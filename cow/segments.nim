## Append-only CRC32-framed segmented blob store (`cow/segments.nim`).
##
## Explicit cold-data storage primitive for `nim-cow`:
## * Stores large cold payloads in sequential CRC32-framed segment files
##   (`seg_<016x>.dat`) without loading payloads into RAM.
## * All shared store metadata, FD LRU entries, and RAM buffers live directly in
##   libc `malloc`/`calloc`/`free` memory (`cow/private/cmem`) — zero Nim GC
##   heap ownership across ephemeral OS threads, even without `-d:useMalloc`.
## * Uses checked raw OS file descriptors (`OsFile`: `write`/`pread`/`fsync`/
##   `ftruncate` with `O_CLOEXEC` and `EINTR` retry loops) with automatic
##   rollback and write-poisoning protection on failed rollbacks.
## * Each record carries a 16-byte header (`"CREC"` magic + length + headerCrc +
##   payloadCrc) for deterministic O(1) torn-tail vs mid-segment corruption
##   detection without false truncations.
## * Supports atomic immutable per-segment sidecar indexes (`seg_<016x>.idx`),
##   targeted `preadIndexBody`, crash-atomic `dropSegment`, and atomic CRC32-
##   framed manifest metadata (`meta_<name>.meta`) with strict name validation.
## * Runs identically on a real directory (`dir != ""`) or a virtual in-RAM disk
##   (`dir == ""`) with deterministic `crash(corruptTail = true)` fault injection.

{.push raises: [].}

import std/[atomics, locks, os, strutils, typetraits]
import results
import ./[crc32, types]
import ./private/[cmem, fsops, ids]

export results

const
  SegDataMagic* = [byte('C'), byte('S'), byte('E'), byte('G')]
  SegRecMagic* = [byte('C'), byte('R'), byte('E'), byte('C')]
  SegIdxMagic* = [byte('C'), byte('I'), byte('D'), byte('X')]
  SegMetaMagic* = [byte('C'), byte('M'), byte('E'), byte('T')]
  SegFormatVersion* = 1'u32
  SegHeaderSize* = 20
    ## `.dat` file header layout: `[4B "CSEG"][4B version][8B unique incarnation][4B headerCrc]`.
  SegTaggedHeaderSize* = 8
    ## `.meta` frame header layout: `[4B "CMET"][4B version]`, then the body and a 4-byte CRC.
  SegIdxHeaderSize* = 24
    ## `.idx` frame header layout: `[4B "CIDX"][4B version][8B datIncarnation][8B datSize]`,
    ## then the body and a 4-byte CRC of all preceding bytes. The two `.dat` fields
    ## bind the sidecar to the exact sealed `.dat` file.
  SegRecordHeaderSize* = 16
    ## Record header layout: `[4B "CREC"][4B payloadLen][4B headerCrc(0..7)][4B payloadCrc]`.

type
  SegmentLoc* = object
    ## 24-byte binary POD locator to a single CRC32-framed record inside a
    ## segment file (`supportsCopyMem == true`).
    segId*: uint64
    offset*: uint32      ## Byte offset of the record header inside `seg_<id>.dat`.
    len*: uint32         ## Payload byte length (excluding `SegRecordHeaderSize`).
    incarnation*: uint64 ## Unique 64-bit segment incarnation stamped in `.dat` header.

  ReadFdBox = object
    segId: uint64
    file: OsFile
    refs: int      # 1 while cached in `readFds`, +1 per concurrent unlocked reader
    detached: bool # true once evicted, dropped, or closed

  SegSizeEntry = object
    segId: uint64
    size: uint64
    incarnation: uint64
    truncGen: uint64
    syncedBytes: uint64
    synced: bool
    dirSynced: bool

  RamSegEntry = object
    segId: uint64
    buf: CBuf

  RamMetaEntry = object
    name: CBytes
    buf: CBuf

  SegCloseState = enum
    scsOpen
    scsClosing
    scsClosed

  SegmentAppendEvent* = object
    ## Stack-allocated snapshot of segment store metrics captured atomically
    ## right after `append()` commits a record (and before `SegmentHooks.onAppend`
    ## runs outside the store lock).
    segId*: uint64
    loc*: SegmentLoc
    segDataBytes*: uint64
    totalBytes*: uint64
    segmentCount*: int
    synced*: bool

  SegmentStore* = object
    ## Copyable, thread-safe handle to a segmented append-only blob store.
    raw: ptr SegmentStoreState

  SegmentHooks* = object
    ## Bare-metal Layer 0 POD callback table (`supportsCopyMem == true`, zero
    ## Nim GC references) attached once at `openSegmentStore`.
    ##
    ## Every callback runs **outside** the store's internal lock, so hooks may
    ## freely invoke `s.syncSegment()`, `s.dropSegment()`, `s.sealIndex()`,
    ## `s.totalBytes()`, `s.listSegments()`, etc. without deadlocking. Compose
    ## multiple independent policies with `SegmentMux` (`cow/hooks.nim`).
    ##
    ## Threading contract: if `onClose` joins a background worker thread owned
    ## by the hook, that worker thread must exit by dropping its handle copy
    ## without calling `s.close()` / `s.closeChecked()`.
    ctx*: pointer
    onAttach*: proc(ctx: pointer, s: SegmentStore): Result[void, CowError] {.nimcall, gcsafe, raises: [].}
    onBeforeAppend*: proc(ctx: pointer, s: SegmentStore, segId: uint64): Result[void, CowError] {.nimcall, gcsafe, raises: [].}
      ## Runs before `append` writes a record to `segId`. An error stops the
      ## append before it writes any byte, so the caller can retry safely.
    onAppend*: proc(ctx: pointer, s: SegmentStore, ev: SegmentAppendEvent): Result[void, CowError] {.nimcall, gcsafe, raises: [].}
      ## Runs after `append` wrote the record. An error does not undo the write.
    onSync*: proc(ctx: pointer, s: SegmentStore, segId: uint64) {.nimcall, gcsafe, raises: [].}
    onSealIndex*: proc(ctx: pointer, s: SegmentStore, segId: uint64, indexBytes: uint64) {.nimcall, gcsafe, raises: [].}
    onDrop*: proc(ctx: pointer, s: SegmentStore, segId: uint64, totalBytes: uint64) {.nimcall, gcsafe, raises: [].}
    onCrash*: proc(ctx: pointer, s: SegmentStore) {.nimcall, gcsafe, raises: [].}
    onClose*: proc(ctx: pointer, s: SegmentStore): Result[void, CowError] {.nimcall, gcsafe, raises: [].}
    onDestroy*: proc(ctx: pointer) {.nimcall, gcsafe, raises: [].}

  SegmentStoreState = object
    id: uint32
    dir: CBytes
    dirLock: DirLock
    writeLock: Lock ## Outer lock serializing writers, disk sync/seal/meta/drop I/O, crash, and close teardown.
    lock: Lock      ## Inner state lock protecting in-memory sizes, read-FD LRU, and lifecycle state.
    closeCond: Cond
    closeState: SegCloseState
    closingTid: int
    activeHookCalls: int
    hooksClosingDone: bool
    closeHadErr: bool
    closeErrKind: CowErrorKind
    closeErrMsg: CBytes
    handleRefs: Atomic[int]
    closed: bool
    # Disk mode handles (write* fields owned exclusively by `writeLock`)
    writeSegId: uint64
    writeFile: OsFile
    writeSize: uint64
    writeIncarnation: uint64
    writeDirSynced: bool
    hasUnsyncedDropUnlink: bool
    inFlightAppendSegId: uint64
    inFlightAppendTargetSize: uint64
    poisonedSegs: CVec[uint64]
    pendingDrops: CVec[uint64]
    verifyExternalChanges: bool
    readFds: CVec[ptr ReadFdBox] # Tiny LRU capped at maxOpenReadFds
    maxOpenReadFds: int
    activeReads: int
    activeIters: int
    when defined(windows):
      winReadDrainWaiters: int
    # Sorted O(log S) size & incarnation accounting across disk and RAM modes
    datSizes: CVec[SegSizeEntry]
    idxSizes: CVec[SegSizeEntry]
    trackedBytes: uint64
    # RAM virtual-disk mode buffers (`dir.len == 0`, 100% libc storage, sorted by segId)
    ramData: CVec[RamSegEntry]
    ramIdx: CVec[RamSegEntry]
    ramMeta: CVec[RamMetaEntry]
    # Monotonic recovery generation
    nextTruncGen: uint64
    hooks: SegmentHooks

static:
  doAssert supportsCopyMem(SegmentLoc)
  doAssert sizeof(SegmentLoc) == 24
  doAssert supportsCopyMem(SegmentHooks)

func isEmpty*(h: SegmentHooks): bool {.inline.} =
  ## Returns `true` if `h` has no callbacks and a nil `ctx`.
  h.ctx.isNil and h.onAttach.isNil and h.onBeforeAppend.isNil and h.onAppend.isNil and h.onSync.isNil and
    h.onSealIndex.isNil and h.onDrop.isNil and h.onCrash.isNil and
    h.onClose.isNil and h.onDestroy.isNil

proc destroy*(h: var SegmentHooks) {.inline, gcsafe.} =
  ## Idempotently destroys an unconsumed `SegmentHooks` (e.g. a `mux.toHooks()`
  ## or `chainSegmentHooks(...)` value aborted before calling `openSegmentStore`).
  let d = h.onDestroy
  let c = h.ctx
  h = default(SegmentHooks)
  if not d.isNil:
    d(c)

# --- Process-global segment store registry (100% libc memory, gcsafe) --------

type SegRegSlot = object
  id: uint32
  raw: ptr SegmentStoreState

var
  gSegRegLock: Lock
  gNextSegStoreId: uint32
  gSegRegData: ptr UncheckedArray[SegRegSlot]
  gSegRegLen: int
  gSegRegCap: int

initLock(gSegRegLock)

proc segIdInUseLocked(id: uint32): bool {.gcsafe.} =
  for i in 0 ..< gSegRegLen:
    if gSegRegData[i].id == id:
      return true
  false

proc allocAndRegisterSegStore(raw: ptr SegmentStoreState): uint32 {.gcsafe.} =
  withLock gSegRegLock:
    var candidate = gNextSegStoreId + 1'u32
    if candidate == 0'u32:
      candidate = 1'u32
    while segIdInUseLocked(candidate):
      inc candidate
      if candidate == 0'u32:
        candidate = 1'u32
    gNextSegStoreId = candidate
    if gSegRegLen == gSegRegCap:
      let newCap = if gSegRegCap == 0: 16 else: gSegRegCap * 2
      let next = cast[ptr UncheckedArray[SegRegSlot]](
        cCalloc(newCap, sizeof(SegRegSlot))
      )
      if gSegRegLen > 0:
        copyMem(next, gSegRegData, gSegRegLen * sizeof(SegRegSlot))
      cFree(gSegRegData)
      gSegRegData = next
      gSegRegCap = newCap
    raw.id = candidate
    gSegRegData[gSegRegLen] = SegRegSlot(id: candidate, raw: raw)
    inc gSegRegLen
    return candidate

proc unregisterSegStore(id: uint32) {.gcsafe.} =
  if id == 0'u32:
    return
  withLock gSegRegLock:
    for i in 0 ..< gSegRegLen:
      if gSegRegData[i].id == id:
        gSegRegData[i] = gSegRegData[gSegRegLen - 1]
        dec gSegRegLen
        return

proc destroySegmentHooks(h: var SegmentHooks) {.inline, gcsafe.} =
  destroy(h)

proc nextSegIncarnation(): uint64 {.inline, gcsafe.} =
  ## Generates a strictly non-zero 64-bit segment incarnation nonce that is
  ## unique across same-process drop+recreate cycles and across restarts.
  newRandomId64()

func mixSegmentFingerprint*(incarnation, dataBytes: uint64): uint64 {.inline.} =
  ## Deterministic non-zero 64-bit segment fingerprint combining a segment's
  ## unique creation `incarnation` and its current `.dat` byte length (`0` if
  ## uninitialized or empty). Guarantees any drop+rewrite (even identical length
  ## with a middle-record edit) produces a strictly distinct fingerprint.
  if incarnation == 0'u64 or dataBytes <= uint64(SegHeaderSize):
    return 0'u64
  let h = splitMix64(incarnation xor splitMix64(dataBytes * 0x9E3779B97F4A7C15'u64))
  if h == 0'u64: 1'u64 else: h

func putU32LE(dst: var openArray[byte], pos: int, v: uint32) {.inline.} =
  dst[pos] = byte(v and 0xFF'u32)
  dst[pos + 1] = byte((v shr 8) and 0xFF'u32)
  dst[pos + 2] = byte((v shr 16) and 0xFF'u32)
  dst[pos + 3] = byte((v shr 24) and 0xFF'u32)

func getU32LE(src: openArray[byte], pos: int): uint32 {.inline.} =
  uint32(src[pos]) or
    (uint32(src[pos + 1]) shl 8) or
    (uint32(src[pos + 2]) shl 16) or
    (uint32(src[pos + 3]) shl 24)

func putU64LE(dst: var openArray[byte], pos: int, v: uint64) {.inline.} =
  for i in 0 ..< 8:
    dst[pos + i] = byte((v shr (i * 8)) and 0xFF'u64)

func getU64LE(src: openArray[byte], pos: int): uint64 {.inline.} =
  var v = 0'u64
  for i in 0 ..< 8:
    v = v or (uint64(src[pos + i]) shl (i * 8))
  v

func segHex(segId: uint64): string {.inline.} =
  toHex(segId, 16).toLowerAscii()

func datPath(dir: string, segId: uint64): string {.inline.} =
  dir / ("seg_" & segHex(segId) & ".dat")

func idxPath(dir: string, segId: uint64): string {.inline.} =
  dir / ("seg_" & segHex(segId) & ".idx")

func idxTmpPath(dir: string, segId: uint64): string {.inline.} =
  dir / ("seg_" & segHex(segId) & ".idx.tmp")

func dropMarkerPath(dir: string, segId: uint64): string {.inline.} =
  dir / ("seg_" & segHex(segId) & ".drop")

func isWindowsReservedStem(stemLower: string): bool =
  case stemLower
  of "con", "prn", "aux", "nul",
     "com1", "com2", "com3", "com4", "com5", "com6", "com7", "com8", "com9",
     "lpt1", "lpt2", "lpt3", "lpt4", "lpt5", "lpt6", "lpt7", "lpt8", "lpt9":
    true
  else:
    false

func validateAndNormMetaName(name: string): Result[string, CowError] =
  ## Validates metadata name (1..128 safe ASCII characters, no traversal,
  ## no leading/trailing dot, no Windows reserved device names) and normalizes
  ## to lowercase for case-consistent disk & RAM behavior.
  if name.len == 0 or name.len > 128:
    return err(cowErr(cowInvalidArg, "metadata name must be 1..128 safe ASCII characters"))
  if name == "." or name == ".." or ".." in name or name[0] == '.' or name[^1] == '.':
    return err(cowErr(cowInvalidArg, "invalid metadata name (path traversal or dot edge rejected)"))
  for ch in name:
    if ch notin {'a' .. 'z', 'A' .. 'Z', '0' .. '9', '_', '-', '.'}:
      return err(cowErr(cowInvalidArg, "invalid character in metadata name: `" & name & "`"))
  let norm = name.toLowerAscii()
  let dotPos = norm.find('.')
  let stem = if dotPos >= 0: norm[0 ..< dotPos] else: norm
  if isWindowsReservedStem(stem):
    return err(cowErr(cowInvalidArg, "reserved device name rejected as metadata name: `" & name & "`"))
  ok(norm)

func metaPath(dir, normName: string): string {.inline.} =
  dir / ("meta_" & normName & ".meta")

func metaTmpPath(dir, normName: string): string {.inline.} =
  dir / ("meta_" & normName & ".meta.tmp")

func parseSegFilename(name, ext: string, segId: var uint64): bool =
  if not name.startsWith("seg_") or not name.endsWith(ext):
    return false
  let mid = name[4 ..< (name.len - ext.len)]
  if mid.len != 16:
    return false
  for ch in mid:
    if ch notin {'0' .. '9', 'a' .. 'f', 'A' .. 'F'}:
      return false
  try:
    segId = fromHex[uint64](mid)
    true
  except CatchableError:
    false

func isCowMetaFilename(name, ext: string): bool =
  if not name.startsWith("meta_") or not name.endsWith(ext):
    return false
  let inner = name[5 ..< (name.len - ext.len)]
  validateAndNormMetaName(inner).isOk

func isCowTombFile(name: string): bool =
  let idx = name.find(".tomb.")
  if idx < 0:
    return false
  let base = name[0 ..< idx]
  var id: uint64
  parseSegFilename(base, ".dat", id) or parseSegFilename(base, ".idx", id)

func isCowStoreFile(name: string): bool =
  var id: uint64
  parseSegFilename(name, ".dat", id) or
    parseSegFilename(name, ".idx", id) or
    parseSegFilename(name, ".idx.tmp", id) or
    parseSegFilename(name, ".drop", id) or
    isCowTombFile(name) or
    isCowMetaFilename(name, ".meta") or
    isCowMetaFilename(name, ".meta.tmp")

func isCowTempFile(name: string): bool =
  var id: uint64
  parseSegFilename(name, ".idx.tmp", id) or
    isCowTombFile(name) or
    isCowMetaFilename(name, ".meta.tmp")

# --- Libc sorted CVec O(log S) lookup helpers (zero Nim GC heap) -------------

proc lowerBoundSize(v: CVec[SegSizeEntry], segId: uint64): int {.inline, gcsafe.} =
  var lo = 0
  var hi = v.len
  while lo < hi:
    let mid = lo + ((hi - lo) shr 1)
    if v[mid].segId < segId:
      lo = mid + 1
    else:
      hi = mid
  lo

proc findSizeIdx(v: CVec[SegSizeEntry], segId: uint64): int {.inline, gcsafe.} =
  let lo = lowerBoundSize(v, segId)
  if lo < v.len and v[lo].segId == segId: lo else: -1

proc getSize(v: CVec[SegSizeEntry], segId: uint64): uint64 {.inline, gcsafe.} =
  let idx = findSizeIdx(v, segId)
  if idx >= 0: v[idx].size else: 0'u64

proc lowerBoundRamSeg(v: CVec[RamSegEntry], segId: uint64): int {.inline, gcsafe.} =
  var lo = 0
  var hi = v.len
  while lo < hi:
    let mid = lo + ((hi - lo) shr 1)
    if v[mid].segId < segId:
      lo = mid + 1
    else:
      hi = mid
  lo

proc findRamSegIdx(v: CVec[RamSegEntry], segId: uint64): int {.inline, gcsafe.} =
  let lo = lowerBoundRamSeg(v, segId)
  if lo < v.len and v[lo].segId == segId: lo else: -1

proc insertRamSegLocked(v: var CVec[RamSegEntry], entry: RamSegEntry): int {.gcsafe.} =
  let lo = lowerBoundRamSeg(v, entry.segId)
  if lo < v.len and v[lo].segId == entry.segId:
    v[lo].buf.freeBuf()
    v[lo] = entry
    return lo
  v.reserve(v.len + 1)
  if lo < v.len:
    moveMem(addr v.data[lo + 1], addr v.data[lo], (v.len - lo) * sizeof(RamSegEntry))
  v.data[lo] = entry
  inc v.len
  lo

proc findRamMetaIdx(v: CVec[RamMetaEntry], normName: string): int {.inline, gcsafe.} =
  for i in 0 ..< v.len:
    if eqCBytesStr(v[i].name, normName):
      return i
  -1

proc deleteRamSegLocked(v: var CVec[RamSegEntry], segId: uint64) {.gcsafe.} =
  let idx = findRamSegIdx(v, segId)
  if idx >= 0:
    v[idx].buf.freeBuf()
    if idx + 1 < v.len:
      moveMem(addr v.data[idx], addr v.data[idx + 1], (v.len - idx - 1) * sizeof(RamSegEntry))
    dec v.len

proc clearRamSegsLocked(v: var CVec[RamSegEntry]) {.gcsafe.} =
  for i in 0 ..< v.len:
    v[i].buf.freeBuf()
  v.clear()

proc clearRamMetaLocked(v: var CVec[RamMetaEntry]) {.gcsafe.} =
  for i in 0 ..< v.len:
    freeCBytes(v[i].name)
    v[i].buf.freeBuf()
  v.clear()

proc isSegPoisonedLocked(st: ptr SegmentStoreState, segId: uint64): bool {.inline, gcsafe.} =
  for i in 0 ..< st.poisonedSegs.len:
    if st.poisonedSegs[i] == segId:
      return true
  false

proc markSegPoisonedLocked(st: ptr SegmentStoreState, segId: uint64) {.inline, gcsafe.} =
  if not isSegPoisonedLocked(st, segId):
    st.poisonedSegs.add(segId)

proc clearSegPoisonedLocked(st: ptr SegmentStoreState, segId: uint64) {.inline, gcsafe.} =
  for i in 0 ..< st.poisonedSegs.len:
    if st.poisonedSegs[i] == segId:
      st.poisonedSegs[i] = st.poisonedSegs[st.poisonedSegs.len - 1]
      dec st.poisonedSegs.len
      return

proc isSegPendingDropLocked(st: ptr SegmentStoreState, segId: uint64): bool {.inline, gcsafe.} =
  for i in 0 ..< st.pendingDrops.len:
    if st.pendingDrops[i] == segId:
      return true
  false

proc markSegPendingDropLocked(st: ptr SegmentStoreState, segId: uint64) {.inline, gcsafe.} =
  if not isSegPendingDropLocked(st, segId):
    st.pendingDrops.add(segId)

proc clearSegPendingDropLocked(st: ptr SegmentStoreState, segId: uint64) {.inline, gcsafe.} =
  for i in 0 ..< st.pendingDrops.len:
    if st.pendingDrops[i] == segId:
      st.pendingDrops[i] = st.pendingDrops[st.pendingDrops.len - 1]
      dec st.pendingDrops.len
      return

# --- O(log S) sorted byte & incarnation accounting (caller holds `st.lock`) --

proc setSizeEntryLocked(
    vec: var CVec[SegSizeEntry],
    trackedBytes: var uint64,
    segId, newSize: uint64,
    incarnation = 0'u64,
    synced = false,
) {.inline, gcsafe.} =
  let lo = lowerBoundSize(vec, segId)
  let found = lo < vec.len and vec[lo].segId == segId
  let oldSize = if found: vec[lo].size else: 0'u64
  if newSize >= oldSize:
    trackedBytes += (newSize - oldSize)
  else:
    let diff = oldSize - newSize
    trackedBytes = if trackedBytes >= diff: trackedBytes - diff else: 0'u64
  if newSize == 0'u64:
    if found:
      if lo + 1 < vec.len:
        moveMem(addr vec.data[lo], addr vec.data[lo + 1], (vec.len - lo - 1) * sizeof(SegSizeEntry))
      dec vec.len
  else:
    if found:
      vec[lo].size = newSize
      vec[lo].synced = synced
      if incarnation != 0'u64:
        if vec[lo].incarnation != incarnation:
          vec[lo].truncGen = 0'u64
          vec[lo].syncedBytes = 0'u64
          vec[lo].dirSynced = synced
        vec[lo].incarnation = incarnation
      if synced:
        vec[lo].syncedBytes = newSize
        vec[lo].dirSynced = true
      elif vec[lo].syncedBytes > newSize:
        vec[lo].syncedBytes = newSize
    else:
      vec.reserve(vec.len + 1)
      if lo < vec.len:
        moveMem(addr vec.data[lo + 1], addr vec.data[lo], (vec.len - lo) * sizeof(SegSizeEntry))
      vec.data[lo] = SegSizeEntry(
        segId: segId,
        size: newSize,
        incarnation: incarnation,
        syncedBytes: if synced: newSize else: 0'u64,
        synced: synced,
        dirSynced: synced,
      )
      inc vec.len

proc markAllDatDirSyncedLocked(st: ptr SegmentStoreState) {.inline, gcsafe.} =
  for i in 0 ..< st.datSizes.len:
    st.datSizes[i].dirSynced = true

proc restoreSizeEntryLocked(
    vec: var CVec[SegSizeEntry], trackedBytes: var uint64, entry: SegSizeEntry
) {.inline, gcsafe.} =
  if entry.size == 0'u64:
    return
  let lo = lowerBoundSize(vec, entry.segId)
  if lo < vec.len and vec[lo].segId == entry.segId:
    return
  vec.reserve(vec.len + 1)
  if lo < vec.len:
    moveMem(addr vec.data[lo + 1], addr vec.data[lo], (vec.len - lo) * sizeof(SegSizeEntry))
  vec.data[lo] = entry
  inc vec.len
  trackedBytes += entry.size

proc bumpDatTruncGenLocked(st: ptr SegmentStoreState, segId: uint64) {.inline, gcsafe.} =
  inc st.nextTruncGen
  let idx = findSizeIdx(st.datSizes, segId)
  if idx >= 0:
    st.datSizes[idx].truncGen = st.nextTruncGen

proc setDatSizeLocked(
    st: ptr SegmentStoreState, segId, newSize: uint64, incarnation = 0'u64, synced = false
) {.inline, gcsafe.} =
  setSizeEntryLocked(st.datSizes, st.trackedBytes, segId, newSize, incarnation, synced)

proc setIdxSizeLocked(st: ptr SegmentStoreState, segId, newSize: uint64) {.inline, gcsafe.} =
  setSizeEntryLocked(st.idxSizes, st.trackedBytes, segId, newSize, 0'u64)

proc sealedOnDiskLocked(
    st: ptr SegmentStoreState, dir: string, segId: uint64
): Result[bool, CowError] =
  # Loss of a known sidecar must never enable writes or tail repair.
  if findSizeIdx(st.idxSizes, segId) >= 0:
    return ok(true)
  fileExistsStrict(idxPath(dir, segId))

proc parseDataHeader(hdr: openArray[byte], label: string): Result[uint64, CowError] {.inline.} =
  ## Checks the magic, then the header CRC, then the version. A correct CRC
  ## with an unknown version gives `cowUnsupportedFormat`.
  if hdr.len < SegHeaderSize:
    return err(cowErr(cowCorrupt, "truncated segment data header in " & label))
  for i in 0 ..< 4:
    if hdr[i] != SegDataMagic[i]:
      return err(cowErr(cowCorrupt, "bad segment data magic in " & label))
  let storedCrc = getU32LE(hdr, 16)
  if crc32(hdr.toOpenArray(0, 15)) != storedCrc:
    return err(cowErr(cowCorrupt, "corrupted segment data header checksum in " & label))
  let ver = getU32LE(hdr, 4)
  if ver != SegFormatVersion:
    return err(
      cowErr(cowUnsupportedFormat, "unsupported segment data version " & $ver & " in " & label)
    )
  let incarnation = getU64LE(hdr, 8)
  if incarnation == 0:
    return err(cowErr(cowCorrupt, "invalid segment incarnation in " & label))
  ok(incarnation)

func trackedDataError(e: CowError, path: string): CowError =
  if e.kind == cowNotFound:
    cowErr(cowCorrupt, "missing data file for tracked segment " & path)
  else:
    e

proc verifyDataFile(
    f: OsFile, path: string, expected: SegSizeEntry, allowExtraTail = false
): Result[int64, CowError] =
  ## Return the physical size so recovery can detect changes during callbacks.
  let size = osFileSize(f, path)
  if size.isErr:
    return err(trackedDataError(size.error, path))
  if size.value < SegHeaderSize or uint64(size.value) < expected.size or
      (not allowExtraTail and uint64(size.value) != expected.size):
    return err(cowErr(cowCorrupt, "segment size changed in " & path))
  var hdr: array[SegHeaderSize, byte]
  let read = osPreadExact(f, addr hdr[0], SegHeaderSize, 0'i64)
  if read.isErr:
    return err(read.error)
  let parsed = parseDataHeader(hdr, path)
  if parsed.isErr:
    return err(parsed.error)
  if parsed.value != expected.incarnation:
    return err(cowErr(cowCorrupt, "segment incarnation changed in " & path))
  ok(size.value)

proc closeWriteLocked(st: ptr SegmentStoreState) {.gcsafe.}

proc checkSegmentDiskUnderWriteLock(
    st: ptr SegmentStoreState,
    path: string,
    expected: SegSizeEntry,
    sync: bool,
    verifyExternal = true,
): Result[void, CowError] {.gcsafe.} =
  ## Verifies and optionally `osSync`s `path` while holding `st.writeLock` with
  ## `st.lock` UNLOCKED so concurrent `SegmentStore.read()` calls never stall on
  ## `fsync()`. Acquires `st.lock` only on fsyncgate poisoning.
  let active = st.writeFile.open and st.writeSegId == expected.segId
  var f = st.writeFile
  if not active:
    let mode = when defined(windows): (if sync: omReadWrite else: omRead) else: omRead
    let opened = openOsFile(path, mode)
    if opened.isErr:
      return err(trackedDataError(opened.error, path))
    f = opened.value
  defer:
    if not active: closeOsFile(f)
  if verifyExternal:
    let verified = verifyDataFile(f, path, expected)
    if verified.isErr:
      if active:
        closeWriteLocked(st)
      return err(verified.error)
    when defined(windows):
      if active:
        discard st.writeFile.seekAppendEnd()
  if sync:
    let sr = osSync(f)
    if sr.isErr:
      # fsyncgate: a failed fsync on Linux drops dirty-page errors on the fd
      # so a blind retry can falsely return 0. Poison this segment and close
      # its active write handle so recovery/reopen or dropSegment is required.
      if active:
        closeWriteLocked(st)
      withLock st.lock:
        markSegPoisonedLocked(st, expected.segId)
      return err(sr.error)
  ok()

proc refreshSizesFromDiskLocked(
    st: ptr SegmentStoreState, outAllIdxIds: ptr seq[uint64] = nil
): Result[void, CowError] {.gcsafe.} =
  inc st.nextTruncGen
  let refreshGen = st.nextTruncGen
  st.datSizes.clear()
  st.idxSizes.clear()
  st.pendingDrops.clear()
  st.trackedBytes = 0'u64
  if st.dir.len == 0:
    for i in 0 ..< st.ramData.len:
      let sz = uint64(st.ramData[i].buf.len)
      if sz > 0'u64:
        let incVal =
          if st.ramData[i].buf.len >= SegHeaderSize:
            let pr = parseDataHeader(
              st.ramData[i].buf.data.toOpenArray(0, SegHeaderSize - 1),
              "segment " & $st.ramData[i].segId,
            )
            if pr.isOk: pr.value else: 0'u64
          else:
            0'u64
        setDatSizeLocked(st, st.ramData[i].segId, sz, incVal)
    for i in 0 ..< st.datSizes.len:
      st.datSizes[i].truncGen = refreshGen
    for i in 0 ..< st.ramIdx.len:
      let sz = uint64(st.ramIdx[i].buf.len)
      if sz > 0'u64:
        setIdxSizeLocked(st, st.ramIdx[i].segId, sz)
    return ok()
  let dirStr = st.dir.toString()
  var datFiles: seq[tuple[id: uint64, path: string]]
  var idxFiles: seq[tuple[id: uint64, path: string]]
  try:
    for kind, path in walkDir(dirStr):
      if kind != pcFile:
        continue
      let name = extractFilename(path)
      var id: uint64
      if parseSegFilename(name, ".dat", id):
        datFiles.add((id, path))
      elif parseSegFilename(name, ".idx", id):
        idxFiles.add((id, path))
      elif parseSegFilename(name, ".drop", id):
        markSegPendingDropLocked(st, id)
  except CatchableError as e:
    return err(cowErr(cowIo, "cannot scan segment directory `" & dirStr & "`: " & e.msg))

  for item in datFiles:
    var fRes = openOsFile(item.path, omRead)
    if fRes.isErr:
      if fRes.error.kind == cowNotFound:
        continue
      return err(fRes.error)
    var f = fRes.value
    let szRes = osFileSize(f)
    if szRes.isErr:
      closeOsFile(f)
      return err(szRes.error)
    let sz = uint64(max(0'i64, szRes.value))
    var incVal = 0'u64
    if sz >= uint64(SegHeaderSize):
      var hdr: array[SegHeaderSize, byte]
      let pr = osPreadExact(f, addr hdr[0], SegHeaderSize, 0'i64)
      if pr.isErr:
        closeOsFile(f)
        return err(pr.error)
      let parsed = parseDataHeader(hdr, item.path)
      if parsed.isOk:
        incVal = parsed.value
      elif parsed.error.kind == cowUnsupportedFormat:
        closeOsFile(f)
        return err(parsed.error)
    closeOsFile(f)
    if sz > 0'u64:
      setDatSizeLocked(st, item.id, sz, incVal)
  for i in 0 ..< st.datSizes.len:
    st.datSizes[i].truncGen = refreshGen
    st.datSizes[i].dirSynced = true

  for item in idxFiles:
    if not outAllIdxIds.isNil:
      outAllIdxIds[].add(item.id)
    var fRes = openOsFile(item.path, omRead)
    if fRes.isErr:
      if fRes.error.kind == cowNotFound:
        continue
      return err(fRes.error)
    var f = fRes.value
    let szRes = osFileSize(f)
    closeOsFile(f)
    if szRes.isErr:
      return err(szRes.error)
    let sz = uint64(max(0'i64, szRes.value))
    if sz > 0'u64:
      setIdxSizeLocked(st, item.id, sz)
  # Sealed data skips the full recovery scan. Its header must still exist
  # and have passed parseDataHeader above to establish the segment identity.
  for i in 0 ..< st.idxSizes.len:
    let segId = st.idxSizes[i].segId
    let idx = findSizeIdx(st.datSizes, segId)
    if idx < 0 or st.datSizes[idx].incarnation == 0'u64:
      return err(cowErr(cowCorrupt, "missing or invalid data header for sealed segment " & $segId))
  ok()

# --- FD management & lifecycle -----------------------------------------------

proc closeWriteLocked(st: ptr SegmentStoreState) {.gcsafe.} =
  if st.writeFile.open:
    closeOsFile(st.writeFile)
    st.writeSegId = 0'u64
    st.writeSize = 0'u64
    st.writeIncarnation = 0'u64
    st.writeDirSynced = true

proc deleteReadFdAtLocked(st: ptr SegmentStoreState, idx: int) {.inline, gcsafe.} =
  for j in idx ..< st.readFds.len - 1:
    st.readFds[j] = st.readFds[j + 1]
  dec st.readFds.len

proc dropReadFdBoxRefLocked(box: ptr ReadFdBox) {.inline, gcsafe.} =
  dec box.refs
  if box.refs <= 0:
    closeOsFile(box.file)
    cFree(box)

proc closeReadForSegLocked(st: ptr SegmentStoreState, segId: uint64): bool {.discardable, gcsafe.} =
  ## Detaches any cached read descriptors for `segId`. Returns `true` if any
  ## detached descriptor still has in-flight unlocked readers.
  var i = 0
  while i < st.readFds.len:
    if st.readFds[i].segId == segId:
      let box = st.readFds[i]
      deleteReadFdAtLocked(st, i)
      box.detached = true
      if box.refs > 1:
        result = true
      dropReadFdBoxRefLocked(box)
    else:
      inc i

proc closeAllFdsLocked(st: ptr SegmentStoreState) {.gcsafe.} =
  closeWriteLocked(st)
  for i in 0 ..< st.readFds.len:
    let box = st.readFds[i]
    box.detached = true
    dropReadFdBoxRefLocked(box)
  st.readFds.clear()

proc destroySegState(raw: ptr SegmentStoreState) {.gcsafe.} =
  if raw.isNil:
    return
  unregisterSegStore(raw.id)
  var hooksToDestroy: SegmentHooks
  withLock raw.lock:
    raw.closed = true
    raw.closeState = scsClosed
    raw.hooksClosingDone = true
    hooksToDestroy = raw.hooks
    raw.hooks = default(SegmentHooks)
    closeAllFdsLocked(raw)
    releaseDirLock(raw.dirLock)
    clearRamSegsLocked(raw.ramData)
    clearRamSegsLocked(raw.ramIdx)
    clearRamMetaLocked(raw.ramMeta)
    raw.ramData.freeVec()
    raw.ramIdx.freeVec()
    raw.ramMeta.freeVec()
    raw.datSizes.freeVec()
    raw.idxSizes.freeVec()
    raw.readFds.freeVec()
    raw.poisonedSegs.freeVec()
    raw.pendingDrops.freeVec()
    freeCBytes(raw.closeErrMsg)
    freeCBytes(raw.dir)
  deinitCond(raw.closeCond)
  deinitLock(raw.lock)
  deinitLock(raw.writeLock)
  cFree(raw)
  destroySegmentHooks(hooksToDestroy)

proc closeSegRawFromDestroy(raw: ptr SegmentStoreState) {.gcsafe.}

proc retainSegStoreRef(raw: ptr SegmentStoreState) {.inline, gcsafe.} =
  if not raw.isNil:
    discard raw.handleRefs.fetchAdd(1, moRelaxed)

proc dropSegStoreRef(raw: ptr SegmentStoreState) {.gcsafe.} =
  if not raw.isNil:
    if raw.handleRefs.fetchSub(1, moAcquireRelease) == 1:
      var needClose = false
      withLock raw.lock:
        needClose = raw.closeState == scsOpen and not raw.hooks.onClose.isNil
      if needClose:
        raw.handleRefs.store(1, moRelease)
        closeSegRawFromDestroy(raw)
        return
      destroySegState(raw)

proc `=destroy`*(s: SegmentStore) =
  dropSegStoreRef(s.raw)

proc `=copy`*(dest: var SegmentStore, src: SegmentStore) =
  if dest.raw == src.raw:
    return
  if not src.raw.isNil:
    discard src.raw.handleRefs.fetchAdd(1, moRelaxed)
  dropSegStoreRef(dest.raw)
  dest.raw = src.raw

proc `=dup`*(src: SegmentStore): SegmentStore =
  if not src.raw.isNil:
    discard src.raw.handleRefs.fetchAdd(1, moRelaxed)
  result.raw = src.raw

proc tryEnterSegHookLocked(
    st: ptr SegmentStoreState, allowDuringClosing: bool
): bool {.inline, gcsafe.} =
  if st.closeState == scsClosed or st.hooksClosingDone:
    return false
  if st.closeState == scsClosing and not allowDuringClosing:
    return false
  inc st.activeHookCalls
  true

proc isSegClosedForCallerLocked(st: ptr SegmentStoreState): bool {.inline, gcsafe.} =
  if st.closed:
    return true
  when compileOption("threads"):
    if st.closeState == scsClosing and
        getThreadId() != st.closingTid and not tlsInHookRaw(st):
      return true
  false

when defined(windows):
  proc waitWinReadDrainLocked(st: ptr SegmentStoreState) {.inline, gcsafe.} =
    while not st.closed and st.winReadDrainWaiters > 0:
      wait(st.closeCond, st.lock)

  proc beginWinReadDrainUnderWriteLock(st: ptr SegmentStoreState) {.inline, gcsafe.} =
    ## Caller holds `st.writeLock` and NOT `st.lock`. Blocks new Windows readers
    ## and waits for all in-flight `activeReads` to finish without yielding
    ## `writeLock` (safe because readers never acquire `writeLock` or run hooks).
    ## Returns with `st.lock` HELD.
    acquire(st.lock)
    inc st.winReadDrainWaiters
    while not st.closed and st.activeReads > 0:
      wait(st.closeCond, st.lock)

  proc endWinReadDrainLocked(st: ptr SegmentStoreState) {.inline, gcsafe.} =
    ## Pairs with `beginWinReadDrainUnderWriteLock` and releases `st.lock`.
    dec st.winReadDrainWaiters
    if st.winReadDrainWaiters == 0:
      broadcast(st.closeCond)
    release(st.lock)

proc reserveSegHookLocked(
    st: ptr SegmentStoreState, allowDuringClosing: bool
): bool {.inline, gcsafe.} =
  ## Atomically reserves an in-flight hook slot + handle reference while `st.lock`
  ## is STILL held, eliminating any TOCTOU window between releasing `st.lock` and
  ## a racing `close()` entering `scsClosing`.
  if tryEnterSegHookLocked(st, allowDuringClosing):
    retainSegStoreRef(st)
    return true
  false

proc finishSegHook(raw: ptr SegmentStoreState) {.inline, gcsafe.} =
  tlsPopHookRaw()
  withLock raw.lock:
    dec raw.activeHookCalls
    if raw.closeState != scsOpen:
      broadcast(raw.closeCond)
  dropSegStoreRef(raw)

proc fireAppendHookReserved(
    s: SegmentStore, ev: SegmentAppendEvent
): Result[void, CowError] {.inline, gcsafe.} =
  let raw = s.raw
  tlsPushHookRaw(raw)
  defer:
    finishSegHook(raw)
  raw.hooks.onAppend(raw.hooks.ctx, s, ev)

proc fireBeforeAppendHookReserved(
    s: SegmentStore, segId: uint64
): Result[void, CowError] {.inline, gcsafe.} =
  let raw = s.raw
  tlsPushHookRaw(raw)
  defer:
    finishSegHook(raw)
  raw.hooks.onBeforeAppend(raw.hooks.ctx, s, segId)

proc fireSyncHookReserved(s: SegmentStore, segId: uint64) {.inline, gcsafe.} =
  let raw = s.raw
  tlsPushHookRaw(raw)
  defer:
    finishSegHook(raw)
  raw.hooks.onSync(raw.hooks.ctx, s, segId)

proc fireSealIndexHookReserved(
    s: SegmentStore, segId: uint64, indexBytes: uint64
) {.inline, gcsafe.} =
  let raw = s.raw
  tlsPushHookRaw(raw)
  defer:
    finishSegHook(raw)
  raw.hooks.onSealIndex(raw.hooks.ctx, s, segId, indexBytes)

proc fireDropHookReserved(
    s: SegmentStore, segId: uint64, totalBytes: uint64
) {.inline, gcsafe.} =
  let raw = s.raw
  tlsPushHookRaw(raw)
  defer:
    finishSegHook(raw)
  raw.hooks.onDrop(raw.hooks.ctx, s, segId, totalBytes)

proc fireSegCrashHookReserved(s: SegmentStore) {.inline, gcsafe.} =
  let raw = s.raw
  tlsPushHookRaw(raw)
  defer:
    finishSegHook(raw)
  raw.hooks.onCrash(raw.hooks.ctx, s)

func isNil*(s: SegmentStore): bool {.inline.} =
  ## Returns `true` if `s` is an uninitialized `SegmentStore` handle.
  s.raw.isNil

func id*(s: SegmentStore): uint32 {.inline.} =
  ## Returns the process-local numeric store identifier (`0` if nil).
  if s.raw.isNil: 0'u32 else: s.raw.id

proc segmentStoreById*(storeId: uint32): Result[SegmentStore, CowError] {.gcsafe.} =
  ## Looks up an open `SegmentStore` by its numeric `storeId` (thread-safe & gcsafe).
  ## Uses a CAS loop on `handleRefs > 0` so a closing store can never be
  ## resurrected into a use-after-free.
  if storeId == 0'u32:
    return err(cowErr(cowInvalidArg, "invalid segment store id 0"))
  withLock gSegRegLock:
    for i in 0 ..< gSegRegLen:
      if gSegRegData[i].id == storeId:
        let r = gSegRegData[i].raw
        var cur = r.handleRefs.load(moAcquire)
        while cur > 0:
          if r.handleRefs.compareExchange(cur, cur + 1, moAcquireRelease, moAcquire):
            return ok(SegmentStore(raw: r))
        return err(cowErr(cowClosed, "segment store #" & $storeId & " is closing"))
  err(cowErr(cowNotFound, "segment store #" & $storeId & " is not open"))

proc makeDataHeader(incarnation: uint64): array[SegHeaderSize, byte] {.inline.} =
  for i in 0 ..< 4:
    result[i] = SegDataMagic[i]
  putU32LE(result, 4, SegFormatVersion)
  putU64LE(result, 8, incarnation)
  putU32LE(result, 16, crc32(result.toOpenArray(0, 15)))

proc computeRecordCrc(payloadLen: uint32, data: openArray[byte]): uint32 {.inline.} =
  var lenBuf: array[4, byte]
  putU32LE(lenBuf, 0, payloadLen)
  var c = crc32Update(0xFFFFFFFF'u32, lenBuf)
  if data.len > 0:
    c = crc32Update(c, data)
  not c

proc buildRecordHeader(payloadLen: uint32, payloadCrc: uint32): array[SegRecordHeaderSize, byte] {.inline.} =
  for i in 0 ..< 4:
    result[i] = SegRecMagic[i]
  putU32LE(result, 4, payloadLen)
  let hdrCrc = crc32(result.toOpenArray(0, 7))
  putU32LE(result, 8, hdrCrc)
  putU32LE(result, 12, payloadCrc)

proc parseRecordHeader(
    hdr: openArray[byte],
    outLen: var uint32,
    outPayloadCrc: var uint32,
): bool {.inline.} =
  ## Returns `true` iff magic is `"CREC"` AND the 4-byte `headerCrc` verifies.
  if hdr.len < SegRecordHeaderSize:
    return false
  if hdr[0] != SegRecMagic[0] or hdr[1] != SegRecMagic[1] or
      hdr[2] != SegRecMagic[2] or hdr[3] != SegRecMagic[3]:
    return false
  outLen = getU32LE(hdr, 4)
  let storedHdrCrc = getU32LE(hdr, 8)
  outPayloadCrc = getU32LE(hdr, 12)
  crc32(hdr.toOpenArray(0, 7)) == storedHdrCrc

# --- Framed sidecar index (`.idx`) & metadata (`.meta`) codecs ---------------

proc encodeTaggedFrame(magic: array[4, byte], body: openArray[byte]): seq[byte] =
  result = newSeq[byte](SegTaggedHeaderSize + body.len + 4)
  for i in 0 ..< 4:
    result[i] = magic[i]
  putU32LE(result, 4, SegFormatVersion)
  if body.len > 0:
    copyMem(addr result[SegTaggedHeaderSize], unsafeAddr body[0], body.len)
  let crc = crc32(result.toOpenArray(0, SegTaggedHeaderSize + body.len - 1))
  putU32LE(result, SegTaggedHeaderSize + body.len, crc)

proc checkTaggedFrame(
    magic: array[4, byte], label: string, raw: openArray[byte], headerSize: int
): Result[void, CowError] =
  ## Checks the magic, then the whole-frame CRC, then the version. A correct
  ## CRC with an unknown version gives `cowUnsupportedFormat`.
  if raw.len < headerSize + 4:
    return err(cowErr(cowCorrupt, label & " truncated"))
  for i in 0 ..< 4:
    if raw[i] != magic[i]:
      return err(cowErr(cowCorrupt, "bad " & label & " magic"))
  let bodyEnd = raw.len - 4
  if crc32(raw.toOpenArray(0, bodyEnd - 1)) != getU32LE(raw, bodyEnd):
    return err(cowErr(cowBitRot, label & " checksum mismatch"))
  let ver = getU32LE(raw, 4)
  if ver != SegFormatVersion:
    return err(cowErr(cowUnsupportedFormat, "unsupported " & label & " version " & $ver))
  ok()

proc decodeTaggedFrame(
    magic: array[4, byte], label: string, raw: openArray[byte]
): Result[seq[byte], CowError] =
  let checked = checkTaggedFrame(magic, label, raw, SegTaggedHeaderSize)
  if checked.isErr:
    return err(checked.error)
  let bodyLen = raw.len - SegTaggedHeaderSize - 4
  var body = newSeq[byte](bodyLen)
  if bodyLen > 0:
    copyMem(addr body[0], unsafeAddr raw[SegTaggedHeaderSize], bodyLen)
  ok(body)

proc encodeIdxFrame(datIncarnation, datSize: uint64, body: openArray[byte]): seq[byte] =
  result = newSeq[byte](SegIdxHeaderSize + body.len + 4)
  for i in 0 ..< 4:
    result[i] = SegIdxMagic[i]
  putU32LE(result, 4, SegFormatVersion)
  putU64LE(result, 8, datIncarnation)
  putU64LE(result, 16, datSize)
  if body.len > 0:
    copyMem(addr result[SegIdxHeaderSize], unsafeAddr body[0], body.len)
  let crc = crc32(result.toOpenArray(0, SegIdxHeaderSize + body.len - 1))
  putU32LE(result, SegIdxHeaderSize + body.len, crc)

proc decodeIdxFrame(raw: openArray[byte]): Result[seq[byte], CowError] =
  let checked = checkTaggedFrame(SegIdxMagic, "segment index", raw, SegIdxHeaderSize)
  if checked.isErr:
    return err(checked.error)
  let bodyLen = raw.len - SegIdxHeaderSize - 4
  var body = newSeq[byte](bodyLen)
  if bodyLen > 0:
    copyMem(addr body[0], unsafeAddr raw[SegIdxHeaderSize], bodyLen)
  ok(body)

proc verifyIdxFileBinding(
    path: string, segId: uint64, dat: SegSizeEntry
): Result[void, CowError] {.gcsafe.} =
  ## Checks a sealed `.idx` file on open without a copy of its body: magic,
  ## streaming whole-file CRC, version, and the `.dat` incarnation and size
  ## that `sealIndex` bound into its header.
  let opened = openOsFile(path, omRead)
  if opened.isErr:
    return err(opened.error)
  var f = opened.value
  defer: closeOsFile(f)
  let szRes = osFileSize(f)
  if szRes.isErr:
    return err(szRes.error)
  let size = szRes.value
  if size < int64(SegIdxHeaderSize + 4):
    return err(cowErr(cowCorrupt, "corrupted `.idx` for segment " & $segId & ": segment index truncated"))
  var hdr: array[SegIdxHeaderSize, byte]
  let hr = osPreadExact(f, addr hdr[0], SegIdxHeaderSize, 0'i64)
  if hr.isErr:
    return err(hr.error)
  for i in 0 ..< 4:
    if hdr[i] != SegIdxMagic[i]:
      return err(cowErr(cowCorrupt, "corrupted `.idx` for segment " & $segId & ": bad segment index magic"))
  var buf: array[65536, byte]
  var crc = crc32Update(0xFFFFFFFF'u32, hdr)
  var pos = int64(SegIdxHeaderSize)
  let bodyEnd = size - 4'i64
  while pos < bodyEnd:
    let n = int(min(bodyEnd - pos, int64(buf.len)))
    let pr = osPreadExact(f, addr buf[0], n, pos)
    if pr.isErr:
      return err(pr.error)
    crc = crc32Update(crc, buf.toOpenArray(0, n - 1))
    pos += int64(n)
  var footer: array[4, byte]
  let fr = osPreadExact(f, addr footer[0], 4, bodyEnd)
  if fr.isErr:
    return err(fr.error)
  if (not crc) != getU32LE(footer, 0):
    return err(cowErr(cowCorrupt, "corrupted `.idx` for segment " & $segId & ": segment index checksum mismatch"))
  let ver = getU32LE(hdr, 4)
  if ver != SegFormatVersion:
    return err(
      cowErr(cowUnsupportedFormat, "unsupported segment index version " & $ver & " for segment " & $segId)
    )
  let boundInc = getU64LE(hdr, 8)
  let boundSize = getU64LE(hdr, 16)
  if boundInc != dat.incarnation or boundSize != dat.size:
    return err(
      cowErr(
        cowCorrupt,
        "sealed segment " & $segId & " data does not match its `.idx` (incarnation " &
        $dat.incarnation & "/" & $boundInc & ", size " & $dat.size & "/" & $boundSize & ")",
      )
    )
  ok()

proc writeSegHeaderIo(f: OsFile, incarnation: uint64): Result[void, CowError] {.gcsafe.} =
  ## Writes `incarnation` into the `.dat` header of `f` and syncs it. A tail
  ## repair calls it with a fresh incarnation BEFORE it truncates, so a crash
  ## between the two steps only repeats the repair. After the change, old
  ## `SegmentLoc`s and zone map fingerprints of the segment are stale.
  let hdr = makeDataHeader(incarnation)
  let w = osPwriteAll(f, hdr, 0'i64)
  if w.isErr:
    return err(w.error)
  osSync(f)

# --- Deterministic mid-segment corruption detection helpers ------------------

proc recordValidAtBuf(buf: openArray[byte], pos: int, outEnd: var int): bool =
  if pos < 0 or pos > buf.len - SegRecordHeaderSize:
    return false
  var payLenU, storedCrc: uint32
  if not parseRecordHeader(buf.toOpenArray(pos, pos + SegRecordHeaderSize - 1), payLenU, storedCrc):
    return false
  let avail = buf.len - (pos + SegRecordHeaderSize)
  if uint64(payLenU) > uint64(avail):
    return false
  let payLen = int(payLenU)
  let bodyStart = pos + SegRecordHeaderSize
  let bodyEnd = bodyStart + payLen
  var c: uint32
  if payLen > 0:
    c = computeRecordCrc(payLenU, buf.toOpenArray(bodyStart, bodyEnd - 1))
  else:
    var empty: array[0, byte]
    c = computeRecordCrc(0'u32, empty)
  if c != storedCrc:
    return false
  outEnd = bodyEnd
  true

proc hasValidRecordAfterBuf(buf: openArray[byte], startPos: int): bool =
  ## Scans `buf[startPos ..< buf.len]` for an intact `"CREC"` record (verified
  ## by BOTH `headerCrc` and `payloadCrc`). Conservatively returns `true` if the
  ## CRC budget is exhausted so crafted data can never force silent truncation.
  if startPos < 0 or startPos > buf.len - SegRecordHeaderSize:
    return false
  var i = startPos
  var budget = max(65536'i64, int64(buf.len - startPos) * 2'i64)
  while i <= buf.len - SegRecordHeaderSize:
    if buf[i] == SegRecMagic[0] and buf[i + 1] == SegRecMagic[1] and
        buf[i + 2] == SegRecMagic[2] and buf[i + 3] == SegRecMagic[3]:
      if 8'i64 > budget:
        return true
      budget -= 8'i64
      var payLenU, storedCrc: uint32
      if parseRecordHeader(buf.toOpenArray(i, i + SegRecordHeaderSize - 1), payLenU, storedCrc):
        let avail = buf.len - (i + SegRecordHeaderSize)
        if uint64(payLenU) <= uint64(avail):
          let payLen = int(payLenU)
          let bodyStart = i + SegRecordHeaderSize
          let bodyEnd = bodyStart + payLen
          let work = int64(SegRecordHeaderSize + payLen)
          if work > budget:
            return true
          budget -= work
          var c: uint32
          if payLen > 0:
            c = computeRecordCrc(payLenU, buf.toOpenArray(bodyStart, bodyEnd - 1))
          else:
            var empty: array[0, byte]
            c = computeRecordCrc(0'u32, empty)
          if c == storedCrc:
            return true
    inc i
  false

type
  ScanAfterResult = enum
    sarClean
    sarFoundValid
    sarIoErr

proc recordValidAtDisk(f: OsFile, fileLen, pos: int64, outEnd: var int64): ScanAfterResult =
  if pos < 0'i64 or pos > fileLen - int64(SegRecordHeaderSize):
    return sarClean
  var recHdr: array[SegRecordHeaderSize, byte]
  let hr = osPreadUpTo(f, addr recHdr[0], SegRecordHeaderSize, pos)
  if hr.isErr:
    return sarIoErr
  if hr.value < SegRecordHeaderSize:
    return sarClean
  var payLenU, storedCrc: uint32
  if not parseRecordHeader(recHdr, payLenU, storedCrc):
    return sarClean
  let bodyStart = pos + int64(SegRecordHeaderSize)
  let bodyEnd = bodyStart + int64(payLenU)
  if bodyEnd < bodyStart or bodyEnd > fileLen or uint64(payLenU) > uint64(high(int)):
    return sarClean
  let payLen = int(payLenU)
  var lenBuf: array[4, byte]
  putU32LE(lenBuf, 0, payLenU)
  var crc = crc32Update(0xFFFFFFFF'u32, lenBuf)
  if payLen > 0:
    var chunk = newSeq[byte](min(payLen, 65536))
    var rem = payLen
    var off = bodyStart
    while rem > 0:
      let n = min(rem, chunk.len)
      let pr = osPreadUpTo(f, addr chunk[0], n, off)
      if pr.isErr:
        return sarIoErr
      if pr.value < n:
        return sarClean
      crc = crc32Update(crc, chunk.toOpenArray(0, n - 1))
      off += int64(n)
      rem -= n
  if (not crc) != storedCrc:
    return sarClean
  outEnd = bodyEnd
  sarFoundValid

proc hasValidRecordAfterDisk(f: OsFile, fileLen, startPos: int64): ScanAfterResult =
  ## Streams across the ENTIRE remaining file `[startPos, fileLen)` in bounded
  ## chunks up to 1 MiB (no 4 MiB truncation limit!) looking for any intact `"CREC"`
  ## record. Propagates OS I/O errors strictly as `sarIoErr`, distinguishes genuine
  ## EOF (concurrent tail truncation) cleanly as `sarClean` without `fstat` TOCTOU,
  ## and conservatively returns `sarFoundValid` on budget exhaustion.
  if startPos < 0'i64 or startPos > fileLen - int64(SegRecordHeaderSize):
    return sarClean
  const ChunkSize = 1024 * 1024
  let bufCap = int(min(fileLen - startPos, int64(ChunkSize)))
  var chunk = newSeq[byte](bufCap)
  var effLen = fileLen
  var budget = max(65536'i64, (effLen - startPos) * 2'i64)
  var fileOff = startPos
  while fileOff <= effLen - int64(SegRecordHeaderSize):
    let rem = effLen - fileOff
    let readLen = int(min(rem, int64(bufCap)))
    let pr = osPreadUpTo(f, addr chunk[0], readLen, fileOff)
    if pr.isErr:
      return sarIoErr
    let got = pr.value
    let hitEof = got < readLen
    if hitEof:
      effLen = fileOff + int64(got)
    if got < SegRecordHeaderSize:
      break
    let limit = got - SegRecordHeaderSize
    var i = 0
    while i <= limit:
      if chunk[i] == SegRecMagic[0] and chunk[i + 1] == SegRecMagic[1] and
          chunk[i + 2] == SegRecMagic[2] and chunk[i + 3] == SegRecMagic[3]:
        if 8'i64 > budget:
          return sarFoundValid
        budget -= 8'i64
        var payLenU, storedCrc: uint32
        if parseRecordHeader(chunk.toOpenArray(i, i + SegRecordHeaderSize - 1), payLenU, storedCrc):
          let candOff = fileOff + int64(i)
          let bodyEnd = candOff + int64(SegRecordHeaderSize) + int64(payLenU)
          if bodyEnd >= candOff and bodyEnd <= effLen:
            let work = int64(SegRecordHeaderSize) + int64(payLenU)
            if work > budget:
              return sarFoundValid
            budget -= work
            var dummyEnd = 0'i64
            let rv = recordValidAtDisk(f, effLen, candOff, dummyEnd)
            if rv != sarClean:
              return rv
      inc i
    if hitEof or readLen < bufCap:
      break
    # Overlap by SegRecordHeaderSize - 1 so headers straddling chunks are never missed.
    fileOff += int64(bufCap - (SegRecordHeaderSize - 1))
  sarClean

proc recoverUnsealedSegmentDiskLocked(
    st: ptr SegmentStoreState, segId: uint64
): Result[void, CowError] =
  ## Validates an existing unsealed `.dat` file on open: truncates a genuine
  ## torn tail via `ftruncate` + `fsync`, or returns `cowCorrupt` if intact
  ## later records follow corruption.
  let path = datPath(st.dir.toString(), segId)
  var fRes = openOsFile(path, omRead)
  if fRes.isErr:
    if fRes.error.kind == cowNotFound:
      return ok()
    return err(fRes.error)
  var f = fRes.value
  let szRes = osFileSize(f)
  if szRes.isErr:
    closeOsFile(f)
    return err(szRes.error)
  let fileLen = szRes.value
  if fileLen == 0'i64:
    closeOsFile(f)
    return ok()
  if fileLen < int64(SegHeaderSize):
    closeOsFile(f)
    let tr = truncateFileInPlace(path, 0'i64, sync = true)
    if tr.isErr:
      return err(tr.error)
    setDatSizeLocked(st, segId, 0'u64)
    return ok()
  var hdr: array[SegHeaderSize, byte]
  let hr = osReadExact(f, addr hdr[0], SegHeaderSize)
  if hr.isErr:
    closeOsFile(f)
    return err(hr.error)
  let hdrRes = parseDataHeader(hdr, "`" & path & "`")
  if hdrRes.isErr:
    # An unsealed `.dat` consisting entirely of 0x00 bytes can result from a
    # power cut on `ext4 data=writeback` / NTFS before Sector 0 of a newly
    # created un-fsynced segment reached disk; truncate cleanly to 0 bytes.
    var allZero = true
    for b in hdr:
      if b != 0'u8:
        allZero = false
        break
    if allZero and fileLen > int64(SegHeaderSize):
      var zbuf: array[4096, byte]
      var zpos = int64(SegHeaderSize)
      while zpos < fileLen and allZero:
        let chunk = int(min(int64(zbuf.len), fileLen - zpos))
        let pr = osPreadExact(f, addr zbuf[0], chunk, zpos)
        if pr.isErr:
          allZero = false
          break
        for i in 0 ..< chunk:
          if zbuf[i] != 0'u8:
            allZero = false
            break
        zpos += int64(chunk)
    closeOsFile(f)
    if allZero:
      let tr = truncateFileInPlace(path, 0'i64, sync = true)
      if tr.isErr:
        return err(tr.error)
      setDatSizeLocked(st, segId, 0'u64)
      return ok()
    return err(hdrRes.error)
  let segInc = hdrRes.value

  var pos = int64(SegHeaderSize)
  var validBytes = pos
  var truncated = false
  var corruptMiddle = false
  var recHdr: array[SegRecordHeaderSize, byte]
  var payloadBuf: seq[byte]
  while pos < fileLen:
    if pos + int64(SegRecordHeaderSize) > fileLen:
      truncated = true
      break
    let prHdr = osPreadExact(f, addr recHdr[0], SegRecordHeaderSize, pos)
    if prHdr.isErr:
      closeOsFile(f)
      return err(prHdr.error)
    var payloadLen, storedCrc: uint32
    let hdrOk = parseRecordHeader(recHdr, payloadLen, storedCrc)
    if not hdrOk:
      truncated = true
      let scanRes = hasValidRecordAfterDisk(f, fileLen, pos + 1'i64)
      if scanRes == sarIoErr:
        closeOsFile(f)
        return err(cowErr(cowIo, "I/O error scanning segment " & $segId & " tail"))
      corruptMiddle = scanRes == sarFoundValid
      break
    let endPos = pos + int64(SegRecordHeaderSize) + int64(payloadLen)
    if endPos > fileLen:
      # Header CRC passed -> payloadLen is intact, file genuinely ended mid-record!
      truncated = true
      corruptMiddle = false
      break
    if uint64(payloadLen) > uint64(high(int)):
      # The record is complete on disk, but this build cannot hold it.
      closeOsFile(f)
      return err(
        cowErr(
          cowUnsupportedFormat,
          "segment " & $segId & " record at byte " & $pos & " exceeds this platform's size limit",
        )
      )
    let payLenInt = int(payloadLen)
    payloadBuf.setLen(payLenInt)
    if payLenInt > 0:
      let prPay = osPreadExact(f, addr payloadBuf[0], payLenInt, pos + int64(SegRecordHeaderSize))
      if prPay.isErr:
        closeOsFile(f)
        return err(prPay.error)
    if computeRecordCrc(payloadLen, payloadBuf) != storedCrc:
      truncated = true
      if endPos < fileLen:
        var dummyEnd = 0'i64
        let rv = recordValidAtDisk(f, fileLen, endPos, dummyEnd)
        if rv == sarIoErr:
          closeOsFile(f)
          return err(cowErr(cowIo, "I/O error scanning segment " & $segId & " tail"))
        if rv == sarFoundValid:
          corruptMiddle = true
        else:
          let scanRes = hasValidRecordAfterDisk(f, fileLen, endPos)
          if scanRes == sarIoErr:
            closeOsFile(f)
            return err(cowErr(cowIo, "I/O error scanning segment " & $segId & " tail"))
          corruptMiddle = scanRes == sarFoundValid
      break
    pos = endPos
    validBytes = pos
  closeOsFile(f)
  if corruptMiddle:
    return err(
      cowErr(
        cowCorrupt,
        "corrupted record in middle of segment " & $segId & " at byte " & $validBytes,
      )
    )
  if truncated:
    # Give the repaired segment a new identity BEFORE the truncate, so that no
    # old `SegmentLoc` or zone map can match a later record at a trimmed offset.
    let rw = openOsFile(path, omReadWrite)
    if rw.isErr:
      return err(rw.error)
    var wf = rw.value
    defer: closeOsFile(wf)
    let newInc = nextSegIncarnation()
    let rot = writeSegHeaderIo(wf, newInc)
    if rot.isErr:
      return err(rot.error)
    let tr = osTruncate(wf, validBytes)
    if tr.isErr:
      return err(tr.error)
    let sr = osSync(wf)
    if sr.isErr:
      return err(sr.error)
    discard segInc
    setDatSizeLocked(st, segId, uint64(validBytes), newInc)
  ok()

proc openSegmentStore*(
    dir = "",
    createDir = true,
    deleteData = false,
    hooks: SegmentHooks = default(SegmentHooks),
    maxOpenReadFds = 32,
    verifyExternalChanges = false,
): Result[SegmentStore, CowError] =
  ## Opens a segmented append-only blob store on `dir` (protected by an
  ## exclusive `<dir>/.lock`) or in RAM when `dir == ""`.
  ## * `deleteData = true`: acquires `<dir>/.lock` FIRST, then removes only
  ##   `nim-cow` segment/index/metadata files (`seg_*` and `meta_*.meta*`)
  ##   without touching unrelated files.
  ## * Finishes interrupted drops, verifies sealed data headers and `.idx`
  ##   checksums, and recovers torn tails on unsealed `.dat` segments on open.
  ## * `maxOpenReadFds`: bounded size of the unlocked `pread()` read-FD LRU cache
  ##   (default `32`; clamped to `>= 1`).
  ## * `verifyExternalChanges = true`: opt-in live per-op external-file tamper
  ##   checks (`fstat`/`stat`/header `pread` on every `read()`, `append()`, and
  ##   `syncSegment()`) for hostile directories where third-party processes may
  ##   mutate or unlink files beneath `<dir>/.lock`. Default `false` relies on
  ##   exclusive `<dir>/.lock`, per-record CRC32, and open/recovery/seal checks
  ##   for single-syscall `pread()` / `write()` throughput.
  ## * `hooks`: optional Layer 0 POD callback table (or `SegmentMux.toHooks()`).
  ##   Ownership transfers immediately on call: if opening or `onAttach` fails,
  ##   `hooks.onDestroy(hooks.ctx)` is guaranteed to run.
  var ownedHooks = hooks
  let dirRes = resolveStoreDir(dir)
  if dirRes.isErr:
    destroySegmentHooks(ownedHooks)
    return err(dirRes.error)
  let absDir = dirRes.value
  var dirLock: DirLock
  if absDir.len > 0:
    if not dirExists(absDir):
      if not createDir:
        destroySegmentHooks(ownedHooks)
        return err(cowErr(cowNotFound, "segment directory does not exist: `" & absDir & "`"))
      let cr = createDirDurable(absDir)
      if cr.isErr:
        destroySegmentHooks(ownedHooks)
        return err(cowErr(cr.error.kind, "cannot prepare segment directory: " & $cr.error))
    # CRITICAL: acquire exclusive lock BEFORE deleteData touches any files!
    let lkRes = acquireDirLock(absDir)
    if lkRes.isErr:
      destroySegmentHooks(ownedHooks)
      return err(lkRes.error)
    dirLock = lkRes.value
    try:
      var pendingDrops: seq[uint64]
      for kind, path in walkDir(absDir):
        if kind != pcFile:
          continue
        let name = extractFilename(path)
        if deleteData:
          if isCowStoreFile(name):
            let ur = unlinkFileSafe(path, syncDir = false)
            if ur.isErr:
              releaseDirLock(dirLock)
              destroySegmentHooks(ownedHooks)
              return err(ur.error)
        else:
          var dropId: uint64
          if parseSegFilename(name, ".drop", dropId):
            pendingDrops.add(dropId)
          elif isCowTempFile(name):
            discard unlinkFileSafe(path, syncDir = false)
      # Complete any interrupted dropSegment cleanly — NEVER unlink `.drop`
      # until AFTER `.idx`, `.idx.tmp`, and `.dat` unlinks are durably synced
      # via `fsyncDir(absDir)` so a power cut mid-recovery can never resurrect old
      # `.idx`/`.dat` without `.drop`!
      if not deleteData and pendingDrops.len > 0:
        for dropId in pendingDrops:
          for target in [
            idxPath(absDir, dropId),
            idxTmpPath(absDir, dropId),
            datPath(absDir, dropId),
          ]:
            let ur = unlinkFileSafe(target, syncDir = false)
            if ur.isErr:
              releaseDirLock(dirLock)
              destroySegmentHooks(ownedHooks)
              return err(ur.error)
        let drDrop1 = fsyncDir(absDir)
        if drDrop1.isErr:
          releaseDirLock(dirLock)
          destroySegmentHooks(ownedHooks)
          return err(drDrop1.error)
        for dropId in pendingDrops:
          let ur = unlinkFileSafe(dropMarkerPath(absDir, dropId), syncDir = false)
          if ur.isErr:
            releaseDirLock(dirLock)
            destroySegmentHooks(ownedHooks)
            return err(ur.error)
        let drDrop2 = fsyncDir(absDir)
        if drDrop2.isErr:
          releaseDirLock(dirLock)
          destroySegmentHooks(ownedHooks)
          return err(drDrop2.error)
      if deleteData:
        let dr = fsyncDir(absDir)
        if dr.isErr:
          releaseDirLock(dirLock)
          destroySegmentHooks(ownedHooks)
          return err(dr.error)
    except CatchableError as e:
      releaseDirLock(dirLock)
      destroySegmentHooks(ownedHooks)
      return err(cowErr(cowIo, "cannot initialize segment directory `" & absDir & "`: " & e.msg))

  let raw = cast[ptr SegmentStoreState](cCalloc(1, sizeof(SegmentStoreState)))
  raw.dir = initCBytes(absDir)
  raw.dirLock = dirLock
  raw.maxOpenReadFds = max(1, maxOpenReadFds)
  raw.verifyExternalChanges = verifyExternalChanges
  raw.hooks = ownedHooks
  ownedHooks = default(SegmentHooks)
  # Keep handleRefs = 0 until validation & recovery finish so `segmentStoreById`
  # can never hand out a handle to a half-opened store!
  raw.handleRefs.store(0, moRelaxed)
  initLock(raw.writeLock)
  initLock(raw.lock)
  initCond(raw.closeCond)
  discard allocAndRegisterSegStore(raw)
  var openErr: CowError
  var hasOpenErr = false
  withLock raw.lock:
    var allIdxIds: seq[uint64]
    let refRes = refreshSizesFromDiskLocked(raw, addr allIdxIds)
    if refRes.isErr:
      openErr = refRes.error
      hasOpenErr = true
    if not hasOpenErr and absDir.len > 0:
      # 1. Verify every present `.idx` file (including 0-byte files) with a
      #    streaming CRC, and check that it still matches its sealed `.dat`.
      for segId in allIdxIds:
        let dIdx = findSizeIdx(raw.datSizes, segId)
        if dIdx < 0:
          openErr = cowErr(cowCorrupt, "missing data file for sealed segment " & $segId)
          hasOpenErr = true
          break
        let vr = verifyIdxFileBinding(idxPath(absDir, segId), segId, raw.datSizes[dIdx])
        if vr.isErr:
          if vr.error.kind == cowNotFound:
            continue
          openErr = vr.error
          hasOpenErr = true
          break
      # 2. Recover any unsealed segments cleanly on open so subsequent appends
      #    never land behind a torn tail!
      if not hasOpenErr:
        var unsealedIds: seq[uint64]
        for i in 0 ..< raw.datSizes.len:
          let segId = raw.datSizes[i].segId
          let exRes = fileExistsStrict(idxPath(absDir, segId))
          if exRes.isErr:
            openErr = exRes.error
            hasOpenErr = true
            break
          if not exRes.value:
            unsealedIds.add(segId)
        if not hasOpenErr:
          for segId in unsealedIds:
            let r = recoverUnsealedSegmentDiskLocked(raw, segId)
            if r.isErr:
              openErr = r.error
              hasOpenErr = true
              break
  if hasOpenErr:
    destroySegState(raw)
    return err(openErr)

  raw.handleRefs.store(1, moRelease)
  let store = SegmentStore(raw: raw)
  if not raw.hooks.onAttach.isNil:
    let ar = raw.hooks.onAttach(raw.hooks.ctx, store)
    if ar.isErr:
      unregisterSegStore(raw.id)
      withLock raw.writeLock:
        withLock raw.lock:
          raw.closed = true
          if raw.closeState == scsOpen:
            raw.closeState = scsClosing
            when compileOption("threads"):
              raw.closingTid = getThreadId()
          raw.hooksClosingDone = true
          broadcast(raw.closeCond)
      withLock raw.lock:
        let myDepth = tlsCountHookRaw(raw)
        let myIterDepth = tlsCountIterRaw(raw)
        while raw.activeHookCalls > myDepth or raw.activeReads > 0 or raw.activeIters > myIterDepth:
          wait(raw.closeCond, raw.lock)
      withLock raw.writeLock:
        withLock raw.lock:
          closeAllFdsLocked(raw)
          releaseDirLock(raw.dirLock)
          raw.closeState = scsClosed
          broadcast(raw.closeCond)
      return err(ar.error)
    var closedInAttach = false
    withLock raw.lock:
      closedInAttach = raw.closed or raw.closeState != scsOpen
    if closedInAttach:
      return err(cowErr(cowClosed, "segment store was closed during onAttach"))
  ok(store)

proc enterExternalHookScope*(s: SegmentStore) {.inline, gcsafe.} =
  ## Internal helper used by `SegmentMux` around live `onAttach`/`onClose` so
  ## callbacks invoking `s.close()` concurrently with another closer are
  ## recognized as re-entrant without skewing `activeHookCalls` drain counts.
  if not s.raw.isNil:
    tlsPushHookRaw(s.raw, counted = false)

proc leaveExternalHookScope*(s: SegmentStore) {.inline, gcsafe.} =
  ## Pairs with `enterExternalHookScope`.
  if not s.raw.isNil:
    tlsPopHookRaw()

proc closeChecked*(s: SegmentStore): Result[void, CowError] {.gcsafe.} =
  ## Closes `s`, waiting for in-flight hook callbacks to drain, invoking
  ## `SegmentHooks.onClose` while `s` is still live (so hooks can flush
  ## `syncSegment` / seal / write ZoneMaps cleanly), then closing all open
  ## file descriptors and releasing the directory lock. Propagates any
  ## `onClose` error while guaranteeing handles and lock are released.
  ## Safe to call concurrently or more than once.
  if s.raw.isNil:
    return ok()
  let raw = s.raw
  retainSegStoreRef(raw)
  defer:
    dropSegStoreRef(raw)
  var runOnClose = false
  var waitForClose = false
  withLock raw.writeLock:
    withLock raw.lock:
      if raw.closeState == scsClosed:
        if raw.closeHadErr:
          return err(cowErr(raw.closeErrKind, raw.closeErrMsg.toString()))
        return ok()
      if raw.closeState == scsClosing:
        when compileOption("threads"):
          if getThreadId() == raw.closingTid or tlsInHookRaw(raw) or tlsCountIterRaw(raw) > 0:
            return ok()
          waitForClose = true
        else:
          if raw.closeHadErr:
            return err(cowErr(raw.closeErrKind, raw.closeErrMsg.toString()))
          return ok()
      else:
        raw.closeState = scsClosing
        when compileOption("threads"):
          raw.closingTid = getThreadId()
        runOnClose = not raw.hooks.onClose.isNil
        broadcast(raw.closeCond)

  if waitForClose:
    withLock raw.lock:
      while raw.closeState != scsClosed:
        wait(raw.closeCond, raw.lock)
      if raw.closeHadErr:
        return err(cowErr(raw.closeErrKind, raw.closeErrMsg.toString()))
      return ok()

  withLock raw.lock:
    let myDepth = tlsCountHookRaw(raw)
    while raw.activeHookCalls > myDepth:
      wait(raw.closeCond, raw.lock)

  var closeErr: CowError
  var hadErr = false
  if runOnClose:
    let cr = raw.hooks.onClose(raw.hooks.ctx, s)
    if cr.isErr:
      closeErr = cr.error
      hadErr = true

  withLock raw.writeLock:
    withLock raw.lock:
      raw.hooksClosingDone = true
      if hadErr:
        raw.closeHadErr = true
        raw.closeErrKind = closeErr.kind
        freeCBytes(raw.closeErrMsg)
        raw.closeErrMsg = initCBytes(closeErr.msg)
      raw.closed = true
      broadcast(raw.closeCond)

  withLock raw.lock:
    let myDepth = tlsCountHookRaw(raw)
    let myIterDepth = tlsCountIterRaw(raw)
    while raw.activeHookCalls > myDepth or raw.activeReads > 0 or raw.activeIters > myIterDepth:
      wait(raw.closeCond, raw.lock)

  withLock raw.writeLock:
    withLock raw.lock:
      closeAllFdsLocked(raw)
      releaseDirLock(raw.dirLock)

  unregisterSegStore(raw.id)
  withLock raw.lock:
    raw.closeState = scsClosed
    broadcast(raw.closeCond)

  if hadErr:
    return err(closeErr)
  ok()

proc close*(s: SegmentStore) =
  ## Closes `s` cleanly (invoking `SegmentHooks.onClose` before closing FDs and
  ## releasing the directory lock). Use `closeChecked` to inspect any `onClose` error.
  discard closeChecked(s)

proc closeSegRawFromDestroy(raw: ptr SegmentStoreState) {.gcsafe.} =
  discard closeChecked(SegmentStore(raw: raw))

# --- Append & sync (checked raw OS descriptors, rollback & poison guard) -----

proc ensureWriteOpenUnderWriteLock(
    st: ptr SegmentStoreState,
    dirStr: string,
    verifyExt: bool,
    hasTracked: bool,
    trackedSize: uint64,
    trackedInc: uint64,
    segId: uint64,
    isNewFile: var bool,
): Result[void, CowError] {.gcsafe.} =
  ## Opens or reuses `st.writeFile` for `segId` under `st.writeLock` with
  ## `st.lock` UNLOCKED so concurrent `SegmentStore.read()` calls never stall.
  isNewFile = false
  if verifyExt:
    let dropEx = fileExistsStrict(dropMarkerPath(dirStr, segId))
    if dropEx.isErr:
      return err(dropEx.error)
    if dropEx.value:
      return err(
        cowErr(
          cowIo,
          "segment " & $segId & " has a pending drop marker; retry dropSegment before appending",
        )
      )
  if st.writeFile.open and st.writeSegId == segId:
    return ok()
  closeWriteLocked(st)
  if not hasTracked and st.hasUnsyncedDropUnlink:
    # Flush any prior un-fsynced `unlink(.drop)` before creating a fresh
    # segment file so a resurrected `.drop` can never wipe a new incarnation.
    let drPrev = fsyncDir(dirStr)
    if drPrev.isErr:
      return err(drPrev.error)
    st.hasUnsyncedDropUnlink = false
    withLock st.lock:
      markAllDatDirSyncedLocked(st)
  let path = datPath(dirStr, segId)
  let fRes = openOsFile(path, if hasTracked: omAppendExisting else: omAppendCreate)
  if fRes.isErr:
    if hasTracked:
      return err(trackedDataError(fRes.error, path))
    return err(fRes.error)
  var f = fRes.value
  let szRes = osFileSize(f)
  if szRes.isErr:
    closeOsFile(f)
    return err(szRes.error)
  let sz = uint64(max(0'i64, szRes.value))
  var segInc = 0'u64
  if hasTracked:
    segInc = trackedInc
    st.writeSize = trackedSize
  elif sz == 0'u64:
    segInc = nextSegIncarnation()
    st.writeSize = 0'u64
    isNewFile = true
  else:
    closeOsFile(f)
    return err(cowErr(cowCorrupt, "unexpected nonempty segment file " & path))
  st.writeFile = f
  st.writeSegId = segId
  st.writeIncarnation = segInc
  st.writeDirSynced = false
  ok()

proc rollbackSegAppendUnderWriteLock(
    st: ptr SegmentStoreState, dirStr: string, segId: uint64, preSize: uint64
) {.gcsafe.} =
  ## Rolls back a failed disk append under `st.writeLock` with `st.lock` UNLOCKED,
  ## acquiring `st.lock` only if rollback/sync fails and requires segment poisoning.
  if st.writeFile.open:
    if osTruncate(st.writeFile, int64(preSize)).isOk:
      if osSync(st.writeFile).isOk:
        return
      # fsyncgate: never retry fsync on a fresh fd after an osSync error!
      closeWriteLocked(st)
      withLock st.lock:
        markSegPoisonedLocked(st, segId)
        let sIdx = findSizeIdx(st.datSizes, segId)
        if sIdx >= 0:
          st.datSizes[sIdx].synced = false
      return
    closeWriteLocked(st)
  if truncateFileInPlace(datPath(dirStr, segId), int64(preSize), sync = true).isErr:
    withLock st.lock:
      markSegPoisonedLocked(st, segId)

proc append*(
    s: SegmentStore, segId: uint64, data: openArray[byte], sync = false
): Result[SegmentLoc, CowError] =
  ## Appends one CRC32-framed record to segment `segId` and returns its 24-byte
  ## `SegmentLoc`. Rolls back partial writes cleanly on `ENOSPC` / I/O error
  ## (and poisons the segment against subsequent appends if rollback fails).
  ##
  ## Disk I/O (`write`, `fsync`, `fsyncDir`) runs under the outer `writeLock`
  ## with the inner state lock unlocked so concurrent `read()` calls never stall.
  ##
  ## `SegmentHooks.onBeforeAppend` runs first, outside the store locks. If it
  ## fails (for example `syncOnRotate` cannot sync the previous segment), the
  ## record is not written and a retry cannot duplicate it.
  if s.raw.isNil:
    return err(cowErr(cowInvalidArg, "segment store is nil"))
  if uint64(data.len) > uint64(high(uint32)) - uint64(SegHeaderSize) - uint64(SegRecordHeaderSize):
    return err(cowErr(cowFull, "record exceeds maximum 4GB segment limit"))
  if not s.raw.hooks.onBeforeAppend.isNil:
    var reservedBefore = false
    withLock s.raw.lock:
      if s.raw.closeState != scsOpen:
        return err(cowErr(cowClosed, "segment store is closed"))
      reservedBefore = reserveSegHookLocked(s.raw, allowDuringClosing = false)
    if reservedBefore:
      let br = fireBeforeAppendHookReserved(s, segId)
      if br.isErr:
        return err(br.error)
  let payloadLen = uint32(data.len)
  let crc = computeRecordCrc(payloadLen, data)
  let recHdr = buildRecordHeader(payloadLen, crc)
  var outLoc: SegmentLoc
  var appEv: SegmentAppendEvent
  var reservedAppendHook = false
  withLock s.raw.writeLock:
    var isDisk = false
    var dirStr = ""
    var verifyExt = false
    var hasTracked = false
    var trackedSize = 0'u64
    var trackedInc = 0'u64
    var inFlightSet = false
    defer:
      if inFlightSet:
        withLock s.raw.lock:
          s.raw.inFlightAppendTargetSize = 0'u64

    withLock s.raw.lock:
      if s.raw.closeState != scsOpen:
        return err(cowErr(cowClosed, "segment store is closed"))
      if isSegPoisonedLocked(s.raw, segId):
        return err(
          cowErr(
            cowIo,
            "segment " & $segId & " is poisoned after a failed rollback; reopen store to recover",
          )
        )
      dirStr = s.raw.dir.toString()
      if dirStr.len == 0:
        if findRamSegIdx(s.raw.ramIdx, segId) >= 0:
          return err(cowErr(cowInvalidArg, "cannot append to sealed segment " & $segId))
        var idx = findRamSegIdx(s.raw.ramData, segId)
        let curLen = if idx < 0: SegHeaderSize else: s.raw.ramData[idx].buf.len
        if uint64(curLen) + uint64(SegRecordHeaderSize) + uint64(data.len) > uint64(high(uint32)):
          return err(cowErr(cowFull, "segment exceeds 4GB limit; rotate to a new segment"))
        var segInc = 0'u64
        if idx < 0:
          segInc = nextSegIncarnation()
          var entry = RamSegEntry(segId: segId)
          let hdr = makeDataHeader(segInc)
          entry.buf.addBytes(hdr)
          idx = insertRamSegLocked(s.raw.ramData, entry)
        else:
          let sIdx = findSizeIdx(s.raw.datSizes, segId)
          if sIdx >= 0 and s.raw.datSizes[sIdx].incarnation != 0'u64:
            segInc = s.raw.datSizes[sIdx].incarnation
          elif s.raw.ramData[idx].buf.len >= SegHeaderSize:
            let pr = parseDataHeader(
              s.raw.ramData[idx].buf.data.toOpenArray(0, SegHeaderSize - 1),
              "segment " & $segId,
            )
            if pr.isOk:
              segInc = pr.value
        let off = uint32(curLen)
        s.raw.ramData[idx].buf.addBytes(recHdr)
        if data.len > 0:
          s.raw.ramData[idx].buf.addBytes(data)
        let nextLen = uint64(s.raw.ramData[idx].buf.len)
        setDatSizeLocked(s.raw, segId, nextLen, segInc, synced = sync)
        outLoc = SegmentLoc(segId: segId, offset: off, len: payloadLen, incarnation: segInc)
        if not s.raw.hooks.onAppend.isNil and reserveSegHookLocked(s.raw, allowDuringClosing = false):
          reservedAppendHook = true
          appEv = SegmentAppendEvent(
            segId: segId,
            loc: outLoc,
            segDataBytes: nextLen,
            totalBytes: s.raw.trackedBytes,
            segmentCount: s.raw.datSizes.len,
            synced: sync,
          )
      else:
        verifyExt = s.raw.verifyExternalChanges
        if findSizeIdx(s.raw.idxSizes, segId) >= 0:
          return err(cowErr(cowInvalidArg, "cannot append to sealed segment " & $segId))
        if not verifyExt and isSegPendingDropLocked(s.raw, segId):
          return err(
            cowErr(
              cowIo,
              "segment " & $segId & " has a pending drop marker; retry dropSegment before appending",
            )
          )
        let szIdx = findSizeIdx(s.raw.datSizes, segId)
        if szIdx >= 0:
          hasTracked = true
          trackedSize = s.raw.datSizes[szIdx].size
          trackedInc = s.raw.datSizes[szIdx].incarnation
        let targetSize =
          if hasTracked: trackedSize + uint64(SegRecordHeaderSize) + uint64(data.len)
          else: uint64(SegHeaderSize) + uint64(SegRecordHeaderSize) + uint64(data.len)
        if targetSize > uint64(high(uint32)):
          return err(cowErr(cowFull, "segment exceeds 4GB limit; rotate to a new segment"))
        s.raw.inFlightAppendSegId = segId
        s.raw.inFlightAppendTargetSize = targetSize
        inFlightSet = true
        isDisk = true

    if isDisk:
      if verifyExt:
        let exRes = fileExistsStrict(idxPath(dirStr, segId))
        if exRes.isErr:
          return err(exRes.error)
        if exRes.value:
          return err(cowErr(cowInvalidArg, "cannot append to sealed segment " & $segId))
      var isNewFile = false
      let oRes = ensureWriteOpenUnderWriteLock(
        s.raw, dirStr, verifyExt, hasTracked, trackedSize, trackedInc, segId, isNewFile
      )
      if oRes.isErr:
        return err(oRes.error)
      if sync and not s.raw.writeDirSynced:
        # Sync the segment file's directory entry BEFORE writing any bytes so
        # an `fsyncDir` error leaves zero uncommitted bytes and needs zero rollback.
        let dr = fsyncDir(dirStr)
        if dr.isErr:
          if isNewFile:
            closeWriteLocked(s.raw)
          return err(dr.error)
        s.raw.writeDirSynced = true
        s.raw.hasUnsyncedDropUnlink = false
        withLock s.raw.lock:
          markAllDatDirSyncedLocked(s.raw)
      var preSize: uint64
      var off: uint32
      var nextWriteSize: uint64
      if isNewFile:
        let totalNew = uint64(SegHeaderSize) + uint64(SegRecordHeaderSize) + uint64(data.len)
        if totalNew > uint64(high(uint32)):
          closeWriteLocked(s.raw)
          return err(cowErr(cowFull, "segment exceeds 4GB limit; rotate to a new segment"))
        preSize = 0'u64
        off = uint32(SegHeaderSize)
        nextWriteSize = totalNew
        let dataHdr = makeDataHeader(s.raw.writeIncarnation)
        if data.len <= 4096:
          var stackNew: array[SegHeaderSize + SegRecordHeaderSize + 4096, byte]
          copyMem(addr stackNew[0], unsafeAddr dataHdr[0], SegHeaderSize)
          copyMem(addr stackNew[SegHeaderSize], unsafeAddr recHdr[0], SegRecordHeaderSize)
          if data.len > 0:
            copyMem(addr stackNew[SegHeaderSize + SegRecordHeaderSize], unsafeAddr data[0], data.len)
          let w = osWriteAll(s.raw.writeFile, stackNew.toOpenArray(0, int(totalNew) - 1))
          if w.isErr:
            rollbackSegAppendUnderWriteLock(s.raw, dirStr, segId, 0'u64)
            closeWriteLocked(s.raw)
            return err(w.error)
        else:
          var combined = newSeq[byte](int(totalNew))
          copyMem(addr combined[0], unsafeAddr dataHdr[0], SegHeaderSize)
          copyMem(addr combined[SegHeaderSize], unsafeAddr recHdr[0], SegRecordHeaderSize)
          copyMem(addr combined[SegHeaderSize + SegRecordHeaderSize], unsafeAddr data[0], data.len)
          let w = osWriteAll(s.raw.writeFile, combined)
          if w.isErr:
            rollbackSegAppendUnderWriteLock(s.raw, dirStr, segId, 0'u64)
            closeWriteLocked(s.raw)
            return err(w.error)
      else:
        if verifyExt:
          let expected = SegSizeEntry(segId: segId, size: s.raw.writeSize,
                                      incarnation: s.raw.writeIncarnation)
          let verified = verifyDataFile(s.raw.writeFile, datPath(dirStr, segId), expected)
          if verified.isErr:
            closeWriteLocked(s.raw)
            return err(verified.error)
          when defined(windows):
            # Reading a header on a synchronous Windows handle moves its file pointer.
            let seek = s.raw.writeFile.seekAppendEnd()
            if seek.isErr:
              return err(seek.error)
        if s.raw.writeSize + uint64(SegRecordHeaderSize) + uint64(data.len) > uint64(high(uint32)):
          return err(cowErr(cowFull, "segment exceeds 4GB limit; rotate to a new segment"))
        preSize = s.raw.writeSize
        off = uint32(preSize)
        nextWriteSize = preSize + uint64(SegRecordHeaderSize) + uint64(data.len)

        if data.len <= 4096:
          var stackRec: array[SegRecordHeaderSize + 4096, byte]
          copyMem(addr stackRec[0], unsafeAddr recHdr[0], SegRecordHeaderSize)
          if data.len > 0:
            copyMem(addr stackRec[SegRecordHeaderSize], unsafeAddr data[0], data.len)
          let w = osWriteAll(s.raw.writeFile, stackRec.toOpenArray(0, SegRecordHeaderSize + data.len - 1))
          if w.isErr:
            rollbackSegAppendUnderWriteLock(s.raw, dirStr, segId, preSize)
            return err(w.error)
        else:
          let w1 = osWriteAll(s.raw.writeFile, recHdr)
          if w1.isErr:
            rollbackSegAppendUnderWriteLock(s.raw, dirStr, segId, preSize)
            return err(w1.error)
          let w2 = osWriteAll(s.raw.writeFile, data)
          if w2.isErr:
            rollbackSegAppendUnderWriteLock(s.raw, dirStr, segId, preSize)
            return err(w2.error)
      if sync:
        let sr = osSync(s.raw.writeFile)
        if sr.isErr:
          # fsyncgate (Linux): after an fsync error, dirty pages from earlier
          # unflushed appends (or the newly written 20-byte header) may have been
          # evicted and the fd error cleared. Always poison & close the writer.
          rollbackSegAppendUnderWriteLock(s.raw, dirStr, segId, preSize)
          closeWriteLocked(s.raw)
          withLock s.raw.lock:
            markSegPoisonedLocked(s.raw, segId)
            let sIdx = findSizeIdx(s.raw.datSizes, segId)
            if sIdx >= 0:
              s.raw.datSizes[sIdx].synced = false
          return err(cowErr(sr.error.kind, "segment append sync failed: " & $sr.error))
      s.raw.writeSize = nextWriteSize
      let segInc = s.raw.writeIncarnation
      withLock s.raw.lock:
        s.raw.inFlightAppendTargetSize = 0'u64
        inFlightSet = false
        setDatSizeLocked(s.raw, segId, s.raw.writeSize, segInc, synced = sync)
        if sync:
          markAllDatDirSyncedLocked(s.raw)
        outLoc = SegmentLoc(segId: segId, offset: off, len: payloadLen, incarnation: segInc)
        if not s.raw.hooks.onAppend.isNil and reserveSegHookLocked(s.raw, allowDuringClosing = false):
          reservedAppendHook = true
          appEv = SegmentAppendEvent(
            segId: segId,
            loc: outLoc,
            segDataBytes: s.raw.writeSize,
            totalBytes: s.raw.trackedBytes,
            segmentCount: s.raw.datSizes.len,
            synced: sync,
          )
  if reservedAppendHook:
    let hr = fireAppendHookReserved(s, appEv)
    if hr.isErr:
      return err(hr.error)
  ok(outLoc)

proc append*(
    s: SegmentStore, segId: uint64, val: string, sync = false
): Result[SegmentLoc, CowError] =
  ## String convenience overload for `append`.
  s.append(segId, val.toOpenArrayByte(0, val.len - 1), sync = sync)

proc segmentNeedsSync*(s: SegmentStore, segId: uint64): bool {.gcsafe.} =
  ## Internal check for callbacks which can arrive after another append.
  if s.raw.isNil:
    return false
  withLock s.raw.lock:
    let i = findSizeIdx(s.raw.datSizes, segId)
    return i >= 0 and not s.raw.datSizes[i].synced

proc syncSegment*(s: SegmentStore, segId: uint64): Result[void, CowError] =
  ## Flushes & fsyncs segment `segId` (whether active or rotated, on both POSIX
  ## and Windows) and syncs its directory entry. Unknown or dropped IDs are
  ## harmless, but a missing or changed file for a tracked ID is an error.
  ##
  ## Runs `osSync` and `fsyncDir` under `writeLock` with the inner state lock
  ## unlocked so concurrent `read()` calls never stall on `fsync()`.
  if s.raw.isNil:
    return err(cowErr(cowInvalidArg, "segment store is nil"))
  var reservedSyncHook = false
  withLock s.raw.writeLock:
    var dirStr = ""
    var expected: SegSizeEntry
    var verifyExt = false
    var isDisk = false
    withLock s.raw.lock:
      if isSegClosedForCallerLocked(s.raw):
        return err(cowErr(cowClosed, "segment store is closed"))
      if isSegPoisonedLocked(s.raw, segId):
        return err(cowErr(cowIo, "recover segment " & $segId & " before syncing"))
      let i = findSizeIdx(s.raw.datSizes, segId)
      if i < 0:
        return ok()
      dirStr = s.raw.dir.toString()
      if dirStr.len == 0:
        s.raw.datSizes[i].synced = true
        if not s.raw.hooks.onSync.isNil:
          reservedSyncHook = reserveSegHookLocked(s.raw, allowDuringClosing = true)
      else:
        expected = s.raw.datSizes[i]
        verifyExt = s.raw.verifyExternalChanges
        isDisk = true
    if isDisk:
      let sr = checkSegmentDiskUnderWriteLock(
        s.raw,
        datPath(dirStr, segId),
        expected,
        sync = true,
        verifyExternal = verifyExt,
      )
      if sr.isErr:
        return err(sr.error)
      let dr = fsyncDir(dirStr)
      if dr.isErr:
        return err(dr.error)
      s.raw.hasUnsyncedDropUnlink = false
      if s.raw.writeFile.open and s.raw.writeSegId == segId:
        s.raw.writeDirSynced = true
      withLock s.raw.lock:
        markAllDatDirSyncedLocked(s.raw)
        let i = findSizeIdx(s.raw.datSizes, segId)
        if i >= 0:
          s.raw.datSizes[i].synced = true
          s.raw.datSizes[i].syncedBytes = s.raw.datSizes[i].size
        if not s.raw.hooks.onSync.isNil:
          reservedSyncHook = reserveSegHookLocked(s.raw, allowDuringClosing = true)
  if reservedSyncHook:
    fireSyncHookReserved(s, segId)
  ok()

# --- Bounded-FD concurrent unlocked random `pread` ---------------------------

proc acquireReadFdLocked(
    st: ptr SegmentStoreState, segId: uint64
): Result[ptr ReadFdBox, CowError] {.gcsafe.} =
  ## Returns a refcounted `ReadFdBox` (LRU-promoted to back of `st.readFds`)
  ## with caller's reader reference already added so `pread` can run unlocked.
  for i in 0 ..< st.readFds.len:
    if st.readFds[i].segId == segId:
      let box = st.readFds[i]
      if i != st.readFds.len - 1:
        deleteReadFdAtLocked(st, i)
        st.readFds.add(box)
      inc box.refs
      return ok(box)
  let maxFds = if st.maxOpenReadFds > 0: st.maxOpenReadFds else: 32
  if st.readFds.len >= maxFds:
    let victim = st.readFds[0]
    deleteReadFdAtLocked(st, 0)
    victim.detached = true
    dropReadFdBoxRefLocked(victim)
  let path = datPath(st.dir.toString(), segId)
  let fRes = openOsFile(path, omRead)
  if fRes.isErr:
    return err(trackedDataError(fRes.error, path))
  let box = cast[ptr ReadFdBox](cCalloc(1, sizeof(ReadFdBox)))
  box.segId = segId
  box.file = fRes.value
  box.refs = 2 # 1 for LRU cache + 1 for this in-flight reader
  box.detached = false
  st.readFds.add(box)
  ok(box)

proc releaseReadFdLocked(
    st: ptr SegmentStoreState, box: ptr ReadFdBox, invalidate = false
) {.gcsafe.} =
  if not box.isNil:
    if invalidate and not box.detached:
      for i in 0 ..< st.readFds.len:
        if st.readFds[i] == box:
          deleteReadFdAtLocked(st, i)
          box.detached = true
          dropReadFdBoxRefLocked(box)
          break
    dropReadFdBoxRefLocked(box)
  dec st.activeReads
  if st.activeReads == 0:
    broadcast(st.closeCond)

proc readRawRecord(
    s: SegmentStore, loc: SegmentLoc, verifyCrc = true
): Result[seq[byte], CowError] {.gcsafe.} =
  ## Reads a single record at `loc` via checked `pread` (zero full-segment RAM
  ## load; validates bounds against actual segment size BEFORE allocating) and
  ## verifies its header and payload CRC32 checksums.
  ##
  ## Disk reads pin a refcounted descriptor under the store lock and execute
  ## `pread` and CRC32 (plus `verifyDataFile` when `verifyExternalChanges = true`)
  ## completely unlocked so concurrent readers scale across OS threads without
  ## serializing on the store mutex.
  if s.raw.isNil:
    return err(cowErr(cowInvalidArg, "segment store is nil"))
  if loc.offset < uint32(SegHeaderSize):
    return err(cowErr(cowInvalidArg, "invalid segment offset"))
  let totalNeed64 = uint64(SegRecordHeaderSize) + uint64(loc.len)
  if totalNeed64 > uint64(high(int)):
    return err(cowErr(cowFull, "segment record size exceeds addressable memory"))
  let endNeed64 = uint64(loc.offset) + totalNeed64
  let raw = s.raw
  retainSegStoreRef(raw)
  defer:
    dropSegStoreRef(raw)

  var rawRec: seq[byte]
  for readAttempt in 0 ..< 2:
    var readBox: ptr ReadFdBox = nil
    var tracked: SegSizeEntry
    var readPath = ""
    var isDisk = false
    var isSealedSnap = false
    var verifyExt = false

    withLock raw.lock:
      when defined(windows):
        waitWinReadDrainLocked(raw)
      if raw.closed:
        return err(cowErr(cowClosed, "segment store is closed"))
      let szIdx = findSizeIdx(raw.datSizes, loc.segId)
      if szIdx < 0:
        return err(cowErr(cowNotFound, "segment not found: " & $loc.segId))
      if loc.incarnation != 0'u64:
        let liveInc = raw.datSizes[szIdx].incarnation
        if liveInc == 0'u64:
          return err(cowErr(cowCorrupt, "invalid segment header for segment " & $loc.segId))
        if liveInc != loc.incarnation:
          return err(
            cowErr(
              cowStaleHandle,
              "segment " & $loc.segId & " incarnation mismatch (segment was dropped and recreated)",
            )
          )
      let dirStr = raw.dir.toString()
      if dirStr.len == 0:
        let idx = findRamSegIdx(raw.ramData, loc.segId)
        if idx < 0:
          return err(cowErr(cowNotFound, "segment not found: " & $loc.segId))
        let segLen = uint64(raw.ramData[idx].buf.len)
        if endNeed64 > segLen:
          let isSealed = findRamSegIdx(raw.ramIdx, loc.segId) >= 0
          if isSealed and uint64(loc.offset) + uint64(SegRecordHeaderSize) <= segLen:
            var hLen, hCrc: uint32
            if parseRecordHeader(
              raw.ramData[idx].buf.data.toOpenArray(
                int(loc.offset), int(loc.offset) + SegRecordHeaderSize - 1
              ),
              hLen,
              hCrc,
            ) and hLen == loc.len:
              return err(cowErr(cowCorrupt, "sealed segment truncated before requested record"))
          return err(cowErr(cowInvalidArg, "record out of segment bounds"))
        rawRec = newSeq[byte](int(totalNeed64))
        copyMem(addr rawRec[0], addr raw.ramData[idx].buf.data[int(loc.offset)], int(totalNeed64))
      else:
        let boxRes = acquireReadFdLocked(raw, loc.segId)
        if boxRes.isErr:
          return err(boxRes.error)
        readBox = boxRes.value
        tracked = raw.datSizes[szIdx]
        verifyExt = raw.verifyExternalChanges
        if verifyExt:
          readPath = datPath(dirStr, loc.segId)
        if endNeed64 > tracked.size:
          if verifyExt:
            let sealRes = sealedOnDiskLocked(raw, dirStr, loc.segId)
            if sealRes.isErr:
              inc raw.activeReads
              releaseReadFdLocked(raw, readBox)
              return err(sealRes.error)
            isSealedSnap = sealRes.value
          else:
            isSealedSnap = findSizeIdx(raw.idxSizes, loc.segId) >= 0
        inc raw.activeReads
        isDisk = true

    if not isDisk:
      break

    # Unlocked phase: multiple threads run pread (and optional verifyDataFile) concurrently!
    var invalidateBox = false
    var diskErr: CowError
    var hasDiskErr = false
    var grownSize = 0'i64
    var checkGrown = false

    if verifyExt:
      let verified = verifyDataFile(readBox.file, readPath, tracked, allowExtraTail = true)
      if verified.isErr:
        diskErr = verified.error
        hasDiskErr = true
        invalidateBox = true
      else:
        let actualSize = verified.value
        if uint64(actualSize) != tracked.size:
          grownSize = actualSize
          checkGrown = true
    if not hasDiskErr:
      if endNeed64 > tracked.size:
        if isSealedSnap and uint64(loc.offset) + uint64(SegRecordHeaderSize) <= tracked.size:
          var recHdr: array[SegRecordHeaderSize, byte]
          var hLen, hCrc: uint32
          if osPreadExact(readBox.file, addr recHdr[0], SegRecordHeaderSize, int64(loc.offset)).isOk and
              parseRecordHeader(recHdr, hLen, hCrc) and hLen == loc.len:
            diskErr = cowErr(cowCorrupt, "sealed segment truncated before requested record")
            hasDiskErr = true
        if not hasDiskErr:
          diskErr = cowErr(cowInvalidArg, "record out of segment bounds")
          hasDiskErr = true
      else:
        rawRec = newSeq[byte](int(totalNeed64))
        let pr = osPreadExact(readBox.file, addr rawRec[0], int(totalNeed64), int64(loc.offset))
        if pr.isErr:
          diskErr = pr.error
          hasDiskErr = true
          invalidateBox = true

    # Remap concurrent drop/close/incarnation/repair errors outside `withLock` so
    # `diskErr` is never overwritten inside `try...finally` (avoids Nim ORC
    # `=sink` elision leaks and keeps error string allocation off `raw.lock`).
    var remapErrKind = 0'u8 # 0=keep diskErr, 1=closed, 2=notFound, 3=staleHandle, 4=retryAfterRepair
    withLock raw.lock:
      if not hasDiskErr and checkGrown:
        # Distinguish a legitimate concurrent `append()` from external file tampering!
        let curIdx = findSizeIdx(raw.datSizes, loc.segId)
        if raw.closed:
          discard
        elif curIdx < 0:
          discard
        elif raw.datSizes[curIdx].incarnation != tracked.incarnation:
          discard
        elif raw.inFlightAppendTargetSize > 0'u64 and
            raw.inFlightAppendSegId == loc.segId and
            uint64(grownSize) <= raw.inFlightAppendTargetSize:
          # Legitimate unlocked disk append in flight on this segment.
          discard
        elif uint64(grownSize) > raw.datSizes[curIdx].size:
          # Re-check current size under lock so a concurrent `append()` that
          # failed and rolled back (or was immediately followed by a smaller live
          # append) is not misreported as external file tampering.
          let minExpected = raw.datSizes[curIdx].size
          let maxExpected =
            if raw.inFlightAppendTargetSize > 0'u64 and raw.inFlightAppendSegId == loc.segId:
              raw.inFlightAppendTargetSize
            else:
              minExpected
          let recheck = osFileSize(readBox.file, readPath)
          if recheck.isErr:
            diskErr = trackedDataError(recheck.error, readPath)
            hasDiskErr = true
            invalidateBox = true
          elif recheck.value < 0'i64 or
              uint64(recheck.value) < minExpected or
              uint64(recheck.value) > maxExpected:
            diskErr = cowErr(cowCorrupt, "segment size changed in " & readPath)
            hasDiskErr = true
            invalidateBox = true
      elif hasDiskErr and invalidateBox:
        # If the segment was legitimately dropped, recreated, or tail-repaired
        # concurrently while we were unlocked, remap cleanly instead of `cowCorrupt`.
        if raw.closed:
          remapErrKind = 1'u8
        else:
          let curIdx = findSizeIdx(raw.datSizes, loc.segId)
          if curIdx < 0:
            remapErrKind = 2'u8
          elif raw.datSizes[curIdx].incarnation != tracked.incarnation:
            remapErrKind = 3'u8
          elif raw.datSizes[curIdx].truncGen != tracked.truncGen:
            remapErrKind = 4'u8
      releaseReadFdLocked(raw, readBox, invalidate = invalidateBox)

    if not hasDiskErr:
      break
    if remapErrKind == 4'u8 and readAttempt == 0:
      continue
    case remapErrKind
    of 1'u8:
      return err(cowErr(cowClosed, "segment store is closed"))
    of 2'u8:
      return err(cowErr(cowNotFound, "segment not found: " & $loc.segId))
    of 3'u8:
      return err(
        cowErr(
          cowStaleHandle,
          "segment " & $loc.segId & " incarnation mismatch (segment was dropped and recreated)",
        )
      )
    else:
      return err(diskErr)

  var storedLen, storedCrc: uint32
  if not parseRecordHeader(rawRec, storedLen, storedCrc):
    return err(cowErr(cowCorrupt, "corrupted segment record header"))
  if storedLen != loc.len:
    return err(cowErr(cowCorrupt, "segment record length mismatch"))
  let payLenInt = int(loc.len)
  if verifyCrc:
    let actualCrc =
      if payLenInt > 0:
        computeRecordCrc(storedLen, rawRec.toOpenArray(SegRecordHeaderSize, SegRecordHeaderSize + payLenInt - 1))
      else:
        computeRecordCrc(storedLen, [])
    if actualCrc != storedCrc:
      return err(cowErr(cowBitRot, "segment checksum mismatch (bit-rot detected)"))
  ok(rawRec)

proc read*(
    s: SegmentStore, loc: SegmentLoc, verifyCrc = true
): Result[seq[byte], CowError] =
  ## Reads a single record at `loc` via checked `pread` and verifies its CRC32.
  ## Disk reads pin a refcounted descriptor under the store lock and execute
  ## `pread` and CRC32 (plus `verifyDataFile` when `verifyExternalChanges = true`)
  ## completely unlocked so concurrent readers scale across OS threads without
  ## serializing on the store mutex.
  let rawRes = s.readRawRecord(loc, verifyCrc = verifyCrc)
  if rawRes.isErr:
    return err(rawRes.error)
  let payLenInt = int(loc.len)
  var payload = newSeq[byte](payLenInt)
  if payLenInt > 0:
    copyMem(addr payload[0], unsafeAddr rawRes.value[SegRecordHeaderSize], payLenInt)
  ok(payload)

proc readString*(
    s: SegmentStore, loc: SegmentLoc, verifyCrc = true
): Result[string, CowError] =
  ## Reads a single record at `loc` via checked `pread` and returns it as a
  ## Nim `string`.
  let rawRes = s.readRawRecord(loc, verifyCrc = verifyCrc)
  if rawRes.isErr:
    return err(rawRes.error)
  let payLenInt = int(loc.len)
  var outStr = newString(payLenInt)
  if payLenInt > 0:
    copyMem(addr outStr[0], unsafeAddr rawRes.value[SegRecordHeaderSize], payLenInt)
  ok(outStr)

# --- Sidecar index (`.idx`) & atomic manifest metadata (`meta_*.meta`) -------

proc sealIndex*(
    s: SegmentStore, segId: uint64, idxData: openArray[byte], sync = true
): Result[void, CowError] =
  ## Seals an existing segment by fsyncing & closing its `.dat` file (even if its
  ## write handle was rotated away!) and atomically writing its CRC32-protected
  ## `.idx` sidecar (`tmp -> fsync -> rename -> fsyncDir`).
  ##
  ## Disk I/O (`osSync`, temp write, rename, `fsyncDir`) runs under `writeLock`
  ## with the inner state lock unlocked so concurrent `read()` calls never stall.
  if s.raw.isNil:
    return err(cowErr(cowInvalidArg, "segment store is nil"))
  var framed: seq[byte]
  var reservedSealHook = false
  var sealRes: Result[void, CowError] = ok()
  withLock s.raw.writeLock:
    var dirStr = ""
    var expected: SegSizeEntry
    var isDisk = false
    withLock s.raw.lock:
      if isSegClosedForCallerLocked(s.raw):
        return err(cowErr(cowClosed, "segment store is closed"))
      if isSegPoisonedLocked(s.raw, segId):
        return err(
          cowErr(
            cowIo,
            "cannot seal poisoned segment " & $segId & " after a failed rollback; reopen store to recover",
          )
        )
      let dataIdx = findSizeIdx(s.raw.datSizes, segId)
      if dataIdx < 0:
        return err(cowErr(cowNotFound, "segment not found: " & $segId))
      if s.raw.datSizes[dataIdx].incarnation == 0'u64:
        return err(cowErr(cowCorrupt, "invalid segment header for segment " & $segId))
      dirStr = s.raw.dir.toString()
      # Bind the sidecar to the exact `.dat` that it seals.
      framed = encodeIdxFrame(
        s.raw.datSizes[dataIdx].incarnation, s.raw.datSizes[dataIdx].size, idxData
      )
      if dirStr.len == 0:
        let idx = findRamSegIdx(s.raw.ramIdx, segId)
        if idx >= 0:
          s.raw.ramIdx[idx].buf.clear()
          s.raw.ramIdx[idx].buf.addBytes(framed)
        else:
          var entry = RamSegEntry(segId: segId)
          entry.buf.addBytes(framed)
          discard insertRamSegLocked(s.raw.ramIdx, entry)
        setIdxSizeLocked(s.raw, segId, uint64(framed.len))
        s.raw.datSizes[dataIdx].synced = sync
        if not s.raw.hooks.onSealIndex.isNil:
          reservedSealHook = reserveSegHookLocked(s.raw, allowDuringClosing = true)
      else:
        expected = s.raw.datSizes[dataIdx]
        isDisk = true
    if isDisk:
      let dropEx = fileExistsStrict(dropMarkerPath(dirStr, segId))
      if dropEx.isErr:
        return err(dropEx.error)
      if dropEx.value:
        return err(
          cowErr(
            cowIo,
            "segment " & $segId & " has a pending drop marker; retry dropSegment",
          )
        )
      # CRITICAL: Once `.idx` appears on disk, `seg_<id>.dat` is permanently
      # sealed and refuses torn-tail repair on reopen. Therefore `.dat` bytes
      # AND `.dat`'s directory entry MUST be durable on platter BEFORE `.idx`
      # is atomically renamed into place — even when `sealIndex(..., sync=false)`.
      let needDatSync = sync or not expected.synced
      let checked = checkSegmentDiskUnderWriteLock(
        s.raw, datPath(dirStr, segId), expected, sync = needDatSync, verifyExternal = true
      )
      if checked.isErr:
        return checked
      if not expected.dirSynced:
        let drDat = fsyncDir(dirStr)
        if drDat.isErr:
          return drDat
        s.raw.hasUnsyncedDropUnlink = false
        withLock s.raw.lock:
          markAllDatDirSyncedLocked(s.raw)
      if needDatSync:
        withLock s.raw.lock:
          let dIdx = findSizeIdx(s.raw.datSizes, segId)
          if dIdx >= 0:
            s.raw.datSizes[dIdx].syncedBytes = s.raw.datSizes[dIdx].size
      if s.raw.writeFile.open and s.raw.writeSegId == segId:
        closeWriteLocked(s.raw)
      let tmpIdx = idxTmpPath(dirStr, segId)
      let dstIdx = idxPath(dirStr, segId)
      # Always fsync the temp `.idx` before atomic rename (matching `atomicWriteFile`)
      # so a power loss never leaves a 0-byte live `.idx` file on disk.
      let wr = writeAllBytes(tmpIdx, framed, sync = true)
      if wr.isErr:
        discard unlinkFileSafe(tmpIdx)
        return wr
      when defined(windows):
        # On Windows NTFS, MoveFileExW(..., MOVEFILE_REPLACE_EXISTING) fails with
        # ERROR_ACCESS_DENIED if any concurrent reader holds a HANDLE to `dstIdx`.
        # Keep the slow temp write+fsync unlocked on `s.raw.lock`, then drain
        # in-flight pure readers under `writeLock` via `winReadDrainWaiters` for
        # only the fast atomic rename + tracked size update (zero livelock/rewrite).
        block winRenameIdx:
          beginWinReadDrainUnderWriteLock(s.raw)
          defer:
            endWinReadDrainLocked(s.raw)
          if s.raw.closed:
            discard unlinkFileSafe(tmpIdx)
            return err(cowErr(cowClosed, "segment store is closed"))
          let rn = renameFileAtomic(tmpIdx, dstIdx)
          if rn.isErr:
            return rn
          setIdxSizeLocked(s.raw, segId, uint64(framed.len))
      else:
        let rn = renameFileAtomic(tmpIdx, dstIdx)
        if rn.isErr:
          return rn
        # Update tracked index size immediately once rename makes `.idx` live on disk
        # so trailing `fsyncDir` EIO cannot desync `segmentBytes` / `totalBytes`.
        withLock s.raw.lock:
          setIdxSizeLocked(s.raw, segId, uint64(framed.len))
      if sync:
        let dr = fsyncDir(dirStr)
        if dr.isErr:
          sealRes = dr
        else:
          s.raw.hasUnsyncedDropUnlink = false
      withLock s.raw.lock:
        if sync and sealRes.isOk:
          markAllDatDirSyncedLocked(s.raw)
        let dataIdx = findSizeIdx(s.raw.datSizes, segId)
        if dataIdx >= 0:
          let didSync = sync and sealRes.isOk
          s.raw.datSizes[dataIdx].synced = didSync
          s.raw.datSizes[dataIdx].syncedBytes = s.raw.datSizes[dataIdx].size
        if not s.raw.hooks.onSealIndex.isNil:
          reservedSealHook = reserveSegHookLocked(s.raw, allowDuringClosing = true)
  if reservedSealHook:
    fireSealIndexHookReserved(s, segId, uint64(framed.len))
  sealRes

proc hasIndex*(s: SegmentStore, segId: uint64): bool =
  ## Returns `true` if segment `segId` has been sealed with an `.idx` sidecar.
  if s.raw.isNil:
    return false
  withLock s.raw.lock:
    if s.raw.closed:
      return false
    return findSizeIdx(s.raw.idxSizes, segId) >= 0

proc readIndex*(s: SegmentStore, segId: uint64): Result[seq[byte], CowError] =
  ## Reads and CRC32-verifies the entire `.idx` sidecar for `segId` (disk I/O
  ## and CRC32 run unlocked via `activeReads` pinning).
  if s.raw.isNil:
    return err(cowErr(cowInvalidArg, "segment store is nil"))
  let raw = s.raw
  retainSegStoreRef(raw)
  defer:
    dropSegStoreRef(raw)
  var rawBytes: seq[byte]
  var dirStr = ""
  var isDisk = false
  withLock raw.lock:
    when defined(windows):
      waitWinReadDrainLocked(raw)
    if raw.closed:
      return err(cowErr(cowClosed, "segment store is closed"))
    dirStr = raw.dir.toString()
    if dirStr.len == 0:
      let idx = findRamSegIdx(raw.ramIdx, segId)
      if idx < 0:
        return err(cowErr(cowNotFound, "segment index not found: " & $segId))
      rawBytes = raw.ramIdx[idx].buf.toSeq()
    else:
      inc raw.activeReads
      isDisk = true
  if isDisk:
    defer:
      withLock raw.lock:
        dec raw.activeReads
        if raw.activeReads == 0:
          broadcast(raw.closeCond)
    let path = idxPath(dirStr, segId)
    let r = readAllBytesEx(path)
    if r.isErr:
      return err(r.error)
    if not r.value.exists:
      return err(cowErr(cowNotFound, "segment index not found: " & $segId))
    rawBytes = r.value.data
  decodeIdxFrame(rawBytes)

proc preadIndexBody*(
    s: SegmentStore, segId: uint64, bodyOffset: int64, length: int
): Result[seq[byte], CowError] =
  ## Targeted range read inside the body of `seg_<id>.idx` (offsets are
  ## relative to the start of the decoded `.idx` body, excluding the 24-byte
  ## frame header and 4-byte trailing CRC). Does NOT verify the whole-file CRC
  ## (call `readIndex` for full checksum verification). Disk I/O runs unlocked.
  if s.raw.isNil:
    return err(cowErr(cowInvalidArg, "segment store is nil"))
  if bodyOffset < 0'i64 or length < 0 or bodyOffset > high(int64) - int64(SegIdxHeaderSize):
    return err(cowErr(cowInvalidArg, "invalid preadIndexBody range"))

  let raw = s.raw
  retainSegStoreRef(raw)
  defer:
    dropSegStoreRef(raw)
  let fileOff = int64(SegIdxHeaderSize) + bodyOffset
  var dirStr = ""
  withLock raw.lock:
    when defined(windows):
      waitWinReadDrainLocked(raw)
    if raw.closed:
      return err(cowErr(cowClosed, "segment store is closed"))
    dirStr = raw.dir.toString()
    if dirStr.len == 0:
      let idx = findRamSegIdx(raw.ramIdx, segId)
      if idx < 0:
        return err(cowErr(cowNotFound, "segment index not found: " & $segId))
      let bodyEnd = int64(raw.ramIdx[idx].buf.len) - 4'i64
      if fileOff > bodyEnd:
        return err(cowErr(cowInvalidArg, "preadIndexBody out of bounds"))
      let avail = int(min(int64(length), bodyEnd - fileOff))
      var sliceBuf = newSeq[byte](avail)
      if avail > 0:
        copyMem(addr sliceBuf[0], addr raw.ramIdx[idx].buf.data[int(fileOff)], avail)
      return ok(sliceBuf)
    inc raw.activeReads

  defer:
    withLock raw.lock:
      dec raw.activeReads
      if raw.activeReads == 0:
        broadcast(raw.closeCond)

  let path = idxPath(dirStr, segId)
  var fRes = openOsFile(path, omRead)
  if fRes.isErr:
    if fRes.error.kind == cowNotFound:
      return err(cowErr(cowNotFound, "segment index not found: " & $segId))
    return err(fRes.error)
  var f = fRes.value
  defer: closeOsFile(f)
  let szRes = osFileSize(f)
  if szRes.isErr:
    return err(szRes.error)
  let bodyEnd = szRes.value - 4'i64
  if fileOff > bodyEnd:
    return err(cowErr(cowInvalidArg, "preadIndexBody out of bounds"))
  let want = int(min(int64(length), bodyEnd - fileOff))
  var outBuf = newSeq[byte](want)
  if want > 0:
    let pr = osPreadExact(f, addr outBuf[0], want, fileOff)
    if pr.isErr:
      return err(pr.error)
  ok(outBuf)

proc writeMeta*(
    s: SegmentStore, name: string, data: openArray[byte], sync = true
): Result[void, CowError] =
  ## Atomically persists a named CRC32-framed metadata/manifest blob
  ## (`meta_<name>.meta`) via `meta_<name>.meta.tmp -> fsync -> rename -> fsyncDir`.
  ## Disk I/O runs under `writeLock` with the inner state lock unlocked so
  ## concurrent `read()` calls never stall on metadata `fsync()`.
  if s.raw.isNil:
    return err(cowErr(cowInvalidArg, "segment store is nil"))
  let normRes = validateAndNormMetaName(name)
  if normRes.isErr:
    return err(normRes.error)
  let norm = normRes.value
  let framed = encodeTaggedFrame(SegMetaMagic, data)
  withLock s.raw.writeLock:
    var dirStr = ""
    withLock s.raw.lock:
      if isSegClosedForCallerLocked(s.raw):
        return err(cowErr(cowClosed, "segment store is closed"))
      dirStr = s.raw.dir.toString()
      if dirStr.len == 0:
        let idx = findRamMetaIdx(s.raw.ramMeta, norm)
        if idx >= 0:
          s.raw.ramMeta[idx].buf.clear()
          s.raw.ramMeta[idx].buf.addBytes(framed)
        else:
          var entry = RamMetaEntry(name: initCBytes(norm))
          entry.buf.addBytes(framed)
          s.raw.ramMeta.add(entry)
        return ok()
    when defined(windows):
      # Keep slow temp write+fsync unlocked on `s.raw.lock`, then drain pure
      # readers under `writeLock` via `winReadDrainWaiters` for only the fast
      # MoveFileExW rename (zero NTFS ERROR_ACCESS_DENIED, zero livelock).
      let tmpMeta = metaTmpPath(dirStr, norm)
      let dstMeta = metaPath(dirStr, norm)
      let wr = writeAllBytes(tmpMeta, framed, sync = true)
      if wr.isErr:
        discard unlinkFileSafe(tmpMeta)
        return wr
      block winRenameMeta:
        beginWinReadDrainUnderWriteLock(s.raw)
        defer:
          endWinReadDrainLocked(s.raw)
        if s.raw.closed:
          discard unlinkFileSafe(tmpMeta)
          return err(cowErr(cowClosed, "segment store is closed"))
        let rn = renameFileAtomic(tmpMeta, dstMeta)
        if rn.isErr:
          return rn
      if sync:
        return fsyncDir(dirStr)
      return ok()
    else:
      return atomicWriteFile(
        metaTmpPath(dirStr, norm), metaPath(dirStr, norm), framed, sync = sync
      )

proc hasMeta*(s: SegmentStore, name: string): bool =
  ## Returns `true` if metadata blob `meta_<name>.meta` exists.
  if s.raw.isNil:
    return false
  let normRes = validateAndNormMetaName(name)
  if normRes.isErr:
    return false
  let norm = normRes.value
  let raw = s.raw
  retainSegStoreRef(raw)
  defer:
    dropSegStoreRef(raw)
  var dirStr = ""
  withLock raw.lock:
    when defined(windows):
      waitWinReadDrainLocked(raw)
    if raw.closed:
      return false
    dirStr = raw.dir.toString()
    if dirStr.len == 0:
      return findRamMetaIdx(raw.ramMeta, norm) >= 0
    inc raw.activeReads
  defer:
    withLock raw.lock:
      dec raw.activeReads
      if raw.activeReads == 0:
        broadcast(raw.closeCond)
  fileExists(metaPath(dirStr, norm))

proc readMeta*(s: SegmentStore, name: string): Result[seq[byte], CowError] =
  ## Reads and CRC32-verifies a named metadata/manifest blob (`meta_<name>.meta`)
  ## with disk I/O and CRC32 executed unlocked via `activeReads` pinning.
  if s.raw.isNil:
    return err(cowErr(cowInvalidArg, "segment store is nil"))
  let normRes = validateAndNormMetaName(name)
  if normRes.isErr:
    return err(normRes.error)
  let norm = normRes.value
  let raw = s.raw
  retainSegStoreRef(raw)
  defer:
    dropSegStoreRef(raw)
  var rawBytes: seq[byte]
  var dirStr = ""
  var isDisk = false
  withLock raw.lock:
    when defined(windows):
      waitWinReadDrainLocked(raw)
    if raw.closed:
      return err(cowErr(cowClosed, "segment store is closed"))
    dirStr = raw.dir.toString()
    if dirStr.len == 0:
      let idx = findRamMetaIdx(raw.ramMeta, norm)
      if idx < 0:
        return err(cowErr(cowNotFound, "metadata not found: " & name))
      rawBytes = raw.ramMeta[idx].buf.toSeq()
    else:
      inc raw.activeReads
      isDisk = true
  if isDisk:
    defer:
      withLock raw.lock:
        dec raw.activeReads
        if raw.activeReads == 0:
          broadcast(raw.closeCond)
    let path = metaPath(dirStr, norm)
    let r = readAllBytesEx(path)
    if r.isErr:
      return err(r.error)
    if not r.value.exists:
      return err(cowErr(cowNotFound, "metadata not found: " & name))
    rawBytes = r.value.data
  decodeTaggedFrame(SegMetaMagic, "segment metadata", rawBytes)

# --- Streaming recovery scan & O(1) crash-safe segment drop ------------------

proc reDirtySegmentRange(
    scanned, tf: OsFile, fromOff, validBytes: int64
): Result[void, CowError] {.gcsafe.} =
  ## Re-writes `[fromOff ..< validBytes)` in 64 KiB chunks back to `tf` via
  ## `osPwriteAll` so Linux clean-page amnesia after a failed `fsync` can never
  ## let a fresh `osSync` return 0 without flushing unconfirmed bytes to media.
  if validBytes <= fromOff:
    return ok()
  const ChunkSize = 64 * 1024
  var buf = newSeq[byte](int(min(int64(ChunkSize), validBytes - fromOff)))
  var off = fromOff
  while off < validBytes:
    let n = int(min(int64(buf.len), validBytes - off))
    let rd = osPreadExact(scanned, addr buf[0], n, off)
    if rd.isErr:
      return err(rd.error)
    let wr = osPwriteAll(tf, buf.toOpenArray(0, n - 1), off)
    if wr.isErr:
      return err(wr.error)
    off += int64(n)
  ok()

proc finishSegRecoveryUnderWriteLock(
    st: ptr SegmentStoreState, path: string, scanned: OsFile,
    expected: SegSizeEntry, validBytes: int64, trimsCommitted = false
): Result[void, CowError] {.gcsafe.} =
  ## Caller MUST hold `st.writeLock` with `st.lock` UNLOCKED.
  ## A callback can replace a path even with a copy of the original header.
  ## Keep the scan handle alive and verify the file before touching its tail.
  ##
  ## * Poisoned segments re-dirty `[syncedBytes ..< validBytes)` via `osPwriteAll`
  ##   before `osSync` (true Linux fsyncgate immunity).
  ## * On POSIX, `osPwriteAll`, `osTruncate`, and `osSync` all execute outside
  ##   `st.lock` so unrelated `read()` calls experience 0 ms stall.
  ## * On Windows, only the fast `osTruncate` uses `beginWinReadDrainUnderWriteLock`.
  let segId = expected.segId
  var wasPoisoned = false
  var syncedWatermark = 0'u64
  withLock st.lock:
    wasPoisoned = isSegPoisonedLocked(st, segId)
    let dIdx = findSizeIdx(st.datSizes, segId)
    if dIdx >= 0:
      syncedWatermark = st.datSizes[dIdx].syncedBytes
  let tfRes = openOsFile(path, omReadWrite)
  if tfRes.isErr:
    return err(trackedDataError(tfRes.error, path))
  var tf = tfRes.value
  defer: closeOsFile(tf)
  let size = osFileSize(scanned, path)
  if size.isErr:
    return err(trackedDataError(size.error, path))
  if size.value != int64(expected.size) or size.value < validBytes:
    return err(cowErr(cowCorrupt, "segment size changed during recovery in " & path))
  if size.value >= SegHeaderSize and not (validBytes == 0 and expected.incarnation == 0'u64):
    let vr = verifyDataFile(tf, path, expected)
    if vr.isErr:
      return err(vr.error)
  if wasPoisoned and validBytes > int64(syncedWatermark):
    let rw = reDirtySegmentRange(scanned, tf, int64(syncedWatermark), validBytes)
    if rw.isErr:
      return err(rw.error)
  if size.value > validBytes:
    if st.writeFile.open and st.writeSegId == segId:
      closeWriteLocked(st)
    # A repair that drops committed bytes (`trimsCommitted`) also gives the
    # segment a new incarnation, so that old `SegmentLoc`s and zone maps can
    # never match a later record at a trimmed offset. Bytes after the committed
    # size (from a failed append rollback) never had a `SegmentLoc`. A
    # header-less file has no identity to change.
    let rotate =
      trimsCommitted and validBytes >= int64(SegHeaderSize) and expected.incarnation != 0'u64
    let newInc = if rotate: nextSegIncarnation() else: expected.incarnation
    when defined(windows):
      beginWinReadDrainUnderWriteLock(st)
      var drainHeld = true
      defer:
        if drainHeld:
          endWinReadDrainLocked(st)
      closeReadForSegLocked(st, segId)
      if rotate:
        let wh = writeSegHeaderIo(tf, newInc)
        if wh.isErr:
          return err(wh.error)
        setDatSizeLocked(st, segId, uint64(size.value), newInc)
      let tr = osTruncate(tf, validBytes)
      if tr.isErr:
        return err(tr.error)
      setDatSizeLocked(st, segId, uint64(validBytes), newInc)
      bumpDatTruncGenLocked(st, segId)
      endWinReadDrainLocked(st)
      drainHeld = false
    else:
      var prevHasDat = false
      var prevDat: SegSizeEntry
      withLock st.lock:
        let prevIdx = findSizeIdx(st.datSizes, segId)
        if prevIdx >= 0:
          prevHasDat = true
          prevDat = st.datSizes[prevIdx]
        closeReadForSegLocked(st, segId)
        # Publish the reduced size and the new incarnation and keep the segment
        # poisoned BEFORE the unlocked header rewrite and `ftruncate`, so readers
        # never read past `validBytes`, unrelated readers experience 0 ms stall,
        # `verifyExternalChanges` readers see the legitimate in-flight upper size
        # bound (`size.value`), and a reader that sees the new header on disk
        # finds a changed incarnation and reports `cowStaleHandle`.
        setDatSizeLocked(st, segId, uint64(validBytes), newInc)
        bumpDatTruncGenLocked(st, segId)
        markSegPoisonedLocked(st, segId)
        st.inFlightAppendSegId = segId
        st.inFlightAppendTargetSize = uint64(size.value)
      var hdrWritten = not rotate
      var tr: Result[void, CowError] = ok()
      if rotate:
        tr = writeSegHeaderIo(tf, newInc)
        hdrWritten = tr.isOk
      if tr.isOk:
        tr = osTruncate(tf, validBytes)
      withLock st.lock:
        st.inFlightAppendSegId = 0'u64
        st.inFlightAppendTargetSize = 0'u64
        if tr.isErr and prevHasDat:
          # Physical file was not truncated: restore the exact pre-existing
          # `datSizes` entry without fabricating a phantom entry for a failed
          # first append or promoting an uncommitted failed-rollback tail. Keep
          # the new incarnation if the header on disk already has it.
          let restoreInc = if hdrWritten: newInc else: prevDat.incarnation
          setDatSizeLocked(st, segId, prevDat.size, restoreInc, synced = prevDat.synced)
          let curIdx = findSizeIdx(st.datSizes, segId)
          if curIdx >= 0:
            st.datSizes[curIdx].syncedBytes = prevDat.syncedBytes
          bumpDatTruncGenLocked(st, segId)
      if tr.isErr:
        return err(tr.error)
  let sr = osSync(tf)
  if sr.isErr:
    withLock st.lock:
      markSegPoisonedLocked(st, segId)
    return err(sr.error)
  withLock st.lock:
    let dIdx = findSizeIdx(st.datSizes, segId)
    if dIdx >= 0 and uint64(validBytes) > st.datSizes[dIdx].syncedBytes:
      st.datSizes[dIdx].syncedBytes = uint64(validBytes)
    clearSegPoisonedLocked(st, segId)
  ok()

proc iterRecords*(
    s: SegmentStore,
    segId: uint64,
    onRecord: proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].},
    allowTruncateCorruptMid = false,
): Result[tuple[count: int, validBytes: int64, truncatedTail: bool], CowError] =
  ## Sequentially scans segment `segId`, verifying header and payload CRC32 on
  ## every record and invoking `onRecord` OUTSIDE the store lock (safe for
  ## re-entrant calls).
  ## * An unknown or dropped ID has no records. A missing, shortened or
  ##   replaced file for a tracked ID returns `cowCorrupt` before callbacks.
  ## * Sealed segments (those with an `.idx`) are NEVER truncated: any corrupt
  ##   or truncated record returns `cowCorrupt`.
  ## * Unsealed segments shrink genuine torn tails in place via `ftruncate` +
  ##   `fsync` ONLY if the segment was not appended to, truncated, sealed, or
  ##   dropped concurrently during iteration, and refuse mid-segment corruption
  ##   (`cowCorrupt`) unless `allowTruncateCorruptMid = true`.
  if s.raw.isNil:
    return err(cowErr(cowInvalidArg, "segment store is nil"))

  let raw = s.raw
  retainSegStoreRef(raw)
  var isRam = false
  var isSealed = false
  var ramSnap: seq[byte]
  var hasRamSeg = false
  var dirStr = ""
  var startTruncGen = 0'u64
  var scanned = SegSizeEntry(segId: segId)
  var f: OsFile
  var hasIterRef = false
  defer:
    closeOsFile(f)
    if hasIterRef:
      tlsPopIterRaw()
      withLock raw.lock:
        dec raw.activeIters
        broadcast(raw.closeCond)
    dropSegStoreRef(raw)
  var fileLen = 0'i64
  var path = ""

  block iterSetup:
    acquire(raw.writeLock)
    defer:
      release(raw.writeLock)
    # Disk setup under `raw.writeLock` (brief `raw.lock` reads only; disk I/O
    # and any header-less recovery run outside `raw.lock` on all platforms).
    var sIdx0 = -1
    var poisoned = false
    var knownSealed = false
    withLock raw.lock:
      if isSegClosedForCallerLocked(raw):
        return err(cowErr(cowClosed, "segment store is closed"))
      dirStr = raw.dir.toString()
      if dirStr.len == 0:
        let sIdxRam = findSizeIdx(raw.datSizes, segId)
        if sIdxRam >= 0:
          startTruncGen = raw.datSizes[sIdxRam].truncGen
        isRam = true
        isSealed = findRamSegIdx(raw.ramIdx, segId) >= 0
        let idx = findRamSegIdx(raw.ramData, segId)
        if idx >= 0:
          hasRamSeg = true
          ramSnap = raw.ramData[idx].buf.toSeq()
        break iterSetup
      if raw.writeFile.open and raw.writeSegId == segId:
        closeWriteLocked(raw)
      discard closeReadForSegLocked(raw, segId)
      sIdx0 = findSizeIdx(raw.datSizes, segId)
      if sIdx0 >= 0:
        startTruncGen = raw.datSizes[sIdx0].truncGen
        scanned = raw.datSizes[sIdx0]
        fileLen = int64(scanned.size)
      poisoned = isSegPoisonedLocked(raw, segId)
      if sIdx0 < 0 and not poisoned:
        return ok((0, 0'i64, false))
      knownSealed = findSizeIdx(raw.idxSizes, segId) >= 0
    if knownSealed:
      isSealed = true
    else:
      let sealRes = fileExistsStrict(idxPath(dirStr, segId))
      if sealRes.isErr:
        return err(sealRes.error)
      isSealed = sealRes.value
    path = datPath(dirStr, segId)
    let fRes = openOsFile(path, omRead)
    if fRes.isErr:
      if sIdx0 < 0 and fRes.error.kind == cowNotFound:
        return ok((0, 0'i64, false))
      return err(trackedDataError(fRes.error, path))
    f = fRes.value
    if fileLen < SegHeaderSize:
      # A crash or a failed first append (including an atomic header+record
      # write whose rollback truncate failed) can leave uncommitted bytes
      # without a committed `datSizes` entry. No records can be delivered, so
      # finish recovery under `writeLock`.
      let sz = osFileSize(f)
      if sz.isErr:
        return err(sz.error)
      let poisonedNewFirstAppend = sIdx0 < 0 and poisoned and not isSealed
      if isSealed or (not poisonedNewFirstAppend and sz.value >= SegHeaderSize) or
          (sIdx0 >= 0 and sz.value != fileLen):
        return err(cowErr(cowCorrupt, "unexpected segment header size in " & path))
      scanned.size = uint64(sz.value)
      let repair = finishSegRecoveryUnderWriteLock(raw, path, f, scanned, 0)
      if repair.isErr:
        return err(repair.error)
      return ok((0, 0'i64, sz.value > 0))
    # Scan only the committed prefix. A failed rollback can leave bytes
    # beyond it, and a callback can append while the scan is in progress.
    let vr = verifyDataFile(f, path, scanned, allowExtraTail = poisoned and not isSealed)
    if vr.isErr:
      return err(vr.error)
    scanned.size = uint64(vr.value)
    withLock raw.lock:
      if isSegClosedForCallerLocked(raw):
        return err(cowErr(cowClosed, "segment store is closed"))
      inc raw.activeIters
      tlsPushIterRaw(raw)
      hasIterRef = true

  var count = 0
  var validBytes = 0'i64
  var truncated = false
  var corruptMiddle = false
  var concurrentlyRecovered = false
  var stoppedEarly = false

  if isRam:
    if not hasRamSeg:
      return ok((0, 0'i64, false))
    let origLen = ramSnap.len
    if ramSnap.len < SegHeaderSize:
      if isSealed:
        return err(cowErr(cowCorrupt, "sealed segment " & $segId & " header is truncated"))
      if ramSnap.len > 0:
        truncated = true
        withLock raw.lock:
          if not isSegClosedForCallerLocked(raw) and findRamSegIdx(raw.ramIdx, segId) < 0:
            let idx = findRamSegIdx(raw.ramData, segId)
            let sIdx = findSizeIdx(raw.datSizes, segId)
            if idx >= 0 and raw.ramData[idx].buf.len == origLen and
                sIdx >= 0 and raw.datSizes[sIdx].incarnation == 0'u64 and
                raw.datSizes[sIdx].truncGen == startTruncGen:
              raw.ramData[idx].buf.clear()
              setDatSizeLocked(raw, segId, 0'u64)
              clearSegPoisonedLocked(raw, segId)
      return ok((0, 0'i64, truncated))
    let hdrRes = parseDataHeader(ramSnap, "segment " & $segId)
    if hdrRes.isErr:
      return err(hdrRes.error)
    let ramInc = hdrRes.value
    var pos = SegHeaderSize
    validBytes = int64(SegHeaderSize)
    while pos < ramSnap.len:
      if pos + SegRecordHeaderSize > ramSnap.len:
        truncated = true
        break
      var payloadLen, storedCrc: uint32
      let hdrOk = parseRecordHeader(
        ramSnap.toOpenArray(pos, pos + SegRecordHeaderSize - 1), payloadLen, storedCrc
      )
      if not hdrOk:
        truncated = true
        corruptMiddle = hasValidRecordAfterBuf(ramSnap, pos + 1)
        break
      let avail = ramSnap.len - (pos + SegRecordHeaderSize)
      if uint64(payloadLen) > uint64(avail):
        # Header CRC passed -> proven torn tail!
        truncated = true
        corruptMiddle = false
        break
      let payLenInt = int(payloadLen)
      let endPos = pos + SegRecordHeaderSize + payLenInt
      var payload = newSeq[byte](payLenInt)
      if payLenInt > 0:
        copyMem(addr payload[0], unsafeAddr ramSnap[pos + SegRecordHeaderSize], payLenInt)
      if computeRecordCrc(payloadLen, payload) != storedCrc:
        truncated = true
        if endPos < ramSnap.len:
          var dummyEnd = 0
          corruptMiddle =
            recordValidAtBuf(ramSnap, endPos, dummyEnd) or
            hasValidRecordAfterBuf(ramSnap, endPos)
        break
      let loc = SegmentLoc(segId: segId, offset: uint32(pos), len: payloadLen, incarnation: ramInc)
      inc count
      pos = endPos
      validBytes = int64(pos)
      if not onRecord(loc, payload):
        stoppedEarly = true
        break
    if truncated:
      if isSealed:
        return err(cowErr(cowCorrupt, "corrupted record in sealed segment " & $segId & " at byte " & $validBytes))
      if corruptMiddle and not allowTruncateCorruptMid:
        return err(cowErr(cowCorrupt, "corrupted record in middle of segment " & $segId & " at byte " & $validBytes))
      withLock raw.lock:
        if not isSegClosedForCallerLocked(raw) and findRamSegIdx(raw.ramIdx, segId) < 0:
          let idx = findRamSegIdx(raw.ramData, segId)
          let sIdx = findSizeIdx(raw.datSizes, segId)
          if idx >= 0 and raw.ramData[idx].buf.len == origLen and
              sIdx >= 0 and raw.datSizes[sIdx].incarnation == ramInc and
              raw.datSizes[sIdx].truncGen == startTruncGen:
            raw.ramData[idx].buf.setLen(int(validBytes))
            # Same identity rule as the disk repair: a repair that drops
            # records gives the segment a new incarnation.
            var newInc = ramInc
            if validBytes < int64(origLen):
              newInc = nextSegIncarnation()
              let hdr = makeDataHeader(newInc)
              copyMem(addr raw.ramData[idx].buf.data[0], unsafeAddr hdr[0], SegHeaderSize)
            setDatSizeLocked(raw, segId, uint64(validBytes), newInc)
            bumpDatTruncGenLocked(raw, segId)
            clearSegPoisonedLocked(raw, segId)
    elif not stoppedEarly and not isSealed:
      withLock raw.lock:
        if not isSegClosedForCallerLocked(raw) and isSegPoisonedLocked(raw, segId):
          let idx = findRamSegIdx(raw.ramData, segId)
          let sIdx = findSizeIdx(raw.datSizes, segId)
          if idx >= 0 and raw.ramData[idx].buf.len == origLen and
              sIdx >= 0 and raw.datSizes[sIdx].incarnation == ramInc and
              raw.datSizes[sIdx].truncGen == startTruncGen:
            clearSegPoisonedLocked(raw, segId)
    return ok((count, validBytes, truncated))

  # Stream through the private descriptor captured under the store lock.
  let diskInc = scanned.incarnation

  proc wasSegConcurrentlyRecovered(
      st: ptr SegmentStoreState, segId, startGen: uint64, origLen: int64, origInc: uint64
  ): bool {.gcsafe.} =
    ## Strictly scoped to `segId` (never matches unrelated segments or `st.closed`).
    withLock st.lock:
      if st.closed:
        return false
      let sIdx = findSizeIdx(st.datSizes, segId)
      if sIdx < 0 or st.datSizes[sIdx].incarnation != origInc or
          st.datSizes[sIdx].truncGen != startGen or
          st.datSizes[sIdx].size < uint64(origLen):
        return true
    false

  var pos = int64(SegHeaderSize)
  validBytes = int64(SegHeaderSize)
  var recHdr: array[SegRecordHeaderSize, byte]
  var payloadBuf: seq[byte]
  while pos < fileLen:
    if pos + int64(SegRecordHeaderSize) > fileLen:
      truncated = true
      break
    let prHdr = osPreadUpTo(f, addr recHdr[0], SegRecordHeaderSize, pos)
    if prHdr.isErr:
      # Real OS I/O error (`pread < 0`): NEVER treat as concurrent recovery or truncate!
      return err(prHdr.error)
    if prHdr.value < SegRecordHeaderSize:
      # Genuine EOF: only treat as concurrent recovery if THIS segment changed!
      if wasSegConcurrentlyRecovered(raw, segId, startTruncGen, fileLen, diskInc):
        concurrentlyRecovered = true
        break
      return err(cowErr(cowIo, "unexpected EOF during pread"))
    var payloadLen, storedCrc: uint32
    let hdrOk = parseRecordHeader(recHdr, payloadLen, storedCrc)
    if not hdrOk:
      truncated = true
      let scanRes = hasValidRecordAfterDisk(f, fileLen, pos + 1'i64)
      if scanRes == sarIoErr:
        return err(cowErr(cowIo, "I/O error scanning segment " & $segId & " tail"))
      corruptMiddle = scanRes == sarFoundValid
      break
    let endPos = pos + int64(SegRecordHeaderSize) + int64(payloadLen)
    if endPos > fileLen:
      # Header CRC passed -> proven torn tail!
      truncated = true
      corruptMiddle = false
      break
    if uint64(payloadLen) > uint64(high(int)):
      # The record is complete on disk, but this build cannot hold it.
      return err(
        cowErr(
          cowUnsupportedFormat,
          "segment " & $segId & " record at byte " & $pos & " exceeds this platform's size limit",
        )
      )
    let payLenInt = int(payloadLen)
    payloadBuf.setLen(payLenInt)
    if payLenInt > 0:
      let prPay = osPreadUpTo(f, addr payloadBuf[0], payLenInt, pos + int64(SegRecordHeaderSize))
      if prPay.isErr:
        return err(prPay.error)
      if prPay.value < payLenInt:
        if wasSegConcurrentlyRecovered(raw, segId, startTruncGen, fileLen, diskInc):
          concurrentlyRecovered = true
          break
        return err(cowErr(cowIo, "unexpected EOF during pread"))
    if computeRecordCrc(payloadLen, payloadBuf) != storedCrc:
      truncated = true
      if endPos < fileLen:
        var dummyEnd = 0'i64
        let rv = recordValidAtDisk(f, fileLen, endPos, dummyEnd)
        if rv == sarIoErr:
          return err(cowErr(cowIo, "I/O error scanning segment " & $segId & " tail"))
        if rv == sarFoundValid:
          corruptMiddle = true
        else:
          let scanRes = hasValidRecordAfterDisk(f, fileLen, endPos)
          if scanRes == sarIoErr:
            return err(cowErr(cowIo, "I/O error scanning segment " & $segId & " tail"))
          corruptMiddle = scanRes == sarFoundValid
      break
    let loc = SegmentLoc(segId: segId, offset: uint32(pos), len: payloadLen, incarnation: diskInc)
    inc count
    pos = endPos
    validBytes = pos
    if not onRecord(loc, payloadBuf):
      stoppedEarly = true
      break

  if concurrentlyRecovered:
    # Another iterRecords/dropSegment already recovered or replaced THIS segment;
    # never touch disk.
    return ok((count, validBytes, true))

  if truncated:
    if isSealed:
      return err(cowErr(cowCorrupt, "corrupted record in sealed segment " & $segId & " at byte " & $validBytes))
    if corruptMiddle and not allowTruncateCorruptMid:
      if wasSegConcurrentlyRecovered(raw, segId, startTruncGen, fileLen, diskInc):
        return ok((count, validBytes, true))
      return err(cowErr(cowCorrupt, "corrupted record in middle of segment " & $segId & " at byte " & $validBytes))

  if not stoppedEarly and not isSealed:
    withLock raw.writeLock:
      var needRepair = false
      var knownSealed = false
      withLock raw.lock:
        if not isSegClosedForCallerLocked(raw) and (truncated or isSegPoisonedLocked(raw, segId)):
          # Skip recovery if another operation already dropped, sealed, repaired
          # or appended to this segment, even if it grew back to the same size.
          let i = findSizeIdx(raw.datSizes, segId)
          if i >= 0 and raw.datSizes[i].size == uint64(fileLen) and
              raw.datSizes[i].incarnation == diskInc and
              raw.datSizes[i].truncGen == startTruncGen:
            needRepair = true
            knownSealed = findSizeIdx(raw.idxSizes, segId) >= 0
      if needRepair and not knownSealed:
        let sealed = fileExistsStrict(idxPath(dirStr, segId))
        if sealed.isErr:
          return err(sealed.error)
        if not sealed.value:
          # `fileLen` is the committed size. Rotate the identity only if the
          # repair drops records that `append` acknowledged.
          let repair = finishSegRecoveryUnderWriteLock(
            raw, path, f, scanned, validBytes, trimsCommitted = validBytes < fileLen
          )
          if repair.isErr:
            return err(repair.error)
          truncated = scanned.size > uint64(validBytes)
  ok((count, validBytes, truncated))

proc dropSegment*(
    s: SegmentStore, segId: uint64, syncDir = false
): Result[void, CowError] =
  ## Crash-atomic segment deletion: closes any open handles on `segId`, writes
  ## a `seg_<id>.drop` marker BEFORE removing `.idx` and `.dat` (so a crash
  ## mid-drop completes deletion on reopen instead of exposing a sealed segment
  ## as unsealed writable), removes the marker (propagating any unlink error so
  ## a stale marker can never silently delete a reused segment ID), and
  ## optionally syncs the directory. All unlinks and `fsyncDir` execute outside
  ## the inner state lock (`lock`), so unrelated concurrent `read()` calls never
  ## stall even when deleting multi-gigabyte segments.
  if s.raw.isNil:
    return err(cowErr(cowInvalidArg, "segment store is nil"))
  var didDrop = false
  var reservedDropHook = false
  var totalAfter = 0'u64
  var dropRes: Result[void, CowError] = ok()

  var dirStr = ""
  var isRam = false
  acquire(s.raw.writeLock)
  var writeLockHeld = true
  defer:
    if writeLockHeld:
      release(s.raw.writeLock)
  withLock s.raw.lock:
    if isSegClosedForCallerLocked(s.raw):
      return err(cowErr(cowClosed, "segment store is closed"))
    dirStr = s.raw.dir.toString()
    isRam = dirStr.len == 0

  if isRam:
    withLock s.raw.lock:
      let existed =
        findRamSegIdx(s.raw.ramData, segId) >= 0 or
        findRamSegIdx(s.raw.ramIdx, segId) >= 0
      deleteRamSegLocked(s.raw.ramIdx, segId)
      deleteRamSegLocked(s.raw.ramData, segId)
      setIdxSizeLocked(s.raw, segId, 0'u64)
      setDatSizeLocked(s.raw, segId, 0'u64)
      clearSegPoisonedLocked(s.raw, segId)
      didDrop = existed
      totalAfter = s.raw.trackedBytes
      if didDrop and not s.raw.hooks.onDrop.isNil:
        reservedDropHook = reserveSegHookLocked(s.raw, allowDuringClosing = true)
  else:
    let dp = datPath(dirStr, segId)
    let ip = idxPath(dirStr, segId)
    let mp = dropMarkerPath(dirStr, segId)
    # Step A (`writeLock` only; `lock` unlocked): check files & persist `.drop` marker.
    let dpEx = fileExistsStrict(dp)
    if dpEx.isErr:
      return err(dpEx.error)
    let ipEx = fileExistsStrict(ip)
    if ipEx.isErr:
      return err(ipEx.error)
    let mpEx = fileExistsStrict(mp)
    if mpEx.isErr:
      return err(mpEx.error)
    let hasFiles = dpEx.value or ipEx.value
    let hadMarker = mpEx.value
    if hadMarker:
      withLock s.raw.lock:
        markSegPendingDropLocked(s.raw, segId)
    if hasFiles and not hadMarker:
      var empty: array[0, byte]
      let mw = writeAllBytes(mp, empty, sync = false)
      if mw.isErr:
        return mw
      withLock s.raw.lock:
        markSegPendingDropLocked(s.raw, segId)
      # Always sync the `.drop` marker to the directory before unlinking `.idx`
      # or `.dat` so a power cut can never leave an orphan `.idx` without `.dat`.
      let dr0 = fsyncDir(dirStr)
      if dr0.isErr:
        # Even if `fsyncDir` failed, `create(.drop)` may still be in the dir
        # journal: MUST sync the rollback unlink before clearing `pendingDrops`,
        # otherwise power loss between create and unlink resurrects `.drop` and
        # wipes the live segment!
        if unlinkFileSafe(mp, syncDir = true).isOk:
          withLock s.raw.lock:
            clearSegPendingDropLocked(s.raw, segId)
        return dr0
      s.raw.hasUnsyncedDropUnlink = false
      withLock s.raw.lock:
        markAllDatDirSyncedLocked(s.raw)
    # Step B1 (brief `lock`, plus Windows NTFS tombstone rename under pure-reader
    # drain): close write handle, detach read FDs, and untrack `idxSizes`/`datSizes`.
    # On Windows, renaming `.idx`/`.dat` to unique `.tomb.<seq>` names frees the
    # live filenames IMMEDIATELY even while concurrent `iterRecords` handles stay
    # open (`FILE_SHARE_DELETE`), eliminating all iterator-wait deadlocks and
    # NTFS delete-pending reuse conflicts. All `unlink()`/`DeleteFileW()` calls
    # then run in Step B2 completely OUTSIDE `s.raw.lock` (0 ms reader stall).
    when defined(windows):
      let tombSuffix = ".tomb." & $nextSegIncarnation()
      let tombIp = ip & tombSuffix
      let tombDp = dp & tombSuffix
      var movedIdx = false
      var movedDat = false
      var stepB1Err: CowError
      var hasStepB1Err = false
      block dropStepB1Win:
        beginWinReadDrainUnderWriteLock(s.raw)
        defer:
          endWinReadDrainLocked(s.raw)
        if s.raw.writeFile.open and s.raw.writeSegId == segId:
          closeWriteLocked(s.raw)
        discard closeReadForSegLocked(s.raw, segId)
        let mi = winRenameToTombstone(ip, tombIp)
        if mi.isErr:
          if not hadMarker:
            # `.drop` was already `fsyncDir`d durable in Step A: sync its unlink
            # before clearing `pendingDrops`, otherwise `.drop` could resurrect
            # on power cut and wipe the live segment!
            if unlinkFileSafe(mp, syncDir = true).isOk:
              clearSegPendingDropLocked(s.raw, segId)
          stepB1Err = mi.error
          hasStepB1Err = true
          break dropStepB1Win
        movedIdx = mi.value
        setIdxSizeLocked(s.raw, segId, 0'u64)
        let md = winRenameToTombstone(dp, tombDp)
        if md.isErr:
          stepB1Err = md.error
          hasStepB1Err = true
          break dropStepB1Win
        movedDat = md.value
        setDatSizeLocked(s.raw, segId, 0'u64)
        clearSegPoisonedLocked(s.raw, segId)
        didDrop = hasFiles
        totalAfter = s.raw.trackedBytes
      if hasStepB1Err:
        if movedIdx:
          discard unlinkFileSafe(tombIp, syncDir = false)
        return err(stepB1Err)
      # Step B2 (`writeLock` only; `lock` unlocked): delete tombstones, temp, and marker.
      if movedIdx:
        discard unlinkFileSafe(tombIp, syncDir = false)
      if movedDat:
        discard unlinkFileSafe(tombDp, syncDir = false)
      let r2 = unlinkFileSafe(idxTmpPath(dirStr, segId), syncDir = false)
      if r2.isErr:
        dropRes = r2
      elif hasFiles or hadMarker:
        let drBarrier = fsyncDir(dirStr)
        if drBarrier.isErr:
          dropRes = drBarrier
        else:
          s.raw.hasUnsyncedDropUnlink = false
          withLock s.raw.lock:
            markAllDatDirSyncedLocked(s.raw)
          let r4 = unlinkFileSafe(mp, syncDir = false)
          if r4.isErr:
            dropRes = r4
          else:
            withLock s.raw.lock:
              clearSegPendingDropLocked(s.raw, segId)
    else:
      var savedHasDat = false
      var savedDat: SegSizeEntry
      var savedHasIdx = false
      var savedIdx: SegSizeEntry
      var savedWasPoisoned = false
      withLock s.raw.lock:
        let dIdx = findSizeIdx(s.raw.datSizes, segId)
        if dIdx >= 0:
          savedHasDat = true
          savedDat = s.raw.datSizes[dIdx]
        let iIdx = findSizeIdx(s.raw.idxSizes, segId)
        if iIdx >= 0:
          savedHasIdx = true
          savedIdx = s.raw.idxSizes[iIdx]
        savedWasPoisoned = isSegPoisonedLocked(s.raw, segId)
        if s.raw.writeFile.open and s.raw.writeSegId == segId:
          closeWriteLocked(s.raw)
        discard closeReadForSegLocked(s.raw, segId)
        setIdxSizeLocked(s.raw, segId, 0'u64)
        setDatSizeLocked(s.raw, segId, 0'u64)
        clearSegPoisonedLocked(s.raw, segId)
        didDrop = hasFiles
        totalAfter = s.raw.trackedBytes
      # Step B2 (`writeLock` only; `lock` unlocked): unlink `.idx`, `.idx.tmp`, `.dat`, `.drop`.
      let r1 = unlinkFileSafe(ip, syncDir = false)
      if r1.isErr:
        var clearedMarker = false
        if not hadMarker:
          # `.drop` was already `fsyncDir`d durable in Step A: MUST `fsyncDir`
          # its unlink before clearing `pendingDrops` and restoring the live
          # segment, otherwise power loss resurrects `.drop` and wipes live data!
          clearedMarker = unlinkFileSafe(mp, syncDir = true).isOk
        withLock s.raw.lock:
          if clearedMarker:
            clearSegPendingDropLocked(s.raw, segId)
          if savedHasIdx:
            restoreSizeEntryLocked(s.raw.idxSizes, s.raw.trackedBytes, savedIdx)
          if savedHasDat:
            restoreSizeEntryLocked(s.raw.datSizes, s.raw.trackedBytes, savedDat)
          if savedWasPoisoned:
            markSegPoisonedLocked(s.raw, segId)
        return r1
      let r2 = unlinkFileSafe(idxTmpPath(dirStr, segId), syncDir = false)
      if r2.isErr:
        withLock s.raw.lock:
          if savedHasDat:
            restoreSizeEntryLocked(s.raw.datSizes, s.raw.trackedBytes, savedDat)
          if savedWasPoisoned:
            markSegPoisonedLocked(s.raw, segId)
        return r2
      let r3 = unlinkFileSafe(dp, syncDir = false)
      if r3.isErr:
        withLock s.raw.lock:
          if savedHasDat:
            restoreSizeEntryLocked(s.raw.datSizes, s.raw.trackedBytes, savedDat)
          if savedWasPoisoned:
            markSegPoisonedLocked(s.raw, segId)
        return r3
      if hasFiles or hadMarker:
        # Barrier: ensure `.idx`/`.dat` unlinks are durably synced BEFORE
        # unlinking `.drop`, so a power cut (or segment-ID reuse) can never
        # commit `unlink(.drop)` while old `.idx`/`.dat` still exist on disk!
        let drBarrier = fsyncDir(dirStr)
        if drBarrier.isErr:
          dropRes = drBarrier
        else:
          s.raw.hasUnsyncedDropUnlink = false
          withLock s.raw.lock:
            markAllDatDirSyncedLocked(s.raw)
          let r4 = unlinkFileSafe(mp, syncDir = false)
          if r4.isErr:
            dropRes = r4
          else:
            withLock s.raw.lock:
              clearSegPendingDropLocked(s.raw, segId)
    # Step C (`writeLock` only; `lock` unlocked): optional final `fsyncDir`.
    if dropRes.isOk and (hasFiles or hadMarker):
      if syncDir:
        dropRes = fsyncDir(dirStr)
        if dropRes.isOk:
          s.raw.hasUnsyncedDropUnlink = false
          withLock s.raw.lock:
            markAllDatDirSyncedLocked(s.raw)
        else:
          s.raw.hasUnsyncedDropUnlink = true
      else:
        s.raw.hasUnsyncedDropUnlink = true
    if didDrop and not s.raw.hooks.onDrop.isNil:
      withLock s.raw.lock:
        reservedDropHook = reserveSegHookLocked(s.raw, allowDuringClosing = true)
  # Release `writeLock` strictly BEFORE firing `onDrop` so re-entrant hooks
  # (writeMeta, cascading dropSegment, syncSegment, append, etc.) never deadlock.
  if writeLockHeld:
    writeLockHeld = false
    release(s.raw.writeLock)
  if reservedDropHook:
    fireDropHookReserved(s, segId, totalAfter)
  dropRes

proc listSegments*(s: SegmentStore): seq[uint64] =
  ## Lists all present segment IDs sorted ascending (O(S) from in-memory metadata,
  ## zero directory walk syscalls).
  if s.raw.isNil:
    return
  withLock s.raw.lock:
    if s.raw.closed:
      return
    result.setLen(s.raw.datSizes.len)
    for i in 0 ..< s.raw.datSizes.len:
      result[i] = s.raw.datSizes[i].segId

proc segmentDataInfo*(
    s: SegmentStore, segId: uint64
): tuple[size, fingerprint: uint64] {.gcsafe.} =
  ## Internal single-lock lookup returning `(size, fingerprint)` atomically for
  ## `cow/zonemap` stamping and staleness checks.
  if s.raw.isNil:
    return (0'u64, 0'u64)
  withLock s.raw.lock:
    if s.raw.closed:
      return (0'u64, 0'u64)
    let idx = findSizeIdx(s.raw.datSizes, segId)
    if idx < 0:
      return (0'u64, 0'u64)
    let entry = s.raw.datSizes[idx]
    return (entry.size, mixSegmentFingerprint(entry.incarnation, entry.size))

proc segmentDataSnapshot*(s: SegmentStore): seq[tuple[segId, size, fingerprint: uint64]] =
  ## Internal snapshot for zone map pruning. Capture membership, sizes and
  ## fingerprints under one lock without scanning the directory.
  if s.raw.isNil:
    return
  withLock s.raw.lock:
    if s.raw.closed:
      return
    result.setLen(s.raw.datSizes.len)
    for i in 0 ..< s.raw.datSizes.len:
      let entry = s.raw.datSizes[i]
      result[i] = (entry.segId, entry.size, mixSegmentFingerprint(entry.incarnation, entry.size))

proc segmentDataBytes*(s: SegmentStore, segId: uint64): uint64 =
  ## O(log S) in-memory byte length of `seg_<id>.dat` (0 if absent, zero syscalls).
  ## Used by `cow/zonemap` to detect stale zone maps after additional records are appended.
  if s.raw.isNil:
    return 0'u64
  withLock s.raw.lock:
    if s.raw.closed:
      return 0'u64
    return getSize(s.raw.datSizes, segId)

proc segmentFingerprint*(s: SegmentStore, segId: uint64): uint64 =
  ## O(log S) in-memory segment fingerprint combining the `.dat` header's unique
  ## 64-bit `incarnation` nonce and current `.dat` byte length (`0` if absent or
  ## empty; zero syscalls). Used by `cow/zonemap` alongside `segmentDataBytes`
  ## so dropping and rewriting a segment (even at identical byte length with a
  ## single middle-record edit) is guaranteed to be detected as stale.
  if s.raw.isNil:
    return 0'u64
  withLock s.raw.lock:
    if s.raw.closed:
      return 0'u64
    let idx = findSizeIdx(s.raw.datSizes, segId)
    if idx < 0:
      return 0'u64
    return mixSegmentFingerprint(s.raw.datSizes[idx].incarnation, s.raw.datSizes[idx].size)

proc segmentBytes*(s: SegmentStore, segId: uint64): uint64 =
  ## O(log S) in-memory total bytes (`.dat` + `.idx`) currently occupied by `segId` (zero syscalls).
  if s.raw.isNil:
    return 0'u64
  withLock s.raw.lock:
    if s.raw.closed:
      return 0'u64
    return getSize(s.raw.datSizes, segId) + getSize(s.raw.idxSizes, segId)

proc totalBytes*(s: SegmentStore): uint64 =
  ## O(1) total bytes across all `.dat` and `.idx` files in the store (zero syscalls).
  if s.raw.isNil:
    return 0'u64
  withLock s.raw.lock:
    if s.raw.closed:
      return 0'u64
    return s.raw.trackedBytes

proc crash*(
    s: SegmentStore, corruptSegId: uint64 = 0'u64, corruptTail = false
): Result[void, CowError] =
  ## Deterministic power-loss fault injection: closes open handles and
  ## optionally appends a torn partial record frame to `corruptSegId` (or the
  ## latest segment when `corruptSegId == 0`) so `iterRecords` recovery is
  ## exercised cleanly.
  if s.raw.isNil:
    return err(cowErr(cowInvalidArg, "segment store is nil"))
  var reservedCrashHook = false
  let myIterDepth = tlsCountIterRaw(s.raw)
  while true:
    acquire(s.raw.writeLock)
    acquire(s.raw.lock)
    if s.raw.closeState != scsOpen or s.raw.closed:
      release(s.raw.lock)
      release(s.raw.writeLock)
      return err(cowErr(cowClosed, "segment store is closed"))
    if s.raw.activeReads == 0 and s.raw.activeIters <= myIterDepth:
      # Keep BOTH `writeLock` and `lock` continuously held straight into `runCrash`
      # so no concurrent reader can enter between drain and file/metadata reset.
      break
    if myIterDepth > 0 and s.raw.activeIters > myIterDepth:
      # Never block waiting on another thread's `iterRecords` while inside our
      # own `iterRecords` callback (two callbacks calling `crash()` would deadlock).
      release(s.raw.lock)
      release(s.raw.writeLock)
      return err(cowErr(cowIo, "cannot call crash() from iterRecords while another iterator is active"))
    # Never hold `writeLock` while waiting on `closeCond` (prevents AB-BA deadlock
    # if an active `iterRecords` callback invokes `append`/`syncSegment`/`dropSegment`).
    release(s.raw.lock)
    release(s.raw.writeLock)
    withLock s.raw.lock:
      while s.raw.closeState == scsOpen and not s.raw.closed and
          (s.raw.activeReads > 0 or s.raw.activeIters > myIterDepth):
        wait(s.raw.closeCond, s.raw.lock)
  block runCrash:
    defer:
      release(s.raw.lock)
      release(s.raw.writeLock)
    closeAllFdsLocked(s.raw)
    var targetId = corruptSegId
    var hasTarget = corruptSegId != 0'u64
    let dirStr = s.raw.dir.toString()
    if corruptTail and not hasTarget:
      # Auto-select the latest UNSEALED segment (sealed segments are immutable,
      # so a realistic power-cut torn append can only happen on an unsealed segment).
      if dirStr.len == 0:
        for idx in countdown(s.raw.ramData.len - 1, 0):
          let sid = s.raw.ramData[idx].segId
          if findRamSegIdx(s.raw.ramIdx, sid) < 0:
            targetId = sid
            hasTarget = true
            break
      else:
        for idx in countdown(s.raw.datSizes.len - 1, 0):
          let sid = s.raw.datSizes[idx].segId
          if findSizeIdx(s.raw.idxSizes, sid) < 0:
            targetId = sid
            hasTarget = true
            break
    if corruptTail and hasTarget:
      let hdr = buildRecordHeader(64'u32, 0xDEADBEEF'u32)
      var torn: array[SegRecordHeaderSize + 12, byte]
      for i in 0 ..< SegRecordHeaderSize:
        torn[i] = hdr[i]
      for i in 0 ..< 12:
        torn[SegRecordHeaderSize + i] = byte(i + 1)
      if dirStr.len == 0:
        let idx = findRamSegIdx(s.raw.ramData, targetId)
        if idx >= 0:
          s.raw.ramData[idx].buf.addBytes(torn)
          markSegPoisonedLocked(s.raw, targetId)
      else:
        let dp = datPath(dirStr, targetId)
        let exRes = fileExistsStrict(dp)
        if exRes.isErr:
          return err(exRes.error)
        if exRes.value:
          var fRes = openOsFile(dp, omAppendCreate)
          if fRes.isErr:
            return err(fRes.error)
          var f = fRes.value
          let w = osWriteAll(f, torn)
          closeOsFile(f)
          if w.isErr:
            return err(w.error)
          markSegPoisonedLocked(s.raw, targetId)
    let refRes = refreshSizesFromDiskLocked(s.raw)
    if refRes.isErr:
      return err(refRes.error)
    # Preserve poison on still-present segments (so unrecovered torn tails remain
    # blocked from append/sealIndex across crash() calls); prune only removed IDs.
    var i = 0
    while i < s.raw.poisonedSegs.len:
      if findSizeIdx(s.raw.datSizes, s.raw.poisonedSegs[i]) < 0:
        s.raw.poisonedSegs[i] = s.raw.poisonedSegs[s.raw.poisonedSegs.len - 1]
        dec s.raw.poisonedSegs.len
      else:
        inc i
    if not s.raw.hooks.onCrash.isNil:
      reservedCrashHook = reserveSegHookLocked(s.raw, allowDuringClosing = false)
  if reservedCrashHook:
    fireSegCrashHookReserved(s)
  ok()
