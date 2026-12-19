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
## * Each record carries a 20-byte header (`"CREC"` magic + length + truncGen +
##   headerCrc + payloadCrc) for deterministic O(1) torn-tail vs mid-segment
##   corruption detection without false truncations.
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
  DirtyRingCap = 64
    ## Recent dirty appends that a store keeps for `onBeforeAppend` checks.
  SegHeaderSlotSize* = 24
    ## One `.dat` header slot: `[4B "CSEG"][4B version][8B unique incarnation]
    ## [4B tailTruncCount][4B headerCrc of slot bytes 0..19]`.
  SegHeaderSize* = 2 * SegHeaderSlotSize
    ## The `.dat` file header has two header slots (slot 0 at bytes 0..23,
    ## slot 1 at bytes 24..47). A new file has the same identity in both slots. A tail
    ## repair keeps the incarnation and writes `tailTruncCount + 1` into slot
    ## `(tailTruncCount + 1) and 1` only, and syncs it, before it cuts the file.
    ## Thus a torn header write always leaves the other slot intact. A reader
    ## takes the valid slot with the higher `tailTruncCount`.
  SegTaggedHeaderSize* = 8
    ## `.meta` frame header layout: `[4B "CMET"][4B version]`, then the body and a 4-byte CRC.
  SegIdxHeaderSize* = 28
    ## `.idx` frame header layout: `[4B "CIDX"][4B version][8B datIncarnation][8B datSize]
    ## [4B datTailTruncCount]`, then the body and a 4-byte CRC of all preceding
    ## bytes. The three `.dat` fields bind the sidecar to the exact sealed `.dat` file.
  SegRecordHeaderSize* = 20
    ## Record header layout: `[4B "CREC"][4B payloadLen][4B truncGen]
    ## [4B headerCrc(0..11)][4B payloadCrc]`. `truncGen` is the `tailTruncCount`
    ## of the segment when `append` wrote the record.

type
  SegmentLoc* = object
    ## 32-byte binary POD locator to a single CRC32-framed record inside a
    ## segment file (`supportsCopyMem == true`).
    ##
    ## `append`, `iterRecords` and `SegmentCursor` fill every field. A read
    ## checks `incarnation`, `payloadCrc` and the `truncGen` of the record
    ## header against the locator. A record that `append` wrote after the
    ## locator was made has a `truncGen` above `tailTruncCount`, because only
    ## a tail repair (which adds 1 to the segment `tailTruncCount`) can free
    ## the offset again. Thus a locator stays valid across a tail repair while
    ## its record survives, and a locator of a cut record that now points at a
    ## new record returns `cowStaleHandle`, also if the two payloads have the
    ## same CRC32. A locator with `incarnation == 0` is a wildcard: a read
    ## checks only the bounds and the record checksums.
    segId*: uint64
    offset*: uint32         ## Byte offset of the record header inside `seg_<id>.dat`.
    len*: uint32            ## Payload byte length (excluding `SegRecordHeaderSize`).
    incarnation*: uint64    ## Unique 64-bit segment incarnation stamped in `.dat` header.
    payloadCrc*: uint32     ## Stored record CRC32 (bytes 16..19 of the `CREC` header).
    tailTruncCount*: uint32 ## `tailTruncCount` of the segment when the locator was made.

  SegmentStoreStats* = object
    ## Point-in-time counters of a `SegmentStore`, read from memory under one lock.
    totalSegments*: int    ## Segments with a `.dat` file.
    sealedSegments*: int   ## Segments with an `.idx` sidecar.
    unsealedSegments*: int ## Segments without an `.idx` sidecar.
    unsyncedSegments*: int ## Segments with bytes that `fsync` did not make durable.
    poisonedSegments*: int ## Segments that refuse writes until recovery.
    datBytes*: uint64      ## Bytes in all `.dat` files.
    idxBytes*: uint64      ## Bytes in all `.idx` files.
    metaBytes*: uint64     ## Bytes in all `meta_*.meta` files.
    openReadFds*: int      ## Read descriptors in the read-FD cache.
    readOnly*: bool        ## The store was opened with `readOnly = true`.
    closed*: bool          ## The store is closed.

  SegmentVerifyReport* = object
    ## Result of a `SegmentStore.verify` scrub. It counts what the scrub checked.
    segmentsChecked*: int    ## `.dat` files whose header and records were checked.
    recordsChecked*: uint64  ## Records whose header CRC and payload CRC were checked.
    indexesChecked*: int     ## `.idx` files whose CRC and `.dat` binding were checked.
    metasChecked*: int       ## `meta_*.meta` files whose CRC was checked.
    totalBytesChecked*: uint64 ## Bytes read from `.dat`, `.idx` and `.meta` data.

  SegIdentity = object
    incarnation: uint64
    tailTruncCount: uint32

  SegHeaderParse = object
    ## Result of a check of both `.dat` header slots.
    ident: SegIdentity
    tornSlot: int ## Index of a slot that failed its checks (`-1` if both are valid).

  MetaSizeEntry = object
    name: CBytes
    size: uint64

  ReadFdBox = object
    segId: uint64
    file: OsFile
    refs: int      # 1 while cached in `readFds`, +1 per concurrent unlocked reader
    detached: bool # true once evicted, dropped, or closed

  SegSizeEntry = object
    segId: uint64
    size: uint64
    diskSize: uint64 ## File size on disk. Above `size` only on a read-only store with a torn tail.
    incarnation: uint64
    tailTruncCount: uint32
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
    writeTailTrunc: uint32
    writeDirSynced: bool
    hasUnsyncedDropUnlink: bool
    inFlightAppendSegId: uint64
    inFlightAppendTargetSize: uint64
    poisonedSegs: CVec[uint64]
    pendingDrops: CVec[uint64]
    metaDirSynced: bool ## `false` after a `deleteMeta` unlink until a directory sync succeeds.
    dirtyEpoch: uint64 ## Count of appends that left their segment not synced.
    dirtyRing: array[DirtyRingCap, uint64] ## `dirtyRing[e mod DirtyRingCap]` is the segment of dirty append `e`.
    readOnly: bool ## Set once at open; never changes.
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
    metaSizes: CVec[MetaSizeEntry] # Disk mode: `meta_<name>.meta` sizes (`listMeta`, `stats`)
    # RAM virtual-disk mode buffers (`dir.len == 0`, 100% libc storage, sorted by segId)
    ramData: CVec[RamSegEntry]
    ramIdx: CVec[RamSegEntry]
    ramMeta: CVec[RamMetaEntry]
    # Monotonic recovery generation
    nextTruncGen: uint64
    hooks: SegmentHooks

static:
  doAssert supportsCopyMem(SegmentLoc)
  doAssert sizeof(SegmentLoc) == 32
  doAssert supportsCopyMem(SegmentHooks)

func readOnlyErr(): CowError {.inline.} =
  cowErr(cowReadOnly, "segment store is open read-only")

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

func mixSegmentFingerprint*(
    incarnation, dataBytes: uint64, tailTruncCount = 0'u32
): uint64 {.inline.} =
  ## Deterministic non-zero 64-bit segment fingerprint combining a segment's
  ## unique creation `incarnation`, its current `.dat` byte length, and its
  ## `tailTruncCount` (`0` if uninitialized or empty). A drop and rewrite, or a
  ## tail repair followed by regrowth to the same length, gives a different
  ## fingerprint.
  if incarnation == 0'u64 or dataBytes <= uint64(SegHeaderSize):
    return 0'u64
  var h = splitMix64(incarnation xor splitMix64(dataBytes * 0x9E3779B97F4A7C15'u64))
  if tailTruncCount != 0'u32:
    h = splitMix64(h xor (uint64(tailTruncCount) * 0xD6E8FEB86659FD93'u64))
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
      vec[lo].diskSize = newSize
      vec[lo].synced = synced
      if incarnation != 0'u64:
        if vec[lo].incarnation != incarnation:
          vec[lo].truncGen = 0'u64
          vec[lo].syncedBytes = 0'u64
          vec[lo].dirSynced = synced
          vec[lo].tailTruncCount = 0'u32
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
        diskSize: newSize,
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

proc setDatTailTruncLocked(
    st: ptr SegmentStoreState, segId: uint64, tailTruncCount: uint32
) {.inline, gcsafe.} =
  let idx = findSizeIdx(st.datSizes, segId)
  if idx >= 0:
    st.datSizes[idx].tailTruncCount = tailTruncCount

proc setDatIdentityLocked(
    st: ptr SegmentStoreState, segId, newSize: uint64, id: SegIdentity, synced = false
) {.inline, gcsafe.} =
  setDatSizeLocked(st, segId, newSize, id.incarnation, synced)
  setDatTailTruncLocked(st, segId, id.tailTruncCount)

proc nextRepairIdentity(id: SegIdentity): SegIdentity {.gcsafe.} =
  ## Returns the identity that a tail repair writes. The incarnation stays, so
  ## locators of the records that survive stay valid, and `tailTruncCount`
  ## grows by 1. At the `uint32` limit the repair takes a new incarnation.
  if id.tailTruncCount == high(uint32):
    SegIdentity(incarnation: nextSegIncarnation(), tailTruncCount: 0'u32)
  else:
    SegIdentity(incarnation: id.incarnation, tailTruncCount: id.tailTruncCount + 1'u32)

func entryIdentity(e: SegSizeEntry): SegIdentity {.inline.} =
  SegIdentity(incarnation: e.incarnation, tailTruncCount: e.tailTruncCount)

func entryFingerprint(e: SegSizeEntry): uint64 {.inline.} =
  mixSegmentFingerprint(e.incarnation, e.size, e.tailTruncCount)

# --- Disk-mode metadata size tracking (caller holds `st.lock`) ---------------

proc findMetaSizeLocked(st: ptr SegmentStoreState, normName: string): int {.inline, gcsafe.} =
  for i in 0 ..< st.metaSizes.len:
    if eqCBytesStr(st.metaSizes[i].name, normName):
      return i
  -1

proc setMetaSizeLocked(st: ptr SegmentStoreState, normName: string, size: uint64) {.gcsafe.} =
  let i = findMetaSizeLocked(st, normName)
  if i >= 0:
    st.metaSizes[i].size = size
  else:
    st.metaSizes.add(MetaSizeEntry(name: initCBytes(normName), size: size))

proc removeMetaSizeLocked(st: ptr SegmentStoreState, normName: string) {.gcsafe.} =
  let i = findMetaSizeLocked(st, normName)
  if i >= 0:
    freeCBytes(st.metaSizes[i].name)
    st.metaSizes[i] = st.metaSizes[st.metaSizes.len - 1]
    dec st.metaSizes.len

proc clearMetaSizesLocked(st: ptr SegmentStoreState) {.gcsafe.} =
  for i in 0 ..< st.metaSizes.len:
    freeCBytes(st.metaSizes[i].name)
  st.metaSizes.clear()

proc sealedOnDiskLocked(
    st: ptr SegmentStoreState, dir: string, segId: uint64
): Result[bool, CowError] =
  # Loss of a known sidecar must never enable writes or tail repair.
  if findSizeIdx(st.idxSizes, segId) >= 0:
    return ok(true)
  fileExistsStrict(idxPath(dir, segId))

type SlotCheck = enum
  scValid       ## Magic, CRC, version and incarnation are correct.
  scBadMagic    ## The magic is not `"CSEG"`.
  scBad         ## Bad CRC or a zero incarnation.
  scUnsupported ## Magic and CRC are correct. The version is unknown.

proc checkHeaderSlot(
    slot: openArray[byte], outId: var SegIdentity, outVer: var uint32
): SlotCheck =
  ## Checks one `.dat` header slot. It checks the magic first, then the CRC,
  ## then the version.
  for i in 0 ..< 4:
    if slot[i] != SegDataMagic[i]:
      return scBadMagic
  if crc32(slot.toOpenArray(0, 19)) != getU32LE(slot, 20):
    return scBad
  outVer = getU32LE(slot, 4)
  if outVer != SegFormatVersion:
    return scUnsupported
  outId = SegIdentity(incarnation: getU64LE(slot, 8), tailTruncCount: getU32LE(slot, 16))
  if outId.incarnation == 0'u64:
    return scBad
  scValid

proc parseDataHeaderEx(
    hdr: openArray[byte], label: string
): Result[SegHeaderParse, CowError] =
  ## Checks both header slots. A slot with a correct CRC and an unknown
  ## version gives `cowUnsupportedFormat`. If one slot is bad (a torn header
  ## write), the other slot gives the identity and `tornSlot` names the bad
  ## one. Two valid slots must have the same incarnation, and the higher
  ## `tailTruncCount` wins. The one exception is a repair at the `uint32`
  ## limit, which takes a new incarnation with count `0`: then the slot with
  ## count `0` wins over the slot with count `high(uint32)`.
  if hdr.len < SegHeaderSize:
    return err(cowErr(cowCorrupt, "truncated segment data header in " & label))
  var a, b: SegIdentity
  var va, vb: uint32
  let ca = checkHeaderSlot(hdr.toOpenArray(0, SegHeaderSlotSize - 1), a, va)
  let cb = checkHeaderSlot(hdr.toOpenArray(SegHeaderSlotSize, SegHeaderSize - 1), b, vb)
  if ca == scUnsupported or cb == scUnsupported:
    let ver = if ca == scUnsupported: va else: vb
    return err(
      cowErr(cowUnsupportedFormat, "unsupported segment data version " & $ver & " in " & label)
    )
  if ca != scValid and cb != scValid:
    if ca == scBadMagic and cb == scBadMagic:
      return err(cowErr(cowCorrupt, "bad segment data magic in " & label))
    return err(cowErr(cowCorrupt, "corrupted segment data header checksum in " & label))
  if ca != scValid:
    return ok(SegHeaderParse(ident: b, tornSlot: 0))
  if cb != scValid:
    return ok(SegHeaderParse(ident: a, tornSlot: 1))
  if a.incarnation == b.incarnation:
    let pick = if a.tailTruncCount >= b.tailTruncCount: a else: b
    return ok(SegHeaderParse(ident: pick, tornSlot: -1))
  if a.tailTruncCount == 0'u32 and b.tailTruncCount == high(uint32):
    return ok(SegHeaderParse(ident: a, tornSlot: -1))
  if b.tailTruncCount == 0'u32 and a.tailTruncCount == high(uint32):
    return ok(SegHeaderParse(ident: b, tornSlot: -1))
  err(cowErr(cowCorrupt, "segment data header slots disagree on the incarnation in " & label))

proc parseDataHeader(hdr: openArray[byte], label: string): Result[SegIdentity, CowError] {.inline.} =
  ## Returns the identity of a `.dat` header (see `parseDataHeaderEx`).
  let p = parseDataHeaderEx(hdr, label)
  if p.isErr:
    return err(p.error)
  ok(p.value.ident)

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
  if parsed.value.incarnation != expected.incarnation or
      parsed.value.tailTruncCount != expected.tailTruncCount:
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
    st: ptr SegmentStoreState,
    outAllIdxIds: ptr seq[uint64] = nil,
    outTornHdrIds: ptr seq[uint64] = nil,
): Result[void, CowError] {.gcsafe.} =
  ## Rebuilds the in-memory sizes, identities and metadata sizes from disk (or
  ## from the RAM buffers). A read-only store leaves out every segment with a
  ## `.drop` marker, because it cannot finish the drop. `outTornHdrIds` gets
  ## each disk segment with one bad header slot.
  inc st.nextTruncGen
  let refreshGen = st.nextTruncGen
  st.datSizes.clear()
  st.idxSizes.clear()
  st.pendingDrops.clear()
  clearMetaSizesLocked(st)
  st.trackedBytes = 0'u64
  if st.dir.len == 0:
    for i in 0 ..< st.ramData.len:
      let sz = uint64(st.ramData[i].buf.len)
      if sz > 0'u64:
        var ident = SegIdentity()
        if st.ramData[i].buf.len >= SegHeaderSize:
          let pr = parseDataHeader(
            st.ramData[i].buf.data.toOpenArray(0, SegHeaderSize - 1),
            "segment " & $st.ramData[i].segId,
          )
          if pr.isOk:
            ident = pr.value
        setDatIdentityLocked(st, st.ramData[i].segId, sz, ident)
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
  var metaFiles: seq[tuple[name: string, path: string]]
  var dropIds: seq[uint64]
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
        dropIds.add(id)
      elif isCowMetaFilename(name, ".meta"):
        metaFiles.add((name[5 ..< name.len - 5].toLowerAscii(), path))
  except CatchableError as e:
    return err(cowErr(cowIo, "cannot scan segment directory `" & dirStr & "`: " & e.msg))
  for id in dropIds:
    markSegPendingDropLocked(st, id)
  if st.readOnly and dropIds.len > 0:
    # Filter in place: a read-only store treats a dropped segment as absent.
    var w = 0
    for r in 0 ..< datFiles.len:
      if datFiles[r].id notin dropIds:
        if w != r:
          datFiles[w] = datFiles[r]
        inc w
    datFiles.setLen(w)
    w = 0
    for r in 0 ..< idxFiles.len:
      if idxFiles[r].id notin dropIds:
        if w != r:
          idxFiles[w] = idxFiles[r]
        inc w
    idxFiles.setLen(w)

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
    var ident = SegIdentity()
    if sz >= uint64(SegHeaderSize):
      var hdr: array[SegHeaderSize, byte]
      let pr = osPreadExact(f, addr hdr[0], SegHeaderSize, 0'i64)
      if pr.isErr:
        closeOsFile(f)
        return err(pr.error)
      let parsed = parseDataHeaderEx(hdr, item.path)
      if parsed.isOk:
        ident = parsed.value.ident
        if parsed.value.tornSlot >= 0 and not outTornHdrIds.isNil:
          outTornHdrIds[].add(item.id)
      elif parsed.error.kind == cowUnsupportedFormat:
        closeOsFile(f)
        return err(parsed.error)
    closeOsFile(f)
    if sz > 0'u64:
      setDatIdentityLocked(st, item.id, sz, ident)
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

  for item in metaFiles:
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
    setMetaSizeLocked(st, item.name, uint64(max(0'i64, szRes.value)))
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
    st.writeTailTrunc = 0'u32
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
    clearMetaSizesLocked(raw)
    raw.metaSizes.freeVec()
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

proc makeHeaderSlot(id: SegIdentity): array[SegHeaderSlotSize, byte] {.inline.} =
  for i in 0 ..< 4:
    result[i] = SegDataMagic[i]
  putU32LE(result, 4, SegFormatVersion)
  putU64LE(result, 8, id.incarnation)
  putU32LE(result, 16, id.tailTruncCount)
  putU32LE(result, 20, crc32(result.toOpenArray(0, 19)))

proc makeDataHeader(id: SegIdentity): array[SegHeaderSize, byte] {.inline.} =
  ## Returns the header of a new file. Both slots hold `id`.
  let slot = makeHeaderSlot(id)
  for i in 0 ..< SegHeaderSlotSize:
    result[i] = slot[i]
    result[SegHeaderSlotSize + i] = slot[i]

func repairSlotIndex(id: SegIdentity): int {.inline.} =
  ## The slot that a tail repair to identity `id` writes. The other slot keeps
  ## the identity before the repair.
  int(id.tailTruncCount and 1'u32)

proc computeRecordCrc(payloadLen: uint32, data: openArray[byte]): uint32 {.inline.} =
  var lenBuf: array[4, byte]
  putU32LE(lenBuf, 0, payloadLen)
  var c = crc32Update(0xFFFFFFFF'u32, lenBuf)
  if data.len > 0:
    c = crc32Update(c, data)
  not c

proc buildRecordHeader(
    payloadLen, truncGen, payloadCrc: uint32
): array[SegRecordHeaderSize, byte] {.inline.} =
  for i in 0 ..< 4:
    result[i] = SegRecMagic[i]
  putU32LE(result, 4, payloadLen)
  putU32LE(result, 8, truncGen)
  let hdrCrc = crc32(result.toOpenArray(0, 11))
  putU32LE(result, 12, hdrCrc)
  putU32LE(result, 16, payloadCrc)

proc parseRecordHeader(
    hdr: openArray[byte],
    outLen: var uint32,
    outTruncGen: var uint32,
    outPayloadCrc: var uint32,
): bool {.inline.} =
  ## Returns `true` iff magic is `"CREC"` AND the 4-byte `headerCrc` verifies.
  if hdr.len < SegRecordHeaderSize:
    return false
  if hdr[0] != SegRecMagic[0] or hdr[1] != SegRecMagic[1] or
      hdr[2] != SegRecMagic[2] or hdr[3] != SegRecMagic[3]:
    return false
  outLen = getU32LE(hdr, 4)
  outTruncGen = getU32LE(hdr, 8)
  let storedHdrCrc = getU32LE(hdr, 12)
  outPayloadCrc = getU32LE(hdr, 16)
  crc32(hdr.toOpenArray(0, 11)) == storedHdrCrc

proc parseRecordHeader(
    hdr: openArray[byte],
    outLen: var uint32,
    outPayloadCrc: var uint32,
): bool {.inline.} =
  ## Like the four-argument form, for a caller that does not need `truncGen`.
  var truncGen: uint32
  parseRecordHeader(hdr, outLen, truncGen, outPayloadCrc)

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

proc encodeIdxFrame(
    datIncarnation, datSize: uint64, datTailTruncCount: uint32, body: openArray[byte]
): seq[byte] =
  result = newSeq[byte](SegIdxHeaderSize + body.len + 4)
  for i in 0 ..< 4:
    result[i] = SegIdxMagic[i]
  putU32LE(result, 4, SegFormatVersion)
  putU64LE(result, 8, datIncarnation)
  putU64LE(result, 16, datSize)
  putU32LE(result, 24, datTailTruncCount)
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
  ## streaming whole-file CRC, version, and the `.dat` incarnation, size and
  ## `tailTruncCount` that `sealIndex` bound into its header.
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
  let boundTrunc = getU32LE(hdr, 24)
  if boundInc != dat.incarnation or boundSize != dat.size or boundTrunc != dat.tailTruncCount:
    return err(
      cowErr(
        cowCorrupt,
        "sealed segment " & $segId & " data does not match its `.idx` (incarnation " &
        $dat.incarnation & "/" & $boundInc & ", size " & $dat.size & "/" & $boundSize &
        ", tailTruncCount " & $dat.tailTruncCount & "/" & $boundTrunc & ")",
      )
    )
  ok()

proc writeHeaderSlotIo(
    f: OsFile, slotIdx: int, id: SegIdentity, outWritten: var bool
): Result[void, CowError] {.gcsafe.} =
  ## Writes `id` into header slot `slotIdx` of `f` and syncs it. Sets
  ## `outWritten = true` when the write of the slot succeeds, also if the sync
  ## after it fails. Then reads of the file show `id`, because the higher
  ## `tailTruncCount` wins (see `parseDataHeaderEx`).
  outWritten = false
  let slot = makeHeaderSlot(id)
  let w = osPwriteAll(f, slot, int64(slotIdx * SegHeaderSlotSize))
  if w.isErr:
    return err(w.error)
  outWritten = true
  osSync(f)

proc writeHeaderSlotIo(f: OsFile, slotIdx: int, id: SegIdentity): Result[void, CowError] {.gcsafe.} =
  ## Writes `id` into header slot `slotIdx` of `f` and syncs it.
  var written = false
  writeHeaderSlotIo(f, slotIdx, id, written)

proc writeSegHeaderIo(
    f: OsFile, id: SegIdentity, outWritten: var bool
): Result[void, CowError] {.gcsafe.} =
  ## Writes `id` into the repair slot of the `.dat` header of `f` (see
  ## `repairSlotIndex`) and syncs it. The other slot keeps the old identity,
  ## so a torn write cannot destroy both. A tail repair calls it with the next
  ## `tailTruncCount` BEFORE it truncates, so a crash between the two steps
  ## only repeats the repair. After the change, zone map fingerprints of the
  ## segment are stale, and a locator of a cut record cannot match a later
  ## record at the same offset (the `truncGen` of that record is higher).
  ## `outWritten` is as in `writeHeaderSlotIo`.
  writeHeaderSlotIo(f, repairSlotIndex(id), id, outWritten)

proc writeSegHeaderIo(f: OsFile, id: SegIdentity): Result[void, CowError] {.gcsafe.} =
  ## Like the form with `outWritten`, for a caller that does not need it.
  var written = false
  writeSegHeaderIo(f, id, written)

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

proc repairTornHeaderSlotIo(path: string): Result[void, CowError] {.gcsafe.} =
  ## Writes the identity of the valid header slot into a bad slot of the
  ## `.dat` file at `path` and syncs it. A torn header write (a crash during
  ## a tail repair) can leave one bad slot. Without this repair, a second torn
  ## write of the other slot would destroy the header.
  let rw = openOsFile(path, omReadWrite)
  if rw.isErr:
    return err(rw.error)
  var f = rw.value
  defer: closeOsFile(f)
  var hdr: array[SegHeaderSize, byte]
  let hr = osPreadExact(f, addr hdr[0], SegHeaderSize, 0'i64)
  if hr.isErr:
    return err(hr.error)
  let parsed = parseDataHeaderEx(hdr, path)
  if parsed.isErr:
    return err(parsed.error)
  if parsed.value.tornSlot < 0:
    return ok()
  writeHeaderSlotIo(f, parsed.value.tornSlot, parsed.value.ident)

proc recoverUnsealedSegmentDiskLocked(
    st: ptr SegmentStoreState, segId: uint64
): Result[void, CowError] =
  ## Validates an existing unsealed `.dat` file on open: truncates a genuine
  ## torn tail via `ftruncate` + `fsync`, or returns `cowCorrupt` if intact
  ## later records follow corruption. A read-only store changes no byte on
  ## disk: it only records the valid length in memory.
  let path = datPath(st.dir.toString(), segId)
  let readOnly = st.readOnly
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
    if not readOnly:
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
      if not readOnly:
        let tr = truncateFileInPlace(path, 0'i64, sync = true)
        if tr.isErr:
          return err(tr.error)
      setDatSizeLocked(st, segId, 0'u64)
      return ok()
    return err(hdrRes.error)
  let segIdent = hdrRes.value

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
    if readOnly:
      # Stop at the torn tail in memory only. The file keeps its bytes, so
      # remember its size for the checks of `verifyExternalChanges`.
      setDatIdentityLocked(st, segId, uint64(validBytes), segIdent)
      let di = findSizeIdx(st.datSizes, segId)
      if di >= 0:
        st.datSizes[di].diskSize = uint64(fileLen)
      return ok()
    # Make the next `tailTruncCount` durable BEFORE the truncate. The
    # incarnation stays, so locators of the surviving records stay valid,
    # while zone maps and the locators of cut records become stale.
    let rw = openOsFile(path, omReadWrite)
    if rw.isErr:
      return err(rw.error)
    var wf = rw.value
    defer: closeOsFile(wf)
    let nextIdent = nextRepairIdentity(segIdent)
    let rot = writeSegHeaderIo(wf, nextIdent)
    if rot.isErr:
      return err(rot.error)
    let tr = osTruncate(wf, validBytes)
    if tr.isErr:
      return err(tr.error)
    let sr = osSync(wf)
    if sr.isErr:
      return err(sr.error)
    setDatIdentityLocked(st, segId, uint64(validBytes), nextIdent)
  ok()

proc openSegmentStore*(
    dir = "",
    createDir = true,
    deleteData = false,
    hooks: SegmentHooks = default(SegmentHooks),
    maxOpenReadFds = 32,
    verifyExternalChanges = false,
    readOnly = false,
): Result[SegmentStore, CowError] =
  ## Opens a segmented append-only blob store on `dir` (protected by an
  ## exclusive `<dir>/.lock`) or in RAM when `dir == ""`.
  ## * `deleteData = true`: acquires `<dir>/.lock` FIRST, then removes only
  ##   `nim-cow` segment/index/metadata files (`seg_*` and `meta_*.meta*`)
  ##   without touching unrelated files.
  ## * Finishes interrupted drops, verifies sealed data headers and `.idx`
  ##   checksums, and recovers torn tails on unsealed `.dat` segments on open.
  ##   A tail repair keeps the incarnation and adds 1 to the `tailTruncCount`
  ##   in the `.dat` header, so locators of surviving records stay valid.
  ## * `maxOpenReadFds`: bounded size of the unlocked `pread()` read-FD LRU cache
  ##   (default `32`; clamped to `>= 1`).
  ## * `verifyExternalChanges = true`: opt-in live per-op external-file tamper
  ##   checks (`fstat`/`stat`/header `pread` on every `read()`, `append()`, and
  ##   `syncSegment()`) for hostile directories where third-party processes may
  ##   mutate or unlink files beneath `<dir>/.lock`. Default `false` relies on
  ##   exclusive `<dir>/.lock`, per-record CRC32, and open/recovery/seal checks
  ##   for single-syscall `pread()` / `write()` throughput.
  ## * `createDir = true` creates a missing `dir` and its missing ancestors and
  ##   syncs their parents. If a sync fails, it removes the empty directories
  ##   that it made. While the store holds no data, each open with
  ##   `createDir = true` syncs the parent of `dir` again, so a retry after a
  ##   failed sync is durable.
  ## * `readOnly = true`: opens an existing directory without any change on
  ##   disk. It never creates `<dir>/.lock`. It takes a shared lock on an
  ##   existing `.lock`, so a running writer gives `cowAlreadyLocked`. If
  ##   `.lock` does not exist, it takes no lock, so a writer that opens the
  ##   directory later is not blocked. Thus do not open a writer on a
  ##   directory without `.lock` (for example a copy of the segment files)
  ##   while a read-only handle reads it. It removes no `*.tmp` file, treats a
  ##   segment with a `.drop` marker as absent (also for `readIndex` and
  ##   `preadIndexBody`), and stops at a torn tail in memory only. `append`,
  ##   `syncSegment`, `syncAll`, `sealIndex`, `sealSegment`, `dropSegment`,
  ##   `writeMeta`, `deleteMeta` and `crash` return `cowReadOnly`. It works on
  ##   a read-only mount. `dir` must not be empty, and `deleteData` must be `false`.
  ## * `hooks`: optional Layer 0 POD callback table (or `SegmentMux.toHooks()`).
  ##   Ownership transfers immediately on call: if opening or `onAttach` fails,
  ##   `hooks.onDestroy(hooks.ctx)` is guaranteed to run.
  var ownedHooks = hooks
  if readOnly and dir.len == 0:
    destroySegmentHooks(ownedHooks)
    return err(cowErr(cowInvalidArg, "readOnly = true requires a segment directory"))
  if readOnly and deleteData:
    destroySegmentHooks(ownedHooks)
    return err(cowErr(cowInvalidArg, "readOnly = true cannot be combined with deleteData = true"))
  let dirRes = resolveStoreDir(dir)
  if dirRes.isErr:
    destroySegmentHooks(ownedHooks)
    return err(dirRes.error)
  let absDir = dirRes.value
  var dirLock: DirLock
  if absDir.len > 0 and readOnly:
    if not dirExists(absDir):
      destroySegmentHooks(ownedHooks)
      return err(cowErr(cowNotFound, "segment directory does not exist: `" & absDir & "`"))
    let lkRes = acquireDirLockShared(absDir)
    if lkRes.isErr:
      destroySegmentHooks(ownedHooks)
      return err(lkRes.error)
    dirLock = lkRes.value
  elif absDir.len > 0:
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
  raw.readOnly = readOnly
  raw.metaDirSynced = true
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
    var tornHdrIds: seq[uint64]
    let refRes = refreshSizesFromDiskLocked(raw, addr allIdxIds, addr tornHdrIds)
    if refRes.isErr:
      openErr = refRes.error
      hasOpenErr = true
    if not hasOpenErr and absDir.len > 0 and not readOnly:
      # 0. Repair a bad header slot that an interrupted header write left, so
      #    each `.dat` has two valid slots again.
      for segId in tornHdrIds:
        let tr = repairTornHeaderSlotIo(datPath(absDir, segId))
        if tr.isErr:
          openErr = tr.error
          hasOpenErr = true
          break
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
  if absDir.len > 0 and createDir and not readOnly and raw.datSizes.len == 0 and
      raw.idxSizes.len == 0 and raw.metaSizes.len == 0:
    # An earlier open can fail at the parent sync after it made the
    # directory. Then the directory exists, but its name is possibly not
    # durable. The store holds no data yet, so sync the parent again.
    let parent = parentDir(absDir)
    let dr = fsyncDir(if parent.len > 0: parent else: ".")
    if dr.isErr:
      destroySegState(raw)
      return err(cowErr(dr.error.kind, "cannot sync the parent of the segment directory: " & $dr.error))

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
    trackedId: SegIdentity,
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
  var ident = SegIdentity()
  if hasTracked:
    ident = trackedId
    st.writeSize = trackedSize
  elif sz == 0'u64:
    ident = SegIdentity(incarnation: nextSegIncarnation(), tailTruncCount: 0'u32)
    st.writeSize = 0'u64
    isNewFile = true
  else:
    closeOsFile(f)
    return err(cowErr(cowCorrupt, "unexpected nonempty segment file " & path))
  st.writeFile = f
  st.writeSegId = segId
  st.writeIncarnation = ident.incarnation
  st.writeTailTrunc = ident.tailTruncCount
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

proc noteDirtyAppendLocked(st: ptr SegmentStoreState, segId: uint64) {.inline, gcsafe.} =
  ## Records an append that left `segId` not synced. Caller holds `st.lock`.
  inc st.dirtyEpoch
  st.dirtyRing[int(st.dirtyEpoch mod uint64(DirtyRingCap))] = segId

proc foreignDirtySinceLocked(
    st: ptr SegmentStoreState, mark, segId: uint64
): bool {.inline, gcsafe.} =
  ## Returns `true` if an append after dirty epoch `mark` left a segment other
  ## than `segId` not synced. If the ring no longer holds every such append,
  ## it returns `true`. Caller holds `st.lock`.
  if st.dirtyEpoch - mark > uint64(DirtyRingCap):
    return true
  var e = mark + 1'u64
  while e <= st.dirtyEpoch:
    if st.dirtyRing[int(e mod uint64(DirtyRingCap))] != segId:
      return true
    inc e
  false

proc segmentDirtySince*(
    s: SegmentStore, sinceEpoch: uint64
): tuple[epoch: uint64, segs: seq[uint64]] {.gcsafe.} =
  ## Internal for `syncOnRotate`. Returns the dirty epoch of `s` and the
  ## segments that appends after `sinceEpoch` left not synced, if they still
  ## need a sync. It also sees an append whose `onAppend` has not run yet. If
  ## the ring no longer holds all of those appends, it returns each segment
  ## that needs a sync.
  if s.raw.isNil:
    return
  withLock s.raw.lock:
    let st = s.raw
    result.epoch = st.dirtyEpoch
    if sinceEpoch >= st.dirtyEpoch:
      return
    if st.dirtyEpoch - sinceEpoch > uint64(DirtyRingCap):
      for i in 0 ..< st.datSizes.len:
        if not st.datSizes[i].synced:
          result.segs.add(st.datSizes[i].segId)
      return
    var e = sinceEpoch + 1'u64
    while e <= st.dirtyEpoch:
      let id = st.dirtyRing[int(e mod uint64(DirtyRingCap))]
      let i = findSizeIdx(st.datSizes, id)
      if i >= 0 and not st.datSizes[i].synced and id notin result.segs:
        result.segs.add(id)
      inc e

proc appendUnderWriteLock(
    s: SegmentStore,
    segId: uint64,
    data: openArray[byte],
    sync: bool,
    payloadLen, crc: uint32,
    outLoc: var SegmentLoc,
    appEv: var SegmentAppendEvent,
    reservedAppendHook: var bool,
): Result[void, CowError] {.gcsafe.} =
  ## Writes one record of `append`. The caller holds `s.raw.writeLock` and NOT
  ## `s.raw.lock`.
  var isDisk = false
  var dirStr = ""
  var verifyExt = false
  var hasTracked = false
  var trackedSize = 0'u64
  var trackedId = SegIdentity()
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
      var segIdent = SegIdentity()
      if idx < 0:
        segIdent = SegIdentity(incarnation: nextSegIncarnation(), tailTruncCount: 0'u32)
        var entry = RamSegEntry(segId: segId)
        let hdr = makeDataHeader(segIdent)
        entry.buf.addBytes(hdr)
        idx = insertRamSegLocked(s.raw.ramData, entry)
      else:
        let sIdx = findSizeIdx(s.raw.datSizes, segId)
        if sIdx >= 0 and s.raw.datSizes[sIdx].incarnation != 0'u64:
          segIdent = entryIdentity(s.raw.datSizes[sIdx])
        elif s.raw.ramData[idx].buf.len >= SegHeaderSize:
          let pr = parseDataHeader(
            s.raw.ramData[idx].buf.data.toOpenArray(0, SegHeaderSize - 1),
            "segment " & $segId,
          )
          if pr.isOk:
            segIdent = pr.value
      let off = uint32(curLen)
      let recHdr = buildRecordHeader(payloadLen, segIdent.tailTruncCount, crc)
      s.raw.ramData[idx].buf.addBytes(recHdr)
      if data.len > 0:
        s.raw.ramData[idx].buf.addBytes(data)
      let nextLen = uint64(s.raw.ramData[idx].buf.len)
      setDatIdentityLocked(s.raw, segId, nextLen, segIdent, synced = sync)
      if not sync:
        noteDirtyAppendLocked(s.raw, segId)
      outLoc = SegmentLoc(
        segId: segId, offset: off, len: payloadLen, incarnation: segIdent.incarnation,
        payloadCrc: crc, tailTruncCount: segIdent.tailTruncCount,
      )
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
        trackedId = entryIdentity(s.raw.datSizes[szIdx])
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
      s.raw, dirStr, verifyExt, hasTracked, trackedSize, trackedId, segId, isNewFile
    )
    if oRes.isErr:
      return err(oRes.error)
    # Every record holds the `tailTruncCount` of its segment.
    let recHdr = buildRecordHeader(payloadLen, s.raw.writeTailTrunc, crc)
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
      let dataHdr = makeDataHeader(
        SegIdentity(incarnation: s.raw.writeIncarnation, tailTruncCount: s.raw.writeTailTrunc)
      )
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
                                    incarnation: s.raw.writeIncarnation,
                                    tailTruncCount: s.raw.writeTailTrunc)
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
        # unflushed appends (or the newly written segment header) may have been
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
    let segIdent = SegIdentity(
      incarnation: s.raw.writeIncarnation, tailTruncCount: s.raw.writeTailTrunc
    )
    withLock s.raw.lock:
      s.raw.inFlightAppendTargetSize = 0'u64
      inFlightSet = false
      setDatIdentityLocked(s.raw, segId, s.raw.writeSize, segIdent, synced = sync)
      if not sync:
        noteDirtyAppendLocked(s.raw, segId)
      if sync:
        markAllDatDirSyncedLocked(s.raw)
      outLoc = SegmentLoc(
        segId: segId, offset: off, len: payloadLen, incarnation: segIdent.incarnation,
        payloadCrc: crc, tailTruncCount: segIdent.tailTruncCount,
      )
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
  ok()

proc append*(
    s: SegmentStore, segId: uint64, data: openArray[byte], sync = false
): Result[SegmentLoc, CowError] =
  ## Appends one CRC32-framed record to segment `segId` and returns its 32-byte
  ## `SegmentLoc`. Rolls back partial writes cleanly on `ENOSPC` / I/O error
  ## (and poisons the segment against subsequent appends if rollback fails).
  ##
  ## Disk I/O (`write`, `fsync`, `fsyncDir`) runs under the outer `writeLock`
  ## with the inner state lock unlocked so concurrent `read()` calls never stall.
  ##
  ## `SegmentHooks.onBeforeAppend` runs first, outside the store locks. If it
  ## fails (for example `syncOnRotate` cannot sync the previous segment), the
  ## record is not written and a retry cannot duplicate it. If another append
  ## leaves a different segment not synced while the hook runs, `append` runs
  ## the hook again before it writes, so the hook always sees the segments
  ## that the write follows.
  ##
  ## The record header holds the segment `tailTruncCount` as `truncGen`. The
  ## returned locator holds the record CRC and the same `tailTruncCount`, so
  ## that `read` can detect a locator of a record that a later tail repair
  ## cut.
  if s.raw.isNil:
    return err(cowErr(cowInvalidArg, "segment store is nil"))
  if s.raw.readOnly:
    return err(readOnlyErr())
  if uint64(data.len) > uint64(high(uint32)) - uint64(SegHeaderSize) - uint64(SegRecordHeaderSize):
    return err(cowErr(cowFull, "record exceeds maximum 4GB segment limit"))
  let payloadLen = uint32(data.len)
  let crc = computeRecordCrc(payloadLen, data)
  var outLoc: SegmentLoc
  var appEv: SegmentAppendEvent
  var reservedAppendHook = false
  let hasBefore = not s.raw.hooks.onBeforeAppend.isNil
  while true:
    var mark = 0'u64
    if hasBefore:
      var reservedBefore = false
      withLock s.raw.lock:
        if s.raw.closeState != scsOpen:
          return err(cowErr(cowClosed, "segment store is closed"))
        mark = s.raw.dirtyEpoch
        reservedBefore = reserveSegHookLocked(s.raw, allowDuringClosing = false)
      if reservedBefore:
        let br = fireBeforeAppendHookReserved(s, segId)
        if br.isErr:
          return err(br.error)
    acquire(s.raw.writeLock)
    if hasBefore:
      var again = false
      withLock s.raw.lock:
        again = foreignDirtySinceLocked(s.raw, mark, segId)
      if again:
        # A write to another segment landed after the hook started. Run the
        # hook again, so that it can sync that segment first.
        release(s.raw.writeLock)
        continue
    let wr = appendUnderWriteLock(
      s, segId, data, sync, payloadLen, crc, outLoc, appEv, reservedAppendHook
    )
    release(s.raw.writeLock)
    if wr.isErr:
      return err(wr.error)
    break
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

proc syncSegmentUnderWriteLock(
    s: SegmentStore, segId: uint64, reservedSyncHook: var bool, reserveHook = true
): Result[void, CowError] {.gcsafe.} =
  ## Caller holds `s.raw.writeLock` and NOT `s.raw.lock`. Sets
  ## `reservedSyncHook` when the caller must fire `onSync` after it releases
  ## `writeLock`. With `reserveHook = false` it reserves no hook call.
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
      if reserveHook and not s.raw.hooks.onSync.isNil:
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
      if reserveHook and not s.raw.hooks.onSync.isNil:
        reservedSyncHook = reserveSegHookLocked(s.raw, allowDuringClosing = true)
  ok()

proc syncSegment*(s: SegmentStore, segId: uint64): Result[void, CowError] =
  ## Flushes & fsyncs segment `segId` (whether active or rotated, on both POSIX
  ## and Windows) and syncs its directory entry. Unknown or dropped IDs are
  ## harmless, but a missing or changed file for a tracked ID is an error.
  ##
  ## Runs `osSync` and `fsyncDir` under `writeLock` with the inner state lock
  ## unlocked so concurrent `read()` calls never stall on `fsync()`.
  if s.raw.isNil:
    return err(cowErr(cowInvalidArg, "segment store is nil"))
  if s.raw.readOnly:
    return err(readOnlyErr())
  var reservedSyncHook = false
  var res: Result[void, CowError]
  withLock s.raw.writeLock:
    res = syncSegmentUnderWriteLock(s, segId, reservedSyncHook)
  if reservedSyncHook:
    fireSyncHookReserved(s, segId)
  res

proc syncAll*(s: SegmentStore): Result[int, CowError] =
  ## Syncs every segment that has bytes `fsync` did not make durable, under
  ## one `writeLock` hold, and returns how many it synced. It tries every
  ## segment, then returns the first error. A poisoned segment is an error
  ## (`cowIo`) until recovery. Fires `onSync` once per synced segment, after
  ## it releases `writeLock`. It reserves each `onSync` call just before that
  ## call, so a callback can close the store, and later calls then stop. It
  ## also retries a directory sync that a failed `deleteMeta(sync = true)`
  ## left.
  if s.raw.isNil:
    return err(cowErr(cowInvalidArg, "segment store is nil"))
  if s.raw.readOnly:
    return err(readOnlyErr())
  var synced: seq[uint64]
  var count = 0
  var firstErr: CowError
  var hasErr = false
  withLock s.raw.writeLock:
    var targets: seq[uint64]
    var metaUnsynced = false
    var dirStr = ""
    withLock s.raw.lock:
      if isSegClosedForCallerLocked(s.raw):
        return err(cowErr(cowClosed, "segment store is closed"))
      for i in 0 ..< s.raw.datSizes.len:
        if not s.raw.datSizes[i].synced:
          targets.add(s.raw.datSizes[i].segId)
      metaUnsynced = not s.raw.metaDirSynced
      dirStr = s.raw.dir.toString()
    for segId in targets:
      var reserved = false
      let r = syncSegmentUnderWriteLock(s, segId, reserved, reserveHook = false)
      if r.isErr:
        if not hasErr:
          firstErr = r.error
          hasErr = true
      else:
        inc count
        synced.add(segId)
    if metaUnsynced and dirStr.len > 0:
      let dr = fsyncDir(dirStr)
      if dr.isErr:
        if not hasErr:
          firstErr = dr.error
          hasErr = true
      else:
        withLock s.raw.lock:
          s.raw.metaDirSynced = true
  for segId in synced:
    var reserved = false
    withLock s.raw.lock:
      # `allowDuringClosing` lets `syncAll` in `onClose` (on the closing
      # thread) fire `onSync`. Another thread whose `syncAll` ends while the
      # store closes must not fire `onSync` at the same time as `onClose`.
      if not isSegClosedForCallerLocked(s.raw) and not s.raw.hooks.onSync.isNil:
        reserved = reserveSegHookLocked(s.raw, allowDuringClosing = true)
    if not reserved:
      break
    fireSyncHookReserved(s, segId)
  if hasErr:
    return err(firstErr)
  ok(count)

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

func staleRecordMsg(loc: SegmentLoc): string =
  "segment " & $loc.segId & " record at byte " & $loc.offset &
    " is not the record of this locator (a tail repair cut it)"

proc liveIdentityDiffers(st: ptr SegmentStoreState, loc: SegmentLoc): bool {.gcsafe.} =
  ## `true` if the tracked identity of the segment of `loc` is not the
  ## identity in `loc` now (checked even after `st.closed` since `datSizes`
  ## remains alive until `destroySegState`).
  withLock st.lock:
    let i = findSizeIdx(st.datSizes, loc.segId)
    return i < 0 or st.datSizes[i].incarnation != loc.incarnation or
      st.datSizes[i].tailTruncCount != loc.tailTruncCount

proc readRawRecord(
    s: SegmentStore, loc: SegmentLoc, verifyCrc = true
): Result[seq[byte], CowError] {.gcsafe.} =
  ## Reads a single record at `loc` via checked `pread` (zero full-segment RAM
  ## load; validates bounds against actual segment size BEFORE allocating) and
  ## verifies its header and payload CRC32 checksums.
  ##
  ## A locator with a non-zero `incarnation` must also match the stored record
  ## CRC, and the `truncGen` of the record must not be above the locator
  ## `tailTruncCount`. A mismatch, or a bad record at the offset of a locator
  ## made before the last tail repair, returns `cowStaleHandle`.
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
  var liveTailTrunc = 0'u32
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
      liveTailTrunc = raw.datSizes[szIdx].tailTruncCount
      let staleEpoch = loc.incarnation != 0'u64 and loc.tailTruncCount != liveTailTrunc
      let dirStr = raw.dir.toString()
      if dirStr.len == 0:
        let idx = findRamSegIdx(raw.ramData, loc.segId)
        if idx < 0:
          return err(cowErr(cowNotFound, "segment not found: " & $loc.segId))
        let segLen = uint64(raw.ramData[idx].buf.len)
        if endNeed64 > segLen:
          if staleEpoch:
            return err(cowErr(cowStaleHandle, staleRecordMsg(loc)))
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
        if endNeed64 > tracked.size and staleEpoch:
          inc raw.activeReads
          releaseReadFdLocked(raw, readBox)
          return err(cowErr(cowStaleHandle, staleRecordMsg(loc)))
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
        elif uint64(grownSize) > max(raw.datSizes[curIdx].size, raw.datSizes[curIdx].diskSize):
          # Re-check current size under lock so a concurrent `append()` that
          # failed and rolled back (or was immediately followed by a smaller live
          # append) is not misreported as external file tampering. A read-only
          # store keeps a torn tail on disk behind `size` (see `diskSize`).
          let minExpected = raw.datSizes[curIdx].size
          let maxExpected =
            if raw.inFlightAppendTargetSize > 0'u64 and raw.inFlightAppendSegId == loc.segId:
              raw.inFlightAppendTargetSize
            else:
              max(minExpected, raw.datSizes[curIdx].diskSize)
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

  let staleEpoch = loc.incarnation != 0'u64 and loc.tailTruncCount != liveTailTrunc
  var storedLen, storedTruncGen, storedCrc: uint32
  if not parseRecordHeader(rawRec, storedLen, storedTruncGen, storedCrc):
    if staleEpoch:
      return err(cowErr(cowStaleHandle, staleRecordMsg(loc)))
    return err(cowErr(cowCorrupt, "corrupted segment record header"))
  # Only a tail repair frees an offset, and it adds 1 to `tailTruncCount`. So
  # a record that was written after the locator was made has a higher
  # `truncGen`, also if its payload has the same CRC32. Check it before the
  # length. A repair and an append can both occur after `liveTailTrunc` was
  # read, and the new record can have a different length. Such a repair
  # changes the live identity. Without a change, a higher `truncGen` comes
  # from before a repair at the `uint32` limit (a new incarnation with count
  # 0), and the record is valid.
  if loc.incarnation != 0'u64 and storedTruncGen > loc.tailTruncCount and
      (staleEpoch or liveIdentityDiffers(raw, loc)):
    return err(cowErr(cowStaleHandle, staleRecordMsg(loc)))
  if storedLen != loc.len:
    if staleEpoch:
      return err(cowErr(cowStaleHandle, staleRecordMsg(loc)))
    return err(cowErr(cowCorrupt, "segment record length mismatch"))
  if loc.incarnation != 0'u64 and storedCrc != loc.payloadCrc:
    return err(cowErr(cowStaleHandle, staleRecordMsg(loc)))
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

proc readView*(
    s: SegmentStore,
    loc: SegmentLoc,
    visitor: proc(data: openArray[byte]) {.gcsafe, raises: [].},
): Result[void, CowError] =
  ## Reads the record at `loc` into one buffer (header and payload in one
  ## `pread`), verifies the header CRC and the payload CRC32, and calls
  ## `visitor` with a view of the payload. No second copy of the payload is
  ## made. `visitor` runs outside the store locks.
  let rawRes = s.readRawRecord(loc, verifyCrc = true)
  if rawRes.isErr:
    return err(rawRes.error)
  if loc.len == 0'u32:
    var empty: array[0, byte]
    visitor(empty)
  else:
    visitor(rawRes.value.toOpenArray(SegRecordHeaderSize, SegRecordHeaderSize + int(loc.len) - 1))
  ok()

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
  if s.raw.readOnly:
    return err(readOnlyErr())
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
        s.raw.datSizes[dataIdx].incarnation, s.raw.datSizes[dataIdx].size,
        s.raw.datSizes[dataIdx].tailTruncCount, idxData,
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
      # A `.drop` marker means that the segment is dropped (a read-only store
      # cannot finish the drop), so its `.idx` must not be read.
      if isSegPendingDropLocked(raw, segId):
        return err(cowErr(cowNotFound, "segment index not found: " & $segId & " (segment is dropped)"))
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
  ## relative to the start of the decoded `.idx` body, excluding the
  ## `SegIdxHeaderSize`-byte frame header and 4-byte trailing CRC). Does NOT verify the whole-file CRC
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
    if isSegPendingDropLocked(raw, segId):
      return err(cowErr(cowNotFound, "segment index not found: " & $segId & " (segment is dropped)"))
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
  if s.raw.readOnly:
    return err(readOnlyErr())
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
        setMetaSizeLocked(s.raw, norm, uint64(framed.len))
      if sync:
        return fsyncDir(dirStr)
      return ok()
    else:
      let wr = atomicWriteFile(
        metaTmpPath(dirStr, norm), metaPath(dirStr, norm), framed, sync = sync
      )
      # `atomicWriteFile` can fail at its final `fsyncDir` after the rename.
      # Then track the size of the file that is now in place (disk I/O stays
      # outside `s.raw.lock`).
      var newSize = -1'i64
      if wr.isOk:
        newSize = int64(framed.len)
      else:
        var fRes = openOsFile(metaPath(dirStr, norm), omRead)
        if fRes.isOk:
          var f = fRes.value
          let sz = osFileSize(f)
          closeOsFile(f)
          if sz.isOk:
            newSize = sz.value
      if newSize >= 0'i64:
        withLock s.raw.lock:
          setMetaSizeLocked(s.raw, norm, uint64(newSize))
      return wr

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
    # A repair that drops committed bytes (`trimsCommitted`) adds 1 to the
    # `tailTruncCount` in the header before it cuts the file. The incarnation
    # stays, so the locators of surviving records stay valid. Zone maps become
    # stale, and a locator of a cut record cannot match a later record at its
    # offset. Bytes after the committed size (from a failed append rollback)
    # never had a `SegmentLoc`. A header-less file has no identity to change.
    let bump =
      trimsCommitted and validBytes >= int64(SegHeaderSize) and expected.incarnation != 0'u64
    let newIdent = if bump: nextRepairIdentity(entryIdentity(expected)) else: entryIdentity(expected)
    when defined(windows):
      beginWinReadDrainUnderWriteLock(st)
      var drainHeld = true
      defer:
        if drainHeld:
          endWinReadDrainLocked(st)
      closeReadForSegLocked(st, segId)
      if bump:
        var hdrWritten = false
        let wh = writeSegHeaderIo(tf, newIdent, hdrWritten)
        if wh.isErr:
          if hdrWritten:
            # The header shows `newIdent` now, but it is possibly not durable.
            # Track the identity that the file shows, and keep the segment
            # poisoned, so that the next scan from offset 0 repeats the repair.
            setDatIdentityLocked(st, segId, uint64(size.value), newIdent)
            bumpDatTruncGenLocked(st, segId)
            markSegPoisonedLocked(st, segId)
          return err(wh.error)
        setDatIdentityLocked(st, segId, uint64(size.value), newIdent)
      let tr = osTruncate(tf, validBytes)
      if tr.isErr:
        # The bad tail is still in the file. Keep the segment poisoned, as
        # the POSIX path does, so no append goes after the bad bytes.
        markSegPoisonedLocked(st, segId)
        return err(tr.error)
      setDatIdentityLocked(st, segId, uint64(validBytes), newIdent)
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
        # Publish the reduced size and the new identity and keep the segment
        # poisoned BEFORE the unlocked header rewrite and `ftruncate`, so readers
        # never read past `validBytes`, unrelated readers experience 0 ms stall,
        # and `verifyExternalChanges` readers see the legitimate in-flight upper
        # size bound (`size.value`).
        setDatIdentityLocked(st, segId, uint64(validBytes), newIdent)
        bumpDatTruncGenLocked(st, segId)
        markSegPoisonedLocked(st, segId)
        st.inFlightAppendSegId = segId
        st.inFlightAppendTargetSize = uint64(size.value)
      var hdrWritten = not bump
      var tr: Result[void, CowError] = ok()
      if bump:
        # `hdrWritten` is `true` also if the write succeeded and its sync
        # failed. Then the file shows `newIdent`, and the restore below must
        # keep it. The segment stays poisoned.
        tr = writeSegHeaderIo(tf, newIdent, hdrWritten)
      if tr.isOk:
        tr = osTruncate(tf, validBytes)
      withLock st.lock:
        st.inFlightAppendSegId = 0'u64
        st.inFlightAppendTargetSize = 0'u64
        if tr.isErr and prevHasDat:
          # Physical file was not truncated: restore the exact pre-existing
          # `datSizes` entry without fabricating a phantom entry for a failed
          # first append or promoting an uncommitted failed-rollback tail. Keep
          # the new identity if the header on disk already has it.
          let restoreIdent = if hdrWritten: newIdent else: entryIdentity(prevDat)
          setDatIdentityLocked(st, segId, prevDat.size, restoreIdent, synced = prevDat.synced)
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

func partialScanBadRecord(segId: uint64, validBytes: int64, startOffset: uint32): CowError =
  cowErr(
    cowCorrupt,
    "bad record in segment " & $segId & " at byte " & $validBytes & " after startOffset " &
    $startOffset & " (a scan from offset 0 repairs a torn tail)",
  )

func shortSegmentStartOffsetErr(segId: uint64, startOffset: uint32): CowError =
  cowErr(
    cowInvalidArg,
    "startOffset " & $startOffset & " is outside segment " & $segId & ", which has no header",
  )

proc iterRecords*(
    s: SegmentStore,
    segId: uint64,
    onRecord: proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].},
    allowTruncateCorruptMid = false,
    startOffset = 0'u32,
): Result[tuple[count: int, validBytes: int64, truncatedTail: bool], CowError] =
  ## Sequentially scans segment `segId`, verifying header and payload CRC32 on
  ## every record and invoking `onRecord` OUTSIDE the store lock (safe for
  ## re-entrant calls).
  ## * `startOffset > 0` starts at that byte offset. It must be `0` or the
  ##   `offset` of a `SegmentLoc` that `append`, `iterRecords` or a
  ##   `SegmentCursor` gave (or the end of the data), else the scan can return
  ##   `cowInvalidArg`. `0` starts at the first record. Only a scan from `0`
  ##   proves where each record starts, so a scan with `startOffset > 0` never
  ##   changes the disk. It never cuts a torn tail and never clears the poison
  ##   of a segment. It returns `cowCorrupt` at a bad record or a torn tail.
  ## * A read-only store never repairs: it stops at a torn tail.
  ## * A repair that cuts records adds 1 to the segment `tailTruncCount`. Thus
  ##   a zone map built from the locators of this scan is stale. Call `stamp`
  ##   on it after the scan, or build it again.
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
      if startOffset > 0'u32:
        # No record starts in a segment without a header. A scan from an
        # offset never changes the disk, so refuse it before the repair below.
        return err(shortSegmentStartOffsetErr(segId, startOffset))
      # A crash or a failed first append (including an atomic header+record
      # write whose rollback truncate failed) can leave uncommitted bytes
      # without a committed `datSizes` entry. No records can be delivered, so
      # finish recovery under `writeLock`.
      let sz = osFileSize(f)
      if sz.isErr:
        return err(sz.error)
      if raw.readOnly:
        # A read-only store tracks no header-less file and never repairs one.
        return ok((0, 0'i64, sz.value > 0))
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
    let vr = verifyDataFile(
      f, path, scanned, allowExtraTail = (poisoned or raw.readOnly) and not isSealed
    )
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
      if startOffset > 0'u32:
        return err(shortSegmentStartOffsetErr(segId, startOffset))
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
    let ramIdent = hdrRes.value
    let ramInc = ramIdent.incarnation
    var pos = SegHeaderSize
    if startOffset > 0'u32:
      let so = int(startOffset)
      if so < SegHeaderSize or so > ramSnap.len:
        return err(cowErr(cowInvalidArg, "startOffset " & $startOffset & " is outside segment " & $segId))
      if so < ramSnap.len:
        var startEnd = 0
        if not recordValidAtBuf(ramSnap, so, startEnd):
          return err(cowErr(cowInvalidArg, "startOffset " & $startOffset & " is not a record of segment " & $segId))
      pos = so
    validBytes = int64(pos)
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
      let loc = SegmentLoc(
        segId: segId, offset: uint32(pos), len: payloadLen, incarnation: ramInc,
        payloadCrc: storedCrc, tailTruncCount: ramIdent.tailTruncCount,
      )
      inc count
      pos = endPos
      validBytes = int64(pos)
      if not onRecord(loc, payload):
        stoppedEarly = true
        break
    if truncated:
      if isSealed:
        return err(cowErr(cowCorrupt, "corrupted record in sealed segment " & $segId & " at byte " & $validBytes))
      if startOffset > 0'u32:
        return err(partialScanBadRecord(segId, validBytes, startOffset))
      if corruptMiddle and not allowTruncateCorruptMid:
        return err(cowErr(cowCorrupt, "corrupted record in middle of segment " & $segId & " at byte " & $validBytes))
      withLock raw.lock:
        if not isSegClosedForCallerLocked(raw) and findRamSegIdx(raw.ramIdx, segId) < 0:
          let idx = findRamSegIdx(raw.ramData, segId)
          let sIdx = findSizeIdx(raw.datSizes, segId)
          if idx >= 0 and raw.ramData[idx].buf.len == origLen and
              sIdx >= 0 and raw.datSizes[sIdx].incarnation == ramInc and
              raw.datSizes[sIdx].tailTruncCount == ramIdent.tailTruncCount and
              raw.datSizes[sIdx].truncGen == startTruncGen:
            raw.ramData[idx].buf.setLen(int(validBytes))
            # Same identity rule as the disk repair: a repair that drops
            # records adds 1 to `tailTruncCount` and keeps the incarnation.
            var newIdent = ramIdent
            if validBytes < int64(origLen):
              newIdent = nextRepairIdentity(ramIdent)
              let slot = makeHeaderSlot(newIdent)
              copyMem(
                addr raw.ramData[idx].buf.data[repairSlotIndex(newIdent) * SegHeaderSlotSize],
                unsafeAddr slot[0], SegHeaderSlotSize,
              )
            setDatIdentityLocked(raw, segId, uint64(validBytes), newIdent)
            bumpDatTruncGenLocked(raw, segId)
            clearSegPoisonedLocked(raw, segId)
    elif not stoppedEarly and not isSealed and startOffset == 0'u32:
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
    ## Strictly scoped to `segId` (checked even after `st.closed` since
    ## `datSizes` remains intact while `iterRecords` retains a handle ref).
    withLock st.lock:
      let sIdx = findSizeIdx(st.datSizes, segId)
      if sIdx < 0 or st.datSizes[sIdx].incarnation != origInc or
          st.datSizes[sIdx].truncGen != startGen or
          st.datSizes[sIdx].size < uint64(origLen):
        return true
    false

  var pos = int64(SegHeaderSize)
  if startOffset > 0'u32:
    let so = int64(startOffset)
    if so < int64(SegHeaderSize) or so > fileLen:
      return err(cowErr(cowInvalidArg, "startOffset " & $startOffset & " is outside segment " & $segId))
    if so < fileLen:
      var startEnd = 0'i64
      let rv = recordValidAtDisk(f, fileLen, so, startEnd)
      if rv == sarIoErr:
        return err(cowErr(cowIo, "I/O error reading segment " & $segId & " at startOffset"))
      if rv != sarFoundValid:
        return err(cowErr(cowInvalidArg, "startOffset " & $startOffset & " is not a record of segment " & $segId))
    pos = so
  validBytes = pos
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
    var payloadLen, recTruncGen, storedCrc: uint32
    let hdrOk = parseRecordHeader(recHdr, payloadLen, recTruncGen, storedCrc)
    if hdrOk and recTruncGen > scanned.tailTruncCount and
        wasSegConcurrentlyRecovered(raw, segId, startTruncGen, fileLen, diskInc):
      # A concurrent tail repair, and then an append, put this record here.
      # Its locator would carry the old `tailTruncCount`, so stop and touch
      # nothing. The repair changes the tracked state before the record
      # exists, so the check above sees it. Without such a change, a higher
      # `truncGen` comes from before a repair at the `uint32` limit, which
      # takes a new incarnation with count 0. That record is valid.
      concurrentlyRecovered = true
      break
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
    let loc = SegmentLoc(
      segId: segId, offset: uint32(pos), len: payloadLen, incarnation: diskInc,
      payloadCrc: storedCrc, tailTruncCount: scanned.tailTruncCount,
    )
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
    if startOffset > 0'u32:
      if wasSegConcurrentlyRecovered(raw, segId, startTruncGen, fileLen, diskInc):
        return ok((count, validBytes, true))
      return err(partialScanBadRecord(segId, validBytes, startOffset))
    if corruptMiddle and not allowTruncateCorruptMid:
      if wasSegConcurrentlyRecovered(raw, segId, startTruncGen, fileLen, diskInc):
        return ok((count, validBytes, true))
      return err(cowErr(cowCorrupt, "corrupted record in middle of segment " & $segId & " at byte " & $validBytes))

  # Only a scan from the first record proves where each record starts, so only
  # such a scan repairs a tail or clears the poison of a segment.
  if not stoppedEarly and not isSealed and not raw.readOnly and startOffset == 0'u32:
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
  if s.raw.readOnly:
    return err(readOnlyErr())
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
    return (entry.size, entryFingerprint(entry))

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
      result[i] = (entry.segId, entry.size, entryFingerprint(entry))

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
  ## 64-bit `incarnation` nonce, its `tailTruncCount`, and the current `.dat`
  ## byte length (`0` if absent or empty, zero syscalls). Used by `cow/zonemap`
  ## alongside `segmentDataBytes` so that a drop and rewrite, or a tail repair
  ## followed by regrowth to the same byte length, is detected as stale.
  if s.raw.isNil:
    return 0'u64
  withLock s.raw.lock:
    if s.raw.closed:
      return 0'u64
    let idx = findSizeIdx(s.raw.datSizes, segId)
    if idx < 0:
      return 0'u64
    return entryFingerprint(s.raw.datSizes[idx])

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
  ## exercised cleanly. A read-only store returns `cowReadOnly`.
  if s.raw.isNil:
    return err(cowErr(cowInvalidArg, "segment store is nil"))
  if s.raw.readOnly:
    return err(readOnlyErr())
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
      let hdr = buildRecordHeader(64'u32, 0'u32, 0xDEADBEEF'u32)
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

# --- Lifecycle getters & point-in-time statistics ----------------------------

proc isClosed*(s: SegmentStore): bool =
  ## Returns `true` if `s` is nil or closed (or closing).
  if s.raw.isNil:
    return true
  withLock s.raw.lock:
    return s.raw.closed or s.raw.closeState != scsOpen

proc dir*(s: SegmentStore): string =
  ## Returns the absolute store directory (`""` for a RAM store or a nil handle).
  if s.raw.isNil:
    return ""
  s.raw.dir.toString()

func isReadOnly*(s: SegmentStore): bool {.inline.} =
  ## Returns `true` if `s` was opened with `readOnly = true`.
  not s.raw.isNil and s.raw.readOnly

proc hasSegment*(s: SegmentStore, segId: uint64): bool =
  ## Returns `true` if segment `segId` has a `.dat` file (zero syscalls).
  if s.raw.isNil:
    return false
  withLock s.raw.lock:
    if s.raw.closed:
      return false
    return findSizeIdx(s.raw.datSizes, segId) >= 0

proc stats*(s: SegmentStore): SegmentStoreStats =
  ## Returns point-in-time counters read under one lock (zero syscalls).
  if s.raw.isNil:
    return SegmentStoreStats(closed: true)
  withLock s.raw.lock:
    result.readOnly = s.raw.readOnly
    if s.raw.closed:
      result.closed = true
      return
    result.totalSegments = s.raw.datSizes.len
    result.sealedSegments = s.raw.idxSizes.len
    for i in 0 ..< s.raw.datSizes.len:
      let e = s.raw.datSizes[i]
      result.datBytes += e.size
      if findSizeIdx(s.raw.idxSizes, e.segId) < 0:
        inc result.unsealedSegments
      if not e.synced:
        inc result.unsyncedSegments
    for i in 0 ..< s.raw.idxSizes.len:
      result.idxBytes += s.raw.idxSizes[i].size
    result.poisonedSegments = s.raw.poisonedSegs.len
    if s.raw.dir.len == 0:
      for i in 0 ..< s.raw.ramMeta.len:
        result.metaBytes += uint64(s.raw.ramMeta[i].buf.len)
    else:
      for i in 0 ..< s.raw.metaSizes.len:
        result.metaBytes += s.raw.metaSizes[i].size
    result.openReadFds = s.raw.readFds.len

# --- Metadata listing, deletion, and string convenience overloads ------------

proc listMeta*(s: SegmentStore): Result[seq[string], CowError] =
  ## Lists the normalized (lowercase) names of all metadata blobs, sorted.
  ## Reads in-memory state only (zero syscalls).
  if s.raw.isNil:
    return err(cowErr(cowInvalidArg, "segment store is nil"))
  var names: seq[string]
  withLock s.raw.lock:
    if s.raw.closed:
      return err(cowErr(cowClosed, "segment store is closed"))
    if s.raw.dir.len == 0:
      for i in 0 ..< s.raw.ramMeta.len:
        names.add(s.raw.ramMeta[i].name.toString())
    else:
      for i in 0 ..< s.raw.metaSizes.len:
        names.add(s.raw.metaSizes[i].name.toString())
  # Insertion sort keeps this module free of `std/algorithm` (lists are tiny).
  for i in 1 ..< names.len:
    var j = i
    while j > 0 and names[j - 1] > names[j]:
      swap(names[j - 1], names[j])
      dec j
  ok(names)

proc deleteMeta*(s: SegmentStore, name: string, sync = true): Result[bool, CowError] =
  ## Removes metadata blob `meta_<name>.meta` under `writeLock`. Returns
  ## `ok(true)` if it existed and `ok(false)` if it was absent. With
  ## `sync = true` the directory is synced after the unlink. If an earlier
  ## directory sync after an unlink failed, a call with `sync = true` syncs
  ## the directory again, also when the file is already absent (`syncAll`
  ## does it too). On Windows, `fsyncDir` does nothing, and NTFS makes the
  ## `DeleteFileW` durable later through its own journal (see
  ## `docs/POLICIES.md`).
  if s.raw.isNil:
    return err(cowErr(cowInvalidArg, "segment store is nil"))
  if s.raw.readOnly:
    return err(readOnlyErr())
  let normRes = validateAndNormMetaName(name)
  if normRes.isErr:
    return err(normRes.error)
  let norm = normRes.value
  withLock s.raw.writeLock:
    var dirStr = ""
    withLock s.raw.lock:
      if isSegClosedForCallerLocked(s.raw):
        return err(cowErr(cowClosed, "segment store is closed"))
      dirStr = s.raw.dir.toString()
      if dirStr.len == 0:
        let idx = findRamMetaIdx(s.raw.ramMeta, norm)
        if idx < 0:
          return ok(false)
        freeCBytes(s.raw.ramMeta[idx].name)
        s.raw.ramMeta[idx].buf.freeBuf()
        s.raw.ramMeta[idx] = s.raw.ramMeta[s.raw.ramMeta.len - 1]
        dec s.raw.ramMeta.len
        return ok(true)
    let mp = metaPath(dirStr, norm)
    let ex = fileExistsStrict(mp)
    if ex.isErr:
      return err(ex.error)
    if not ex.value:
      var retrySync = false
      withLock s.raw.lock:
        removeMetaSizeLocked(s.raw, norm)
        retrySync = sync and not s.raw.metaDirSynced
      if retrySync:
        # An earlier unlink is possibly not durable yet.
        let dr = fsyncDir(dirStr)
        if dr.isErr:
          return err(dr.error)
        withLock s.raw.lock:
          s.raw.metaDirSynced = true
      return ok(false)
    when defined(windows):
      block winUnlinkMeta:
        beginWinReadDrainUnderWriteLock(s.raw)
        defer:
          endWinReadDrainLocked(s.raw)
        if isSegClosedForCallerLocked(s.raw):
          return err(cowErr(cowClosed, "segment store is closed"))
        let ur = unlinkFileSafe(mp, syncDir = false)
        if ur.isErr:
          return err(ur.error)
        removeMetaSizeLocked(s.raw, norm)
        s.raw.metaDirSynced = false
    else:
      # Stop the tracking before the unlink, as `dropSegment` does. Else a
      # concurrent `verify` can find the file absent while the store still
      # tracks it, and report a missing metadata file.
      var hadSize = false
      var savedSize = 0'u64
      withLock s.raw.lock:
        let i = findMetaSizeLocked(s.raw, norm)
        if i >= 0:
          hadSize = true
          savedSize = s.raw.metaSizes[i].size
          removeMetaSizeLocked(s.raw, norm)
      let ur = unlinkFileSafe(mp, syncDir = false)
      if ur.isErr:
        if hadSize:
          withLock s.raw.lock:
            setMetaSizeLocked(s.raw, norm, savedSize)
        return err(ur.error)
      withLock s.raw.lock:
        s.raw.metaDirSynced = false
    if sync:
      let dr = fsyncDir(dirStr)
      if dr.isErr:
        return err(dr.error)
      withLock s.raw.lock:
        s.raw.metaDirSynced = true
    return ok(true)

proc writeMeta*(
    s: SegmentStore, name: string, data: string, sync = true
): Result[void, CowError] =
  ## String convenience overload for `writeMeta`.
  s.writeMeta(name, data.toOpenArrayByte(0, data.len - 1), sync = sync)

proc readMetaString*(s: SegmentStore, name: string): Result[string, CowError] =
  ## Reads and CRC32-verifies metadata blob `name` as a Nim `string`.
  let r = s.readMeta(name)
  if r.isErr:
    return err(r.error)
  ok(cowString(r.value))

proc sealIndex*(
    s: SegmentStore, segId: uint64, idxData: string, sync = true
): Result[void, CowError] =
  ## String convenience overload for `sealIndex`.
  s.sealIndex(segId, idxData.toOpenArrayByte(0, idxData.len - 1), sync = sync)

proc sealSegment*(s: SegmentStore, segId: uint64, sync = true): Result[void, CowError] =
  ## Seals `segId` with an empty `.idx` body (`sealIndex(segId, [], sync)`),
  ## so that `openSegmentStore` skips its recovery scan.
  var empty: array[0, byte]
  s.sealIndex(segId, empty, sync = sync)

proc readIndexString*(s: SegmentStore, segId: uint64): Result[string, CowError] =
  ## Reads and CRC32-verifies the `.idx` body of `segId` as a Nim `string`.
  let r = s.readIndex(segId)
  if r.isErr:
    return err(r.error)
  ok(cowString(r.value))

# --- Streaming SegmentCursor -------------------------------------------------

type
  SegmentCursorObj = object
    store: SegmentStore
    segId: uint64
    ident: SegIdentity
    isRam: bool
    isSealed: bool
    file: OsFile
    pos: int64     ## Offset of the next record to read.
    endPos: int64  ## Tracked segment size when last checked.
    cur: SegmentLoc
    buf: seq[byte]
    isValid: bool
    closed: bool
    hasErr: bool
    errKind: CowErrorKind
    errMsg: string
    hadTruncatedTail: bool

  SegmentCursor* = ref SegmentCursorObj
    ## Streaming forward cursor over the records of one segment (sealed or
    ## unsealed). It holds its own read descriptor and a store handle, and no
    ## lock between calls, so a loop body can run any Nim code (including code
    ## that raises). It never repairs a segment. `next` follows records that
    ## `append` adds after the cursor opened, also after it reached the end. If
    ## the segment is dropped, recreated or tail-repaired, the next step stops
    ## with `cowStaleHandle` (see `status`). A closed store gives `cowClosed`.
    ## Close it with `close()` (destruction also closes it). It is a
    ## thread-local Nim `ref`.

proc `=copy`(dest: var SegmentCursorObj, src: SegmentCursorObj) {.error.}
proc `=dup`(src: SegmentCursorObj): SegmentCursorObj {.error.}

proc `=destroy`(obj: SegmentCursorObj) =
  if obj.file.open:
    var f = obj.file
    closeOsFile(f)
  `=destroy`(obj.buf)
  `=destroy`(obj.errMsg)
  `=destroy`(obj.store)

proc setCursorErr(c: SegmentCursor, e: CowError) =
  c.isValid = false
  c.hasErr = true
  c.errKind = e.kind
  c.errMsg = e.msg

proc close*(c: SegmentCursor) =
  ## Closes the cursor's read descriptor and drops its store handle, so a
  ## closed cursor keeps no store alive. Idempotent.
  if c.isNil or c.closed:
    return
  c.closed = true
  c.isValid = false
  closeOsFile(c.file)
  c.buf.setLen(0)
  c.store = SegmentStore()

func valid*(c: SegmentCursor): bool {.inline.} =
  ## Returns `true` if `c` is open and positioned at a verified record.
  not c.isNil and not c.closed and c.isValid

func loc*(c: SegmentCursor): SegmentLoc {.inline.} =
  ## Locator of the current record (requires `c.valid()`).
  if not c.valid():
    raise newException(IndexDefect, "SegmentCursor is closed or not positioned at a valid record")
  c.cur

func data*(c: SegmentCursor): lent seq[byte] {.inline.} =
  ## Payload of the current record (requires `c.valid()`). The cursor reuses
  ## the buffer on `next`.
  if not c.valid():
    raise newException(IndexDefect, "SegmentCursor is closed or not positioned at a valid record")
  c.buf

func dataString*(c: SegmentCursor): string =
  ## Payload of the current record as a Nim `string` (requires `c.valid()`).
  if not c.valid():
    raise newException(IndexDefect, "SegmentCursor is closed or not positioned at a valid record")
  cowString(c.buf)

func truncatedTail*(c: SegmentCursor): bool {.inline.} =
  ## `true` if the cursor stopped at a torn tail of an unsealed segment that
  ## `iterRecords` or a reopen has not repaired yet.
  not c.isNil and c.hadTruncatedTail

func status*(c: SegmentCursor): Result[void, CowError] =
  ## Returns `ok()` while the cursor has no error. Otherwise it returns the
  ## error that stopped the cursor.
  if c.isNil:
    return err(cowErr(cowInvalidArg, "segment cursor is nil"))
  if c.hasErr:
    return err(cowErr(c.errKind, c.errMsg))
  ok()

proc refreshCursorEnd(c: SegmentCursor): Result[bool, CowError] {.gcsafe.} =
  ## Reads the live size of the segment under the store lock. Returns `false`
  ## if the cursor must stop cleanly, or an error if the segment changed.
  let raw = c.store.raw
  withLock raw.lock:
    if raw.closed:
      return err(cowErr(cowClosed, "segment store is closed"))
    let i = findSizeIdx(raw.datSizes, c.segId)
    if i < 0 or raw.datSizes[i].incarnation != c.ident.incarnation or
        raw.datSizes[i].tailTruncCount != c.ident.tailTruncCount:
      return err(
        cowErr(cowStaleHandle, "segment " & $c.segId & " was dropped, recreated or repaired under the cursor")
      )
    c.endPos = int64(raw.datSizes[i].size)
    c.isSealed = c.isSealed or findSizeIdx(raw.idxSizes, c.segId) >= 0
  ok(c.pos < c.endPos)

proc cursorIdentityLocked(c: SegmentCursor, raw: ptr SegmentStoreState): bool {.inline, gcsafe.} =
  ## `true` if the segment still has the identity that the cursor opened.
  ## Caller holds `raw.lock`.
  let i = findSizeIdx(raw.datSizes, c.segId)
  i >= 0 and raw.datSizes[i].incarnation == c.ident.incarnation and
    raw.datSizes[i].tailTruncCount == c.ident.tailTruncCount

proc readCursorBytes(
    c: SegmentCursor, dst: ptr byte, n: int, off: int64
): Result[void, CowError] {.gcsafe.} =
  if n <= 0:
    return ok()
  if c.isRam:
    let raw = c.store.raw
    withLock raw.lock:
      if raw.closed:
        return err(cowErr(cowClosed, "segment store is closed"))
      # Check the identity in the same critical section as the copy, so a
      # drop and recreate cannot give the bytes of a new segment.
      let idx = findRamSegIdx(raw.ramData, c.segId)
      if not c.cursorIdentityLocked(raw) or idx < 0 or off < 0 or
          off + int64(n) > int64(raw.ramData[idx].buf.len):
        return err(cowErr(cowStaleHandle, "segment " & $c.segId & " changed under the cursor"))
      copyMem(dst, addr raw.ramData[idx].buf.data[int(off)], n)
    return ok()
  osPreadExact(c.file, dst, n, off)

proc cursorHasValidAfter(c: SegmentCursor, startPos: int64): Result[bool, CowError] {.gcsafe.} =
  ## Returns `true` if an intact record follows `startPos` before `endPos`.
  if c.isRam:
    var snap: seq[byte]
    let raw = c.store.raw
    withLock raw.lock:
      if raw.closed:
        return err(cowErr(cowClosed, "segment store is closed"))
      if not c.cursorIdentityLocked(raw):
        return err(cowErr(cowStaleHandle, "segment " & $c.segId & " changed under the cursor"))
      let idx = findRamSegIdx(raw.ramData, c.segId)
      if idx < 0:
        return ok(false)
      let n = min(int64(raw.ramData[idx].buf.len), c.endPos)
      snap = newSeq[byte](int(n))
      if n > 0:
        copyMem(addr snap[0], addr raw.ramData[idx].buf.data[0], int(n))
    return ok(hasValidRecordAfterBuf(snap, int(startPos)))
  case hasValidRecordAfterDisk(c.file, c.endPos, startPos)
  of sarIoErr: err(cowErr(cowIo, "I/O error scanning segment " & $c.segId))
  of sarFoundValid: ok(true)
  of sarClean: ok(false)

func cursorRepairedErr(segId: uint64): CowError =
  cowErr(cowStaleHandle, "segment " & $segId & " was repaired under the cursor")

proc cursorIdentityChanged(c: SegmentCursor): bool {.gcsafe.} =
  ## `true` if the segment lost the identity that the cursor opened (a drop,
  ## a recreate or a tail repair), checked even after `raw.closed`.
  let raw = c.store.raw
  withLock raw.lock:
    result = not c.cursorIdentityLocked(raw)

proc loadCursorRecord(c: SegmentCursor): bool {.gcsafe.} =
  ## Reads and verifies the record at `c.pos`. On success the cursor is valid
  ## and `c.pos` moves past the record.
  c.isValid = false
  # Check the identity on every step (one brief lock), so a drop, recreate or
  # repair stops the cursor at once, on disk and in RAM alike.
  let more = c.refreshCursorEnd()
  if more.isErr:
    c.setCursorErr(more.error)
    return false
  if not more.value:
    return false
  var hdr: array[SegRecordHeaderSize, byte]
  var badRecord = false
  var badKind = cowCorrupt
  var payloadLen, recTruncGen, storedCrc: uint32
  if c.pos + int64(SegRecordHeaderSize) > c.endPos:
    badRecord = true
  else:
    let hr = c.readCursorBytes(addr hdr[0], SegRecordHeaderSize, c.pos)
    if hr.isErr:
      c.setCursorErr(hr.error)
      return false
    let hdrOk = parseRecordHeader(hdr, payloadLen, recTruncGen, storedCrc)
    if hdrOk and recTruncGen > c.ident.tailTruncCount and c.cursorIdentityChanged():
      # A tail repair and a new append happened after the identity check
      # above. The locator of this record would carry the old
      # `tailTruncCount`. Without a change of identity, the record comes from
      # before a repair at the `uint32` limit, and it is valid.
      c.setCursorErr(cursorRepairedErr(c.segId))
      return false
    if not hdrOk or
        c.pos + int64(SegRecordHeaderSize) + int64(payloadLen) > c.endPos:
      badRecord = true
    elif uint64(payloadLen) > uint64(high(int)):
      c.setCursorErr(
        cowErr(cowUnsupportedFormat, "segment " & $c.segId & " record exceeds this platform's size limit")
      )
      return false
    else:
      c.buf.setLen(int(payloadLen))
      if payloadLen > 0'u32:
        let pr = c.readCursorBytes(addr c.buf[0], int(payloadLen), c.pos + int64(SegRecordHeaderSize))
        if pr.isErr:
          c.setCursorErr(pr.error)
          return false
      if computeRecordCrc(payloadLen, c.buf) != storedCrc:
        badRecord = true
        badKind = cowBitRot
  if badRecord:
    # A bad record with no intact record after it on an unsealed segment is a
    # torn tail: stop without an error and leave the repair to `iterRecords`.
    if not c.isSealed:
      let later = c.cursorHasValidAfter(c.pos + 1'i64)
      if later.isErr:
        c.setCursorErr(later.error)
        return false
      if not later.value:
        c.hadTruncatedTail = true
        return false
    c.setCursorErr(
      cowErr(badKind, "bad record in segment " & $c.segId & " at byte " & $c.pos)
    )
    return false
  c.cur = SegmentLoc(
    segId: c.segId, offset: uint32(c.pos), len: payloadLen, incarnation: c.ident.incarnation,
    payloadCrc: storedCrc, tailTruncCount: c.ident.tailTruncCount,
  )
  c.pos += int64(SegRecordHeaderSize) + int64(payloadLen)
  c.isValid = true
  true

proc next*(c: SegmentCursor): bool =
  ## Moves to the next record. Returns `false` at the end, at a torn tail, or
  ## on an error (see `status`).
  if c.isNil or c.closed or c.hasErr:
    return false
  c.loadCursorRecord()

proc openSegmentCursor*(
    s: SegmentStore, segId: uint64, startOffset = 0'u32
): Result[SegmentCursor, CowError] =
  ## Opens a streaming cursor over segment `segId` positioned at its first
  ## record, or at `startOffset`. `startOffset` must be `0`, the `offset` of a
  ## `SegmentLoc` that `append`, `iterRecords` or a `SegmentCursor` gave, or
  ## the end of the data. A cursor never changes the disk, at any offset.
  ## Returns `cowNotFound` for an unknown segment and `cowInvalidArg` if
  ## `startOffset` is outside the data or no complete record starts there.
  if s.raw.isNil:
    return err(cowErr(cowInvalidArg, "segment store is nil"))
  let raw = s.raw
  var dirStr = ""
  var entry: SegSizeEntry
  var isSealed = false
  withLock raw.lock:
    if raw.closed:
      return err(cowErr(cowClosed, "segment store is closed"))
    let i = findSizeIdx(raw.datSizes, segId)
    if i < 0:
      return err(cowErr(cowNotFound, "segment not found: " & $segId))
    entry = raw.datSizes[i]
    if entry.incarnation == 0'u64 or entry.size < uint64(SegHeaderSize):
      return err(cowErr(cowCorrupt, "invalid segment header for segment " & $segId))
    dirStr = raw.dir.toString()
    isSealed = findSizeIdx(raw.idxSizes, segId) >= 0
  let c = SegmentCursor(
    store: s,
    segId: segId,
    ident: entryIdentity(entry),
    isRam: dirStr.len == 0,
    isSealed: isSealed,
    pos: int64(SegHeaderSize),
    endPos: int64(entry.size),
  )
  if not c.isRam:
    let path = datPath(dirStr, segId)
    let fRes = openOsFile(path, omRead)
    if fRes.isErr:
      return err(trackedDataError(fRes.error, path))
    c.file = fRes.value
    var hdr: array[SegHeaderSize, byte]
    let hr = osPreadExact(c.file, addr hdr[0], SegHeaderSize, 0'i64)
    if hr.isErr:
      c.close()
      return err(hr.error)
    let parsed = parseDataHeader(hdr, path)
    if parsed.isErr:
      c.close()
      return err(parsed.error)
    if parsed.value.incarnation != c.ident.incarnation or
        parsed.value.tailTruncCount != c.ident.tailTruncCount:
      c.close()
      return err(cowErr(cowStaleHandle, "segment " & $segId & " changed while the cursor opened"))
  if startOffset > 0'u32:
    let so = int64(startOffset)
    if so < int64(SegHeaderSize) or so > c.endPos:
      c.close()
      return err(cowErr(cowInvalidArg, "startOffset " & $startOffset & " is outside segment " & $segId))
    if so < c.endPos:
      var hdr: array[SegRecordHeaderSize, byte]
      var hLen, hTruncGen, hCrc: uint32
      let hdrOk = so + int64(SegRecordHeaderSize) <= c.endPos and
        c.readCursorBytes(addr hdr[0], SegRecordHeaderSize, so).isOk and
        parseRecordHeader(hdr, hLen, hTruncGen, hCrc)
      if hdrOk and hTruncGen > c.ident.tailTruncCount and c.cursorIdentityChanged():
        # A record of a later repair epoch, as in `loadCursorRecord`.
        c.close()
        return err(cursorRepairedErr(segId))
      var ok0 = hdrOk and
        so + int64(SegRecordHeaderSize) + int64(hLen) <= c.endPos and
        uint64(hLen) <= uint64(high(int))
      if ok0:
        # The payload CRC must also match, as in `iterRecords`.
        var pay = newSeq[byte](int(hLen))
        if hLen > 0'u32:
          ok0 = c.readCursorBytes(addr pay[0], int(hLen), so + int64(SegRecordHeaderSize)).isOk
        ok0 = ok0 and computeRecordCrc(hLen, pay) == hCrc
      if not ok0:
        c.close()
        return err(cowErr(cowInvalidArg, "startOffset " & $startOffset & " is not a record of segment " & $segId))
    c.pos = so
  discard c.loadCursorRecord()
  if c.hasErr:
    let e = cowErr(c.errKind, c.errMsg)
    c.close()
    return err(e)
  ok(c)

# --- Non-mutating bit-rot scrubber -------------------------------------------

proc verifyRecordsBuf(
    buf: openArray[byte], endPos: int, segId: uint64, outRecords: var uint64
): Result[void, CowError] =
  var pos = SegHeaderSize
  while pos < endPos:
    var payloadLen, storedCrc: uint32
    if pos + SegRecordHeaderSize > endPos or
        not parseRecordHeader(buf.toOpenArray(pos, pos + SegRecordHeaderSize - 1), payloadLen, storedCrc):
      return err(cowErr(cowCorrupt, "bad record header in segment " & $segId & " at byte " & $pos))
    let bodyEnd = pos + SegRecordHeaderSize + int(payloadLen)
    if uint64(pos) + uint64(SegRecordHeaderSize) + uint64(payloadLen) > uint64(endPos):
      return err(cowErr(cowCorrupt, "record in segment " & $segId & " at byte " & $pos & " passes the end"))
    let c =
      if payloadLen > 0'u32:
        computeRecordCrc(payloadLen, buf.toOpenArray(pos + SegRecordHeaderSize, bodyEnd - 1))
      else:
        computeRecordCrc(0'u32, [])
    if c != storedCrc:
      return err(cowErr(cowBitRot, "record checksum mismatch in segment " & $segId & " at byte " & $pos))
    inc outRecords
    pos = bodyEnd
  ok()

func badHeaderSlotError(slot: int, label: string): CowError =
  ## The other slot still holds the identity, but the header has no second
  ## copy until a writable open repairs the bad slot.
  cowErr(
    cowCorrupt,
    "header slot " & $slot & " is damaged in " & label & " (a writable open repairs it)",
  )

proc verifySegmentDisk(
    f: OsFile, path: string, entry: SegSizeEntry, outRecords: var uint64
): Result[void, CowError] {.gcsafe.} =
  ## Streams the header and every record of `f` up to `entry.size`.
  let size = osFileSize(f)
  if size.isErr:
    return err(size.error)
  if size.value < int64(entry.size) or entry.size < uint64(SegHeaderSize):
    return err(cowErr(cowCorrupt, "segment file is shorter than its tracked size: " & path))
  var hdr: array[SegHeaderSize, byte]
  let hr = osPreadExact(f, addr hdr[0], SegHeaderSize, 0'i64)
  if hr.isErr:
    return err(hr.error)
  let parsed = parseDataHeaderEx(hdr, path)
  if parsed.isErr:
    return err(parsed.error)
  if parsed.value.ident.incarnation != entry.incarnation or
      parsed.value.ident.tailTruncCount != entry.tailTruncCount:
    return err(cowErr(cowCorrupt, "segment identity changed in " & path))
  if parsed.value.tornSlot >= 0:
    return err(badHeaderSlotError(parsed.value.tornSlot, path))
  let endPos = int64(entry.size)
  var pos = int64(SegHeaderSize)
  var recHdr: array[SegRecordHeaderSize, byte]
  var chunk = newSeq[byte](65536)
  while pos < endPos:
    var payloadLen, storedCrc: uint32
    if pos + int64(SegRecordHeaderSize) > endPos:
      return err(cowErr(cowCorrupt, "truncated record header in " & path & " at byte " & $pos))
    let rh = osPreadExact(f, addr recHdr[0], SegRecordHeaderSize, pos)
    if rh.isErr:
      return err(rh.error)
    if not parseRecordHeader(recHdr, payloadLen, storedCrc):
      return err(cowErr(cowCorrupt, "bad record header in " & path & " at byte " & $pos))
    let bodyStart = pos + int64(SegRecordHeaderSize)
    let bodyEnd = bodyStart + int64(payloadLen)
    if bodyEnd > endPos:
      return err(cowErr(cowCorrupt, "record in " & path & " at byte " & $pos & " passes the end"))
    var lenBuf: array[4, byte]
    putU32LE(lenBuf, 0, payloadLen)
    var crc = crc32Update(0xFFFFFFFF'u32, lenBuf)
    var off = bodyStart
    while off < bodyEnd:
      let n = int(min(int64(chunk.len), bodyEnd - off))
      let pr = osPreadExact(f, addr chunk[0], n, off)
      if pr.isErr:
        return err(pr.error)
      crc = crc32Update(crc, chunk.toOpenArray(0, n - 1))
      off += int64(n)
    if (not crc) != storedCrc:
      return err(cowErr(cowBitRot, "record checksum mismatch in " & path & " at byte " & $pos))
    inc outRecords
    pos = bodyEnd
  ok()

proc verify*(s: SegmentStore): Result[SegmentVerifyReport, CowError] =
  ## Scrubs the whole store without any change on disk: every `.dat` header
  ## (both slots; one damaged slot is `cowCorrupt`, because the header then
  ## has no second copy until a writable open repairs it) and every record
  ## (header CRC and payload CRC32), every `.idx` file (CRC
  ## and its `.dat` incarnation, size and `tailTruncCount` binding), and every
  ## `meta_*.meta` file (CRC). A tracked metadata file that is missing is an
  ## error, unless a concurrent `deleteMeta` removed it. It never truncates or repairs. A torn tail that a read-only
  ## store or an unrecovered crash left behind the tracked size is not
  ## scanned. Returns `cowCorrupt`, `cowBitRot` or `cowUnsupportedFormat` on
  ## the first damage. A segment that a concurrent drop, recreate or repair
  ## changes during the scrub is skipped. Disk reads run without the store
  ## locks. `close()` waits for the scrub.
  if s.raw.isNil:
    return err(cowErr(cowInvalidArg, "segment store is nil"))
  let raw = s.raw
  retainSegStoreRef(raw)
  defer:
    dropSegStoreRef(raw)
  var dirStr = ""
  var entries: seq[tuple[entry: SegSizeEntry, sealed: bool]]
  var metaNames: seq[string]
  withLock raw.lock:
    when defined(windows):
      waitWinReadDrainLocked(raw)
    if raw.closed:
      return err(cowErr(cowClosed, "segment store is closed"))
    dirStr = raw.dir.toString()
    for i in 0 ..< raw.datSizes.len:
      let e = raw.datSizes[i]
      entries.add((e, findSizeIdx(raw.idxSizes, e.segId) >= 0))
    if dirStr.len == 0:
      for i in 0 ..< raw.ramMeta.len:
        metaNames.add(raw.ramMeta[i].name.toString())
    else:
      for i in 0 ..< raw.metaSizes.len:
        metaNames.add(raw.metaSizes[i].name.toString())
    inc raw.activeReads
  defer:
    withLock raw.lock:
      dec raw.activeReads
      if raw.activeReads == 0:
        broadcast(raw.closeCond)

  proc segChanged(st: ptr SegmentStoreState, e: SegSizeEntry): bool {.gcsafe.} =
    withLock st.lock:
      if st.closed:
        return false
      let i = findSizeIdx(st.datSizes, e.segId)
      return i < 0 or st.datSizes[i].incarnation != e.incarnation or
        st.datSizes[i].tailTruncCount != e.tailTruncCount or
        st.datSizes[i].truncGen != e.truncGen or
        st.datSizes[i].size < e.size

  var report: SegmentVerifyReport
  for item in entries:
    let e = item.entry
    var records = 0'u64
    if dirStr.len == 0:
      var buf: seq[byte]
      var idxBuf: seq[byte]
      withLock raw.lock:
        let i = findRamSegIdx(raw.ramData, e.segId)
        if i >= 0:
          buf = raw.ramData[i].buf.toSeq()
        let j = findRamSegIdx(raw.ramIdx, e.segId)
        if j >= 0:
          idxBuf = raw.ramIdx[j].buf.toSeq()
      if buf.len < int(e.size):
        if segChanged(raw, e):
          continue
        return err(cowErr(cowCorrupt, "segment " & $e.segId & " is shorter than its tracked size"))
      let label = "segment " & $e.segId
      let hp = parseDataHeaderEx(buf, label)
      if hp.isErr or hp.value.ident.incarnation != e.incarnation or
          hp.value.ident.tailTruncCount != e.tailTruncCount or hp.value.tornSlot >= 0:
        if segChanged(raw, e):
          continue
        if hp.isErr:
          return err(hp.error)
        if hp.value.tornSlot >= 0:
          return err(badHeaderSlotError(hp.value.tornSlot, label))
        return err(cowErr(cowCorrupt, label & " identity changed"))
      let vr = verifyRecordsBuf(buf, int(e.size), e.segId, records)
      if vr.isErr:
        if segChanged(raw, e):
          continue
        return err(vr.error)
      inc report.segmentsChecked
      report.recordsChecked += records
      report.totalBytesChecked += e.size
      if item.sealed and idxBuf.len > 0:
        let dr = decodeIdxFrame(idxBuf)
        if dr.isErr:
          if segChanged(raw, e):
            continue
          return err(dr.error)
        if getU64LE(idxBuf, 8) != e.incarnation or getU64LE(idxBuf, 16) != e.size or
            getU32LE(idxBuf, 24) != e.tailTruncCount:
          if segChanged(raw, e):
            continue
          return err(cowErr(cowCorrupt, "sealed segment " & $e.segId & " data does not match its index"))
        inc report.indexesChecked
        report.totalBytesChecked += uint64(idxBuf.len)
      continue
    let path = datPath(dirStr, e.segId)
    let fRes = openOsFile(path, omRead)
    if fRes.isErr:
      if fRes.error.kind == cowNotFound and segChanged(raw, e):
        continue
      return err(trackedDataError(fRes.error, path))
    var f = fRes.value
    let vr = verifySegmentDisk(f, path, e, records)
    closeOsFile(f)
    if vr.isErr:
      if segChanged(raw, e):
        continue
      return err(vr.error)
    inc report.segmentsChecked
    report.recordsChecked += records
    report.totalBytesChecked += e.size
    if item.sealed:
      let ip = idxPath(dirStr, e.segId)
      let ib = verifyIdxFileBinding(ip, e.segId, e)
      if ib.isErr:
        # A concurrent drop, recreate or repair changes the binding too.
        if segChanged(raw, e):
          continue
        return err(ib.error)
      inc report.indexesChecked
      var idxF = openOsFile(ip, omRead)
      if idxF.isOk:
        var fi = idxF.value
        let sz = osFileSize(fi)
        closeOsFile(fi)
        if sz.isOk:
          report.totalBytesChecked += uint64(max(0'i64, sz.value))
  proc metaStillTracked(st: ptr SegmentStoreState, name: string): bool {.gcsafe.} =
    withLock st.lock:
      return not st.closed and findMetaSizeLocked(st, name) >= 0

  for name in metaNames:
    var rawBytes: seq[byte]
    if dirStr.len == 0:
      var found = false
      withLock raw.lock:
        let i = findRamMetaIdx(raw.ramMeta, name)
        if i >= 0:
          rawBytes = raw.ramMeta[i].buf.toSeq()
          found = true
      if not found:
        # Only `deleteMeta` removes a RAM metadata blob.
        continue
    else:
      let r = readAllBytesEx(metaPath(dirStr, name))
      if r.isErr:
        return err(r.error)
      if not r.value.exists:
        # Skip a file that a concurrent `deleteMeta` removed. A file that the
        # store still tracks must exist.
        if metaStillTracked(raw, name):
          return err(cowErr(cowCorrupt, "missing metadata file `meta_" & name & ".meta`"))
        continue
      rawBytes = r.value.data
    let dr = checkTaggedFrame(SegMetaMagic, "segment metadata `" & name & "`", rawBytes, SegTaggedHeaderSize)
    if dr.isErr:
      return err(dr.error)
    inc report.metasChecked
    report.totalBytesChecked += uint64(rawBytes.len)
  ok(report)
