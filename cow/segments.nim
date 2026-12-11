## Append-only CRC32-framed segmented blob store (`cow/segments.nim`).
##
## Explicit cold-data storage primitive for `nim-cow`:
## * Stores large cold payloads in sequential CRC32-framed segment files
##   (`seg_<016x>.dat`) without loading payloads into RAM.
## * Uses checked raw OS file descriptors (`OsFile`: `write`/`pread`/`fsync`/
##   `ftruncate` with `O_CLOEXEC` and `EINTR` retry loops) with automatic
##   rollback on partial/failed appends.
## * Supports atomic immutable per-segment sidecar indexes (`seg_<016x>.idx`),
##   targeted `preadIndexBody`, and atomic CRC32-framed manifest metadata
##   (`writeMeta` / `readMeta`) with strict name validation.
## * Protects sealed segments from truncation, rejects mid-segment corruption
##   by default, recovers unsealed active tails on open, and caps open read FDs
##   via a bounded LRU (`<= 8` read FDs).
## * Runs identically on a real directory (`dir != ""`) or a virtual in-RAM disk
##   (`dir == ""`) with deterministic `crash(corruptTail = true)` fault injection.

{.push raises: [].}

import std/[algorithm, atomics, locks, os, strutils, tables, typetraits]
import results
import ./[crc32, types]
import ./private/[cmem, fsops]

export results

const
  SegDataMagic* = [byte('C'), byte('S'), byte('E'), byte('G')]
  SegIdxMagic* = [byte('C'), byte('I'), byte('D'), byte('X')]
  SegMetaMagic* = [byte('C'), byte('M'), byte('E'), byte('T')]
  SegFormatVersion* = 1'u32
  SegHeaderSize* = 8
  SegRecordHeaderSize* = 8
  MaxOpenReadFds = 8

type
  SegmentLoc* = object
    ## 16-byte binary POD locator to a single CRC32-framed record inside a
    ## segment file (`supportsCopyMem == true`).
    segId*: uint64
    offset*: uint32 ## Byte offset of the record header inside `seg_<id>.dat`.
    len*: uint32    ## Payload byte length (excluding 8-byte record header).

  ReadFdEntry = object
    segId: uint64
    file: OsFile

  SegmentStoreState = object
    dir: string
    dirLock: DirLock
    lock: Lock
    handleRefs: Atomic[int]
    closed: bool
    # Disk mode handles (bounded FDs, raw OS descriptors!)
    writeSegId: uint64
    writeFile: OsFile
    writeSize: uint64
    writeDirSynced: bool
    readFds: seq[ReadFdEntry] # Tiny LRU capped at MaxOpenReadFds
    # O(1) size accounting across both disk and RAM modes
    datSizes: Table[uint64, uint64]
    idxSizes: Table[uint64, uint64]
    trackedBytes: uint64
    # RAM virtual-disk mode buffers (`dir == ""`)
    ramData: Table[uint64, seq[byte]]
    ramIdx: Table[uint64, seq[byte]]
    ramMeta: Table[string, seq[byte]]
    # Stats
    crashesSimulated: uint64
    bitRotDetected: uint64

  SegmentStore* = object
    ## Copyable, thread-safe handle to a segmented append-only blob store.
    raw: ptr SegmentStoreState

static:
  doAssert supportsCopyMem(SegmentLoc)
  doAssert sizeof(SegmentLoc) == 16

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

func segHex(segId: uint64): string {.inline.} =
  toHex(segId, 16).toLowerAscii()

func datPath(dir: string, segId: uint64): string {.inline.} =
  dir / ("seg_" & segHex(segId) & ".dat")

func idxPath(dir: string, segId: uint64): string {.inline.} =
  dir / ("seg_" & segHex(segId) & ".idx")

func idxTmpPath(dir: string, segId: uint64): string {.inline.} =
  dir / ("seg_" & segHex(segId) & ".idx.tmp")

func validateMetaName(name: string): Result[void, CowError] =
  ## Rejects empty names, path separators, NUL bytes, and `..` traversal.
  if name.len == 0 or name.len > 128:
    return err(cowErr(cowInvalidArg, "metadata name must be 1..128 safe ASCII characters"))
  if name == "." or name == ".." or ".." in name:
    return err(cowErr(cowInvalidArg, "invalid metadata name (path traversal rejected)"))
  for ch in name:
    if ch notin {'a' .. 'z', 'A' .. 'Z', '0' .. '9', '_', '-', '.'}:
      return err(cowErr(cowInvalidArg, "invalid character in metadata name: `" & name & "`"))
  ok()

func metaPath(dir, name: string): string {.inline.} =
  dir / (name & ".meta")

func metaTmpPath(dir, name: string): string {.inline.} =
  dir / (name & ".meta.tmp")

func parseSegFilename(name, ext: string, segId: var uint64): bool =
  if not name.startsWith("seg_") or not name.endsWith(ext):
    return false
  let mid = name[4 ..< (name.len - ext.len)]
  if mid.len != 16:
    return false
  try:
    segId = fromHex[uint64](mid)
    true
  except CatchableError:
    false

func isCowStoreFile(name: string): bool =
  var id: uint64
  parseSegFilename(name, ".dat", id) or
    parseSegFilename(name, ".idx", id) or
    parseSegFilename(name, ".idx.tmp", id) or
    name.endsWith(".meta") or
    name.endsWith(".meta.tmp")

# --- O(1) byte accounting helpers (caller holds `st.lock`) -------------------

proc setDatSizeLocked(st: ptr SegmentStoreState, segId, newSize: uint64) {.inline.} =
  let oldSize = st.datSizes.getOrDefault(segId, 0'u64)
  if newSize >= oldSize:
    st.trackedBytes += (newSize - oldSize)
  else:
    let diff = oldSize - newSize
    st.trackedBytes = if st.trackedBytes >= diff: st.trackedBytes - diff else: 0'u64
  if newSize == 0'u64:
    st.datSizes.del(segId)
  else:
    st.datSizes[segId] = newSize

proc setIdxSizeLocked(st: ptr SegmentStoreState, segId, newSize: uint64) {.inline.} =
  let oldSize = st.idxSizes.getOrDefault(segId, 0'u64)
  if newSize >= oldSize:
    st.trackedBytes += (newSize - oldSize)
  else:
    let diff = oldSize - newSize
    st.trackedBytes = if st.trackedBytes >= diff: st.trackedBytes - diff else: 0'u64
  if newSize == 0'u64:
    st.idxSizes.del(segId)
  else:
    st.idxSizes[segId] = newSize

proc refreshSizesFromDiskLocked(st: ptr SegmentStoreState) =
  st.datSizes.clear()
  st.idxSizes.clear()
  st.trackedBytes = 0'u64
  if st.dir.len == 0:
    for segId, buf in st.ramData.pairs:
      let sz = uint64(buf.len)
      st.datSizes[segId] = sz
      st.trackedBytes += sz
    for segId, buf in st.ramIdx.pairs:
      let sz = uint64(buf.len)
      st.idxSizes[segId] = sz
      st.trackedBytes += sz
    return
  try:
    for kind, path in walkDir(st.dir):
      if kind != pcFile:
        continue
      let name = extractFilename(path)
      var id: uint64
      if parseSegFilename(name, ".dat", id):
        let sz = uint64(getFileSize(path))
        st.datSizes[id] = sz
        st.trackedBytes += sz
      elif parseSegFilename(name, ".idx", id):
        let sz = uint64(getFileSize(path))
        st.idxSizes[id] = sz
        st.trackedBytes += sz
  except CatchableError:
    discard

# --- FD management & lifecycle -----------------------------------------------

proc closeWriteLocked(st: ptr SegmentStoreState) =
  if st.writeFile.open:
    closeOsFile(st.writeFile)
    st.writeSegId = 0'u64
    st.writeSize = 0'u64
    st.writeDirSynced = true

proc closeReadForSegLocked(st: ptr SegmentStoreState, segId: uint64) =
  var i = 0
  while i < st.readFds.len:
    if st.readFds[i].segId == segId:
      closeOsFile(st.readFds[i].file)
      st.readFds.delete(i)
    else:
      inc i

proc closeAllFdsLocked(st: ptr SegmentStoreState) =
  closeWriteLocked(st)
  for i in 0 ..< st.readFds.len:
    closeOsFile(st.readFds[i].file)
  st.readFds.setLen(0)

proc destroySegState(raw: ptr SegmentStoreState) {.gcsafe.} =
  if raw.isNil:
    return
  withLock raw.lock:
    raw.closed = true
    closeAllFdsLocked(raw)
    releaseDirLock(raw.dirLock)
    raw.ramData.clear()
    raw.ramIdx.clear()
    raw.ramMeta.clear()
    raw.datSizes.clear()
    raw.idxSizes.clear()
  deinitLock(raw.lock)
  `=destroy`(raw[])
  cFree(raw)

proc `=destroy`*(s: SegmentStore) =
  if not s.raw.isNil:
    if s.raw.handleRefs.fetchSub(1, moAcquireRelease) == 1:
      destroySegState(s.raw)

proc `=copy`*(dest: var SegmentStore, src: SegmentStore) =
  if dest.raw == src.raw:
    return
  if not src.raw.isNil:
    discard src.raw.handleRefs.fetchAdd(1, moRelaxed)
  if not dest.raw.isNil:
    if dest.raw.handleRefs.fetchSub(1, moAcquireRelease) == 1:
      destroySegState(dest.raw)
  dest.raw = src.raw

proc `=dup`*(src: SegmentStore): SegmentStore =
  if not src.raw.isNil:
    discard src.raw.handleRefs.fetchAdd(1, moRelaxed)
  result.raw = src.raw

func isNil*(s: SegmentStore): bool {.inline.} =
  ## Returns `true` if `s` is an uninitialized `SegmentStore` handle.
  s.raw.isNil

proc makeDataHeader(): array[SegHeaderSize, byte] {.inline.} =
  for i in 0 ..< 4:
    result[i] = SegDataMagic[i]
  putU32LE(result, 4, SegFormatVersion)

proc computeRecordCrc(payloadLen: uint32, data: openArray[byte]): uint32 {.inline.} =
  var lenBuf: array[4, byte]
  putU32LE(lenBuf, 0, payloadLen)
  var c = crc32Update(0xFFFFFFFF'u32, lenBuf)
  if data.len > 0:
    c = crc32Update(c, data)
  not c

# --- Mid-segment corruption detection helpers --------------------------------

proc recordValidAtBuf(buf: openArray[byte], pos: int, outEnd: var int): bool =
  if pos < 0 or pos > buf.len - SegRecordHeaderSize:
    return false
  let payLenU = getU32LE(buf, pos)
  let storedCrc = getU32LE(buf, pos + 4)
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
  ## Scans `buf[startPos ..< buf.len]` in bounded O(N) CRC work for an intact
  ## later record that reaches EOF or chains into another intact record.
  var i = startPos
  var budget = max(4096'i64, int64(buf.len) * 2'i64)
  while i <= buf.len - SegRecordHeaderSize and budget > 0'i64:
    let payLenU = getU32LE(buf, i)
    let avail = buf.len - (i + SegRecordHeaderSize)
    if uint64(payLenU) <= uint64(avail):
      let payLen = int(payLenU)
      let work = int64(SegRecordHeaderSize + payLen)
      if work <= budget:
        budget -= work
        var nextEnd = 0
        if recordValidAtBuf(buf, i, nextEnd):
          if nextEnd == buf.len:
            return true
          var nextEnd2 = 0
          if recordValidAtBuf(buf, nextEnd, nextEnd2):
            return true
    inc i
  false

proc hasValidRecordAfterDisk(f: OsFile, fileLen, startPos: int64): bool =
  ## Reads tail window from `f` starting at `startPos` (up to 4 MiB) or checks
  ## the immediate next offset for intact later records.
  if startPos >= fileLen or fileLen - startPos < int64(SegRecordHeaderSize):
    return false
  let rem = fileLen - startPos
  let winLen = int(min(rem, 4'i64 * 1024 * 1024))
  var win = newSeq[byte](winLen)
  if osPreadExact(f, addr win[0], winLen, startPos).isErr:
    return false
  hasValidRecordAfterBuf(win, 0)

proc recoverUnsealedSegmentDiskLocked(
    st: ptr SegmentStoreState, segId: uint64
): Result[void, CowError] =
  ## Validates an existing unsealed `.dat` file on open: truncates a genuine
  ## torn tail via `ftruncate` + `fsync`, or returns `cowCorrupt` if intact
  ## later records follow corruption.
  let path = datPath(st.dir, segId)
  if not fileExists(path):
    return ok()
  var fRes = openOsFile(path, omRead)
  if fRes.isErr:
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
  for i in 0 ..< 4:
    if hdr[i] != SegDataMagic[i]:
      closeOsFile(f)
      return err(cowErr(cowCorrupt, "bad segment data magic in `" & path & "`"))
  if getU32LE(hdr, 4) != SegFormatVersion:
    closeOsFile(f)
    return err(cowErr(cowCorrupt, "unsupported segment data version in `" & path & "`"))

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
    if osPreadExact(f, addr recHdr[0], SegRecordHeaderSize, pos).isErr:
      truncated = true
      break
    let payloadLen = getU32LE(recHdr, 0)
    let storedCrc = getU32LE(recHdr, 4)
    let endPos = pos + int64(SegRecordHeaderSize) + int64(payloadLen)
    if endPos < pos or endPos > fileLen or uint64(payloadLen) > uint64(high(int)):
      truncated = true
      corruptMiddle = hasValidRecordAfterDisk(f, fileLen, pos + 1'i64)
      break
    let payLenInt = int(payloadLen)
    payloadBuf.setLen(payLenInt)
    if payLenInt > 0:
      if osPreadExact(f, addr payloadBuf[0], payLenInt, pos + int64(SegRecordHeaderSize)).isErr:
        truncated = true
        corruptMiddle = hasValidRecordAfterDisk(f, fileLen, pos + 1'i64)
        break
    if computeRecordCrc(payloadLen, payloadBuf) != storedCrc:
      truncated = true
      corruptMiddle = hasValidRecordAfterDisk(f, fileLen, pos + 1'i64)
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
    let tr = truncateFileInPlace(path, validBytes, sync = true)
    if tr.isErr:
      return err(tr.error)
    setDatSizeLocked(st, segId, uint64(validBytes))
  ok()

proc openSegmentStore*(
    dir = "",
    createDir = true,
    deleteData = false,
): Result[SegmentStore, CowError] =
  ## Opens a segmented append-only blob store on `dir` (protected by an
  ## exclusive `<dir>/.lock`) or in RAM when `dir == ""`.
  ## * `deleteData = true`: acquires `<dir>/.lock` FIRST, then removes only
  ##   `nim-cow` segment/index/metadata files without touching unrelated files.
  ## * Automatically recovers torn tails on unsealed `.dat` segments on open
  ##   (refusing mid-segment corruption with `cowCorrupt`).
  var dirLock: DirLock
  if dir.len > 0:
    try:
      if not dirExists(dir):
        if createDir:
          os.createDir(dir)
        else:
          return err(cowErr(cowNotFound, "segment directory does not exist: `" & dir & "`"))
    except CatchableError as e:
      return err(cowErr(cowIo, "cannot prepare segment directory `" & dir & "`: " & e.msg))
    # CRITICAL: acquire exclusive lock BEFORE deleteData touches any files!
    let lkRes = acquireDirLock(dir)
    if lkRes.isErr:
      return err(lkRes.error)
    dirLock = lkRes.value
    try:
      for kind, path in walkDir(dir):
        if kind != pcFile:
          continue
        let name = extractFilename(path)
        if deleteData:
          if isCowStoreFile(name):
            let ur = unlinkFileSafe(path, syncDir = false)
            if ur.isErr:
              releaseDirLock(dirLock)
              return err(ur.error)
        elif name.endsWith(".idx.tmp") or name.endsWith(".meta.tmp"):
          discard unlinkFileSafe(path, syncDir = false)
      if deleteData:
        let dr = fsyncDir(dir)
        if dr.isErr:
          releaseDirLock(dirLock)
          return err(dr.error)
    except CatchableError as e:
      releaseDirLock(dirLock)
      return err(cowErr(cowIo, "cannot initialize segment directory `" & dir & "`: " & e.msg))

  let raw = cast[ptr SegmentStoreState](cCalloc(1, sizeof(SegmentStoreState)))
  raw.dir = dir
  raw.dirLock = dirLock
  raw.handleRefs.store(1, moRelaxed)
  initLock(raw.lock)
  var openErr: CowError
  var hasOpenErr = false
  withLock raw.lock:
    refreshSizesFromDiskLocked(raw)
    if dir.len > 0:
      # Recover any unsealed segments cleanly on open so subsequent appends
      # never land behind a torn tail!
      var unsealedIds: seq[uint64]
      for segId in raw.datSizes.keys:
        if not fileExists(idxPath(dir, segId)):
          unsealedIds.add(segId)
      for segId in unsealedIds:
        let r = recoverUnsealedSegmentDiskLocked(raw, segId)
        if r.isErr:
          openErr = r.error
          hasOpenErr = true
          break
  if hasOpenErr:
    destroySegState(raw)
    return err(openErr)
  ok(SegmentStore(raw: raw))

proc close*(s: SegmentStore) =
  ## Closes all open file descriptors and releases the directory lock.
  if s.raw.isNil:
    return
  withLock s.raw.lock:
    if s.raw.closed:
      return
    s.raw.closed = true
    closeAllFdsLocked(s.raw)
    releaseDirLock(s.raw.dirLock)

# --- Append & sync (checked raw OS descriptors, rollback on failure) ---------

proc ensureWriteOpenLocked(
    st: ptr SegmentStoreState, segId: uint64, syncDirOnCreate: bool
): Result[void, CowError] =
  if st.writeFile.open and st.writeSegId == segId:
    if syncDirOnCreate and not st.writeDirSynced:
      let dr = fsyncDir(st.dir)
      if dr.isErr:
        return err(dr.error)
      st.writeDirSynced = true
    return ok()
  closeWriteLocked(st)
  let path = datPath(st.dir, segId)
  let existed = fileExists(path)
  var fRes = openOsFile(path, omAppendCreate)
  if fRes.isErr:
    return err(fRes.error)
  var f = fRes.value
  let szRes = osFileSize(f)
  if szRes.isErr:
    closeOsFile(f)
    return err(szRes.error)
  let sz = uint64(max(0'i64, szRes.value))
  if sz == 0'u64:
    let hdr = makeDataHeader()
    let w = osWriteAll(f, hdr)
    if w.isErr:
      discard osTruncate(f, 0'i64)
      closeOsFile(f)
      return err(w.error)
    st.writeSize = uint64(SegHeaderSize)
    setDatSizeLocked(st, segId, st.writeSize)
  else:
    st.writeSize = sz
    setDatSizeLocked(st, segId, st.writeSize)
  st.writeFile = f
  st.writeSegId = segId
  st.writeDirSynced = existed
  if not existed and syncDirOnCreate:
    let dr = fsyncDir(st.dir)
    if dr.isErr:
      return err(dr.error)
    st.writeDirSynced = true
  ok()

proc append*(
    s: SegmentStore, segId: uint64, data: openArray[byte], sync = false
): Result[SegmentLoc, CowError] =
  ## Appends one CRC32-framed record to segment `segId` and returns its 16-byte
  ## `SegmentLoc`. Rolls back partial writes cleanly on `ENOSPC` / I/O error.
  if s.raw.isNil:
    return err(cowErr(cowInvalidArg, "segment store is nil"))
  if uint64(data.len) > uint64(high(uint32)) - uint64(SegRecordHeaderSize):
    return err(cowErr(cowFull, "record exceeds maximum 4GB segment limit"))
  withLock s.raw.lock:
    if s.raw.closed:
      return err(cowErr(cowClosed, "segment store is closed"))
    # Refuse appending to an already-sealed segment!
    let isSealed =
      if s.raw.dir.len == 0: segId in s.raw.ramIdx
      else: fileExists(idxPath(s.raw.dir, segId))
    if isSealed:
      return err(cowErr(cowInvalidArg, "cannot append to sealed segment " & $segId))

    let payloadLen = uint32(data.len)
    let crc = computeRecordCrc(payloadLen, data)
    var recHdr: array[SegRecordHeaderSize, byte]
    putU32LE(recHdr, 0, payloadLen)
    putU32LE(recHdr, 4, crc)

    if s.raw.dir.len == 0:
      if segId notin s.raw.ramData:
        let hdr = makeDataHeader()
        var initBuf = newSeq[byte](SegHeaderSize)
        copyMem(addr initBuf[0], unsafeAddr hdr[0], SegHeaderSize)
        s.raw.ramData[segId] = initBuf
      var curLen = 0
      var off = 0'u32
      var nextLen = 0
      s.raw.ramData.withValue(segId, buf):
        curLen = buf[].len
        if uint64(curLen) + uint64(SegRecordHeaderSize) + uint64(data.len) > uint64(high(uint32)):
          return err(cowErr(cowFull, "segment exceeds 4GB limit; rotate to a new segment"))
        off = uint32(curLen)
        nextLen = curLen + SegRecordHeaderSize + data.len
        buf[].setLen(nextLen)
        copyMem(addr buf[][curLen], unsafeAddr recHdr[0], SegRecordHeaderSize)
        if data.len > 0:
          copyMem(addr buf[][curLen + SegRecordHeaderSize], unsafeAddr data[0], data.len)
      setDatSizeLocked(s.raw, segId, uint64(nextLen))
      return ok(SegmentLoc(segId: segId, offset: off, len: payloadLen))

    let oRes = ensureWriteOpenLocked(s.raw, segId, syncDirOnCreate = sync)
    if oRes.isErr:
      return err(oRes.error)
    if s.raw.writeSize + uint64(SegRecordHeaderSize) + uint64(data.len) > uint64(high(uint32)):
      return err(cowErr(cowFull, "segment exceeds 4GB limit; rotate to a new segment"))
    let preSize = s.raw.writeSize
    let off = uint32(preSize)

    # Combine header + payload into one write when small, or two checked writes
    # with immediate rollback to preSize on any failure!
    let w1 = osWriteAll(s.raw.writeFile, recHdr)
    if w1.isErr:
      discard osTruncate(s.raw.writeFile, int64(preSize))
      return err(w1.error)
    if data.len > 0:
      let w2 = osWriteAll(s.raw.writeFile, data)
      if w2.isErr:
        discard osTruncate(s.raw.writeFile, int64(preSize))
        return err(w2.error)
    if sync:
      let sr = osSync(s.raw.writeFile)
      if sr.isErr:
        discard osTruncate(s.raw.writeFile, int64(preSize))
        return err(cowErr(sr.error.kind, "segment append sync failed: " & $sr.error))
      if not s.raw.writeDirSynced:
        let dr = fsyncDir(s.raw.dir)
        if dr.isErr:
          discard osTruncate(s.raw.writeFile, int64(preSize))
          return err(dr.error)
        s.raw.writeDirSynced = true
    s.raw.writeSize = preSize + uint64(SegRecordHeaderSize) + uint64(data.len)
    setDatSizeLocked(s.raw, segId, s.raw.writeSize)
    return ok(SegmentLoc(segId: segId, offset: off, len: payloadLen))

proc syncSegment*(s: SegmentStore, segId: uint64): Result[void, CowError] =
  ## Flushes & fsyncs segment `segId` (whether active or rotated, on both POSIX
  ## and Windows) and syncs its directory entry.
  if s.raw.isNil:
    return err(cowErr(cowInvalidArg, "segment store is nil"))
  withLock s.raw.lock:
    if s.raw.closed:
      return err(cowErr(cowClosed, "segment store is closed"))
    if s.raw.dir.len > 0:
      if s.raw.writeFile.open and s.raw.writeSegId == segId:
        let sr = osSync(s.raw.writeFile)
        if sr.isErr:
          return err(sr.error)
        s.raw.writeDirSynced = true
      else:
        let path = datPath(s.raw.dir, segId)
        if fileExists(path):
          let sr = syncPath(path)
          if sr.isErr:
            return err(sr.error)
      return fsyncDir(s.raw.dir)
    return ok()

# --- Bounded-FD random `pread` -----------------------------------------------

proc getReadFdLocked(
    st: ptr SegmentStoreState, segId: uint64
): Result[int, CowError] =
  ## Returns index in `st.readFds` (LRU-promoted to back) for `segId`.
  for i in 0 ..< st.readFds.len:
    if st.readFds[i].segId == segId:
      if i != st.readFds.len - 1:
        let entry = st.readFds[i]
        st.readFds.delete(i)
        st.readFds.add(entry)
      return ok(st.readFds.len - 1)
  if st.readFds.len >= MaxOpenReadFds:
    closeOsFile(st.readFds[0].file)
    st.readFds.delete(0)
  let path = datPath(st.dir, segId)
  let fRes = openOsFile(path, omRead)
  if fRes.isErr:
    return err(fRes.error)
  st.readFds.add(ReadFdEntry(segId: segId, file: fRes.value))
  ok(st.readFds.len - 1)

proc read*(
    s: SegmentStore, loc: SegmentLoc, verifyCrc = true
): Result[seq[byte], CowError] =
  ## Reads a single record at `loc` via checked `pread` (zero full-segment RAM
  ## load; validates bounds against actual segment size BEFORE allocating) and
  ## verifies its CRC32 checksum.
  if s.raw.isNil:
    return err(cowErr(cowInvalidArg, "segment store is nil"))
  if loc.offset < uint32(SegHeaderSize):
    return err(cowErr(cowInvalidArg, "invalid segment offset"))
  let totalNeed64 = uint64(SegRecordHeaderSize) + uint64(loc.len)
  if totalNeed64 > uint64(high(int)):
    return err(cowErr(cowFull, "segment record size exceeds addressable memory"))
  let endNeed64 = uint64(loc.offset) + totalNeed64
  var rawRec: seq[byte]

  withLock s.raw.lock:
    if s.raw.closed:
      return err(cowErr(cowClosed, "segment store is closed"))
    if s.raw.dir.len == 0:
      var found = false
      s.raw.ramData.withValue(loc.segId, buf):
        found = true
        if endNeed64 > uint64(buf[].len):
          return err(cowErr(cowInvalidArg, "record out of segment bounds"))
        rawRec = newSeq[byte](int(totalNeed64))
        copyMem(addr rawRec[0], unsafeAddr buf[][int(loc.offset)], int(totalNeed64))
      if not found:
        return err(cowErr(cowNotFound, "segment not found: " & $loc.segId))
    else:
      let idxRes = getReadFdLocked(s.raw, loc.segId)
      if idxRes.isErr:
        return err(idxRes.error)
      let entry = s.raw.readFds[idxRes.value]
      let szRes = osFileSize(entry.file)
      if szRes.isErr:
        return err(szRes.error)
      if szRes.value < 0'i64 or endNeed64 > uint64(szRes.value):
        return err(cowErr(cowInvalidArg, "record out of segment bounds"))
      rawRec = newSeq[byte](int(totalNeed64))
      let pr = osPreadExact(entry.file, addr rawRec[0], int(totalNeed64), int64(loc.offset))
      if pr.isErr:
        return err(pr.error)

  let storedLen = getU32LE(rawRec, 0)
  let storedCrc = getU32LE(rawRec, 4)
  if storedLen != loc.len:
    return err(cowErr(cowCorrupt, "segment record length mismatch"))
  let payLenInt = int(loc.len)
  var payload = newSeq[byte](payLenInt)
  if payLenInt > 0:
    copyMem(addr payload[0], addr rawRec[SegRecordHeaderSize], payLenInt)
  if verifyCrc:
    let actualCrc = computeRecordCrc(storedLen, payload)
    if actualCrc != storedCrc:
      withLock s.raw.lock:
        inc s.raw.bitRotDetected
      return err(cowErr(cowBitRot, "segment checksum mismatch (bit-rot detected)"))
  ok(payload)

# --- Framed sidecar index (`.idx`) & atomic manifest metadata (`.meta`) ------

proc encodeTaggedFrame(magic: array[4, byte], body: openArray[byte]): seq[byte] =
  result = newSeq[byte](SegHeaderSize + body.len + 4)
  for i in 0 ..< 4:
    result[i] = magic[i]
  putU32LE(result, 4, SegFormatVersion)
  if body.len > 0:
    copyMem(addr result[SegHeaderSize], unsafeAddr body[0], body.len)
  let crc = crc32(result.toOpenArray(0, SegHeaderSize + body.len - 1))
  putU32LE(result, SegHeaderSize + body.len, crc)

proc decodeTaggedFrame(
    magic: array[4, byte], label: string, raw: openArray[byte]
): Result[seq[byte], CowError] =
  if raw.len < SegHeaderSize + 4:
    return err(cowErr(cowCorrupt, label & " truncated"))
  for i in 0 ..< 4:
    if raw[i] != magic[i]:
      return err(cowErr(cowCorrupt, "bad " & label & " magic"))
  if getU32LE(raw, 4) != SegFormatVersion:
    return err(cowErr(cowCorrupt, "unsupported " & label & " version"))
  let bodyLen = raw.len - SegHeaderSize - 4
  let expectedCrc = getU32LE(raw, SegHeaderSize + bodyLen)
  let actualCrc = crc32(raw.toOpenArray(0, SegHeaderSize + bodyLen - 1))
  if actualCrc != expectedCrc:
    return err(cowErr(cowBitRot, label & " checksum mismatch"))
  var body = newSeq[byte](bodyLen)
  if bodyLen > 0:
    copyMem(addr body[0], unsafeAddr raw[SegHeaderSize], bodyLen)
  ok(body)

proc sealIndex*(
    s: SegmentStore, segId: uint64, idxData: openArray[byte], sync = true
): Result[void, CowError] =
  ## Seals segment `segId` by fsyncing & closing its `.dat` file (even if its
  ## write handle was rotated away!) and atomically writing its CRC32-protected
  ## `.idx` sidecar (`tmp -> fsync -> rename -> fsyncDir`).
  if s.raw.isNil:
    return err(cowErr(cowInvalidArg, "segment store is nil"))
  let framed = encodeTaggedFrame(SegIdxMagic, idxData)
  withLock s.raw.lock:
    if s.raw.closed:
      return err(cowErr(cowClosed, "segment store is closed"))
    if s.raw.dir.len == 0:
      s.raw.ramIdx[segId] = framed
      setIdxSizeLocked(s.raw, segId, uint64(framed.len))
      return ok()
    if s.raw.writeFile.open and s.raw.writeSegId == segId:
      if sync:
        let sr = osSync(s.raw.writeFile)
        if sr.isErr:
          return err(cowErr(sr.error.kind, "failed to sync segment data before seal: " & $sr.error))
      closeWriteLocked(s.raw)
    elif sync:
      let dp = datPath(s.raw.dir, segId)
      if fileExists(dp):
        let sr = syncPath(dp)
        if sr.isErr:
          return err(cowErr(sr.error.kind, "failed to sync rotated segment data before seal: " & $sr.error))
    let wr = atomicWriteFile(
      idxTmpPath(s.raw.dir, segId), idxPath(s.raw.dir, segId), framed, sync = sync
    )
    if wr.isErr:
      return wr
    setIdxSizeLocked(s.raw, segId, uint64(framed.len))
    return ok()

proc hasIndex*(s: SegmentStore, segId: uint64): bool =
  ## Returns `true` if segment `segId` has been sealed with an `.idx` sidecar.
  if s.raw.isNil:
    return false
  withLock s.raw.lock:
    if s.raw.closed:
      return false
    if s.raw.dir.len == 0:
      return segId in s.raw.ramIdx
    return fileExists(idxPath(s.raw.dir, segId))

proc readIndex*(s: SegmentStore, segId: uint64): Result[seq[byte], CowError] =
  ## Reads and CRC32-verifies the entire `.idx` sidecar for `segId`.
  if s.raw.isNil:
    return err(cowErr(cowInvalidArg, "segment store is nil"))
  var raw: seq[byte]
  withLock s.raw.lock:
    if s.raw.closed:
      return err(cowErr(cowClosed, "segment store is closed"))
    if s.raw.dir.len == 0:
      var found = false
      s.raw.ramIdx.withValue(segId, buf):
        found = true
        raw = buf[]
      if not found:
        return err(cowErr(cowNotFound, "segment index not found: " & $segId))
    else:
      let path = idxPath(s.raw.dir, segId)
      let r = readAllBytesEx(path)
      if r.isErr:
        return err(r.error)
      if not r.value.exists:
        return err(cowErr(cowNotFound, "segment index not found: " & $segId))
      raw = r.value.data
  decodeTaggedFrame(SegIdxMagic, "segment index", raw)

proc preadIndexBody*(
    s: SegmentStore, segId: uint64, bodyOffset: int64, length: int
): Result[seq[byte], CowError] =
  ## Targeted range read inside the body of `seg_<id>.idx` (offsets are
  ## relative to the start of the decoded `.idx` body, excluding the 8-byte
  ## frame header and 4-byte trailing CRC). Does NOT verify the whole-file CRC
  ## (call `readIndex` for full checksum verification).
  if s.raw.isNil:
    return err(cowErr(cowInvalidArg, "segment store is nil"))
  if bodyOffset < 0'i64 or length < 0 or bodyOffset > high(int64) - int64(SegHeaderSize):
    return err(cowErr(cowInvalidArg, "invalid preadIndexBody range"))
  if length == 0:
    return ok(newSeq[byte]())

  let fileOff = int64(SegHeaderSize) + bodyOffset
  withLock s.raw.lock:
    if s.raw.closed:
      return err(cowErr(cowClosed, "segment store is closed"))
    if s.raw.dir.len == 0:
      var found = false
      var sliceBuf: seq[byte]
      s.raw.ramIdx.withValue(segId, buf):
        found = true
        let bodyEnd = int64(buf[].len) - 4'i64
        if fileOff > bodyEnd:
          return err(cowErr(cowInvalidArg, "preadIndexBody out of bounds"))
        let avail = int(min(int64(length), bodyEnd - fileOff))
        sliceBuf = newSeq[byte](avail)
        if avail > 0:
          copyMem(addr sliceBuf[0], unsafeAddr buf[][int(fileOff)], avail)
      if not found:
        return err(cowErr(cowNotFound, "segment index not found: " & $segId))
      return ok(sliceBuf)

    let path = idxPath(s.raw.dir, segId)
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
    return ok(outBuf)

proc writeMeta*(
    s: SegmentStore, name: string, data: openArray[byte], sync = true
): Result[void, CowError] =
  ## Atomically persists a named CRC32-framed metadata/manifest blob (`<name>.meta`)
  ## via `<name>.meta.tmp -> fsync -> rename -> fsyncDir`. Rejects unsafe names
  ## containing path separators or `..`.
  if s.raw.isNil:
    return err(cowErr(cowInvalidArg, "segment store is nil"))
  let vName = validateMetaName(name)
  if vName.isErr:
    return err(vName.error)
  let framed = encodeTaggedFrame(SegMetaMagic, data)
  withLock s.raw.lock:
    if s.raw.closed:
      return err(cowErr(cowClosed, "segment store is closed"))
    if s.raw.dir.len == 0:
      s.raw.ramMeta[name] = framed
      return ok()
    return atomicWriteFile(
      metaTmpPath(s.raw.dir, name), metaPath(s.raw.dir, name), framed, sync = sync
    )

proc hasMeta*(s: SegmentStore, name: string): bool =
  ## Returns `true` if metadata blob `<name>.meta` exists.
  if s.raw.isNil or validateMetaName(name).isErr:
    return false
  withLock s.raw.lock:
    if s.raw.closed:
      return false
    if s.raw.dir.len == 0:
      return name in s.raw.ramMeta
    return fileExists(metaPath(s.raw.dir, name))

proc readMeta*(s: SegmentStore, name: string): Result[seq[byte], CowError] =
  ## Reads and CRC32-verifies a named metadata/manifest blob (`<name>.meta`).
  if s.raw.isNil:
    return err(cowErr(cowInvalidArg, "segment store is nil"))
  let vName = validateMetaName(name)
  if vName.isErr:
    return err(vName.error)
  var raw: seq[byte]
  withLock s.raw.lock:
    if s.raw.closed:
      return err(cowErr(cowClosed, "segment store is closed"))
    if s.raw.dir.len == 0:
      var found = false
      s.raw.ramMeta.withValue(name, buf):
        found = true
        raw = buf[]
      if not found:
        return err(cowErr(cowNotFound, "metadata not found: " & name))
    else:
      let path = metaPath(s.raw.dir, name)
      let r = readAllBytesEx(path)
      if r.isErr:
        return err(r.error)
      if not r.value.exists:
        return err(cowErr(cowNotFound, "metadata not found: " & name))
      raw = r.value.data
  decodeTaggedFrame(SegMetaMagic, "segment metadata", raw)

# --- Streaming recovery scan & O(1) segment drop -----------------------------

proc iterRecords*(
    s: SegmentStore,
    segId: uint64,
    onRecord: proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].},
    allowTruncateCorruptMid = false,
): Result[tuple[count: int, validBytes: int, truncatedTail: bool], CowError] =
  ## Sequentially scans segment `segId`, verifying CRC32 on every record and
  ## invoking `onRecord` OUTSIDE the store lock (safe for re-entrant reads).
  ## * Sealed segments (those with an `.idx`) are NEVER truncated: any corrupt
  ##   or truncated record returns `cowCorrupt`.
  ## * Unsealed segments shrink genuine torn tails in place via `ftruncate` +
  ##   `fsync`, while refusing mid-segment corruption (`cowCorrupt`) unless
  ##   `allowTruncateCorruptMid = true`.
  if s.raw.isNil:
    return err(cowErr(cowInvalidArg, "segment store is nil"))

  var isRam = false
  var isSealed = false
  var ramSnap: seq[byte]
  var hasRamSeg = false
  var dirStr = ""

  withLock s.raw.lock:
    if s.raw.closed:
      return err(cowErr(cowClosed, "segment store is closed"))
    if s.raw.dir.len == 0:
      isRam = true
      isSealed = segId in s.raw.ramIdx
      s.raw.ramData.withValue(segId, b):
        hasRamSeg = true
        ramSnap = b[]
    else:
      dirStr = s.raw.dir
      isSealed = fileExists(idxPath(dirStr, segId))
      if s.raw.writeFile.open and s.raw.writeSegId == segId:
        closeWriteLocked(s.raw)
      closeReadForSegLocked(s.raw, segId)

  var count = 0
  var validBytes = 0
  var truncated = false
  var corruptMiddle = false

  if isRam:
    if not hasRamSeg:
      return ok((0, 0, false))
    if ramSnap.len < SegHeaderSize:
      if isSealed:
        return err(cowErr(cowCorrupt, "sealed segment " & $segId & " header is truncated"))
      if ramSnap.len > 0:
        truncated = true
        withLock s.raw.lock:
          if not s.raw.closed and segId in s.raw.ramData:
            s.raw.ramData[segId] = @[]
            setDatSizeLocked(s.raw, segId, 0'u64)
      return ok((0, 0, truncated))
    for i in 0 ..< 4:
      if ramSnap[i] != SegDataMagic[i]:
        return err(cowErr(cowCorrupt, "bad segment data magic in segment " & $segId))
    if getU32LE(ramSnap, 4) != SegFormatVersion:
      return err(cowErr(cowCorrupt, "unsupported segment data version in segment " & $segId))
    var pos = SegHeaderSize
    validBytes = SegHeaderSize
    while pos < ramSnap.len:
      if pos + SegRecordHeaderSize > ramSnap.len:
        truncated = true
        break
      let payloadLen = getU32LE(ramSnap, pos)
      let storedCrc = getU32LE(ramSnap, pos + 4)
      let avail = ramSnap.len - (pos + SegRecordHeaderSize)
      if uint64(payloadLen) > uint64(avail):
        truncated = true
        corruptMiddle = hasValidRecordAfterBuf(ramSnap, pos + 1)
        break
      let payLenInt = int(payloadLen)
      let endPos = pos + SegRecordHeaderSize + payLenInt
      var payload = newSeq[byte](payLenInt)
      if payLenInt > 0:
        copyMem(addr payload[0], unsafeAddr ramSnap[pos + SegRecordHeaderSize], payLenInt)
      if computeRecordCrc(payloadLen, payload) != storedCrc:
        truncated = true
        corruptMiddle = hasValidRecordAfterBuf(ramSnap, pos + 1)
        break
      let loc = SegmentLoc(segId: segId, offset: uint32(pos), len: payloadLen)
      inc count
      pos = endPos
      validBytes = pos
      if not onRecord(loc, payload):
        break
    if truncated:
      if isSealed:
        return err(cowErr(cowCorrupt, "corrupted record in sealed segment " & $segId & " at byte " & $validBytes))
      if corruptMiddle and not allowTruncateCorruptMid:
        return err(cowErr(cowCorrupt, "corrupted record in middle of segment " & $segId & " at byte " & $validBytes))
      withLock s.raw.lock:
        if not s.raw.closed and segId in s.raw.ramData:
          s.raw.ramData.withValue(segId, b):
            b[].setLen(validBytes)
          setDatSizeLocked(s.raw, segId, uint64(validBytes))
    return ok((count, validBytes, truncated))

  # Disk streaming scan (constant RAM, unlocked during `onRecord` callback!)
  let path = datPath(dirStr, segId)
  if not fileExists(path):
    return ok((0, 0, false))
  var fRes = openOsFile(path, omRead)
  if fRes.isErr:
    return err(fRes.error)
  var f = fRes.value
  let szRes = osFileSize(f)
  if szRes.isErr:
    closeOsFile(f)
    return err(szRes.error)
  let fileLen = szRes.value
  if fileLen < int64(SegHeaderSize):
    closeOsFile(f)
    if isSealed:
      return err(cowErr(cowCorrupt, "sealed segment " & $segId & " header is truncated"))
    if fileLen > 0'i64:
      truncated = true
      withLock s.raw.lock:
        if not s.raw.closed:
          let tr = truncateFileInPlace(path, 0'i64, sync = true)
          if tr.isErr:
            return err(tr.error)
          setDatSizeLocked(s.raw, segId, 0'u64)
    return ok((0, 0, truncated))

  var hdr: array[SegHeaderSize, byte]
  let hr = osPreadExact(f, addr hdr[0], SegHeaderSize, 0'i64)
  if hr.isErr:
    closeOsFile(f)
    return err(hr.error)
  for i in 0 ..< 4:
    if hdr[i] != SegDataMagic[i]:
      closeOsFile(f)
      return err(cowErr(cowCorrupt, "bad segment data magic in `" & path & "`"))
  if getU32LE(hdr, 4) != SegFormatVersion:
    closeOsFile(f)
    return err(cowErr(cowCorrupt, "unsupported segment data version in `" & path & "`"))

  var pos = int64(SegHeaderSize)
  validBytes = SegHeaderSize
  var recHdr: array[SegRecordHeaderSize, byte]
  var payloadBuf: seq[byte]
  while pos < fileLen:
    if pos + int64(SegRecordHeaderSize) > fileLen:
      truncated = true
      break
    if osPreadExact(f, addr recHdr[0], SegRecordHeaderSize, pos).isErr:
      truncated = true
      break
    let payloadLen = getU32LE(recHdr, 0)
    let storedCrc = getU32LE(recHdr, 4)
    let endPos = pos + int64(SegRecordHeaderSize) + int64(payloadLen)
    if endPos < pos or endPos > fileLen or uint64(payloadLen) > uint64(high(int)):
      truncated = true
      corruptMiddle = hasValidRecordAfterDisk(f, fileLen, pos + 1'i64)
      break
    let payLenInt = int(payloadLen)
    payloadBuf.setLen(payLenInt)
    if payLenInt > 0:
      if osPreadExact(f, addr payloadBuf[0], payLenInt, pos + int64(SegRecordHeaderSize)).isErr:
        truncated = true
        corruptMiddle = hasValidRecordAfterDisk(f, fileLen, pos + 1'i64)
        break
    if computeRecordCrc(payloadLen, payloadBuf) != storedCrc:
      truncated = true
      corruptMiddle = hasValidRecordAfterDisk(f, fileLen, pos + 1'i64)
      break
    let loc = SegmentLoc(segId: segId, offset: uint32(pos), len: payloadLen)
    inc count
    pos = endPos
    validBytes = int(pos)
    if not onRecord(loc, payloadBuf):
      break
  closeOsFile(f)

  if truncated:
    if isSealed:
      return err(cowErr(cowCorrupt, "corrupted record in sealed segment " & $segId & " at byte " & $validBytes))
    if corruptMiddle and not allowTruncateCorruptMid:
      return err(cowErr(cowCorrupt, "corrupted record in middle of segment " & $segId & " at byte " & $validBytes))
    withLock s.raw.lock:
      if not s.raw.closed:
        if s.raw.writeFile.open and s.raw.writeSegId == segId:
          closeWriteLocked(s.raw)
        closeReadForSegLocked(s.raw, segId)
        let tr = truncateFileInPlace(path, int64(validBytes), sync = true)
        if tr.isErr:
          return err(tr.error)
        setDatSizeLocked(s.raw, segId, uint64(validBytes))
  ok((count, validBytes, truncated))

proc dropSegment*(
    s: SegmentStore, segId: uint64, syncDir = false
): Result[void, CowError] =
  ## O(1) segment deletion: closes any open handles on `segId`, unlinks `.idx`
  ## BEFORE `.dat` (so a crash never leaves an orphaned `.idx` for a reused ID),
  ## updates O(1) accounting after unlinks succeed, and optionally calls `fsyncDir`.
  if s.raw.isNil:
    return err(cowErr(cowInvalidArg, "segment store is nil"))
  withLock s.raw.lock:
    if s.raw.closed:
      return err(cowErr(cowClosed, "segment store is closed"))
    if s.raw.dir.len == 0:
      s.raw.ramIdx.del(segId)
      s.raw.ramData.del(segId)
      setIdxSizeLocked(s.raw, segId, 0'u64)
      setDatSizeLocked(s.raw, segId, 0'u64)
      return ok()
    if s.raw.writeFile.open and s.raw.writeSegId == segId:
      closeWriteLocked(s.raw)
    closeReadForSegLocked(s.raw, segId)
    # CRITICAL: unlink .idx and .idx.tmp BEFORE .dat!
    let r1 = unlinkFileSafe(idxPath(s.raw.dir, segId), syncDir = false)
    if r1.isErr:
      return r1
    setIdxSizeLocked(s.raw, segId, 0'u64)
    let r2 = unlinkFileSafe(idxTmpPath(s.raw.dir, segId), syncDir = false)
    if r2.isErr:
      return r2
    let r3 = unlinkFileSafe(datPath(s.raw.dir, segId), syncDir = false)
    if r3.isErr:
      return r3
    setDatSizeLocked(s.raw, segId, 0'u64)
    if syncDir:
      return fsyncDir(s.raw.dir)
    return ok()

proc listSegments*(s: SegmentStore): seq[uint64] =
  ## Lists all present segment IDs sorted ascending.
  if s.raw.isNil:
    return
  withLock s.raw.lock:
    if s.raw.closed:
      return
    if s.raw.dir.len == 0:
      for k in s.raw.ramData.keys:
        result.add(k)
    else:
      try:
        for kind, path in walkDir(s.raw.dir):
          if kind != pcFile:
            continue
          var id: uint64
          if parseSegFilename(extractFilename(path), ".dat", id):
            result.add(id)
      except CatchableError:
        discard
  result.sort()

proc segmentDataBytes*(s: SegmentStore, segId: uint64): uint64 =
  ## O(1) byte length of `seg_<id>.dat` (0 if absent). Used by `cow/zonemap`
  ## to detect stale zone maps after additional records are appended.
  if s.raw.isNil:
    return 0'u64
  withLock s.raw.lock:
    if s.raw.closed:
      return 0'u64
    return s.raw.datSizes.getOrDefault(segId, 0'u64)

proc segmentBytes*(s: SegmentStore, segId: uint64): uint64 =
  ## O(1) total bytes (`.dat` + `.idx`) currently occupied by `segId`.
  if s.raw.isNil:
    return 0'u64
  withLock s.raw.lock:
    if s.raw.closed:
      return 0'u64
    return s.raw.datSizes.getOrDefault(segId, 0'u64) +
      s.raw.idxSizes.getOrDefault(segId, 0'u64)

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
  var targetId = corruptSegId
  if corruptTail and targetId == 0'u64:
    let segs = s.listSegments()
    if segs.len > 0:
      targetId = segs[^1]
  withLock s.raw.lock:
    if s.raw.closed:
      return err(cowErr(cowClosed, "segment store is closed"))
    inc s.raw.crashesSimulated
    closeAllFdsLocked(s.raw)
    if corruptTail and targetId != 0'u64:
      var torn: array[SegRecordHeaderSize + 12, byte]
      putU32LE(torn, 0, 64'u32)
      putU32LE(torn, 4, 0xDEADBEEF'u32)
      for i in 0 ..< 12:
        torn[SegRecordHeaderSize + i] = byte(i + 1)
      if s.raw.dir.len == 0:
        if targetId in s.raw.ramData:
          s.raw.ramData.withValue(targetId, b):
            let oldLen = b[].len
            b[].setLen(oldLen + torn.len)
            copyMem(addr b[][oldLen], unsafeAddr torn[0], torn.len)
      else:
        let dp = datPath(s.raw.dir, targetId)
        if fileExists(dp):
          var fRes = openOsFile(dp, omAppendCreate)
          if fRes.isErr:
            return err(fRes.error)
          var f = fRes.value
          let w = osWriteAll(f, torn)
          closeOsFile(f)
          if w.isErr:
            return err(w.error)
    refreshSizesFromDiskLocked(s.raw)
    return ok()
