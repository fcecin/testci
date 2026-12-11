## Append-only CRC32-framed segmented blob store (`cow/segments.nim`).
##
## Explicit cold-data storage primitive for `nim-cow` (ADR 0014 / ADR 0015):
## * Stores large cold payloads (e.g. 30 GiB+ message archives) in sequential
##   CRC32-framed segment files (`seg_<016x>.dat`) without loading payloads into
##   RAM.
## * Supports atomic immutable per-segment sidecar indexes (`seg_<016x>.idx`),
##   zero-LRU-pollution targeted `preadIndex`, and atomic CRC32-framed manifest
##   metadata (`writeMeta` / `readMeta` via `.meta.tmp -> fsync -> rename -> fsyncDir`)
##   for crash-atomic segment rewrites & instant O(1) cold startup.
## * O(1) tracked `totalBytes` / `segmentBytes` (zero `walkDir` / `stat` loops),
##   O(1) space reclamation via `dropSegment(segId)` (`unlink` + `fsyncDir`),
##   exclusive OS directory lock (`<dir>/.lock`), and strictly bounded open FD
##   count (`<= 10` FDs regardless of segment count).
## * Runs identically on a real directory (`dir != ""`) or a virtual in-RAM disk
##   (`dir == ""`) with deterministic `crash(corruptTail = true)` torn-tail DST.

{.push raises: [].}

import std/[algorithm, atomics, locks, os, strutils, tables, typetraits]
when defined(posix):
  import std/posix
import results
import ./[crc32, fsops, types]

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
    when defined(posix):
      fd: cint
    else:
      file: File

  SegmentStoreState = object
    dir: string
    dirLock: DirLock
    lock: Lock
    handleRefs: Atomic[int]
    closed: bool
    # Disk mode handles (bounded FDs!)
    writeSegId: uint64
    hasWriteFile: bool
    writeFile: File
    writeSize: uint64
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
  if st.hasWriteFile:
    try:
      st.writeFile.flushFile()
      st.writeFile.close()
    except CatchableError:
      discard
    st.hasWriteFile = false
    st.writeSegId = 0'u64
    st.writeSize = 0'u64

proc closeReadFdEntry(e: ReadFdEntry) =
  when defined(posix):
    if e.fd >= 0:
      discard posix.close(e.fd)
  else:
    try:
      e.file.close()
    except CatchableError:
      discard

proc closeReadForSegLocked(st: ptr SegmentStoreState, segId: uint64) =
  var i = 0
  while i < st.readFds.len:
    if st.readFds[i].segId == segId:
      closeReadFdEntry(st.readFds[i])
      st.readFds.delete(i)
    else:
      inc i

proc closeAllFdsLocked(st: ptr SegmentStoreState) =
  closeWriteLocked(st)
  for e in st.readFds:
    closeReadFdEntry(e)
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
  deallocShared(raw)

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

proc openSegmentStore*(
    dir = "",
    createDir = true,
    deleteData = false,
): Result[SegmentStore, CowError] =
  ## Opens a segmented append-only blob store on `dir` (protected by an
  ## exclusive `<dir>/.lock`) or in RAM when `dir == ""`.
  var dirLock: DirLock
  if dir.len > 0:
    try:
      if deleteData and dirExists(dir):
        removeDir(dir)
      if not dirExists(dir):
        if createDir:
          os.createDir(dir)
        else:
          return err(cowErr(cowNotFound, "segment directory does not exist: `" & dir & "`"))
    except CatchableError as e:
      return err(cowErr(cowIo, "cannot prepare segment directory `" & dir & "`: " & e.msg))
    let lkRes = acquireDirLock(dir)
    if lkRes.isErr:
      return err(lkRes.error)
    dirLock = lkRes.value
    try:
      # Clean up leftover temp files from any prior crash.
      for kind, path in walkDir(dir):
        if kind == pcFile and (path.endsWith(".idx.tmp") or path.endsWith(".meta.tmp")):
          try:
            removeFile(path)
          except CatchableError:
            discard
    except CatchableError:
      discard

  let raw = createShared(SegmentStoreState)
  raw.dir = dir
  raw.dirLock = dirLock
  raw.handleRefs.store(1, moRelaxed)
  initLock(raw.lock)
  withLock raw.lock:
    refreshSizesFromDiskLocked(raw)
  ok(SegmentStore(raw: raw))

proc close*(s: SegmentStore) =
  if s.raw.isNil:
    return
  withLock s.raw.lock:
    if s.raw.closed:
      return
    s.raw.closed = true
    closeAllFdsLocked(s.raw)
    releaseDirLock(s.raw.dirLock)

# --- Append & sync -----------------------------------------------------------

proc ensureWriteOpenLocked(
    st: ptr SegmentStoreState, segId: uint64, syncDirOnCreate: bool
): Result[void, CowError] =
  if st.hasWriteFile and st.writeSegId == segId:
    return ok()
  closeWriteLocked(st)
  let path = datPath(st.dir, segId)
  try:
    let existed = fileExists(path)
    var f: File
    if existed:
      f = open(path, fmReadWriteExisting)
      let sz = uint64(f.getFileSize())
      if sz == 0'u64:
        let hdr = makeDataHeader()
        if f.writeBuffer(unsafeAddr hdr[0], hdr.len) != hdr.len:
          f.close()
          return err(cowErr(cowIo, "short header write to `" & path & "`"))
        f.flushFile()
        st.writeSize = uint64(SegHeaderSize)
        setDatSizeLocked(st, segId, st.writeSize)
      else:
        f.setFilePos(int64(sz))
        st.writeSize = sz
        setDatSizeLocked(st, segId, st.writeSize)
    else:
      f = open(path, fmReadWrite)
      let hdr = makeDataHeader()
      if f.writeBuffer(unsafeAddr hdr[0], hdr.len) != hdr.len:
        f.close()
        return err(cowErr(cowIo, "short header write to `" & path & "`"))
      f.flushFile()
      st.writeSize = uint64(SegHeaderSize)
      setDatSizeLocked(st, segId, st.writeSize)
      if syncDirOnCreate:
        let dr = fsyncDir(st.dir)
        if dr.isErr:
          f.close()
          return err(dr.error)
    st.writeFile = f
    st.writeSegId = segId
    st.hasWriteFile = true
    ok()
  except CatchableError as e:
    err(cowErr(cowIo, "cannot open segment `" & path & "` for append: " & e.msg))

proc append*(
    s: SegmentStore, segId: uint64, data: openArray[byte], sync = false
): Result[SegmentLoc, CowError] =
  ## Appends one CRC32-framed record to segment `segId` and returns its 16-byte
  ## `SegmentLoc`.
  if s.raw.isNil:
    return err(cowErr(cowInvalidArg, "segment store is nil"))
  when sizeof(int) > 4:
    if data.len > int(high(uint32)) - SegRecordHeaderSize:
      return err(cowErr(cowFull, "record exceeds maximum 4GB segment limit"))
  withLock s.raw.lock:
    if s.raw.closed:
      return err(cowErr(cowClosed, "segment store is closed"))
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
    let off = uint32(s.raw.writeSize)
    try:
      if s.raw.writeFile.writeBuffer(unsafeAddr recHdr[0], SegRecordHeaderSize) != SegRecordHeaderSize:
        closeWriteLocked(s.raw)
        return err(cowErr(cowIo, "short record header write"))
      if data.len > 0:
        if s.raw.writeFile.writeBuffer(unsafeAddr data[0], data.len) != data.len:
          closeWriteLocked(s.raw)
          return err(cowErr(cowIo, "short record payload write"))
      if sync:
        let sr = syncFileHandle(s.raw.writeFile)
        if sr.isErr:
          closeWriteLocked(s.raw)
          return err(cowErr(cowIo, "segment append sync failed: " & $sr.error))
      else:
        s.raw.writeFile.flushFile()
      s.raw.writeSize += uint64(SegRecordHeaderSize + data.len)
      setDatSizeLocked(s.raw, segId, s.raw.writeSize)
      return ok(SegmentLoc(segId: segId, offset: off, len: payloadLen))
    except CatchableError as e:
      closeWriteLocked(s.raw)
      return err(cowErr(cowIo, "segment append failed: " & e.msg))

proc syncSegment*(s: SegmentStore, segId: uint64): Result[void, CowError] =
  ## Flushes & fsyncs segment `segId` (and its parent directory on POSIX).
  if s.raw.isNil:
    return err(cowErr(cowInvalidArg, "segment store is nil"))
  withLock s.raw.lock:
    if s.raw.closed:
      return err(cowErr(cowClosed, "segment store is closed"))
    if s.raw.dir.len > 0:
      if s.raw.hasWriteFile and s.raw.writeSegId == segId:
        let sr = syncFileHandle(s.raw.writeFile)
        if sr.isErr:
          return err(sr.error)
      else:
        let path = datPath(s.raw.dir, segId)
        if fileExists(path):
          when defined(posix):
            let fd = posix.open(path.cstring, O_RDONLY)
            if fd >= 0:
              defer: discard posix.close(fd)
              let sr = fsyncFd(fd)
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
    closeReadFdEntry(st.readFds[0])
    st.readFds.delete(0)
  let path = datPath(st.dir, segId)
  when defined(posix):
    let fd = posix.open(path.cstring, O_RDONLY)
    if fd < 0:
      return err(cowErr(cowIo, "cannot open segment `" & path & "` for read"))
    st.readFds.add(ReadFdEntry(segId: segId, fd: fd))
    ok(st.readFds.len - 1)
  else:
    try:
      let f = open(path, fmRead)
      st.readFds.add(ReadFdEntry(segId: segId, file: f))
      ok(st.readFds.len - 1)
    except CatchableError as e:
      err(cowErr(cowIo, "cannot open segment `" & path & "` for read: " & e.msg))

proc read*(
    s: SegmentStore, loc: SegmentLoc, verifyCrc = true
): Result[seq[byte], CowError] =
  ## Reads a single record at `loc` via `pread` (zero full-segment RAM load)
  ## and verifies its CRC32 checksum.
  if s.raw.isNil:
    return err(cowErr(cowInvalidArg, "segment store is nil"))
  if loc.offset < uint32(SegHeaderSize):
    return err(cowErr(cowInvalidArg, "invalid segment offset"))
  let totalNeed = SegRecordHeaderSize + int(loc.len)
  var rawRec = newSeq[byte](totalNeed)

  withLock s.raw.lock:
    if s.raw.closed:
      return err(cowErr(cowClosed, "segment store is closed"))
    if s.raw.dir.len == 0:
      var found = false
      s.raw.ramData.withValue(loc.segId, buf):
        found = true
        let off = int(loc.offset)
        if off + totalNeed > buf[].len:
          return err(cowErr(cowIo, "record out of segment bounds"))
        copyMem(addr rawRec[0], unsafeAddr buf[][off], totalNeed)
      if not found:
        return err(cowErr(cowNotFound, "segment not found: " & $loc.segId))
    else:
      let idxRes = getReadFdLocked(s.raw, loc.segId)
      if idxRes.isErr:
        return err(idxRes.error)
      let entry = s.raw.readFds[idxRes.value]
      when defined(posix):
        var got = 0
        while got < totalNeed:
          let n = posix.pread(
            entry.fd,
            addr rawRec[got],
            totalNeed - got,
            Off(int64(loc.offset) + int64(got)),
          )
          if n <= 0:
            return err(cowErr(cowIo, "short pread on segment " & $loc.segId))
          got += int(n)
      else:
        try:
          entry.file.setFilePos(int64(loc.offset))
          let got = entry.file.readBuffer(addr rawRec[0], totalNeed)
          if got != totalNeed:
            return err(cowErr(cowIo, "short read on segment " & $loc.segId))
        except CatchableError as e:
          return err(cowErr(cowIo, "segment read failed: " & e.msg))

  let storedLen = getU32LE(rawRec, 0)
  let storedCrc = getU32LE(rawRec, 4)
  if storedLen != loc.len:
    return err(cowErr(cowCorrupt, "segment record length mismatch"))
  var payload = newSeq[byte](int(loc.len))
  if loc.len > 0'u32:
    copyMem(addr payload[0], addr rawRec[SegRecordHeaderSize], int(loc.len))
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
  ## Seals segment `segId` by fsyncing & closing its `.dat` write handle and
  ## atomically writing its CRC32-protected `.idx` sidecar (`tmp -> fsync ->
  ## rename -> fsyncDir`).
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
    if s.raw.hasWriteFile and s.raw.writeSegId == segId:
      if sync:
        let sr = syncFileHandle(s.raw.writeFile)
        if sr.isErr:
          return err(cowErr(cowIo, "failed to sync segment data before seal: " & $sr.error))
      closeWriteLocked(s.raw)
    let wr = atomicWriteFile(
      idxTmpPath(s.raw.dir, segId), idxPath(s.raw.dir, segId), framed, sync = sync
    )
    if wr.isErr:
      return wr
    setIdxSizeLocked(s.raw, segId, uint64(framed.len))
    return ok()

proc hasIndex*(s: SegmentStore, segId: uint64): bool =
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
      if not fileExists(path):
        return err(cowErr(cowNotFound, "segment index not found: " & $segId))
      let r = readAllBytes(path)
      if r.isErr:
        return err(r.error)
      raw = r.value
  decodeTaggedFrame(SegIdxMagic, "segment index", raw)

proc preadIndexBody*(
    s: SegmentStore, segId: uint64, bodyOffset: int64, length: int
): Result[seq[byte], CowError] =
  ## Targeted range read inside the body of `seg_<id>.idx` (offsets are
  ## relative to the start of the decoded `.idx` body, excluding the 8-byte
  ## frame header and 4-byte trailing CRC). Does NOT read or decode the full
  ## `.idx` file and does NOT touch any `.idx` LRU cache.
  if s.raw.isNil:
    return err(cowErr(cowInvalidArg, "segment store is nil"))
  if bodyOffset < 0 or length < 0:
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
        let bodyEnd = buf[].len - 4
        if int(fileOff) > bodyEnd:
          return err(cowErr(cowInvalidArg, "preadIndexBody out of bounds"))
        let avail = min(length, bodyEnd - int(fileOff))
        sliceBuf = newSeq[byte](avail)
        if avail > 0:
          copyMem(addr sliceBuf[0], unsafeAddr buf[][int(fileOff)], avail)
      if not found:
        return err(cowErr(cowNotFound, "segment index not found: " & $segId))
      return ok(sliceBuf)

    let path = idxPath(s.raw.dir, segId)
    if not fileExists(path):
      return err(cowErr(cowNotFound, "segment index not found: " & $segId))
    when defined(posix):
      let fd = posix.open(path.cstring, O_RDONLY)
      if fd < 0:
        return err(cowErr(cowIo, "cannot open index `" & path & "` for pread"))
      defer:
        discard posix.close(fd)
      var st: Stat
      if fstat(fd, st) != 0:
        return err(cowErr(cowIo, "cannot stat index `" & path & "`"))
      let bodyEnd = int64(st.st_size) - 4
      if fileOff > bodyEnd:
        return err(cowErr(cowInvalidArg, "preadIndexBody out of bounds"))
      let want = int(min(int64(length), bodyEnd - fileOff))
      var outBuf = newSeq[byte](want)
      var got = 0
      while got < want:
        let n = posix.pread(fd, addr outBuf[got], want - got, Off(fileOff + int64(got)))
        if n <= 0:
          return err(cowErr(cowIo, "short pread on index `" & path & "`"))
        got += int(n)
      return ok(outBuf)
    else:
      try:
        let f = open(path, fmRead)
        defer: f.close()
        let bodyEnd = int64(f.getFileSize()) - 4
        if fileOff > bodyEnd:
          return err(cowErr(cowInvalidArg, "preadIndexBody out of bounds"))
        let want = int(min(int64(length), bodyEnd - fileOff))
        var outBuf = newSeq[byte](want)
        f.setFilePos(fileOff)
        if want > 0:
          let got = f.readBuffer(addr outBuf[0], want)
          outBuf.setLen(got)
        return ok(outBuf)
      except CatchableError as e:
        return err(cowErr(cowIo, "preadIndexBody failed on `" & path & "`: " & e.msg))

proc writeMeta*(
    s: SegmentStore, name: string, data: openArray[byte], sync = true
): Result[void, CowError] =
  ## Atomically persists a named CRC32-framed metadata/manifest blob (`<name>.meta`)
  ## via `<name>.meta.tmp -> fsync -> rename -> fsyncDir`. Works identically in
  ## RAM virtual-disk mode for crash-atomic manifest DST.
  if s.raw.isNil:
    return err(cowErr(cowInvalidArg, "segment store is nil"))
  if name.len == 0:
    return err(cowErr(cowInvalidArg, "metadata name is empty"))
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
  if s.raw.isNil or name.len == 0:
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
      if not fileExists(path):
        return err(cowErr(cowNotFound, "metadata not found: " & name))
      let r = readAllBytes(path)
      if r.isErr:
        return err(r.error)
      raw = r.value
  decodeTaggedFrame(SegMetaMagic, "segment metadata", raw)

# --- Streaming recovery scan & O(1) segment drop -----------------------------

proc iterRecords*(
    s: SegmentStore,
    segId: uint64,
    onRecord: proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].},
): Result[tuple[count: int, validBytes: int, truncatedTail: bool], CowError] =
  ## Sequentially scans segment `segId`, verifying CRC32 on every record.
  ## If a trailing record is torn or corrupted (power loss), shrinks the
  ## segment in place via `ftruncate` + `fsync` at `validBytes` and reports
  ## `truncatedTail = true`. Return `false` from `onRecord` to stop early.
  if s.raw.isNil:
    return err(cowErr(cowInvalidArg, "segment store is nil"))
  var count = 0
  var validBytes = 0
  var truncated = false

  withLock s.raw.lock:
    if s.raw.closed:
      return err(cowErr(cowClosed, "segment store is closed"))
    if s.raw.dir.len == 0:
      var hasSeg = false
      var buf: seq[byte]
      s.raw.ramData.withValue(segId, b):
        hasSeg = true
        buf = b[]
      if not hasSeg:
        return ok((0, 0, false))
      if buf.len < SegHeaderSize:
        s.raw.ramData[segId] = @[]
        setDatSizeLocked(s.raw, segId, 0'u64)
        return ok((0, 0, buf.len > 0))
      for i in 0 ..< 4:
        if buf[i] != SegDataMagic[i]:
          return err(cowErr(cowCorrupt, "bad segment data magic in segment " & $segId))
      if getU32LE(buf, 4) != SegFormatVersion:
        return err(cowErr(cowCorrupt, "unsupported segment data version in segment " & $segId))
      var pos = SegHeaderSize
      validBytes = SegHeaderSize
      while pos < buf.len:
        if pos + SegRecordHeaderSize > buf.len:
          truncated = true
          break
        let payloadLen = getU32LE(buf, pos)
        let storedCrc = getU32LE(buf, pos + 4)
        let endPos = pos + SegRecordHeaderSize + int(payloadLen)
        if endPos < pos or endPos > buf.len:
          truncated = true
          break
        var payload = newSeq[byte](int(payloadLen))
        if payloadLen > 0'u32:
          copyMem(addr payload[0], unsafeAddr buf[pos + SegRecordHeaderSize], int(payloadLen))
        if computeRecordCrc(payloadLen, payload) != storedCrc:
          truncated = true
          break
        let loc = SegmentLoc(segId: segId, offset: uint32(pos), len: payloadLen)
        inc count
        pos = endPos
        validBytes = pos
        if not onRecord(loc, payload):
          break
      if truncated:
        s.raw.ramData.withValue(segId, b):
          b[].setLen(validBytes)
        setDatSizeLocked(s.raw, segId, uint64(validBytes))
      return ok((count, validBytes, truncated))

    # Disk streaming scan (constant RAM — never loads whole segment file!)
    if s.raw.hasWriteFile and s.raw.writeSegId == segId:
      closeWriteLocked(s.raw)
    closeReadForSegLocked(s.raw, segId)
    let path = datPath(s.raw.dir, segId)
    if not fileExists(path):
      return ok((0, 0, false))
    try:
      let f = open(path, fmRead)
      var fileLen = int64(f.getFileSize())
      var hdr: array[SegHeaderSize, byte]
      if fileLen < SegHeaderSize:
        f.close()
        if fileLen > 0:
          truncated = true
          let tr = truncateFileInPlace(path, 0'i64, sync = true)
          if tr.isErr:
            return err(tr.error)
          setDatSizeLocked(s.raw, segId, 0'u64)
        return ok((0, 0, truncated))
      if f.readBuffer(addr hdr[0], SegHeaderSize) != SegHeaderSize:
        f.close()
        return err(cowErr(cowIo, "short header read in `" & path & "`"))
      for i in 0 ..< 4:
        if hdr[i] != SegDataMagic[i]:
          f.close()
          return err(cowErr(cowCorrupt, "bad segment data magic in `" & path & "`"))
      if getU32LE(hdr, 4) != SegFormatVersion:
        f.close()
        return err(cowErr(cowCorrupt, "unsupported segment data version in `" & path & "`"))
      var pos = int64(SegHeaderSize)
      validBytes = SegHeaderSize
      var recHdr: array[SegRecordHeaderSize, byte]
      var payloadBuf: seq[byte]
      while pos < fileLen:
        if pos + SegRecordHeaderSize > fileLen:
          truncated = true
          break
        if f.readBuffer(addr recHdr[0], SegRecordHeaderSize) != SegRecordHeaderSize:
          truncated = true
          break
        let payloadLen = getU32LE(recHdr, 0)
        let storedCrc = getU32LE(recHdr, 4)
        let endPos = pos + int64(SegRecordHeaderSize) + int64(payloadLen)
        if endPos < pos or endPos > fileLen:
          truncated = true
          break
        payloadBuf.setLen(int(payloadLen))
        if payloadLen > 0'u32:
          if f.readBuffer(addr payloadBuf[0], int(payloadLen)) != int(payloadLen):
            truncated = true
            break
        if computeRecordCrc(payloadLen, payloadBuf) != storedCrc:
          truncated = true
          break
        let loc = SegmentLoc(segId: segId, offset: uint32(pos), len: payloadLen)
        inc count
        pos = endPos
        validBytes = int(pos)
        if not onRecord(loc, payloadBuf):
          break
      f.close()
      if truncated:
        let tr = truncateFileInPlace(path, int64(validBytes), sync = true)
        if tr.isErr:
          return err(tr.error)
        setDatSizeLocked(s.raw, segId, uint64(validBytes))
      return ok((count, validBytes, truncated))
    except CatchableError as e:
      return err(cowErr(cowIo, "cannot scan segment `" & path & "`: " & e.msg))

proc dropSegment*(
    s: SegmentStore, segId: uint64, syncDir = false
): Result[void, CowError] =
  ## O(1) segment deletion: closes any open handles on `segId`, unlinks `.dat`
  ## and `.idx` files immediately, updates O(1) size accounting, and optionally
  ## calls `fsyncDir`.
  if s.raw.isNil:
    return err(cowErr(cowInvalidArg, "segment store is nil"))
  withLock s.raw.lock:
    if s.raw.closed:
      return err(cowErr(cowClosed, "segment store is closed"))
    setDatSizeLocked(s.raw, segId, 0'u64)
    setIdxSizeLocked(s.raw, segId, 0'u64)
    if s.raw.dir.len == 0:
      s.raw.ramData.del(segId)
      s.raw.ramIdx.del(segId)
      return ok()
    if s.raw.hasWriteFile and s.raw.writeSegId == segId:
      closeWriteLocked(s.raw)
    closeReadForSegLocked(s.raw, segId)
    let r1 = unlinkFileSafe(datPath(s.raw.dir, segId), syncDir = false)
    if r1.isErr:
      return r1
    let r2 = unlinkFileSafe(idxPath(s.raw.dir, segId), syncDir = false)
    if r2.isErr:
      return r2
    let r3 = unlinkFileSafe(idxTmpPath(s.raw.dir, segId), syncDir = false)
    if r3.isErr:
      return r3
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
  ## exercised cleanly in DST.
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
      # Append a half-written record claiming 64 bytes with only 12 bytes written.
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
          try:
            let f = open(dp, fmAppend)
            defer: f.close()
            discard f.writeBuffer(unsafeAddr torn[0], torn.len)
            f.flushFile()
          except CatchableError as e:
            return err(cowErr(cowIo, "cannot inject torn tail: " & e.msg))
    refreshSizesFromDiskLocked(s.raw)
    return ok()
