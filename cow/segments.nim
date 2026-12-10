## Append-only CRC32-framed segmented blob store (`cow/segments.nim`).
##
## Explicit cold-data storage primitive for `nim-cow` (ADR 0014 / ADR 0015):
## * Stores large cold payloads (e.g. 30 GiB+ message archives) in sequential
##   CRC32-framed segment files (`seg_<016x>.dat`) without loading payloads into
##   RAM.
## * Supports atomic immutable per-segment sidecar indexes (`seg_<016x>.idx`)
##   so indexing remains strictly bounded in RAM via an application-owned LRU
##   cache (`logkv` separation).
## * O(1) space reclamation via `dropSegment(segId)` (`unlink`), zero `VACUUM`,
##   strictly bounded open FD count (`<= 9` FDs regardless of segment count).
## * Runs identically on a real directory (`dir != ""`) or a virtual in-RAM disk
##   (`dir == ""`) with deterministic `crash(corruptTail = true)` torn-tail DST.

{.push raises: [].}

import std/[algorithm, atomics, locks, os, strutils, tables, typetraits]
when defined(posix):
  import std/posix
elif defined(windows):
  import std/widestrs
import results
import ./crc32

export results

const
  SegDataMagic* = [byte('C'), byte('S'), byte('E'), byte('G')]
  SegIdxMagic* = [byte('C'), byte('I'), byte('D'), byte('X')]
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
    lock: Lock
    handleRefs: Atomic[int]
    closed: bool
    # Disk mode handles (bounded FDs!)
    writeSegId: uint64
    hasWriteFile: bool
    writeFile: File
    writeSize: uint64
    readFds: seq[ReadFdEntry] # Tiny LRU capped at MaxOpenReadFds
    # RAM virtual-disk mode buffers (`dir == ""`)
    ramData: Table[uint64, seq[byte]]
    ramIdx: Table[uint64, seq[byte]]
    # Stats
    crashesSimulated: uint64
    bitRotDetected: uint64

  SegmentStore* = object
    ## Copyable, thread-safe handle to a segmented append-only blob store.
    raw: ptr SegmentStoreState

static:
  doAssert supportsCopyMem(SegmentLoc)
  doAssert sizeof(SegmentLoc) == 16

when defined(windows):
  proc cCommit(fd: cint): cint {.importc: "_commit", header: "<io.h>".}
  proc winMoveFileExW(
      lpExistingFileName, lpNewFileName: WideCString, dwFlags: uint32
  ): int32 {.importc: "MoveFileExW", stdcall, dynlib: "kernel32".}

  const
    MoveFileReplaceExisting = 0x1'u32
    MoveFileWriteThrough = 0x8'u32
else:
  proc cRename(oldname, newname: cstring): cint {.importc: "rename", header: "<stdio.h>".}
  proc cTruncate(path: cstring, length: Off): cint {.importc: "truncate", header: "<unistd.h>".}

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

proc syncFileHandle(f: File) =
  try:
    f.flushFile()
    when defined(posix):
      discard posix.fsync(f.getFileHandle())
    elif defined(windows):
      discard cCommit(cint(f.getFileHandle()))
  except IOError:
    discard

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
    raw.ramData.clear()
    raw.ramIdx.clear()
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
): Result[SegmentStore, string] =
  ## Opens a segmented append-only blob store on `dir` (or in RAM when `dir == ""`).
  if dir.len > 0:
    try:
      if deleteData and dirExists(dir):
        removeDir(dir)
      if not dirExists(dir):
        if createDir:
          os.createDir(dir)
        else:
          return err("segment directory does not exist: `" & dir & "`")
      # Clean up leftover `.idx.tmp` files from any prior crash.
      for kind, path in walkDir(dir):
        if kind == pcFile and path.endsWith(".idx.tmp"):
          try:
            removeFile(path)
          except CatchableError:
            discard
    except CatchableError as e:
      return err("cannot prepare segment directory `" & dir & "`: " & e.msg)

  let raw = createShared(SegmentStoreState)
  raw.dir = dir
  raw.handleRefs.store(1, moRelaxed)
  initLock(raw.lock)
  ok(SegmentStore(raw: raw))

proc close*(s: SegmentStore) =
  if s.raw.isNil:
    return
  withLock s.raw.lock:
    if s.raw.closed:
      return
    s.raw.closed = true
    closeAllFdsLocked(s.raw)

proc ensureWriteOpenLocked(st: ptr SegmentStoreState, segId: uint64): Result[void, string] =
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
          return err("short header write to `" & path & "`")
        f.flushFile()
        st.writeSize = uint64(SegHeaderSize)
      else:
        f.setFilePos(int64(sz))
        st.writeSize = sz
    else:
      f = open(path, fmReadWrite)
      let hdr = makeDataHeader()
      if f.writeBuffer(unsafeAddr hdr[0], hdr.len) != hdr.len:
        f.close()
        return err("short header write to `" & path & "`")
      f.flushFile()
      st.writeSize = uint64(SegHeaderSize)
    st.writeFile = f
    st.writeSegId = segId
    st.hasWriteFile = true
    ok()
  except CatchableError as e:
    err("cannot open segment `" & path & "` for append: " & e.msg)

proc append*(
    s: SegmentStore, segId: uint64, data: openArray[byte], sync = false
): Result[SegmentLoc, string] =
  ## Appends one CRC32-framed record to segment `segId` and returns its 16-byte
  ## `SegmentLoc`.
  if s.raw.isNil:
    return err("segment store is nil")
  when sizeof(int) > 4:
    if data.len > int(high(uint32)) - SegRecordHeaderSize:
      return err("record exceeds maximum 4GB segment limit")
  withLock s.raw.lock:
    if s.raw.closed:
      return err("segment store is closed")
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
      s.raw.ramData.withValue(segId, buf):
        curLen = buf[].len
        if uint64(curLen) + uint64(SegRecordHeaderSize) + uint64(data.len) > uint64(high(uint32)):
          return err("segment exceeds 4GB limit; rotate to a new segment")
        off = uint32(curLen)
        let nextLen = curLen + SegRecordHeaderSize + data.len
        buf[].setLen(nextLen)
        copyMem(addr buf[][curLen], unsafeAddr recHdr[0], SegRecordHeaderSize)
        if data.len > 0:
          copyMem(addr buf[][curLen + SegRecordHeaderSize], unsafeAddr data[0], data.len)
      return ok(SegmentLoc(segId: segId, offset: off, len: payloadLen))

    let oRes = ensureWriteOpenLocked(s.raw, segId)
    if oRes.isErr:
      return err(oRes.error)
    if s.raw.writeSize + uint64(SegRecordHeaderSize) + uint64(data.len) > uint64(high(uint32)):
      return err("segment exceeds 4GB limit; rotate to a new segment")
    let off = uint32(s.raw.writeSize)
    try:
      if s.raw.writeFile.writeBuffer(unsafeAddr recHdr[0], SegRecordHeaderSize) != SegRecordHeaderSize:
        return err("short record header write")
      if data.len > 0:
        if s.raw.writeFile.writeBuffer(unsafeAddr data[0], data.len) != data.len:
          return err("short record payload write")
      if sync:
        syncFileHandle(s.raw.writeFile)
      else:
        s.raw.writeFile.flushFile()
      s.raw.writeSize += uint64(SegRecordHeaderSize + data.len)
      return ok(SegmentLoc(segId: segId, offset: off, len: payloadLen))
    except CatchableError as e:
      return err("segment append failed: " & e.msg)

proc syncSegment*(s: SegmentStore, segId: uint64): Result[void, string] =
  ## Flushes & fsyncs the active write handle if open on `segId`.
  if s.raw.isNil:
    return err("segment store is nil")
  withLock s.raw.lock:
    if s.raw.closed:
      return err("segment store is closed")
    if s.raw.dir.len > 0 and s.raw.hasWriteFile and s.raw.writeSegId == segId:
      syncFileHandle(s.raw.writeFile)
    return ok()

proc getReadFdLocked(
    st: ptr SegmentStoreState, segId: uint64
): Result[int, string] =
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
      return err("cannot open segment `" & path & "` for read")
    st.readFds.add(ReadFdEntry(segId: segId, fd: fd))
    ok(st.readFds.len - 1)
  else:
    try:
      let f = open(path, fmRead)
      st.readFds.add(ReadFdEntry(segId: segId, file: f))
      ok(st.readFds.len - 1)
    except CatchableError as e:
      err("cannot open segment `" & path & "` for read: " & e.msg)

proc read*(
    s: SegmentStore, loc: SegmentLoc, verifyCrc = true
): Result[seq[byte], string] =
  ## Reads a single record at `loc` via `pread` (zero full-segment RAM load)
  ## and verifies its CRC32 checksum.
  if s.raw.isNil:
    return err("segment store is nil")
  if loc.offset < uint32(SegHeaderSize):
    return err("invalid segment offset")
  let totalNeed = SegRecordHeaderSize + int(loc.len)
  var rawRec = newSeq[byte](totalNeed)

  withLock s.raw.lock:
    if s.raw.closed:
      return err("segment store is closed")
    if s.raw.dir.len == 0:
      var found = false
      s.raw.ramData.withValue(loc.segId, buf):
        found = true
        let off = int(loc.offset)
        if off + totalNeed > buf[].len:
          return err("record out of segment bounds")
        copyMem(addr rawRec[0], unsafeAddr buf[][off], totalNeed)
      if not found:
        return err("segment not found: " & $loc.segId)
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
            return err("short pread on segment " & $loc.segId)
          got += int(n)
      else:
        try:
          entry.file.setFilePos(int64(loc.offset))
          let got = entry.file.readBuffer(addr rawRec[0], totalNeed)
          if got != totalNeed:
            return err("short read on segment " & $loc.segId)
        except CatchableError as e:
          return err("segment read failed: " & e.msg)

  let storedLen = getU32LE(rawRec, 0)
  let storedCrc = getU32LE(rawRec, 4)
  if storedLen != loc.len:
    return err("segment record length mismatch")
  var payload = newSeq[byte](int(loc.len))
  if loc.len > 0'u32:
    copyMem(addr payload[0], addr rawRec[SegRecordHeaderSize], int(loc.len))
  if verifyCrc:
    let actualCrc = computeRecordCrc(storedLen, payload)
    if actualCrc != storedCrc:
      withLock s.raw.lock:
        inc s.raw.bitRotDetected
      return err("segment checksum mismatch (bit-rot detected)")
  ok(payload)

proc encodeIdxFrame(idxData: openArray[byte]): seq[byte] =
  result = newSeq[byte](SegHeaderSize + idxData.len + 4)
  for i in 0 ..< 4:
    result[i] = SegIdxMagic[i]
  putU32LE(result, 4, SegFormatVersion)
  if idxData.len > 0:
    copyMem(addr result[SegHeaderSize], unsafeAddr idxData[0], idxData.len)
  let crc = crc32(result.toOpenArray(0, SegHeaderSize + idxData.len - 1))
  putU32LE(result, SegHeaderSize + idxData.len, crc)

proc decodeIdxFrame(raw: openArray[byte]): Result[seq[byte], string] =
  if raw.len < SegHeaderSize + 4:
    return err("segment index truncated")
  for i in 0 ..< 4:
    if raw[i] != SegIdxMagic[i]:
      return err("bad segment index magic")
  if getU32LE(raw, 4) != SegFormatVersion:
    return err("unsupported segment index version")
  let bodyLen = raw.len - SegHeaderSize - 4
  let expectedCrc = getU32LE(raw, SegHeaderSize + bodyLen)
  let actualCrc = crc32(raw.toOpenArray(0, SegHeaderSize + bodyLen - 1))
  if actualCrc != expectedCrc:
    return err("segment index checksum mismatch")
  var body = newSeq[byte](bodyLen)
  if bodyLen > 0:
    copyMem(addr body[0], unsafeAddr raw[SegHeaderSize], bodyLen)
  ok(body)

proc writeAtomicFile(
    tmpPath, finalPath: string, data: openArray[byte], sync: bool
): Result[void, string] =
  try:
    let f = open(tmpPath, fmWrite)
    defer: f.close()
    if data.len > 0:
      if f.writeBuffer(unsafeAddr data[0], data.len) != data.len:
        return err("short write to `" & tmpPath & "`")
    if sync:
      syncFileHandle(f)
    else:
      f.flushFile()
  except CatchableError as e:
    return err("cannot write `" & tmpPath & "`: " & e.msg)
  when defined(windows):
    let wTmp = newWideCString(tmpPath)
    let wDst = newWideCString(finalPath)
    if winMoveFileExW(wTmp, wDst, MoveFileReplaceExisting or MoveFileWriteThrough) == 0:
      return err("cannot atomically replace `" & finalPath & "`")
    ok()
  else:
    if cRename(tmpPath.cstring, finalPath.cstring) != 0:
      return err("cannot atomically rename `" & tmpPath & "` to `" & finalPath & "`")
    ok()

proc sealIndex*(
    s: SegmentStore, segId: uint64, idxData: openArray[byte], sync = true
): Result[void, string] =
  ## Seals segment `segId` by closing its write handle (after fsync if `sync`)
  ## and atomically writing its CRC32-protected `.idx` sidecar.
  if s.raw.isNil:
    return err("segment store is nil")
  let framed = encodeIdxFrame(idxData)
  withLock s.raw.lock:
    if s.raw.closed:
      return err("segment store is closed")
    if s.raw.dir.len == 0:
      s.raw.ramIdx[segId] = framed
      return ok()
    if s.raw.hasWriteFile and s.raw.writeSegId == segId:
      if sync:
        syncFileHandle(s.raw.writeFile)
      closeWriteLocked(s.raw)
    return writeAtomicFile(idxTmpPath(s.raw.dir, segId), idxPath(s.raw.dir, segId), framed, sync)

proc hasIndex*(s: SegmentStore, segId: uint64): bool =
  if s.raw.isNil:
    return false
  withLock s.raw.lock:
    if s.raw.closed:
      return false
    if s.raw.dir.len == 0:
      return segId in s.raw.ramIdx
    return fileExists(idxPath(s.raw.dir, segId))

proc readIndex*(s: SegmentStore, segId: uint64): Result[seq[byte], string] =
  ## Reads and verifies the CRC32 `.idx` sidecar for `segId`.
  if s.raw.isNil:
    return err("segment store is nil")
  var raw: seq[byte]
  withLock s.raw.lock:
    if s.raw.closed:
      return err("segment store is closed")
    if s.raw.dir.len == 0:
      var found = false
      s.raw.ramIdx.withValue(segId, buf):
        found = true
        raw = buf[]
      if not found:
        return err("segment index not found: " & $segId)
    else:
      let path = idxPath(s.raw.dir, segId)
      if not fileExists(path):
        return err("segment index not found: " & $segId)
      try:
        let f = open(path, fmRead)
        defer: f.close()
        let sz = int(f.getFileSize())
        raw = newSeq[byte](sz)
        if sz > 0:
          let got = f.readBuffer(addr raw[0], sz)
          raw.setLen(got)
      except CatchableError as e:
        return err("cannot read segment index `" & path & "`: " & e.msg)
  decodeIdxFrame(raw)

proc iterRecords*(
    s: SegmentStore,
    segId: uint64,
    onRecord: proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].},
): Result[tuple[count: int, validBytes: int, truncatedTail: bool], string] =
  ## Sequentially scans segment `segId`, verifying CRC32 on every record.
  ## If a trailing record is torn or corrupted (power loss), truncates the
  ## segment cleanly at `validBytes` and reports `truncatedTail = true`.
  ## Return `false` from `onRecord` to stop early.
  if s.raw.isNil:
    return err("segment store is nil")
  var count = 0
  var validBytes = 0
  var truncated = false

  withLock s.raw.lock:
    if s.raw.closed:
      return err("segment store is closed")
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
        return ok((0, 0, buf.len > 0))
      for i in 0 ..< 4:
        if buf[i] != SegDataMagic[i]:
          return err("bad segment data magic in segment " & $segId)
      if getU32LE(buf, 4) != SegFormatVersion:
        return err("unsupported segment data version in segment " & $segId)
      var pos = SegHeaderSize
      validBytes = SegHeaderSize
      while pos < buf.len:
        if pos + SegRecordHeaderSize > buf.len:
          truncated = true
          break
        let payloadLen = getU32LE(buf, pos)
        let storedCrc = getU32LE(buf, pos + 4)
        let endPos = pos + SegRecordHeaderSize + int(payloadLen)
        if endPos > buf.len:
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
          when defined(posix):
            discard cTruncate(path.cstring, 0)
        return ok((0, 0, truncated))
      if f.readBuffer(addr hdr[0], SegHeaderSize) != SegHeaderSize:
        f.close()
        return err("short header read in `" & path & "`")
      for i in 0 ..< 4:
        if hdr[i] != SegDataMagic[i]:
          f.close()
          return err("bad segment data magic in `" & path & "`")
      if getU32LE(hdr, 4) != SegFormatVersion:
        f.close()
        return err("unsupported segment data version in `" & path & "`")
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
        if endPos > fileLen:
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
        when defined(posix):
          if cTruncate(path.cstring, Off(validBytes)) != 0:
            return err("failed to truncate torn segment `" & path & "`")
        else:
          # Rewrite valid prefix on non-POSIX
          let rf = open(path, fmRead)
          var kept = newSeq[byte](validBytes)
          if validBytes > 0:
            discard rf.readBuffer(addr kept[0], validBytes)
          rf.close()
          let wf = open(path, fmWrite)
          if validBytes > 0:
            discard wf.writeBuffer(addr kept[0], validBytes)
          syncFileHandle(wf)
          wf.close()
      return ok((count, validBytes, truncated))
    except CatchableError as e:
      return err("cannot scan segment `" & path & "`: " & e.msg)

proc dropSegment*(s: SegmentStore, segId: uint64): Result[void, string] =
  ## O(1) segment deletion: closes any open handles on `segId` and unlinks both
  ## `.dat` and `.idx` files immediately.
  if s.raw.isNil:
    return err("segment store is nil")
  withLock s.raw.lock:
    if s.raw.closed:
      return err("segment store is closed")
    if s.raw.dir.len == 0:
      s.raw.ramData.del(segId)
      s.raw.ramIdx.del(segId)
      return ok()
    if s.raw.hasWriteFile and s.raw.writeSegId == segId:
      closeWriteLocked(s.raw)
    closeReadForSegLocked(s.raw, segId)
    try:
      let dp = datPath(s.raw.dir, segId)
      if fileExists(dp):
        removeFile(dp)
      let ip = idxPath(s.raw.dir, segId)
      if fileExists(ip):
        removeFile(ip)
      let tp = idxTmpPath(s.raw.dir, segId)
      if fileExists(tp):
        removeFile(tp)
      return ok()
    except CatchableError as e:
      return err("failed to drop segment " & $segId & ": " & e.msg)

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
  ## Total bytes (`.dat` + `.idx`) currently occupied by `segId`.
  if s.raw.isNil:
    return 0'u64
  withLock s.raw.lock:
    if s.raw.closed:
      return 0'u64
    if s.raw.dir.len == 0:
      var tot = 0'u64
      s.raw.ramData.withValue(segId, b):
        tot += uint64(b[].len)
      s.raw.ramIdx.withValue(segId, b):
        tot += uint64(b[].len)
      return tot
    var tot = 0'u64
    try:
      let dp = datPath(s.raw.dir, segId)
      if fileExists(dp):
        tot += uint64(getFileSize(dp))
      let ip = idxPath(s.raw.dir, segId)
      if fileExists(ip):
        tot += uint64(getFileSize(ip))
    except CatchableError:
      discard
    return tot

proc totalBytes*(s: SegmentStore): uint64 =
  ## Total bytes across all `.dat` and `.idx` files in the store.
  for id in s.listSegments():
    result += s.segmentBytes(id)

proc crash*(
    s: SegmentStore, corruptSegId: uint64 = 0'u64, corruptTail = false
): Result[void, string] =
  ## Deterministic power-loss fault injection: closes open handles and
  ## optionally appends a torn partial record frame to `corruptSegId` (or the
  ## latest segment when `corruptSegId == 0`) so `iterRecords` recovery is
  ## exercised cleanly in DST.
  if s.raw.isNil:
    return err("segment store is nil")
  var targetId = corruptSegId
  if corruptTail and targetId == 0'u64:
    let segs = s.listSegments()
    if segs.len > 0:
      targetId = segs[^1]
  withLock s.raw.lock:
    if s.raw.closed:
      return err("segment store is closed")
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
            return err("cannot inject torn tail: " & e.msg)
    return ok()
