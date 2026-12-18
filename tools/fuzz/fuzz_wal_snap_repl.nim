## LLVM libFuzzer target: Volume WAL, Snapshot, Replication, and Disk Recovery.
## Exercises untouched raw inputs, CRC32-fixed CSNP snapshots, CRC32-fixed CWAL
## streams, and two-file on-disk `openVolume` recovery under quota limits.

import std/os
import cow

proc NimMain() {.importc.}
proc cAbort() {.importc: "abort", header: "<stdlib.h>".}
var inited = false
var fuzzDir = ""

func putU32LE(b: var seq[byte], off: int, v: uint32) {.inline.} =
  b[off] = byte(v and 0xFF'u32)
  b[off + 1] = byte((v shr 8) and 0xFF'u32)
  b[off + 2] = byte((v shr 16) and 0xFF'u32)
  b[off + 3] = byte((v shr 24) and 0xFF'u32)

func putU64LE(b: var seq[byte], off: int, v: uint64) {.inline.} =
  for i in 0 ..< 8:
    b[off + i] = byte((v shr (i * 8)) and 0xFF'u64)

const
  WalHdr = 40      # [magic][ver][flags][lineage][seq][payLen][hdrCrc][frameCrc]
  WalHdrCrcAt = 32 # header CRC covers bytes 0 ..< 32
  WalFrameCrcAt = 36 # frame CRC covers bytes 0 ..< 32 and the payload
  SnapHdr = 32     # [magic][ver][flags][lineage][lastSeq][hdrCrc]
  SnapHdrCrcAt = 28
  SnapMin = SnapHdr + 12
  FuzzLineage = 1'u64

proc fixSnapCrc(raw: openArray[byte]): seq[byte] =
  ## Makes `raw` a format v1 snapshot with correct header and file CRCs.
  if raw.len >= 4 and raw[0] == byte('C') and raw[1] == byte('S') and
      raw[2] == byte('N') and raw[3] == byte('P'):
    result = @raw
    if result.len < SnapMin:
      result.setLen(SnapMin)
  else:
    result = newSeq[byte](SnapHdr + raw.len + 4)
    result[0] = byte('C'); result[1] = byte('S'); result[2] = byte('N'); result[3] = byte('P')
    putU64LE(result, 12, FuzzLineage)
    putU64LE(result, 20, 1'u64)
    if raw.len > 0:
      copyMem(addr result[SnapHdr], unsafeAddr raw[0], raw.len)
  putU32LE(result, 4, 1'u32)
  putU32LE(result, 8, 0'u32)
  putU32LE(result, SnapHdrCrcAt, crc32(result.toOpenArray(0, SnapHdrCrcAt - 1)))
  # The footer CRC covers the header fields and the body, not the header CRC.
  var c = crc32Update(0xFFFFFFFF'u32, result.toOpenArray(0, SnapHdrCrcAt - 1))
  if result.len - 4 > SnapHdr:
    c = crc32Update(c, result.toOpenArray(SnapHdr, result.len - 5))
  putU32LE(result, result.len - 4, not c)

proc sealFrame(b: var seq[byte], pos: int, payLen: uint32) =
  putU32LE(b, pos + 4, 1'u32)
  putU32LE(b, pos + 8, 0'u32)
  putU64LE(b, pos + 12, FuzzLineage)
  putU32LE(b, pos + 28, payLen)
  putU32LE(b, pos + WalHdrCrcAt, crc32(b.toOpenArray(pos, pos + WalHdrCrcAt - 1)))
  # The frame CRC covers the header fields and the payload, not the header CRC.
  var c = crc32Update(0xFFFFFFFF'u32, b.toOpenArray(pos, pos + WalHdrCrcAt - 1))
  if payLen > 0'u32:
    c = crc32Update(c, b.toOpenArray(pos + WalHdr, pos + WalHdr + int(payLen) - 1))
  putU32LE(b, pos + WalFrameCrcAt, not c)

proc fixWalCrc(raw: openArray[byte]): seq[byte] =
  ## Makes `raw` a stream of format v1 frames with correct header and frame
  ## CRCs, so the fuzzer reaches the op decoder and the apply paths.
  if raw.len >= WalHdr and raw[0] == byte('C') and raw[1] == byte('W') and
      raw[2] == byte('A') and raw[3] == byte('L'):
    result = @raw
    var pos = 0
    while pos + WalHdr <= result.len:
      if result[pos] != byte('C') or result[pos + 1] != byte('W') or
          result[pos + 2] != byte('A') or result[pos + 3] != byte('L'):
        break
      let payLen = uint32(result[pos + 28]) or (uint32(result[pos + 29]) shl 8) or
                   (uint32(result[pos + 30]) shl 16) or (uint32(result[pos + 31]) shl 24)
      let avail = uint64(result.len - (pos + WalHdr))
      let clampedPay = uint32(min(uint64(payLen), avail))
      sealFrame(result, pos, clampedPay)
      pos += WalHdr + int(clampedPay)
  else:
    result = newSeq[byte](WalHdr + raw.len)
    result[0] = byte('C'); result[1] = byte('W'); result[2] = byte('A'); result[3] = byte('L')
    putU64LE(result, 20, 1'u64)
    if raw.len > 0:
      copyMem(addr result[WalHdr], unsafeAddr raw[0], raw.len)
    sealFrame(result, 0, uint32(raw.len))

proc writeRawBytes(path: string, data: openArray[byte]) =
  var s = newString(data.len)
  if data.len > 0:
    copyMem(addr s[0], unsafeAddr data[0], data.len)
  writeFile(path, s)

proc runOne(raw: openArray[byte]) =
  if raw.len == 0:
    return
  let mode = raw[0] and 3'u8
  let body = if raw.len > 1: @(raw.toOpenArray(1, raw.len - 1)) else: newSeq[byte]()

  case mode
  of 0'u8:
    let v = openVolume(maxBytes = 256 * 1024, maxKeys = 512).get()
    defer: v.close()
    discard v.applySnapshot(body)
    discard v.applyFrames(body)
    discard v.applyFrames(body, stopAtSeq = 1'u64)
  of 1'u8:
    let img = fixSnapCrc(body)
    let v = openVolume(maxBytes = 256 * 1024, maxKeys = 512).get()
    defer: v.close()
    let r = v.applySnapshot(img, allowRollback = true)
    if r.isOk:
      for k in v.keys():
        doAssert v.readBytes(k).isOk
      doAssert v.exportSnapshot().isOk
  of 2'u8:
    let stream = fixWalCrc(body)
    let v = openVolume(maxBytes = 256 * 1024, maxKeys = 512).get()
    defer: v.close()
    let r = v.applyFrames(stream)
    if r.isOk:
      for k in v.keys():
        doAssert v.readBytes(k).isOk
      discard v.exportFrames()
      if v.save().isOk:
        discard v.exportSnapshot()
  else:
    if body.len < 2:
      return
    let split = int(uint16(body[0]) or (uint16(body[1]) shl 8))
    let restLen = body.len - 2
    let cut = min(split, restLen)
    let snapPart = if cut > 0: @(body.toOpenArray(2, 2 + cut - 1)) else: newSeq[byte]()
    let walPart = if cut < restLen: @(body.toOpenArray(2 + cut, body.len - 1)) else: newSeq[byte]()
    let snapPath = fuzzDir / "snapshot.cow"
    let walPath = fuzzDir / "wal.cow"
    if fileExists(snapPath): removeFile(snapPath)
    if fileExists(walPath): removeFile(walPath)
    let fixFlags = raw[0] shr 2
    if snapPart.len > 0:
      if (fixFlags and 1'u8) != 0'u8:
        writeRawBytes(snapPath, fixSnapCrc(snapPart))
      else:
        writeRawBytes(snapPath, snapPart)
    if walPart.len > 0:
      if (fixFlags and 2'u8) != 0'u8:
        writeRawBytes(walPath, fixWalCrc(walPart))
      else:
        writeRawBytes(walPath, walPart)
    # A read-only open must change no byte, scrub cleanly, and see the same
    # state as the read-write open that follows (which may repair the tail).
    proc fileOrEmpty(p: string): string =
      if fileExists(p): readFile(p) else: "<absent>"
    let snapBefore = fileOrEmpty(snapPath)
    let walBefore = fileOrEmpty(walPath)
    var roOk = false
    var roState: seq[(string, seq[byte])]
    var roSeq = 0'u64
    block readOnlyPass:
      let roRes = openVolume(fuzzDir, maxBytes = 256 * 1024, maxKeys = 512, readOnly = true)
      if roRes.isOk:
        let ro = roRes.value
        roOk = true
        roSeq = ro.stats().writtenFrameSeq
        for k in ro.keys():
          roState.add((k, ro.readBytes(k).get()))
        let vr = ro.verify()
        if vr.isErr:
          stderr.writeLine("verify failed on a read-only open that succeeded: " & $vr.error)
          cAbort()
        discard ro.exportFrames()
        discard ro.exportSnapshot()
        ro.close()
    if fileOrEmpty(snapPath) != snapBefore or fileOrEmpty(walPath) != walBefore:
      stderr.writeLine("read-only open changed snapshot.cow or wal.cow")
      cAbort()
    let vRes = openVolume(fuzzDir, maxBytes = 256 * 1024, maxKeys = 512)
    if vRes.isOk != roOk:
      stderr.writeLine("read-only and read-write opens disagree: ro=" & $roOk & " rw=" & $vRes.isOk)
      cAbort()
    if vRes.isOk:
      let v = vRes.value
      defer: v.close()
      var rwState: seq[(string, seq[byte])]
      for k in v.keys():
        let b = v.readBytes(k)
        doAssert b.isOk
        rwState.add((k, b.value))
      if rwState != roState or v.stats().writtenFrameSeq != roSeq:
        stderr.writeLine("read-only and read-write opens recovered different states")
        cAbort()
      discard v.exportFrames()
      discard v.exportSnapshot()

proc LLVMFuzzerTestOneInput(data: ptr UncheckedArray[byte], size: csize_t): cint {.exportc, cdecl.} =
  if not inited:
    inited = true
    NimMain()
    let base = getEnv("COW_FUZZ_WORKDIR", getTempDir() / "nimcow_fuzz")
    fuzzDir = base / "work_wal" / ("run_" & $getCurrentProcessId())
    createDir(fuzzDir)
  try:
    if size > 0:
      runOne(toOpenArray(data, 0, int(size) - 1))
  except CatchableError as e:
    stderr.writeLine("UNHANDLED CatchableError: " & e.msg)
    cAbort()
  except Defect as d:
    stderr.writeLine("UNHANDLED Defect: " & d.msg)
    cAbort()
  0
