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

proc fixSnapCrc(raw: openArray[byte]): seq[byte] =
  if raw.len >= 4 and raw[0] == byte('C') and raw[1] == byte('S') and
      raw[2] == byte('N') and raw[3] == byte('P'):
    result = @raw
    if result.len < 20:
      result.setLen(20)
    putU32LE(result, 4, 1'u32)
    let c = crc32(result.toOpenArray(0, result.len - 5))
    putU32LE(result, result.len - 4, c)
  else:
    result = newSeq[byte](16 + raw.len + 4)
    result[0] = byte('C'); result[1] = byte('S'); result[2] = byte('N'); result[3] = byte('P')
    putU32LE(result, 4, 1'u32)
    putU64LE(result, 8, 1'u64)
    if raw.len > 0:
      copyMem(addr result[16], unsafeAddr raw[0], raw.len)
    let c = crc32(result.toOpenArray(0, result.len - 5))
    putU32LE(result, result.len - 4, c)

proc fixWalCrc(raw: openArray[byte]): seq[byte] =
  if raw.len >= 28 and raw[0] == byte('C') and raw[1] == byte('W') and
      raw[2] == byte('A') and raw[3] == byte('L'):
    result = @raw
    var pos = 0
    while pos + 28 <= result.len:
      if result[pos] != byte('C') or result[pos + 1] != byte('W') or
          result[pos + 2] != byte('A') or result[pos + 3] != byte('L'):
        break
      putU32LE(result, pos + 4, 1'u32)
      let payLen = uint32(result[pos + 16]) or (uint32(result[pos + 17]) shl 8) or
                   (uint32(result[pos + 18]) shl 16) or (uint32(result[pos + 19]) shl 24)
      let avail = uint64(result.len - (pos + 28))
      let clampedPay = uint32(min(uint64(payLen), avail))
      putU32LE(result, pos + 16, clampedPay)
      let hCrc = crc32(result.toOpenArray(pos, pos + 19))
      putU32LE(result, pos + 20, hCrc)
      var fCrc = crc32Update(0'u32, result.toOpenArray(pos, pos + 23))
      if clampedPay > 0'u32:
        fCrc = crc32Update(fCrc, result.toOpenArray(pos + 28, pos + 28 + int(clampedPay) - 1))
      putU32LE(result, pos + 24, fCrc)
      pos += 28 + int(clampedPay)
  else:
    result = newSeq[byte](28 + raw.len)
    result[0] = byte('C'); result[1] = byte('W'); result[2] = byte('A'); result[3] = byte('L')
    putU32LE(result, 4, 1'u32)
    putU64LE(result, 8, 1'u64)
    putU32LE(result, 16, uint32(raw.len))
    if raw.len > 0:
      copyMem(addr result[28], unsafeAddr raw[0], raw.len)
    let hCrc = crc32(result.toOpenArray(0, 19))
    putU32LE(result, 20, hCrc)
    var fCrc = crc32Update(0'u32, result.toOpenArray(0, 23))
    if raw.len > 0:
      fCrc = crc32Update(fCrc, result.toOpenArray(28, 28 + raw.len - 1))
    putU32LE(result, 24, fCrc)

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
    let vRes = openVolume(fuzzDir, maxBytes = 256 * 1024, maxKeys = 512)
    if vRes.isOk:
      let v = vRes.value
      defer: v.close()
      for k in v.keys():
        doAssert v.readBytes(k).isOk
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
