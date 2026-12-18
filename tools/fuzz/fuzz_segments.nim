## LLVM libFuzzer target: SegmentStore `.dat`, `.idx`, `.meta`, and `.drop`
## parsing and recovery (raw, CRC32-punched, split, and byte-mutated inputs).

import std/[os, strutils]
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

proc writeRawBytes(path: string, data: openArray[byte]) =
  var s = newString(data.len)
  if data.len > 0:
    copyMem(addr s[0], unsafeAddr data[0], data.len)
  writeFile(path, s)

proc buildHeaderSlot(inc: uint64, tailTruncCount: uint32): seq[byte] =
  ## One `CSEG` header slot: [magic][version 1][incarnation][tailTruncCount][CRC of 0..19].
  result = newSeq[byte](24)
  result[0] = byte('C'); result[1] = byte('S'); result[2] = byte('E'); result[3] = byte('G')
  putU32LE(result, 4, 1'u32)
  putU64LE(result, 8, inc)
  putU32LE(result, 16, tailTruncCount)
  putU32LE(result, 20, crc32(result.toOpenArray(0, 19)))

proc buildValidDat(raw: openArray[byte], tailTruncCount = 0'u32, tornSlot = -1): seq[byte] =
  ## A `.dat` file with two header slots and `CREC` records
  ## ([magic][len][truncGen][CRC of 0..11][CRC of len and payload]) from `raw`.
  ## The repair slot of `tailTruncCount` holds it, and the other slot holds the
  ## count before it (both hold `0` for a new file). `tornSlot` damages a slot.
  let cur = buildHeaderSlot(777'u64, tailTruncCount)
  let prev = buildHeaderSlot(777'u64, if tailTruncCount > 0'u32: tailTruncCount - 1'u32 else: 0'u32)
  let curIdx = int(tailTruncCount and 1'u32)
  result = if curIdx == 0: cur & prev else: prev & cur
  if tornSlot in 0 .. 1:
    result[tornSlot * 24 + 9] = result[tornSlot * 24 + 9] xor 0x21'u8
  var pos = 0
  while pos < raw.len:
    let tag = raw[pos]
    inc pos
    if (tag and 0x80'u8) != 0'u8:
      if pos < raw.len:
        result.add(raw.toOpenArray(pos, raw.len - 1))
      break
    let wantLen = int(tag and 0x3F'u8)
    let take = min(wantLen, raw.len - pos)
    let recOff = result.len
    result.setLen(recOff + 20 + take)
    result[recOff] = byte('C'); result[recOff + 1] = byte('R')
    result[recOff + 2] = byte('E'); result[recOff + 3] = byte('C')
    putU32LE(result, recOff + 4, uint32(take))
    # Bit 6 of the tag writes a record of an older tail repair.
    let truncGen = if (tag and 0x40'u8) != 0'u8 and tailTruncCount > 0'u32: tailTruncCount - 1'u32 else: tailTruncCount
    putU32LE(result, recOff + 8, truncGen)
    putU32LE(result, recOff + 12, crc32(result.toOpenArray(recOff, recOff + 11)))
    if take > 0:
      copyMem(addr result[recOff + 20], unsafeAddr raw[pos], take)
    # The payload CRC covers the 4-byte length and the payload.
    putU32LE(result, recOff + 16, crc32(result[recOff + 4 .. recOff + 7] & result[recOff + 20 ..< recOff + 20 + take]))
    pos += take

proc buildTagged(magic: array[4, byte], body: openArray[byte]): seq[byte] =
  ## `CMET` frame: [magic][version 1][body][CRC].
  result = newSeq[byte](8 + body.len + 4)
  for i in 0 ..< 4: result[i] = magic[i]
  putU32LE(result, 4, 1'u32)
  if body.len > 0:
    copyMem(addr result[8], unsafeAddr body[0], body.len)
  let c = crc32(result.toOpenArray(0, result.len - 5))
  putU32LE(result, result.len - 4, c)

proc buildIdx(body: openArray[byte], datSize: int, tailTruncCount = 0'u32): seq[byte] =
  ## `CIDX` frame bound to the `.dat` that `buildValidDat` makes:
  ## [magic][version 1][datIncarnation][datSize][datTailTruncCount][body][CRC].
  result = newSeq[byte](28 + body.len + 4)
  result[0] = byte('C'); result[1] = byte('I'); result[2] = byte('D'); result[3] = byte('X')
  putU32LE(result, 4, 1'u32)
  putU64LE(result, 8, 777'u64)
  putU64LE(result, 16, uint64(datSize))
  putU32LE(result, 24, tailTruncCount)
  if body.len > 0:
    copyMem(addr result[28], unsafeAddr body[0], body.len)
  let c = crc32(result.toOpenArray(0, result.len - 5))
  putU32LE(result, result.len - 4, c)

proc cleanDir(d: string) =
  for kind, p in walkDir(d):
    if kind == pcFile and extractFilename(p) != ".lock":
      removeFile(p)

proc runOne(raw: openArray[byte]) =
  if raw.len == 0:
    return
  cleanDir(fuzzDir)
  let mode = raw[0] and 3'u8
  let flags = raw[0] shr 2
  let body = if raw.len > 1: @(raw.toOpenArray(1, raw.len - 1)) else: newSeq[byte]()
  let datPath = fuzzDir / "seg_0000000000000001.dat"
  let idxPath = fuzzDir / "seg_0000000000000001.idx"
  let metaPath = fuzzDir / "meta_m.meta"
  let dropPath = fuzzDir / "seg_0000000000000001.drop"

  case mode
  of 0'u8:
    writeRawBytes(datPath, body)
    if (flags and 1'u8) != 0'u8:
      writeRawBytes(idxPath, body)
    if (flags and 2'u8) != 0'u8:
      writeRawBytes(metaPath, body)
    if (flags and 4'u8) != 0'u8:
      writeFile(dropPath, "")
  of 1'u8:
    let ttc = uint32(flags and 3'u8)
    let torn = if (flags and 16'u8) != 0'u8: int((flags shr 5) and 1'u8) else: -1
    let dat = buildValidDat(body, tailTruncCount = ttc, tornSlot = torn)
    writeRawBytes(datPath, dat)
    if (flags and 1'u8) != 0'u8:
      writeRawBytes(idxPath, buildIdx(body, dat.len, ttc))
    if (flags and 2'u8) != 0'u8:
      writeRawBytes(metaPath, buildTagged([byte('C'), byte('M'), byte('E'), byte('T')], body))
  of 2'u8:
    if body.len < 2:
      return
    let cut = min(int(uint16(body[0]) or (uint16(body[1]) shl 8)), body.len - 2)
    let p1 = if cut > 0: @(body.toOpenArray(2, 2 + cut - 1)) else: newSeq[byte]()
    let p2 = if 2 + cut < body.len: @(body.toOpenArray(2 + cut, body.len - 1)) else: newSeq[byte]()
    let dat = if (flags and 1'u8) != 0'u8: buildValidDat(p1) else: p1
    writeRawBytes(datPath, dat)
    writeRawBytes(idxPath, if (flags and 2'u8) != 0'u8: buildIdx(p2, dat.len) else: p2)
  else:
    var dat = buildValidDat(body)
    if body.len >= 3 and dat.len > 0:
      let pos = int(uint16(body[0]) or (uint16(body[1]) shl 8)) mod dat.len
      dat[pos] = dat[pos] xor (if body[2] == 0'u8: 1'u8 else: body[2])
    writeRawBytes(datPath, dat)

  # A read-only open and a scrub must never change a byte on disk.
  block readOnlyPass:
    var before: seq[(string, string)]
    for kind, p in walkDir(fuzzDir):
      if kind == pcFile:
        before.add((extractFilename(p), readFile(p)))
    let roRes = openSegmentStore(fuzzDir, readOnly = true)
    if roRes.isOk:
      let ro = roRes.value
      discard ro.verify()
      for segId in ro.listSegments():
        let cRes = ro.openSegmentCursor(segId)
        if cRes.isOk:
          let c = cRes.value
          var steps = 0
          while c.valid() and steps < 32:
            discard ro.read(c.loc())
            discard c.next()
            inc steps
          c.close()
      discard ro.listMeta()
      discard ro.stats()
      ro.close()
    var after: seq[(string, string)]
    for kind, p in walkDir(fuzzDir):
      if kind == pcFile:
        after.add((extractFilename(p), readFile(p)))
    if before.len != after.len:
      stderr.writeLine("read-only open changed the directory listing")
      cAbort()
    for item in before:
      if item notin after:
        stderr.writeLine("read-only open changed file " & item[0])
        cAbort()

  let sRes = openSegmentStore(fuzzDir)
  if sRes.isOk:
    let s = sRes.value
    defer: s.close()
    for segId in s.listSegments():
      var locs: seq[SegmentLoc]
      let ir = s.iterRecords(
        segId,
        proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} =
          if locs.len < 32:
            locs.add(loc)
          true,
        allowTruncateCorruptMid = (flags and 8'u8) != 0'u8,
      )
      if ir.isOk:
        for loc in locs:
          discard s.read(loc, verifyCrc = true)
          discard s.read(loc, verifyCrc = false)
        # A scan from a later offset never changes the file.
        if locs.len > 1:
          let p = fuzzDir / ("seg_" & toHex(segId, 16).toLowerAscii() & ".dat")
          let before = readFile(p)
          discard s.iterRecords(
            segId,
            proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} = true,
            allowTruncateCorruptMid = true,
            startOffset = locs[^1].offset,
          )
          if readFile(p) != before:
            stderr.writeLine("iterRecords with startOffset > 0 changed a segment")
            cAbort()
      discard s.readIndex(segId)
      discard s.preadIndexBody(segId, 0'i64, 16)
      discard s.preadIndexBody(segId, 4'i64, 0)
    discard s.readMeta("m")

proc LLVMFuzzerTestOneInput(data: ptr UncheckedArray[byte], size: csize_t): cint {.exportc, cdecl.} =
  if not inited:
    inited = true
    NimMain()
    let base = getEnv("COW_FUZZ_WORKDIR", getTempDir() / "nimcow_fuzz")
    fuzzDir = base / "work_seg" / ("run_" & $getCurrentProcessId())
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
