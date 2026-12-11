## `logkv`-inspired binary CRC32-framed WAL & snapshot codec (`cow/wal.nim`).
##
## Uses the exact same binary framing for both RAM-only volumes (DST crash/torn-
## tail simulation & replication streaming) and disk-backed directories.
##
## WAL frame wire layout (little-endian):
##   [4B magic "CWAL"] [4B version=1] [8B frameSeq] [4B payloadLen] [4B crc32]
##   [payloadLen bytes]:
##     [4B opCount]
##     repeat opCount:
##       [1B opKind: 1=Put, 2=Del, 3=Patch, 4=DelRange]
##       [4B keyLen] [keyLen bytes]
##       if Put:      [4B dataLen] [dataLen bytes]
##       if Patch:    [4B offset]  [4B dataLen] [dataLen bytes]
##       if DelRange: [4B hasStop] [4B stopLen] [stopLen bytes]
##
## Snapshot wire layout (little-endian):
##   [4B magic "CSNP"] [4B version=1] [8B lastFrameSeq] [4B entryCount]
##   repeat entryCount:
##     [4B keyLen] [keyLen bytes] [8B version] [4B valLen] [valLen bytes]
##   [4B crc32(all preceding bytes)]

{.push raises: [].}

import ./[crc32, types]

const
  WalMagic* = [byte('C'), byte('W'), byte('A'), byte('L')]
  SnapMagic* = [byte('C'), byte('S'), byte('N'), byte('P')]
  FormatVersion* = 1'u32
  WalHeaderSize* = 24

type
  WalFrame* = object
    seqNo*: uint64
    ops*: seq[WalOp]

  WalDecodeResult* = object
    frames*: seq[WalFrame]
    validBytes*: int
    truncatedTail*: bool
    corruptMiddle*: bool ## True if a valid intact frame exists AFTER the corrupted frame.

  SnapEntry* = object
    key*: string
    version*: uint64
    data*: seq[byte]

  DecodedSnapshot* = object
    lastFrameSeq*: uint64
    entries*: seq[SnapEntry]

proc putU32(dst: var seq[byte], v: uint32) {.inline.} =
  dst.add(byte(v and 0xFF'u32))
  dst.add(byte((v shr 8) and 0xFF'u32))
  dst.add(byte((v shr 16) and 0xFF'u32))
  dst.add(byte((v shr 24) and 0xFF'u32))

proc putU64(dst: var seq[byte], v: uint64) {.inline.} =
  for i in 0 ..< 8:
    dst.add(byte((v shr (i * 8)) and 0xFF'u64))

proc putRaw(dst: var seq[byte], s: string) {.inline.} =
  if s.len > 0:
    let oldLen = dst.len
    dst.setLen(oldLen + s.len)
    copyMem(addr dst[oldLen], unsafeAddr s[0], s.len)

proc putRaw(dst: var seq[byte], bytes: openArray[byte]) {.inline.} =
  if bytes.len > 0:
    let oldLen = dst.len
    dst.setLen(oldLen + bytes.len)
    copyMem(addr dst[oldLen], unsafeAddr bytes[0], bytes.len)

proc getU32(src: openArray[byte], pos: var int, val: var uint32): bool {.inline.} =
  if pos + 4 > src.len:
    return false
  val =
    uint32(src[pos]) or
    (uint32(src[pos + 1]) shl 8) or
    (uint32(src[pos + 2]) shl 16) or
    (uint32(src[pos + 3]) shl 24)
  pos += 4
  true

proc getU64(src: openArray[byte], pos: var int, val: var uint64): bool {.inline.} =
  if pos + 8 > src.len:
    return false
  var acc = 0'u64
  for i in 0 ..< 8:
    acc = acc or (uint64(src[pos + i]) shl (i * 8))
  pos += 8
  val = acc
  true

proc getBytes(src: openArray[byte], pos: var int, n: int, outSeq: var seq[byte]): bool =
  if n < 0 or pos + n > src.len:
    return false
  outSeq = newSeq[byte](n)
  if n > 0:
    copyMem(addr outSeq[0], unsafeAddr src[pos], n)
  pos += n
  true

proc getString(src: openArray[byte], pos: var int, n: int, outStr: var string): bool =
  if n < 0 or pos + n > src.len:
    return false
  outStr = newString(n)
  if n > 0:
    copyMem(addr outStr[0], unsafeAddr src[pos], n)
  pos += n
  true

proc encodeWalFrame*(seqNo: uint64, ops: openArray[WalOp]): seq[byte] =
  ## Encodes an atomic batch of `ops` into a CRC32-protected binary WAL frame.
  var payload = newSeqOfCap[byte](64)
  payload.putU32(uint32(ops.len))
  for op in ops:
    payload.add(byte(ord(op.kind)))
    payload.putU32(uint32(op.key.len))
    payload.putRaw(op.key)
    case op.kind
    of CowOpKind.Put:
      payload.putU32(uint32(op.data.len))
      payload.putRaw(op.data)
    of CowOpKind.Patch:
      payload.putU32(uint32(op.offset))
      payload.putU32(uint32(op.data.len))
      payload.putRaw(op.data)
    of CowOpKind.Del:
      discard
    of CowOpKind.DelRange:
      payload.putU32(uint32(op.offset))
      payload.putU32(uint32(op.data.len))
      payload.putRaw(op.data)
    of CowOpKind.Clone:
      payload.putU32(uint32(op.data.len))
      payload.putRaw(op.data)

  result = newSeqOfCap[byte](WalHeaderSize + payload.len)
  result.putRaw(WalMagic)
  result.putU32(FormatVersion)
  result.putU64(seqNo)
  result.putU32(uint32(payload.len))
  # CRC covers header[0..19] + payload.
  var crc = crc32Update(0xFFFFFFFF'u32, result)
  crc = crc32Update(crc, payload)
  result.putU32(not crc)
  result.putRaw(payload)

proc hasValidFrameAfter(raw: openArray[byte], startPos: int): bool =
  ## Scans `raw[startPos ..< raw.len]` for any subsequent intact CRC32-verified
  ## WAL frame. Used to distinguish mid-WAL bit-rot from a genuine torn tail.
  var i = startPos
  while i + WalHeaderSize <= raw.len:
    if raw[i] == WalMagic[0] and raw[i + 1] == WalMagic[1] and
        raw[i + 2] == WalMagic[2] and raw[i + 3] == WalMagic[3]:
      var p = i + 4
      var ver, payLen, storedCrc: uint32
      var seqNo: uint64
      if getU32(raw, p, ver) and ver == FormatVersion and
          getU64(raw, p, seqNo) and
          getU32(raw, p, payLen) and
          getU32(raw, p, storedCrc):
        let payloadStart = p
        let frameEnd = payloadStart + int(payLen)
        if frameEnd >= payloadStart and frameEnd <= raw.len:
          var c = crc32Update(0xFFFFFFFF'u32, raw.toOpenArray(i, i + 19))
          if payLen > 0'u32:
            c = crc32Update(c, raw.toOpenArray(payloadStart, frameEnd - 1))
          if (not c) == storedCrc:
            return true
    inc i
  false

proc decodeWalFrames*(
    raw: openArray[byte],
    sinceSeq: uint64 = 0'u64,
    stopAtSeq: uint64 = high(uint64),
): WalDecodeResult =
  ## Sequentially decodes WAL frames from `raw`. Stops cleanly on EOF or on any
  ## truncated/corrupted frame, distinguishing a torn tail (`truncatedTail = true`,
  ## `corruptMiddle = false`) from corruption followed by later valid frames
  ## (`corruptMiddle = true`).
  var pos = 0
  while pos < raw.len:
    let frameStart = pos
    if pos + WalHeaderSize > raw.len:
      result.truncatedTail = true
      break
    if raw[pos] != WalMagic[0] or raw[pos + 1] != WalMagic[1] or
        raw[pos + 2] != WalMagic[2] or raw[pos + 3] != WalMagic[3]:
      result.truncatedTail = true
      result.corruptMiddle = hasValidFrameAfter(raw, frameStart + 1)
      break
    pos += 4
    var ver, payLen, storedCrc: uint32
    var seqNo: uint64
    if not getU32(raw, pos, ver) or ver != FormatVersion or
        not getU64(raw, pos, seqNo) or
        not getU32(raw, pos, payLen) or
        not getU32(raw, pos, storedCrc):
      result.truncatedTail = true
      result.corruptMiddle = hasValidFrameAfter(raw, frameStart + 4)
      break
    let payloadStart = pos
    let frameEnd = payloadStart + int(payLen)
    if frameEnd < payloadStart or frameEnd > raw.len:
      result.truncatedTail = true
      result.corruptMiddle = hasValidFrameAfter(raw, frameStart + 4)
      break
    # Verify IEEE CRC32 over header[0..19] + payload.
    var c = crc32Update(0xFFFFFFFF'u32, raw.toOpenArray(frameStart, frameStart + 19))
    if payLen > 0'u32:
      c = crc32Update(c, raw.toOpenArray(payloadStart, frameEnd - 1))
    if (not c) != storedCrc:
      result.truncatedTail = true
      result.corruptMiddle = hasValidFrameAfter(raw, frameEnd)
      break

    # Decode ops inside the verified payload.
    var pPos = payloadStart
    var opCount: uint32
    if not getU32(raw, pPos, opCount):
      result.truncatedTail = true
      break
    var ops = newSeqOfCap[WalOp](int(opCount))
    var bad = false
    for _ in 0'u32 ..< opCount:
      if pPos >= frameEnd:
        bad = true
        break
      let tag = raw[pPos]
      inc pPos
      var keyLen: uint32
      var key: string
      if not getU32(raw, pPos, keyLen) or int(keyLen) > frameEnd - pPos or
          not getString(raw, pPos, int(keyLen), key):
        bad = true
        break
      case tag
      of 1'u8: # Put
        var valLen: uint32
        var data: seq[byte]
        if not getU32(raw, pPos, valLen) or int(valLen) > frameEnd - pPos or
            not getBytes(raw, pPos, int(valLen), data):
          bad = true
          break
        ops.add(WalOp(kind: CowOpKind.Put, key: key, data: data))
      of 2'u8: # Del
        ops.add(WalOp(kind: CowOpKind.Del, key: key))
      of 3'u8: # Patch
        var off, dLen: uint32
        var data: seq[byte]
        if not getU32(raw, pPos, off) or not getU32(raw, pPos, dLen) or
            int(dLen) > frameEnd - pPos or
            not getBytes(raw, pPos, int(dLen), data):
          bad = true
          break
        ops.add(WalOp(kind: CowOpKind.Patch, key: key, offset: int64(off), data: data))
      of 4'u8: # DelRange
        var hasStopFlag, sLen: uint32
        var stopData: seq[byte]
        if not getU32(raw, pPos, hasStopFlag) or not getU32(raw, pPos, sLen) or
            int(sLen) > frameEnd - pPos or
            not getBytes(raw, pPos, int(sLen), stopData):
          bad = true
          break
        ops.add(WalOp(kind: CowOpKind.DelRange, key: key, offset: int64(hasStopFlag), data: stopData))
      of 5'u8: # Clone
        var dLen: uint32
        var dstData: seq[byte]
        if not getU32(raw, pPos, dLen) or int(dLen) > frameEnd - pPos or
            not getBytes(raw, pPos, int(dLen), dstData):
          bad = true
          break
        ops.add(WalOp(kind: CowOpKind.Clone, key: key, data: dstData))
      else:
        bad = true
        break
    if bad or pPos != frameEnd:
      result.truncatedTail = true
      break

    pos = frameEnd
    result.validBytes = pos
    if seqNo > sinceSeq and seqNo <= stopAtSeq:
      result.frames.add(WalFrame(seqNo: seqNo, ops: ops))

proc sliceWalFramesAfter*(raw: openArray[byte], sinceSeq: uint64): seq[byte] =
  ## Extracts raw encoded WAL bytes for all intact frames with `seqNo > sinceSeq`
  ## (for replication streaming with zero re-encoding).
  var pos = 0
  while pos + WalHeaderSize <= raw.len:
    let frameStart = pos
    if raw[pos] != WalMagic[0] or raw[pos + 1] != WalMagic[1] or
        raw[pos + 2] != WalMagic[2] or raw[pos + 3] != WalMagic[3]:
      break
    pos += 4
    var ver, payLen, storedCrc: uint32
    var seqNo: uint64
    if not getU32(raw, pos, ver) or ver != FormatVersion or
        not getU64(raw, pos, seqNo) or
        not getU32(raw, pos, payLen) or
        not getU32(raw, pos, storedCrc):
      break
    let payloadStart = pos
    let frameEnd = payloadStart + int(payLen)
    if frameEnd < payloadStart or frameEnd > raw.len:
      break
    var c = crc32Update(0xFFFFFFFF'u32, raw.toOpenArray(frameStart, frameStart + 19))
    if payLen > 0'u32:
      c = crc32Update(c, raw.toOpenArray(payloadStart, frameEnd - 1))
    if (not c) != storedCrc:
      break
    if seqNo > sinceSeq:
      result.putRaw(raw.toOpenArray(frameStart, frameEnd - 1))
    pos = frameEnd

proc encodeSnapshot*(lastFrameSeq: uint64, entries: openArray[SnapEntry]): seq[byte] =
  ## Encodes a full point-in-time snapshot with a trailing whole-file IEEE CRC32.
  result = newSeqOfCap[byte](64 + entries.len * 32)
  result.putRaw(SnapMagic)
  result.putU32(FormatVersion)
  result.putU64(lastFrameSeq)
  result.putU32(uint32(entries.len))
  for e in entries:
    result.putU32(uint32(e.key.len))
    result.putRaw(e.key)
    result.putU64(e.version)
    result.putU32(uint32(e.data.len))
    result.putRaw(e.data)
  let c = crc32(result)
  result.putU32(c)

proc decodeSnapshot*(raw: openArray[byte]): Result[DecodedSnapshot, CowError] =
  ## Verifies whole-file CRC32 and decodes a binary snapshot image.
  if raw.len < 24:
    return err(cowErr(cowCorrupt, "snapshot truncated"))
  let bodyLen = raw.len - 4
  var crcPos = bodyLen
  var storedCrc: uint32
  discard getU32(raw, crcPos, storedCrc)
  let actualCrc = crc32(raw.toOpenArray(0, bodyLen - 1))
  if actualCrc != storedCrc:
    return err(cowErr(cowBitRot, "snapshot checksum mismatch"))

  var pos = 0
  if raw[0] != SnapMagic[0] or raw[1] != SnapMagic[1] or
      raw[2] != SnapMagic[2] or raw[3] != SnapMagic[3]:
    return err(cowErr(cowCorrupt, "invalid snapshot magic"))
  pos = 4
  var ver, entryCount: uint32
  var lastSeq: uint64
  if not getU32(raw, pos, ver) or ver != FormatVersion or
      not getU64(raw, pos, lastSeq) or
      not getU32(raw, pos, entryCount):
    return err(cowErr(cowCorrupt, "corrupted snapshot header"))

  var entries = newSeqOfCap[SnapEntry](int(entryCount))
  for _ in 0'u32 ..< entryCount:
    var kLen, vLen: uint32
    var key: string
    var kVer: uint64
    var data: seq[byte]
    if not getU32(raw, pos, kLen) or int(kLen) > bodyLen - pos or
        not getString(raw, pos, int(kLen), key) or
        not getU64(raw, pos, kVer) or
        not getU32(raw, pos, vLen) or int(vLen) > bodyLen - pos or
        not getBytes(raw, pos, int(vLen), data):
      return err(cowErr(cowCorrupt, "corrupted snapshot entry"))
    entries.add(SnapEntry(key: key, version: kVer, data: data))
  if pos != bodyLen:
    return err(cowErr(cowCorrupt, "snapshot trailing bytes"))
  ok(DecodedSnapshot(lastFrameSeq: lastSeq, entries: entries))
