## Binary CRC32-framed WAL & deduplicated snapshot codec (`cow/private/wal.nim`).
##
## Uses the exact same binary framing for both RAM-only volumes (simulation
## crash/torn-tail testing & replication streaming) and disk-backed directories.
##
## WAL frame wire layout (little-endian):
##
## .. code-block::
##
##   [4B magic "CWAL"] [4B version=1] [8B frameSeq] [4B payloadLen]
##   [4B headerCrc32(0..19)] [4B frameCrc32(0..23 + payload)]
##   [payloadLen bytes]:
##     [4B opCount]
##     repeat opCount:
##       [1B opKind: 1=Put, 2=Del, 3=Patch, 4=DelRange, 5=Clone]
##       [4B keyLen] [keyLen bytes]
##       if Put:      [4B dataLen] [dataLen bytes]
##       if Patch:    [4B offset]  [4B dataLen] [dataLen bytes]
##       if DelRange: [4B hasStop] [4B stopLen] [stopLen bytes]
##       if Clone:    [4B dstLen]  [dstLen bytes]
##
## Deduplicated snapshot wire layout (little-endian):
##
## .. code-block::
##
##   [4B magic "CSNP"] [4B version=1] [8B lastFrameSeq]
##   [4B blockCount]
##   repeat blockCount:
##     [4B valLen] [valLen bytes]
##   [4B entryCount]
##   repeat entryCount:
##     [4B keyLen] [keyLen bytes] [8B version] [4B blockIdx]
##   [4B crc32(all preceding bytes)]

{.push raises: [].}

import std/sets
import ../[crc32, types]

const
  WalMagic* = [byte('C'), byte('W'), byte('A'), byte('L')]
  SnapMagic* = [byte('C'), byte('S'), byte('N'), byte('P')]
  FormatVersion* = 1'u32
  WalHeaderSize* = 28
  WalMaxPayloadBytes* =
    when sizeof(int) > 4:
      uint64(high(uint32)) - uint64(WalHeaderSize)
    else:
      uint64(high(int)) - uint64(WalHeaderSize)

type
  WalFrame* = object
    seqNo*: uint64
    ops*: seq[WalOp]
    fileOffset*: int64
    frameLen*: int

  WalFrameIndexEntry* = object
    seqNo*: uint64
    offset*: int64
    payloadLen*: uint32
    frameCrc*: uint32

  WalDecodeResult* = object
    frames*: seq[WalFrame]
    validBytes*: int
    truncatedTail*: bool
    corruptMiddle*: bool ## True if a valid intact frame exists AFTER the corrupted frame.
    firstSeq*: uint64    ## Sequence number of first intact frame in the WAL (0 if none).
    lastSeq*: uint64     ## Sequence number of last intact frame in the WAL (0 if none).

  SnapEntry* = object
    key*: string
    version*: uint64
    blockIdx*: uint32

  DecodedSnapshot* = object
    lastFrameSeq*: uint64
    blocks*: seq[seq[byte]]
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
  if pos < 0 or pos > src.len - 4:
    return false
  val =
    uint32(src[pos]) or
    (uint32(src[pos + 1]) shl 8) or
    (uint32(src[pos + 2]) shl 16) or
    (uint32(src[pos + 3]) shl 24)
  pos += 4
  true

proc walFrameChecksum*(frame: openArray[byte]): uint32 {.inline.} =
  ## Read the checksum from an encoded or already verified frame.
  var pos = WalHeaderSize - 4
  discard getU32(frame, pos, result)

proc getU64(src: openArray[byte], pos: var int, val: var uint64): bool {.inline.} =
  if pos < 0 or pos > src.len - 8:
    return false
  var acc = 0'u64
  for i in 0 ..< 8:
    acc = acc or (uint64(src[pos + i]) shl (i * 8))
  pos += 8
  val = acc
  true

func length*(entry: WalFrameIndexEntry): int {.inline.} =
  WalHeaderSize + int(entry.payloadLen)

proc matchesWalHeader*(header: openArray[byte], entry: WalFrameIndexEntry): bool =
  ## Verify the previous frame's identity without rescanning its payload.
  if header.len < WalHeaderSize:
    return false
  for i in 0 ..< WalMagic.len:
    if header[i] != WalMagic[i]:
      return false
  var pos = 4
  var ver, payloadLen, hdrCrc, frameCrc: uint32
  var seqNo: uint64
  getU32(header, pos, ver) and ver == FormatVersion and
    getU64(header, pos, seqNo) and seqNo == entry.seqNo and
    getU32(header, pos, payloadLen) and payloadLen == entry.payloadLen and
    getU32(header, pos, hdrCrc) and hdrCrc == crc32(header.toOpenArray(0, 19)) and
    getU32(header, pos, frameCrc) and frameCrc == entry.frameCrc

func u32Fits(v: uint32, avail: int, outLen: var int): bool {.inline.} =
  ## 32-bit-safe bounds check converting `uint32` to `int` only when `<= avail`.
  if avail < 0 or uint64(v) > uint64(avail):
    return false
  outLen = int(v)
  true

proc getBytes(src: openArray[byte], pos: var int, n: int, outSeq: var seq[byte]): bool =
  if n < 0 or pos < 0 or n > src.len - pos:
    return false
  outSeq = newSeq[byte](n)
  if n > 0:
    copyMem(addr outSeq[0], unsafeAddr src[pos], n)
  pos += n
  true

proc getString(src: openArray[byte], pos: var int, n: int, outStr: var string): bool =
  if n < 0 or pos < 0 or n > src.len - pos:
    return false
  outStr = newString(n)
  if n > 0:
    copyMem(addr outStr[0], unsafeAddr src[pos], n)
  pos += n
  true

func opEncodedSize*(op: WalOp): Result[uint64, CowError] =
  if uint64(op.key.len) > uint64(high(uint32)):
    return err(cowErr(cowFull, "WAL op key exceeds 4GB limit"))
  if uint64(op.data.len) > uint64(high(uint32)):
    return err(cowErr(cowFull, "WAL op data exceeds 4GB limit"))
  var sz = 1'u64 + 4'u64 + uint64(op.key.len)
  case op.kind
  of CowOpKind.Put, CowOpKind.Clone:
    sz += 4'u64 + uint64(op.data.len)
  of CowOpKind.Patch:
    if op.offset < 0'i64:
      return err(cowErr(cowInvalidArg, "negative patch offset"))
    if op.offset > int64(high(uint32)):
      return err(cowErr(cowFull, "patch offset exceeds 4GB limit"))
    sz += 4'u64 + 4'u64 + uint64(op.data.len)
  of CowOpKind.Del:
    discard
  of CowOpKind.DelRange:
    sz += 4'u64 + 4'u64 + uint64(op.data.len)
  ok(sz)

proc buildWalFrameFromRawOps*(
    seqNo: uint64,
    opCount: int,
    part1: ptr UncheckedArray[byte],
    part1Len: int,
    part2: openArray[byte] = [],
): Result[seq[byte], CowError] {.gcsafe.} =
  ## Builds a header+frame CRC32-protected WAL frame directly from raw encoded
  ## op bytes (shared single source of truth for `wal.nim` and `volume.nim`).
  if seqNo == 0'u64 or seqNo == high(uint64):
    return err(cowErr(cowInvalidArg, "WAL frame sequence number out of valid range"))
  if opCount < 0 or uint64(opCount) > uint64(high(uint32)):
    return err(cowErr(cowFull, "WAL frame op count exceeds uint32 limit"))
  let payloadLen64 = 4'u64 + uint64(part1Len) + uint64(part2.len)
  if payloadLen64 > WalMaxPayloadBytes:
    return err(cowErr(cowFull, "WAL frame payload exceeds maximum 4GB limit"))
  let payloadLen = int(payloadLen64)
  let totalLen = WalHeaderSize + payloadLen
  var frame = newSeq[byte](totalLen)
  # Header [0..19]: magic(4) + version(4) + seqNo(8) + payloadLen(4)
  for i in 0 ..< 4:
    frame[i] = WalMagic[i]
  for i in 0 ..< 4:
    frame[4 + i] = byte((FormatVersion shr (i * 8)) and 0xFF'u32)
  for i in 0 ..< 8:
    frame[8 + i] = byte((seqNo shr (i * 8)) and 0xFF'u64)
  let plU32 = uint32(payloadLen64)
  for i in 0 ..< 4:
    frame[16 + i] = byte((plU32 shr (i * 8)) and 0xFF'u32)
  # Header CRC [20..23] over header[0..19]
  let hdrCrc = crc32(frame.toOpenArray(0, 19))
  for i in 0 ..< 4:
    frame[20 + i] = byte((hdrCrc shr (i * 8)) and 0xFF'u32)
  # Payload starts at WalHeaderSize (28): opCount(4) + part1 + part2
  let ocU32 = uint32(opCount)
  for i in 0 ..< 4:
    frame[WalHeaderSize + i] = byte((ocU32 shr (i * 8)) and 0xFF'u32)
  if part1Len > 0:
    copyMem(addr frame[WalHeaderSize + 4], part1, part1Len)
  if part2.len > 0:
    copyMem(addr frame[WalHeaderSize + 4 + part1Len], unsafeAddr part2[0], part2.len)
  # Frame CRC [24..27] over header[0..23] + payload[28 ..< totalLen]
  var crc = crc32Update(0xFFFFFFFF'u32, frame.toOpenArray(0, 23))
  crc = crc32Update(crc, frame.toOpenArray(WalHeaderSize, totalLen - 1))
  let finalCrc = not crc
  for i in 0 ..< 4:
    frame[24 + i] = byte((finalCrc shr (i * 8)) and 0xFF'u32)
  ok(frame)

proc encodeWalFrame*(
    seqNo: uint64, ops: openArray[WalOp]
): Result[seq[byte], CowError] =
  ## Encodes an atomic batch of `ops` into a CRC32-protected binary WAL frame.
  ## Returns `cowFull` if the frame payload would exceed the 4 GiB wire limit.
  if seqNo == 0'u64 or seqNo == high(uint64):
    return err(cowErr(cowInvalidArg, "WAL frame sequence number out of valid range"))
  if uint64(ops.len) > uint64(high(uint32)):
    return err(cowErr(cowFull, "WAL frame op count exceeds uint32 limit"))
  var totalPayload = 4'u64
  for op in ops:
    let osz = opEncodedSize(op)
    if osz.isErr:
      return err(osz.error)
    if osz.value > WalMaxPayloadBytes or totalPayload > WalMaxPayloadBytes - osz.value:
      return err(cowErr(cowFull, "WAL frame payload exceeds maximum 4GB limit"))
    totalPayload += osz.value

  var payload = newSeqOfCap[byte](int(totalPayload))
  payload.putU32(uint32(ops.len))
  for op in ops:
    payload.add(byte(ord(op.kind)))
    payload.putU32(uint32(op.key.len))
    payload.putRaw(op.key)
    case op.kind
    of CowOpKind.Put, CowOpKind.Clone:
      payload.putU32(uint32(op.data.len))
      payload.putRaw(op.data)
    of CowOpKind.Patch:
      payload.putU32(uint32(op.offset))
      payload.putU32(uint32(op.data.len))
      payload.putRaw(op.data)
    of CowOpKind.Del:
      discard
    of CowOpKind.DelRange:
      payload.putU32(if op.offset != 0'i64: 1'u32 else: 0'u32)
      payload.putU32(uint32(op.data.len))
      payload.putRaw(op.data)

  var res = newSeqOfCap[byte](WalHeaderSize + payload.len)
  res.putRaw(WalMagic)
  res.putU32(FormatVersion)
  res.putU64(seqNo)
  res.putU32(uint32(payload.len))
  let hdrCrc = crc32(res.toOpenArray(0, 19))
  res.putU32(hdrCrc)
  # Frame CRC covers header[0..23] + payload.
  var crc = crc32Update(0xFFFFFFFF'u32, res)
  crc = crc32Update(crc, payload)
  res.putU32(not crc)
  res.putRaw(payload)
  ok(res)

proc validateOpsPayload*(raw: openArray[byte], payloadStart, frameEnd: int): bool =
  ## Validates structural syntax of ops inside a CRC-verified WAL payload
  ## without allocating (used during O(N) mid-WAL corruption detection).
  var pPos = payloadStart
  var opCount: uint32
  if not getU32(raw, pPos, opCount):
    return false
  let maxOps = (frameEnd - pPos) div 5
  if uint64(opCount) > uint64(maxOps):
    return false
  for _ in 0'u32 ..< opCount:
    if pPos >= frameEnd:
      return false
    let tag = raw[pPos]
    inc pPos
    var keyLenU: uint32
    var keyLen: int
    if not getU32(raw, pPos, keyLenU) or not u32Fits(keyLenU, frameEnd - pPos, keyLen):
      return false
    pPos += keyLen
    case tag
    of 1'u8, 5'u8: # Put, Clone
      var dLenU: uint32
      var dLen: int
      if not getU32(raw, pPos, dLenU) or not u32Fits(dLenU, frameEnd - pPos, dLen):
        return false
      pPos += dLen
    of 2'u8: # Del
      discard
    of 3'u8: # Patch
      var offU, dLenU: uint32
      var dLen: int
      if not getU32(raw, pPos, offU) or not getU32(raw, pPos, dLenU) or
          not u32Fits(dLenU, frameEnd - pPos, dLen):
        return false
      pPos += dLen
    of 4'u8: # DelRange
      var hasStopFlag, sLenU: uint32
      var sLen: int
      if not getU32(raw, pPos, hasStopFlag) or hasStopFlag > 1'u32 or
          not getU32(raw, pPos, sLenU) or not u32Fits(sLenU, frameEnd - pPos, sLen):
        return false
      pPos += sLen
    else:
      return false
  pPos == frameEnd

proc peekWalFrameHeaderMeta*(
    hdr: openArray[byte],
    outSeqNo: var uint64,
    outPayLen: var uint32,
): bool {.inline.} =
  ## Fast pre-CRC check for WAL header magic, format version, and sequence bounds.
  if hdr.len < WalHeaderSize:
    return false
  if hdr[0] != WalMagic[0] or hdr[1] != WalMagic[1] or
      hdr[2] != WalMagic[2] or hdr[3] != WalMagic[3]:
    return false
  var pos = 4
  var ver: uint32
  getU32(hdr, pos, ver) and ver == FormatVersion and
    getU64(hdr, pos, outSeqNo) and outSeqNo > 0'u64 and outSeqNo < high(uint64) and
    getU32(hdr, pos, outPayLen)

proc parseWalFrameHeader*(
    hdr: openArray[byte],
    outSeqNo: var uint64,
    outPayLen: var uint32,
    outFrameCrc: var uint32,
): bool =
  ## Validates a 28-byte WAL frame header (magic, version, non-zero non-max
  ## `seqNo`, and header CRC32 over bytes `0..19`).
  if hdr.len < WalHeaderSize:
    return false
  if hdr[0] != WalMagic[0] or hdr[1] != WalMagic[1] or
      hdr[2] != WalMagic[2] or hdr[3] != WalMagic[3]:
    return false
  var pos = 4
  var ver, hdrCrc: uint32
  if not getU32(hdr, pos, ver) or ver != FormatVersion or
      not getU64(hdr, pos, outSeqNo) or outSeqNo == 0'u64 or outSeqNo == high(uint64) or
      not getU32(hdr, pos, outPayLen) or
      not getU32(hdr, pos, hdrCrc) or
      not getU32(hdr, pos, outFrameCrc):
    return false
  crc32(hdr.toOpenArray(0, 19)) == hdrCrc

proc decodeWalFrameOps*(
    raw: openArray[byte],
    payloadStart, frameEnd: int,
    outOps: var seq[WalOp],
): bool =
  ## Decodes all operations from a CRC32-verified WAL frame payload slice
  ## `raw[payloadStart ..< frameEnd]`, bounding `opCount` before allocating.
  var pPos = payloadStart
  var opCountU: uint32
  if not getU32(raw, pPos, opCountU):
    return false
  let maxPossibleOps = (frameEnd - pPos) div 5
  var opCount: int
  if not u32Fits(opCountU, maxPossibleOps, opCount):
    return false
  outOps = newSeqOfCap[WalOp](opCount)
  for _ in 0 ..< opCount:
    if pPos >= frameEnd:
      return false
    let tag = raw[pPos]
    inc pPos
    var keyLenU: uint32
    var keyLen: int
    var key: string
    if not getU32(raw, pPos, keyLenU) or
        not u32Fits(keyLenU, frameEnd - pPos, keyLen) or
        not getString(raw, pPos, keyLen, key):
      return false
    case tag
    of 1'u8: # Put
      var valLenU: uint32
      var valLen: int
      var data: seq[byte]
      if not getU32(raw, pPos, valLenU) or
          not u32Fits(valLenU, frameEnd - pPos, valLen) or
          not getBytes(raw, pPos, valLen, data):
        return false
      outOps.add(WalOp(kind: CowOpKind.Put, key: key, data: data))
    of 2'u8: # Del
      outOps.add(WalOp(kind: CowOpKind.Del, key: key))
    of 3'u8: # Patch
      var offU, dLenU: uint32
      var dLen: int
      var data: seq[byte]
      if not getU32(raw, pPos, offU) or not getU32(raw, pPos, dLenU) or
          not u32Fits(dLenU, frameEnd - pPos, dLen) or
          not getBytes(raw, pPos, dLen, data):
        return false
      outOps.add(WalOp(kind: CowOpKind.Patch, key: key, offset: int64(offU), data: data))
    of 4'u8: # DelRange
      var hasStopFlag, sLenU: uint32
      var sLen: int
      var stopData: seq[byte]
      if not getU32(raw, pPos, hasStopFlag) or hasStopFlag > 1'u32 or
          not getU32(raw, pPos, sLenU) or
          not u32Fits(sLenU, frameEnd - pPos, sLen) or
          not getBytes(raw, pPos, sLen, stopData):
        return false
      outOps.add(WalOp(kind: CowOpKind.DelRange, key: key, offset: int64(hasStopFlag), data: stopData))
    of 5'u8: # Clone
      var dLenU: uint32
      var dLen: int
      var dstData: seq[byte]
      if not getU32(raw, pPos, dLenU) or
          not u32Fits(dLenU, frameEnd - pPos, dLen) or
          not getBytes(raw, pPos, dLen, dstData):
        return false
      outOps.add(WalOp(kind: CowOpKind.Clone, key: key, data: dstData))
    else:
      return false
  pPos == frameEnd

proc isValidWalFrameAt(
    raw: openArray[byte], pos: int, minSeq: uint64
): bool =
  if pos < 0 or pos + WalHeaderSize > raw.len:
    return false
  if raw[pos] != WalMagic[0] or raw[pos + 1] != WalMagic[1] or
      raw[pos + 2] != WalMagic[2] or raw[pos + 3] != WalMagic[3]:
    return false
  var p = pos + 4
  var ver, payLenU, hdrCrc, frameCrc: uint32
  var seqNo: uint64
  var payLen: int
  if not getU32(raw, p, ver) or ver != FormatVersion or
      not getU64(raw, p, seqNo) or seqNo == 0'u64 or seqNo == high(uint64) or seqNo < minSeq or
      not getU32(raw, p, payLenU) or
      not getU32(raw, p, hdrCrc) or
      not getU32(raw, p, frameCrc):
    return false
  if crc32(raw.toOpenArray(pos, pos + 19)) != hdrCrc:
    return false
  let payloadStart = p
  if not u32Fits(payLenU, raw.len - payloadStart, payLen):
    return false
  let frameEnd = payloadStart + payLen
  var c = crc32Update(0xFFFFFFFF'u32, raw.toOpenArray(pos, pos + 23))
  if payLen > 0:
    c = crc32Update(c, raw.toOpenArray(payloadStart, frameEnd - 1))
  (not c) == frameCrc and validateOpsPayload(raw, payloadStart, frameEnd)

proc hasValidFrameAfter(
    raw: openArray[byte], startPos: int, lastValidSeq: uint64, sinceSeq: uint64 = 0'u64
): bool =
  ## Scans `raw[startPos ..< raw.len]` in bounded linear O(N) CRC work for any
  ## subsequent intact, header-CRC & frame-CRC verified WAL frame whose sequence
  ## strictly follows a skipped/corrupted frame (`seqNo >= lastValidSeq + 2`) AND
  ## exceeds `sinceSeq` (frames `<= sinceSeq` are already superseded by an intact
  ## snapshot and cannot mask live data loss).
  ## Conservatively returns `true` if the CRC scan budget is exhausted so
  ## crafted payloads can never mask mid-WAL corruption as a torn tail.
  var i = startPos
  var crcBudget = max(65536'i64, int64(raw.len) * 2'i64)
  let seqAfterLast =
    if lastValidSeq <= high(uint64) - 2'u64:
      lastValidSeq + 2'u64
    else:
      high(uint64)
  let seqAfterSnap =
    if sinceSeq < high(uint64):
      sinceSeq + 1'u64
    else:
      high(uint64)
  let minNextSeq = max(seqAfterLast, seqAfterSnap)
  while i + WalHeaderSize <= raw.len:
    if raw[i] == WalMagic[0] and raw[i + 1] == WalMagic[1] and
        raw[i + 2] == WalMagic[2] and raw[i + 3] == WalMagic[3]:
      var p = i + 4
      var ver, payLenU, hdrCrc, frameCrc: uint32
      var seqNo: uint64
      var payLen: int
      if getU32(raw, p, ver) and ver == FormatVersion and
          getU64(raw, p, seqNo) and seqNo > 0'u64 and seqNo < high(uint64) and seqNo >= minNextSeq and
          getU32(raw, p, payLenU) and
          getU32(raw, p, hdrCrc) and
          getU32(raw, p, frameCrc):
        let payloadStart = p
        if u32Fits(payLenU, raw.len - payloadStart, payLen):
          let frameEnd = payloadStart + payLen
          if 20'i64 > crcBudget:
            return true # Budget exhausted -> conservatively refuse silent truncation!
          crcBudget -= 20'i64
          if crc32(raw.toOpenArray(i, i + 19)) == hdrCrc:
            let work = int64(24 + payLen)
            if work > crcBudget:
              return true # Budget exhausted -> conservatively refuse silent truncation!
            crcBudget -= work
            var c = crc32Update(0xFFFFFFFF'u32, raw.toOpenArray(i, i + 23))
            if payLen > 0:
              c = crc32Update(c, raw.toOpenArray(payloadStart, frameEnd - 1))
            if (not c) == frameCrc and validateOpsPayload(raw, payloadStart, frameEnd):
              return true
    inc i
  false

proc decodeWalFrames*(
    raw: openArray[byte],
    sinceSeq: uint64 = 0'u64,
    stopAtSeq: uint64 = high(uint64),
): WalDecodeResult =
  ## Sequentially decodes WAL frames from `raw`. Stops cleanly on EOF or on any
  ## truncated/corrupted frame, using the per-frame `headerCrc` to distinguish
  ## a genuine torn tail (`truncatedTail = true`, `corruptMiddle = false`) from
  ## mid-WAL corruption (`corruptMiddle = true`) without scanning payload bytes
  ## of genuinely truncated tail frames.
  var pos = 0
  var lastSeenSeq = 0'u64
  while pos < raw.len:
    let frameStart = pos
    if pos + WalHeaderSize > raw.len:
      result.truncatedTail = true
      break
    let magicOk =
      raw[pos] == WalMagic[0] and raw[pos + 1] == WalMagic[1] and
      raw[pos + 2] == WalMagic[2] and raw[pos + 3] == WalMagic[3]
    pos += 4
    var ver, payLenU, hdrCrc, frameCrc: uint32
    var seqNo: uint64
    let fieldsOk =
      magicOk and
      getU32(raw, pos, ver) and ver == FormatVersion and
      getU64(raw, pos, seqNo) and seqNo > 0'u64 and seqNo < high(uint64) and
      getU32(raw, pos, payLenU) and
      getU32(raw, pos, hdrCrc) and
      getU32(raw, pos, frameCrc)
    let headerOk = fieldsOk and crc32(raw.toOpenArray(frameStart, frameStart + 19)) == hdrCrc
    if not headerOk:
      result.truncatedTail = true
      result.corruptMiddle = hasValidFrameAfter(raw, frameStart + 1, lastSeenSeq, sinceSeq)
      break
    let payloadStart = pos
    var payLen: int
    if not u32Fits(payLenU, raw.len - payloadStart, payLen):
      # Header CRC passed -> payloadLen is intact and file genuinely ended
      # mid-payload (proven torn tail; never scan inside torn value bytes!).
      result.truncatedTail = true
      result.corruptMiddle = false
      break
    let frameEnd = payloadStart + payLen
    # Verify IEEE CRC32 over header[0..23] + payload.
    var c = crc32Update(0xFFFFFFFF'u32, raw.toOpenArray(frameStart, frameStart + 23))
    if payLen > 0:
      c = crc32Update(c, raw.toOpenArray(payloadStart, frameEnd - 1))
    if (not c) != frameCrc:
      result.truncatedTail = true
      if frameEnd < raw.len:
        let seqAfterLast =
          if lastSeenSeq <= high(uint64) - 2'u64: lastSeenSeq + 2'u64
          else: high(uint64)
        let seqAfterSnap =
          if sinceSeq < high(uint64): sinceSeq + 1'u64
          else: high(uint64)
        let minNext = max(seqAfterLast, seqAfterSnap)
        result.corruptMiddle =
          isValidWalFrameAt(raw, frameEnd, minNext) or
          hasValidFrameAfter(raw, frameEnd, lastSeenSeq, sinceSeq)
      break

    # Decode ops inside the verified payload (bound opCount BEFORE allocating!).
    var ops: seq[WalOp]
    if not decodeWalFrameOps(raw, payloadStart, frameEnd, ops):
      result.truncatedTail = true
      if frameEnd < raw.len:
        result.corruptMiddle = hasValidFrameAfter(raw, frameEnd, lastSeenSeq, sinceSeq)
      break

    pos = frameEnd
    result.validBytes = pos
    if result.firstSeq == 0'u64:
      result.firstSeq = seqNo
    result.lastSeq = seqNo
    if seqNo > lastSeenSeq:
      lastSeenSeq = seqNo
    if seqNo > sinceSeq and seqNo <= stopAtSeq:
      result.frames.add(
        WalFrame(
          seqNo: seqNo,
          ops: ops,
          fileOffset: int64(frameStart),
          frameLen: frameEnd - frameStart,
        )
      )

proc sliceWalFramesAfter*(
    raw: openArray[byte], sinceSeq: uint64, index: openArray[WalFrameIndexEntry] = []
): tuple[bytes: seq[byte], firstSeq: uint64, lastSeq: uint64, slicedFirstSeq: uint64] =
  ## Extracts raw encoded WAL bytes for all intact frames with `seqNo > sinceSeq`
  ## (for replication streaming with zero re-encoding), also reporting the first
  ## and last intact sequence numbers present in `raw` and the first exported seq.
  var pos = 0
  while pos + WalHeaderSize <= raw.len:
    let frameStart = pos
    if raw[pos] != WalMagic[0] or raw[pos + 1] != WalMagic[1] or
        raw[pos + 2] != WalMagic[2] or raw[pos + 3] != WalMagic[3]:
      break
    pos += 4
    var ver, payLenU, hdrCrc, frameCrc: uint32
    var seqNo: uint64
    if not getU32(raw, pos, ver) or ver != FormatVersion or
        not getU64(raw, pos, seqNo) or seqNo == 0'u64 or seqNo == high(uint64) or
        not getU32(raw, pos, payLenU) or
        not getU32(raw, pos, hdrCrc) or
        not getU32(raw, pos, frameCrc):
      break
    if crc32(raw.toOpenArray(frameStart, frameStart + 19)) != hdrCrc:
      break
    let payloadStart = pos
    var payLen: int
    if not u32Fits(payLenU, raw.len - payloadStart, payLen):
      break
    let frameEnd = payloadStart + payLen
    var c = crc32Update(0xFFFFFFFF'u32, raw.toOpenArray(frameStart, frameStart + 23))
    if payLen > 0:
      c = crc32Update(c, raw.toOpenArray(payloadStart, frameEnd - 1))
    if (not c) != frameCrc:
      break
    # A stale prefix may precede the requested range after compaction. Once
    # the range starts, every frame must be the immediate successor.
    if result.slicedFirstSeq != 0'u64 and seqNo != result.lastSeq + 1'u64:
      break
    # A valid frame from another log can have the expected sequence number.
    # The index covers consecutive frames starting after the snapshot.
    if seqNo > sinceSeq and index.len > 0:
      if seqNo < index[0].seqNo or seqNo - index[0].seqNo >= uint64(index.len):
        break
      let entry = index[int(seqNo - index[0].seqNo)]
      if entry.seqNo != seqNo or entry.length != frameEnd - frameStart or
          entry.frameCrc != frameCrc:
        break
    if result.firstSeq == 0'u64:
      result.firstSeq = seqNo
    result.lastSeq = seqNo
    if seqNo > sinceSeq:
      if result.slicedFirstSeq == 0'u64:
        result.slicedFirstSeq = seqNo
      result.bytes.putRaw(raw.toOpenArray(frameStart, frameEnd - 1))
    pos = frameEnd

proc encodeSnapshot*(
    lastFrameSeq: uint64,
    blocks: openArray[seq[byte]],
    entries: openArray[SnapEntry],
): Result[seq[byte], CowError] =
  ## Encodes a deduplicated point-in-time snapshot with a trailing whole-file
  ## IEEE CRC32. Cloned keys share one physical block index on disk.
  if lastFrameSeq == high(uint64):
    return err(cowErr(cowInvalidArg, "snapshot sequence number out of valid range"))
  if uint64(blocks.len) > uint64(high(uint32)) or uint64(entries.len) > uint64(high(uint32)):
    return err(cowErr(cowFull, "snapshot exceeds uint32 count limit"))
  var estBytes = 28'u64
  for b in blocks:
    if uint64(b.len) > uint64(high(uint32)):
      return err(cowErr(cowFull, "snapshot block exceeds 4GB limit"))
    estBytes += 4'u64 + uint64(b.len)
  for e in entries:
    if uint64(e.key.len) > uint64(high(uint32)):
      return err(cowErr(cowFull, "snapshot key exceeds 4GB limit"))
    if uint64(e.blockIdx) >= uint64(blocks.len):
      return err(cowErr(cowInvalidArg, "snapshot block index out of range"))
    estBytes += 16'u64 + uint64(e.key.len)
  if estBytes > uint64(high(int)):
    return err(cowErr(cowFull, "snapshot exceeds addressable memory"))

  var res = newSeqOfCap[byte](int(estBytes))
  res.putRaw(SnapMagic)
  res.putU32(FormatVersion)
  res.putU64(lastFrameSeq)
  res.putU32(uint32(blocks.len))
  for b in blocks:
    res.putU32(uint32(b.len))
    res.putRaw(b)
  res.putU32(uint32(entries.len))
  for e in entries:
    res.putU32(uint32(e.key.len))
    res.putRaw(e.key)
    res.putU64(e.version)
    res.putU32(e.blockIdx)
  let c = crc32(res)
  res.putU32(c)
  ok(res)

proc storedSnapshotCrc*(raw: openArray[byte]): uint32 {.inline.} =
  ## Read the checksum of an encoded or already verified snapshot.
  var pos = raw.len - 4
  discard getU32(raw, pos, result)

proc verifySnapshotCrc*(raw: openArray[byte]): Result[uint32, CowError] =
  ## Check the image without allocating a decoded copy of all its blocks.
  if raw.len < 28:
    return err(cowErr(cowCorrupt, "snapshot truncated"))
  let actualCrc = crc32(raw.toOpenArray(0, raw.len - 5))
  if actualCrc != storedSnapshotCrc(raw):
    return err(cowErr(cowBitRot, "snapshot checksum mismatch"))
  ok(actualCrc)

proc decodeSnapshot*(raw: openArray[byte]): Result[DecodedSnapshot, CowError] =
  ## Verifies whole-file CRC32 and decodes a deduplicated binary snapshot image.
  ## Bounds all counts against remaining bytes before allocating.
  let checked = verifySnapshotCrc(raw)
  if checked.isErr:
    return err(checked.error)
  let bodyLen = raw.len - 4
  if raw[0] != SnapMagic[0] or raw[1] != SnapMagic[1] or
      raw[2] != SnapMagic[2] or raw[3] != SnapMagic[3]:
    return err(cowErr(cowCorrupt, "invalid snapshot magic"))
  var pos = 4
  var ver, blockCountU: uint32
  var lastSeq: uint64
  if not getU32(raw, pos, ver) or ver != FormatVersion or
      not getU64(raw, pos, lastSeq) or lastSeq == high(uint64) or
      not getU32(raw, pos, blockCountU):
    return err(cowErr(cowCorrupt, "corrupted snapshot header"))

  let maxBlocks = (bodyLen - pos) div 4
  var blockCount: int
  if not u32Fits(blockCountU, maxBlocks, blockCount):
    return err(cowErr(cowCorrupt, "snapshot block count exceeds payload size"))

  var blocks = newSeqOfCap[seq[byte]](blockCount)
  for _ in 0 ..< blockCount:
    var vLenU: uint32
    var vLen: int
    var data: seq[byte]
    if not getU32(raw, pos, vLenU) or
        not u32Fits(vLenU, bodyLen - pos, vLen) or
        not getBytes(raw, pos, vLen, data):
      return err(cowErr(cowCorrupt, "corrupted snapshot block"))
    blocks.add(data)

  var entryCountU: uint32
  if not getU32(raw, pos, entryCountU):
    return err(cowErr(cowCorrupt, "corrupted snapshot entry count"))
  let maxEntries = (bodyLen - pos) div 16
  var entryCount: int
  if not u32Fits(entryCountU, maxEntries, entryCount):
    return err(cowErr(cowCorrupt, "snapshot entry count exceeds payload size"))

  var entries = newSeqOfCap[SnapEntry](entryCount)
  var seenKeys = initHashSet[string]()
  for _ in 0 ..< entryCount:
    var kLenU, blkIdx: uint32
    var kLen: int
    var key: string
    var kVer: uint64
    if not getU32(raw, pos, kLenU) or
        not u32Fits(kLenU, bodyLen - pos, kLen) or
        not getString(raw, pos, kLen, key) or
        not getU64(raw, pos, kVer) or
        not getU32(raw, pos, blkIdx) or
        uint64(blkIdx) >= uint64(blockCount):
      return err(cowErr(cowCorrupt, "corrupted snapshot entry"))
    if key in seenKeys:
      return err(cowErr(cowCorrupt, "duplicate key in snapshot"))
    seenKeys.incl(key)
    entries.add(SnapEntry(key: key, version: kVer, blockIdx: blkIdx))

  if pos != bodyLen:
    return err(cowErr(cowCorrupt, "snapshot trailing bytes"))
  ok(DecodedSnapshot(lastFrameSeq: lastSeq, blocks: blocks, entries: entries))
