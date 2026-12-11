## Binary CRC32-framed WAL & deduplicated snapshot codec (`cow/wal.nim`).
##
## Uses the exact same binary framing for both RAM-only volumes (simulation
## crash/torn-tail testing & replication streaming) and disk-backed directories.
##
## WAL frame wire layout (little-endian):
##
## .. code-block::
##
##   [4B magic "CWAL"] [4B version=1] [8B frameSeq] [4B payloadLen] [4B crc32]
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

import ../[crc32, types]

const
  WalMagic* = [byte('C'), byte('W'), byte('A'), byte('L')]
  SnapMagic* = [byte('C'), byte('S'), byte('N'), byte('P')]
  FormatVersion* = 1'u32
  WalHeaderSize* = 24
  WalMaxPayloadBytes* =
    when sizeof(int) > 4:
      uint64(high(uint32)) - uint64(WalHeaderSize)
    else:
      uint64(high(int)) - uint64(WalHeaderSize)

type
  WalFrame* = object
    seqNo*: uint64
    ops*: seq[WalOp]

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

proc getU64(src: openArray[byte], pos: var int, val: var uint64): bool {.inline.} =
  if pos < 0 or pos > src.len - 8:
    return false
  var acc = 0'u64
  for i in 0 ..< 8:
    acc = acc or (uint64(src[pos + i]) shl (i * 8))
  pos += 8
  val = acc
  true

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

proc encodeWalFrame*(
    seqNo: uint64, ops: openArray[WalOp]
): Result[seq[byte], CowError] =
  ## Encodes an atomic batch of `ops` into a CRC32-protected binary WAL frame.
  ## Returns `cowFull` if the frame payload would exceed the 4 GiB wire limit.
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
  # CRC covers header[0..19] + payload.
  var crc = crc32Update(0xFFFFFFFF'u32, res)
  crc = crc32Update(crc, payload)
  res.putU32(not crc)
  res.putRaw(payload)
  ok(res)

proc validateOpsPayload(raw: openArray[byte], payloadStart, frameEnd: int): bool =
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

proc hasValidFrameAfter(
    raw: openArray[byte], startPos: int, lastValidSeq: uint64
): bool =
  ## Scans `raw[startPos ..< raw.len]` in bounded linear O(N) CRC work for any
  ## subsequent intact, structurally-valid WAL frame whose sequence number
  ## strictly follows a skipped/corrupted frame (`seqNo >= lastValidSeq + 2`)
  ## and either ends cleanly at EOF or chains directly into the next WAL magic.
  var i = startPos
  var crcBudget = max(4096'i64, int64(raw.len) * 2'i64)
  let minNextSeq =
    if lastValidSeq <= high(uint64) - 2'u64:
      lastValidSeq + 2'u64
    else:
      high(uint64)
  while i + WalHeaderSize <= raw.len and crcBudget > 0'i64:
    if raw[i] == WalMagic[0] and raw[i + 1] == WalMagic[1] and
        raw[i + 2] == WalMagic[2] and raw[i + 3] == WalMagic[3]:
      var p = i + 4
      var ver, payLenU, storedCrc: uint32
      var seqNo: uint64
      var payLen: int
      if getU32(raw, p, ver) and ver == FormatVersion and
          getU64(raw, p, seqNo) and seqNo >= minNextSeq and
          getU32(raw, p, payLenU) and
          getU32(raw, p, storedCrc):
        let payloadStart = p
        if u32Fits(payLenU, raw.len - payloadStart, payLen):
          let frameEnd = payloadStart + payLen
          # Require either clean EOF at frameEnd OR another plausible WAL header
          # right at frameEnd (rules out embedded frames inside torn Put values!).
          let plausibleEnd =
            frameEnd == raw.len or
            (frameEnd + 4 <= raw.len and
              raw[frameEnd] == WalMagic[0] and raw[frameEnd + 1] == WalMagic[1] and
              raw[frameEnd + 2] == WalMagic[2] and raw[frameEnd + 3] == WalMagic[3])
          if plausibleEnd:
            let work = int64(20 + payLen)
            if work <= crcBudget:
              crcBudget -= work
              var c = crc32Update(0xFFFFFFFF'u32, raw.toOpenArray(i, i + 19))
              if payLen > 0:
                c = crc32Update(c, raw.toOpenArray(payloadStart, frameEnd - 1))
              if (not c) == storedCrc and validateOpsPayload(raw, payloadStart, frameEnd):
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
  ## `corruptMiddle = false`) from corruption followed by later intact frames
  ## (`corruptMiddle = true`).
  var pos = 0
  var lastSeenSeq = sinceSeq
  while pos < raw.len:
    let frameStart = pos
    if pos + WalHeaderSize > raw.len:
      result.truncatedTail = true
      break
    if raw[pos] != WalMagic[0] or raw[pos + 1] != WalMagic[1] or
        raw[pos + 2] != WalMagic[2] or raw[pos + 3] != WalMagic[3]:
      result.truncatedTail = true
      result.corruptMiddle = hasValidFrameAfter(raw, frameStart + 1, lastSeenSeq)
      break
    pos += 4
    var ver, payLenU, storedCrc: uint32
    var seqNo: uint64
    if not getU32(raw, pos, ver) or ver != FormatVersion or
        not getU64(raw, pos, seqNo) or
        not getU32(raw, pos, payLenU) or
        not getU32(raw, pos, storedCrc):
      result.truncatedTail = true
      result.corruptMiddle = hasValidFrameAfter(raw, frameStart + 1, lastSeenSeq)
      break
    let payloadStart = pos
    var payLen: int
    if not u32Fits(payLenU, raw.len - payloadStart, payLen):
      result.truncatedTail = true
      result.corruptMiddle = hasValidFrameAfter(raw, frameStart + 1, lastSeenSeq)
      break
    let frameEnd = payloadStart + payLen
    # Verify IEEE CRC32 over header[0..19] + payload.
    var c = crc32Update(0xFFFFFFFF'u32, raw.toOpenArray(frameStart, frameStart + 19))
    if payLen > 0:
      c = crc32Update(c, raw.toOpenArray(payloadStart, frameEnd - 1))
    if (not c) != storedCrc:
      result.truncatedTail = true
      # Always scan from frameStart + 1 (NOT frameEnd!) so a single bit-flip in
      # payloadLen cannot jump past intact later frames!
      result.corruptMiddle = hasValidFrameAfter(raw, frameStart + 1, lastSeenSeq)
      break

    # Decode ops inside the verified payload (bound opCount BEFORE allocating!).
    var pPos = payloadStart
    var opCountU: uint32
    if not getU32(raw, pPos, opCountU):
      result.truncatedTail = true
      result.corruptMiddle = hasValidFrameAfter(raw, frameStart + 1, lastSeenSeq)
      break
    let maxPossibleOps = (frameEnd - pPos) div 5
    var opCount: int
    if not u32Fits(opCountU, maxPossibleOps, opCount):
      result.truncatedTail = true
      result.corruptMiddle = hasValidFrameAfter(raw, frameStart + 1, lastSeenSeq)
      break
    var ops = newSeqOfCap[WalOp](opCount)
    var bad = false
    for _ in 0 ..< opCount:
      if pPos >= frameEnd:
        bad = true
        break
      let tag = raw[pPos]
      inc pPos
      var keyLenU: uint32
      var keyLen: int
      var key: string
      if not getU32(raw, pPos, keyLenU) or
          not u32Fits(keyLenU, frameEnd - pPos, keyLen) or
          not getString(raw, pPos, keyLen, key):
        bad = true
        break
      case tag
      of 1'u8: # Put
        var valLenU: uint32
        var valLen: int
        var data: seq[byte]
        if not getU32(raw, pPos, valLenU) or
            not u32Fits(valLenU, frameEnd - pPos, valLen) or
            not getBytes(raw, pPos, valLen, data):
          bad = true
          break
        ops.add(WalOp(kind: CowOpKind.Put, key: key, data: data))
      of 2'u8: # Del
        ops.add(WalOp(kind: CowOpKind.Del, key: key))
      of 3'u8: # Patch
        var offU, dLenU: uint32
        var dLen: int
        var data: seq[byte]
        if not getU32(raw, pPos, offU) or not getU32(raw, pPos, dLenU) or
            not u32Fits(dLenU, frameEnd - pPos, dLen) or
            not getBytes(raw, pPos, dLen, data):
          bad = true
          break
        ops.add(WalOp(kind: CowOpKind.Patch, key: key, offset: int64(offU), data: data))
      of 4'u8: # DelRange
        var hasStopFlag, sLenU: uint32
        var sLen: int
        var stopData: seq[byte]
        if not getU32(raw, pPos, hasStopFlag) or hasStopFlag > 1'u32 or
            not getU32(raw, pPos, sLenU) or
            not u32Fits(sLenU, frameEnd - pPos, sLen) or
            not getBytes(raw, pPos, sLen, stopData):
          bad = true
          break
        ops.add(WalOp(kind: CowOpKind.DelRange, key: key, offset: int64(hasStopFlag), data: stopData))
      of 5'u8: # Clone
        var dLenU: uint32
        var dLen: int
        var dstData: seq[byte]
        if not getU32(raw, pPos, dLenU) or
            not u32Fits(dLenU, frameEnd - pPos, dLen) or
            not getBytes(raw, pPos, dLen, dstData):
          bad = true
          break
        ops.add(WalOp(kind: CowOpKind.Clone, key: key, data: dstData))
      else:
        bad = true
        break
    if bad or pPos != frameEnd:
      result.truncatedTail = true
      result.corruptMiddle = hasValidFrameAfter(raw, frameStart + 1, lastSeenSeq)
      break

    pos = frameEnd
    result.validBytes = pos
    if result.firstSeq == 0'u64:
      result.firstSeq = seqNo
    result.lastSeq = seqNo
    if seqNo > lastSeenSeq:
      lastSeenSeq = seqNo
    if seqNo > sinceSeq and seqNo <= stopAtSeq:
      result.frames.add(WalFrame(seqNo: seqNo, ops: ops))

proc sliceWalFramesAfter*(
    raw: openArray[byte], sinceSeq: uint64
): tuple[bytes: seq[byte], firstSeq: uint64, lastSeq: uint64] =
  ## Extracts raw encoded WAL bytes for all intact frames with `seqNo > sinceSeq`
  ## (for replication streaming with zero re-encoding), also reporting the first
  ## and last intact sequence numbers present in `raw`.
  var pos = 0
  while pos + WalHeaderSize <= raw.len:
    let frameStart = pos
    if raw[pos] != WalMagic[0] or raw[pos + 1] != WalMagic[1] or
        raw[pos + 2] != WalMagic[2] or raw[pos + 3] != WalMagic[3]:
      break
    pos += 4
    var ver, payLenU, storedCrc: uint32
    var seqNo: uint64
    if not getU32(raw, pos, ver) or ver != FormatVersion or
        not getU64(raw, pos, seqNo) or
        not getU32(raw, pos, payLenU) or
        not getU32(raw, pos, storedCrc):
      break
    let payloadStart = pos
    var payLen: int
    if not u32Fits(payLenU, raw.len - payloadStart, payLen):
      break
    let frameEnd = payloadStart + payLen
    var c = crc32Update(0xFFFFFFFF'u32, raw.toOpenArray(frameStart, frameStart + 19))
    if payLen > 0:
      c = crc32Update(c, raw.toOpenArray(payloadStart, frameEnd - 1))
    if (not c) != storedCrc:
      break
    if result.firstSeq == 0'u64:
      result.firstSeq = seqNo
    result.lastSeq = seqNo
    if seqNo > sinceSeq:
      result.bytes.putRaw(raw.toOpenArray(frameStart, frameEnd - 1))
    pos = frameEnd

proc encodeSnapshot*(
    lastFrameSeq: uint64,
    blocks: openArray[seq[byte]],
    entries: openArray[SnapEntry],
): Result[seq[byte], CowError] =
  ## Encodes a deduplicated point-in-time snapshot with a trailing whole-file
  ## IEEE CRC32. Cloned keys share one physical block index on disk.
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

proc decodeSnapshot*(raw: openArray[byte]): Result[DecodedSnapshot, CowError] =
  ## Verifies whole-file CRC32 and decodes a deduplicated binary snapshot image.
  ## Bounds all counts against remaining bytes before allocating.
  if raw.len < 28:
    return err(cowErr(cowCorrupt, "snapshot truncated"))
  let bodyLen = raw.len - 4
  var crcPos = bodyLen
  var storedCrc: uint32
  discard getU32(raw, crcPos, storedCrc)
  let actualCrc = crc32(raw.toOpenArray(0, bodyLen - 1))
  if actualCrc != storedCrc:
    return err(cowErr(cowBitRot, "snapshot checksum mismatch"))

  if raw[0] != SnapMagic[0] or raw[1] != SnapMagic[1] or
      raw[2] != SnapMagic[2] or raw[3] != SnapMagic[3]:
    return err(cowErr(cowCorrupt, "invalid snapshot magic"))
  var pos = 4
  var ver, blockCountU: uint32
  var lastSeq: uint64
  if not getU32(raw, pos, ver) or ver != FormatVersion or
      not getU64(raw, pos, lastSeq) or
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
    entries.add(SnapEntry(key: key, version: kVer, blockIdx: blkIdx))

  if pos != bodyLen:
    return err(cowErr(cowCorrupt, "snapshot trailing bytes"))
  ok(DecodedSnapshot(lastFrameSeq: lastSeq, blocks: blocks, entries: entries))
