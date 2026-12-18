## Binary CRC32-framed WAL & deduplicated snapshot codec (`cow/private/wal.nim`).
##
## Uses the exact same binary framing for both RAM-only volumes (simulation
## crash/torn-tail testing & replication streaming) and disk-backed directories.
##
## WAL frame wire layout (format version 1, little-endian):
##
## .. code-block::
##
##   [4B magic "CWAL"] [4B version=1] [4B flags=0] [8B lineageId]
##   [8B frameSeq] [4B payloadLen]
##   [4B headerCrc32(bytes 0..31)] [4B frameCrc32(bytes 0..31 + payload)]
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
## Deduplicated snapshot wire layout (format version 1, little-endian):
##
## .. code-block::
##
##   [4B magic "CSNP"] [4B version=1] [4B flags=0] [8B lineageId]
##   [8B lastFrameSeq] [4B headerCrc32(bytes 0..27)]
##   [4B blockCount]
##   repeat blockCount:
##     [4B valLen] [valLen bytes]
##   [4B entryCount]
##   repeat entryCount:
##     [4B keyLen] [keyLen bytes] [8B version] [4B blockIdx]
##   [4B crc32(bytes 0..27 + bytes 32..end-5)]
##
## The frame CRC and the snapshot footer CRC do not cover the header CRC. The
## CRC32 of a block followed by its own CRC32 is the same constant for each
## block. Thus an outer CRC that covers the header CRC does not see a change
## from one valid header to a different valid header.
##
## Format rules for all versions:
## * Every format version keeps the header fields up to and including the
##   header CRC at the offsets above. Thus a reader can always check the magic
##   and the header CRC of a frame or snapshot from a newer writer.
## * A reader checks the magic and the header CRC first. If both are correct
##   but the version or the flags are unknown, the reader returns
##   `cowUnsupportedFormat` and does not change the file.
## * `lineageId` identifies one database history. The value `0` means that the
##   history is not known. Volumes never write `0`.

{.push raises: [].}

import std/sets
import ../[crc32, types]

const
  WalMagic* = [byte('C'), byte('W'), byte('A'), byte('L')]
  SnapMagic* = [byte('C'), byte('S'), byte('N'), byte('P')]
  FormatVersion* = 1'u32
  WalHeaderSize* = 40
    ## Size of the WAL frame header, including both checksums.
  WalHdrCrcSpan* = 32
    ## Number of WAL header bytes that the header CRC covers.
  WalFrameCrcPos* = 36
    ## Byte offset of the frame CRC inside the WAL header.
  SnapHeaderSize* = 32
    ## Size of the snapshot header, including the header CRC.
  SnapHdrCrcSpan* = 28
    ## Number of snapshot header bytes that the header CRC covers.
  SnapMinSize* = SnapHeaderSize + 4 + 4 + 4
    ## Smallest valid snapshot: header, block count, entry count, file CRC.
  WalMaxPayloadBytes* =
    when sizeof(int) > 4:
      uint64(high(uint32)) - uint64(WalHeaderSize)
    else:
      uint64(high(int)) - uint64(WalHeaderSize)

type
  WalFrame* = object
    seqNo*: uint64
    lineageId*: uint64
    ops*: seq[WalOp]
    fileOffset*: int64
    frameLen*: int

  WalFrameIndexEntry* = object
    seqNo*: uint64
    offset*: int64
    payloadLen*: uint32
    frameCrc*: uint32
    lineageId*: uint64 ## Lineage ID in the frame header.

  WalHeader* = object
    ## Decoded fields of a WAL frame header.
    version*: uint32
    flags*: uint32
    lineageId*: uint64
    seqNo*: uint64
    payloadLen*: uint32
    frameCrc*: uint32

  WalHeaderCheck* = enum
    whcValid       ## Magic, header CRC, version, flags and sequence are correct.
    whcBad         ## Bad magic, bad header CRC or bad sequence. This is not a frame.
    whcUnsupported ## Magic and header CRC are correct. The version or flags are unknown.

  WalOpsCheck* = enum
    wocValid       ## All ops decode and fill the payload exactly.
    wocMalformed   ## The op structure is not correct.
    wocUnsupported ## The payload has an op kind that this reader does not know.

  WalDecodeResult* = object
    frames*: seq[WalFrame]
    validBytes*: int
    truncatedTail*: bool
    corruptMiddle*: bool ## True if a valid intact frame exists AFTER the corrupted frame.
    unsupported*: bool   ## True if a frame from a newer format stopped the decode.
    mixedLineage*: bool  ## True if two frames have different non-zero lineage IDs.
    lineageId*: uint64   ## Lineage ID of the first intact frame (0 if none).
    firstSeq*: uint64    ## Sequence number of first intact frame in the WAL (0 if none).
    lastSeq*: uint64     ## Sequence number of last intact frame in the WAL (0 if none).

  SnapEntry* = object
    key*: string
    version*: uint64
    blockIdx*: uint32

  SnapshotHeader* = object
    ## Decoded fields of a snapshot header.
    lineageId*: uint64
    lastFrameSeq*: uint64

  DecodedSnapshot* = object
    lineageId*: uint64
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

func storeU32(dst: var openArray[byte], pos: int, v: uint32) {.inline.} =
  for i in 0 ..< 4:
    dst[pos + i] = byte((v shr (i * 8)) and 0xFF'u32)

func storeU64(dst: var openArray[byte], pos: int, v: uint64) {.inline.} =
  for i in 0 ..< 8:
    dst[pos + i] = byte((v shr (i * 8)) and 0xFF'u64)

func loadU32(src: openArray[byte], pos: int): uint32 {.inline.} =
  uint32(src[pos]) or
    (uint32(src[pos + 1]) shl 8) or
    (uint32(src[pos + 2]) shl 16) or
    (uint32(src[pos + 3]) shl 24)

func loadU64(src: openArray[byte], pos: int): uint64 {.inline.} =
  for i in 0 ..< 8:
    result = result or (uint64(src[pos + i]) shl (i * 8))

proc getU32(src: openArray[byte], pos: var int, val: var uint32): bool {.inline.} =
  if pos < 0 or pos > src.len - 4:
    return false
  val = loadU32(src, pos)
  pos += 4
  true

proc getU64(src: openArray[byte], pos: var int, val: var uint64): bool {.inline.} =
  if pos < 0 or pos > src.len - 8:
    return false
  val = loadU64(src, pos)
  pos += 8
  true

# --- WAL frame header --------------------------------------------------------

func hasWalMagicAt(raw: openArray[byte], pos: int): bool {.inline.} =
  pos >= 0 and pos + 4 <= raw.len and
    raw[pos] == WalMagic[0] and raw[pos + 1] == WalMagic[1] and
    raw[pos + 2] == WalMagic[2] and raw[pos + 3] == WalMagic[3]

func walFrameCrcSeed*(hdr: openArray[byte]): uint32 {.inline.} =
  ## Returns the CRC32 state after the WAL header fields (bytes
  ## `0 ..< WalHdrCrcSpan`). The frame CRC continues from it over the payload.
  ## It does not cover the header CRC or the frame CRC.
  crc32Update(0xFFFFFFFF'u32, hdr.toOpenArray(0, WalHdrCrcSpan - 1))

func snapCrcSeed*(hdr: openArray[byte]): uint32 {.inline.} =
  ## Returns the CRC32 state after the snapshot header fields (bytes
  ## `0 ..< SnapHdrCrcSpan`). The footer CRC continues from it over the bytes
  ## from `SnapHeaderSize` to the footer. It does not cover the header CRC.
  crc32Update(0xFFFFFFFF'u32, hdr.toOpenArray(0, SnapHdrCrcSpan - 1))

func snapshotBodyCrc*(raw: openArray[byte]): uint32 =
  ## Returns the footer CRC that a complete image `raw` must have. The caller
  ## makes sure that `raw.len >= SnapHeaderSize + 4`.
  var c = snapCrcSeed(raw)
  if raw.len - 4 > SnapHeaderSize:
    c = crc32Update(c, raw.toOpenArray(SnapHeaderSize, raw.len - 5))
  not c

proc checkWalHeader*(hdr: openArray[byte], outHdr: var WalHeader): WalHeaderCheck =
  ## Checks a WAL frame header in this order: magic, header CRC, version and
  ## flags, sequence number. The version and the flags are read only after the
  ## header CRC is correct.
  if hdr.len < WalHeaderSize or not hasWalMagicAt(hdr, 0):
    return whcBad
  if crc32(hdr.toOpenArray(0, WalHdrCrcSpan - 1)) != loadU32(hdr, WalHdrCrcSpan):
    return whcBad
  outHdr = WalHeader(
    version: loadU32(hdr, 4),
    flags: loadU32(hdr, 8),
    lineageId: loadU64(hdr, 12),
    seqNo: loadU64(hdr, 20),
    payloadLen: loadU32(hdr, 28),
    frameCrc: loadU32(hdr, WalFrameCrcPos),
  )
  if outHdr.version != FormatVersion or outHdr.flags != 0'u32:
    return whcUnsupported
  if outHdr.seqNo == 0'u64 or outHdr.seqNo == high(uint64):
    return whcBad
  whcValid

proc walFrameChecksum*(frame: openArray[byte]): uint32 {.inline.} =
  ## Read the checksum from an encoded or already verified frame.
  if frame.len >= WalHeaderSize:
    result = loadU32(frame, WalFrameCrcPos)

proc walFrameLineage*(frame: openArray[byte]): uint64 {.inline.} =
  ## Read the lineage ID from an encoded or already verified frame.
  if frame.len >= WalHeaderSize:
    result = loadU64(frame, 12)

func length*(entry: WalFrameIndexEntry): int {.inline.} =
  WalHeaderSize + int(entry.payloadLen)

proc matchesWalHeader*(header: openArray[byte], entry: WalFrameIndexEntry): bool =
  ## Verify the previous frame's identity without rescanning its payload.
  var h: WalHeader
  checkWalHeader(header, h) == whcValid and h.seqNo == entry.seqNo and
    h.lineageId == entry.lineageId and h.payloadLen == entry.payloadLen and
    h.frameCrc == entry.frameCrc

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

proc writeWalHeader(
    frame: var openArray[byte], seqNo, lineageId: uint64, payloadLen: uint32
) {.inline.} =
  for i in 0 ..< 4:
    frame[i] = WalMagic[i]
  storeU32(frame, 4, FormatVersion)
  storeU32(frame, 8, 0'u32)
  storeU64(frame, 12, lineageId)
  storeU64(frame, 20, seqNo)
  storeU32(frame, 28, payloadLen)
  storeU32(frame, WalHdrCrcSpan, crc32(frame.toOpenArray(0, WalHdrCrcSpan - 1)))

proc sealWalFrameCrc(frame: var openArray[byte], totalLen: int) {.inline.} =
  var crc = walFrameCrcSeed(frame)
  if totalLen > WalHeaderSize:
    crc = crc32Update(crc, frame.toOpenArray(WalHeaderSize, totalLen - 1))
  storeU32(frame, WalFrameCrcPos, not crc)

proc buildWalFrameFromRawOps*(
    seqNo: uint64,
    lineageId: uint64,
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
  writeWalHeader(frame, seqNo, lineageId, uint32(payloadLen64))
  storeU32(frame, WalHeaderSize, uint32(opCount))
  if part1Len > 0:
    copyMem(addr frame[WalHeaderSize + 4], part1, part1Len)
  if part2.len > 0:
    copyMem(addr frame[WalHeaderSize + 4 + part1Len], unsafeAddr part2[0], part2.len)
  sealWalFrameCrc(frame, totalLen)
  ok(frame)

proc encodeWalFrame*(
    seqNo: uint64, ops: openArray[WalOp], lineageId = 0'u64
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

  var res = newSeqOfCap[byte](WalHeaderSize + int(totalPayload))
  res.setLen(WalHeaderSize)
  res.putU32(uint32(ops.len))
  for op in ops:
    res.add(byte(ord(op.kind)))
    res.putU32(uint32(op.key.len))
    res.putRaw(op.key)
    case op.kind
    of CowOpKind.Put, CowOpKind.Clone:
      res.putU32(uint32(op.data.len))
      res.putRaw(op.data)
    of CowOpKind.Patch:
      res.putU32(uint32(op.offset))
      res.putU32(uint32(op.data.len))
      res.putRaw(op.data)
    of CowOpKind.Del:
      discard
    of CowOpKind.DelRange:
      res.putU32(if op.offset != 0'i64: 1'u32 else: 0'u32)
      res.putU32(uint32(op.data.len))
      res.putRaw(op.data)
  writeWalHeader(res, seqNo, lineageId, uint32(totalPayload))
  sealWalFrameCrc(res, res.len)
  ok(res)

# --- WAL frame payload --------------------------------------------------------

proc validateOpsPayload*(raw: openArray[byte], payloadStart, frameEnd: int): WalOpsCheck =
  ## Validates structural syntax of ops inside a CRC-verified WAL payload
  ## without allocating (used during O(N) mid-WAL corruption detection).
  var pPos = payloadStart
  var opCount: uint32
  if not getU32(raw, pPos, opCount):
    return wocMalformed
  let maxOps = (frameEnd - pPos) div 5
  if uint64(opCount) > uint64(maxOps):
    return wocMalformed
  for _ in 0'u32 ..< opCount:
    if pPos >= frameEnd:
      return wocMalformed
    let tag = raw[pPos]
    inc pPos
    var keyLenU: uint32
    var keyLen: int
    if not getU32(raw, pPos, keyLenU) or not u32Fits(keyLenU, frameEnd - pPos, keyLen):
      return wocMalformed
    pPos += keyLen
    case tag
    of 1'u8, 5'u8: # Put, Clone
      var dLenU: uint32
      var dLen: int
      if not getU32(raw, pPos, dLenU) or not u32Fits(dLenU, frameEnd - pPos, dLen):
        return wocMalformed
      pPos += dLen
    of 2'u8: # Del
      discard
    of 3'u8: # Patch
      var offU, dLenU: uint32
      var dLen: int
      if not getU32(raw, pPos, offU) or not getU32(raw, pPos, dLenU) or
          not u32Fits(dLenU, frameEnd - pPos, dLen):
        return wocMalformed
      pPos += dLen
    of 4'u8: # DelRange
      var hasStopFlag, sLenU: uint32
      var sLen: int
      if not getU32(raw, pPos, hasStopFlag) or hasStopFlag > 1'u32 or
          not getU32(raw, pPos, sLenU) or not u32Fits(sLenU, frameEnd - pPos, sLen):
        return wocMalformed
      pPos += sLen
    else:
      # The frame CRC is correct, so a newer writer made this op.
      return wocUnsupported
  if pPos == frameEnd: wocValid else: wocMalformed

proc decodeWalFrameOps*(
    raw: openArray[byte],
    payloadStart, frameEnd: int,
    outOps: var seq[WalOp],
): WalOpsCheck =
  ## Decodes all operations from a CRC32-verified WAL frame payload slice
  ## `raw[payloadStart ..< frameEnd]`, bounding `opCount` before allocating.
  var pPos = payloadStart
  var opCountU: uint32
  if not getU32(raw, pPos, opCountU):
    return wocMalformed
  let maxPossibleOps = (frameEnd - pPos) div 5
  var opCount: int
  if not u32Fits(opCountU, maxPossibleOps, opCount):
    return wocMalformed
  outOps = newSeqOfCap[WalOp](opCount)
  for _ in 0 ..< opCount:
    if pPos >= frameEnd:
      return wocMalformed
    let tag = raw[pPos]
    inc pPos
    if tag < 1'u8 or tag > 5'u8:
      return wocUnsupported
    var keyLenU: uint32
    var keyLen: int
    var key: string
    if not getU32(raw, pPos, keyLenU) or
        not u32Fits(keyLenU, frameEnd - pPos, keyLen) or
        not getString(raw, pPos, keyLen, key):
      return wocMalformed
    case tag
    of 1'u8: # Put
      var valLenU: uint32
      var valLen: int
      var data: seq[byte]
      if not getU32(raw, pPos, valLenU) or
          not u32Fits(valLenU, frameEnd - pPos, valLen) or
          not getBytes(raw, pPos, valLen, data):
        return wocMalformed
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
        return wocMalformed
      outOps.add(WalOp(kind: CowOpKind.Patch, key: key, offset: int64(offU), data: data))
    of 4'u8: # DelRange
      var hasStopFlag, sLenU: uint32
      var sLen: int
      var stopData: seq[byte]
      if not getU32(raw, pPos, hasStopFlag) or hasStopFlag > 1'u32 or
          not getU32(raw, pPos, sLenU) or
          not u32Fits(sLenU, frameEnd - pPos, sLen) or
          not getBytes(raw, pPos, sLen, stopData):
        return wocMalformed
      outOps.add(WalOp(kind: CowOpKind.DelRange, key: key, offset: int64(hasStopFlag), data: stopData))
    else: # Clone
      var dLenU: uint32
      var dLen: int
      var dstData: seq[byte]
      if not getU32(raw, pPos, dLenU) or
          not u32Fits(dLenU, frameEnd - pPos, dLen) or
          not getBytes(raw, pPos, dLen, dstData):
        return wocMalformed
      outOps.add(WalOp(kind: CowOpKind.Clone, key: key, data: dstData))
  if pPos == frameEnd: wocValid else: wocMalformed

proc frameCrcMatches(raw: openArray[byte], pos, payloadStart, frameEnd: int, expected: uint32): bool {.inline.} =
  var c = walFrameCrcSeed(raw.toOpenArray(pos, pos + WalHeaderSize - 1))
  if frameEnd > payloadStart:
    c = crc32Update(c, raw.toOpenArray(payloadStart, frameEnd - 1))
  (not c) == expected

proc isValidWalFrameAt(
    raw: openArray[byte], pos: int, minSeq: uint64
): bool =
  ## Returns `true` if `raw[pos ..]` holds an intact frame with `seqNo >= minSeq`,
  ## or a frame from a newer format whose header CRC is correct.
  if pos < 0 or pos + WalHeaderSize > raw.len:
    return false
  var h: WalHeader
  case checkWalHeader(raw.toOpenArray(pos, pos + WalHeaderSize - 1), h)
  of whcBad:
    return false
  of whcUnsupported:
    return true
  of whcValid:
    discard
  if h.seqNo < minSeq:
    return false
  let payloadStart = pos + WalHeaderSize
  var payLen: int
  if not u32Fits(h.payloadLen, raw.len - payloadStart, payLen):
    return false
  let frameEnd = payloadStart + payLen
  frameCrcMatches(raw, pos, payloadStart, frameEnd, h.frameCrc) and
    validateOpsPayload(raw, payloadStart, frameEnd) != wocMalformed

proc hasValidFrameAfter(
    raw: openArray[byte], startPos: int, lastValidSeq: uint64, sinceSeq: uint64 = 0'u64
): bool =
  ## Scans `raw[startPos ..< raw.len]` in bounded linear O(N) CRC work for any
  ## subsequent intact, header-CRC & frame-CRC verified WAL frame whose sequence
  ## strictly follows a skipped/corrupted frame (`seqNo >= lastValidSeq + 2`) AND
  ## exceeds `sinceSeq` (frames `<= sinceSeq` are already superseded by an intact
  ## snapshot and cannot mask live data loss). A frame from a newer format with
  ## a correct header CRC also counts.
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
    if hasWalMagicAt(raw, i):
      # A header check costs at most 32 CRC bytes, and the magic cannot overlap
      # itself, so all header checks together stay below 8 bytes of CRC work per
      # input byte. The budget bounds the payload CRC work only.
      var h: WalHeader
      case checkWalHeader(raw.toOpenArray(i, i + WalHeaderSize - 1), h)
      of whcUnsupported:
        return true
      of whcBad:
        discard
      of whcValid:
        let payloadStart = i + WalHeaderSize
        var payLen: int
        if h.seqNo >= minNextSeq and u32Fits(h.payloadLen, raw.len - payloadStart, payLen):
          let work = int64(WalHdrCrcSpan + payLen)
          if work > crcBudget:
            return true # Budget exhausted -> conservatively refuse silent truncation!
          crcBudget -= work
          let frameEnd = payloadStart + payLen
          if frameCrcMatches(raw, i, payloadStart, frameEnd, h.frameCrc) and
              validateOpsPayload(raw, payloadStart, frameEnd) != wocMalformed:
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
  ## of genuinely truncated tail frames. A frame from a newer format, or a frame
  ## of a different lineage, stops the decode with `unsupported = true` or
  ## `mixedLineage = true`. These flags never set `truncatedTail`.
  var pos = 0
  var lastSeenSeq = 0'u64
  while pos < raw.len:
    let frameStart = pos
    if pos + WalHeaderSize > raw.len:
      result.truncatedTail = true
      break
    var h: WalHeader
    let hc = checkWalHeader(raw.toOpenArray(frameStart, frameStart + WalHeaderSize - 1), h)
    if hc == whcUnsupported:
      result.unsupported = true
      break
    if hc == whcBad:
      result.truncatedTail = true
      result.corruptMiddle = hasValidFrameAfter(raw, frameStart + 1, lastSeenSeq, sinceSeq)
      break
    let payloadStart = frameStart + WalHeaderSize
    var payLen: int
    if not u32Fits(h.payloadLen, raw.len - payloadStart, payLen):
      # Header CRC passed -> payloadLen is intact and file genuinely ended
      # mid-payload (proven torn tail; never scan inside torn value bytes!).
      result.truncatedTail = true
      result.corruptMiddle = false
      break
    let frameEnd = payloadStart + payLen
    if not frameCrcMatches(raw, frameStart, payloadStart, frameEnd, h.frameCrc):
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
    case decodeWalFrameOps(raw, payloadStart, frameEnd, ops)
    of wocUnsupported:
      result.unsupported = true
      break
    of wocMalformed:
      result.truncatedTail = true
      if frameEnd < raw.len:
        result.corruptMiddle = hasValidFrameAfter(raw, frameEnd, lastSeenSeq, sinceSeq)
      break
    of wocValid:
      discard

    if h.lineageId != 0'u64:
      if result.lineageId == 0'u64:
        result.lineageId = h.lineageId
      elif h.lineageId != result.lineageId:
        result.mixedLineage = true
        break
    pos = frameEnd
    result.validBytes = pos
    if result.firstSeq == 0'u64:
      result.firstSeq = h.seqNo
    result.lastSeq = h.seqNo
    if h.seqNo > lastSeenSeq:
      lastSeenSeq = h.seqNo
    if h.seqNo > sinceSeq and h.seqNo <= stopAtSeq:
      result.frames.add(
        WalFrame(
          seqNo: h.seqNo,
          lineageId: h.lineageId,
          ops: ops,
          fileOffset: int64(frameStart),
          frameLen: frameEnd - frameStart,
        )
      )

proc sliceWalFramesAfter*(
    raw: openArray[byte],
    sinceSeq: uint64,
    index: openArray[WalFrameIndexEntry] = [],
    stopAtSeq = high(uint64),
    maxBytes = 0'i64,
): tuple[bytes: seq[byte], firstSeq: uint64, lastSeq: uint64, slicedFirstSeq: uint64, budgetCut: bool] =
  ## Extracts raw encoded WAL bytes for all intact frames with
  ## `sinceSeq < seqNo <= stopAtSeq` (for replication streaming with zero
  ## re-encoding), also reporting the first and last intact sequence numbers
  ## read from `raw` and the first exported seq. With `maxBytes > 0`, stops
  ## before a frame that would make the output larger than `maxBytes`, but
  ## always exports at least one frame (`budgetCut = true` when it stops so).
  var pos = 0
  while pos + WalHeaderSize <= raw.len:
    let frameStart = pos
    var h: WalHeader
    if checkWalHeader(raw.toOpenArray(frameStart, frameStart + WalHeaderSize - 1), h) != whcValid:
      break
    let payloadStart = frameStart + WalHeaderSize
    var payLen: int
    if not u32Fits(h.payloadLen, raw.len - payloadStart, payLen):
      break
    let frameEnd = payloadStart + payLen
    if not frameCrcMatches(raw, frameStart, payloadStart, frameEnd, h.frameCrc):
      break
    let seqNo = h.seqNo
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
          entry.frameCrc != h.frameCrc or entry.lineageId != h.lineageId:
        break
    if seqNo > sinceSeq:
      if seqNo > stopAtSeq:
        break
      if maxBytes > 0'i64 and result.bytes.len > 0 and
          int64(result.bytes.len) + int64(frameEnd - frameStart) > maxBytes:
        result.budgetCut = true
        break
    if result.firstSeq == 0'u64:
      result.firstSeq = seqNo
    result.lastSeq = seqNo
    if seqNo > sinceSeq:
      if result.slicedFirstSeq == 0'u64:
        result.slicedFirstSeq = seqNo
      result.bytes.putRaw(raw.toOpenArray(frameStart, frameEnd - 1))
    pos = frameEnd

# --- Snapshot ----------------------------------------------------------------

proc encodeSnapshotHeader*(lineageId, lastFrameSeq: uint64): array[SnapHeaderSize, byte] =
  ## Encodes the 32-byte snapshot header, including its header CRC.
  for i in 0 ..< 4:
    result[i] = SnapMagic[i]
  storeU32(result, 4, FormatVersion)
  storeU32(result, 8, 0'u32)
  storeU64(result, 12, lineageId)
  storeU64(result, 20, lastFrameSeq)
  storeU32(result, SnapHdrCrcSpan, crc32(result.toOpenArray(0, SnapHdrCrcSpan - 1)))

proc checkSnapshotHeader*(
    hdr: openArray[byte], outHdr: var SnapshotHeader
): Result[void, CowError] =
  ## Checks a snapshot header in this order: magic, header CRC, version and
  ## flags, sequence number. Returns `cowUnsupportedFormat` for an unknown
  ## version or unknown flags behind a correct header CRC.
  if hdr.len < SnapHeaderSize:
    return err(cowErr(cowCorrupt, "snapshot truncated"))
  if hdr[0] != SnapMagic[0] or hdr[1] != SnapMagic[1] or
      hdr[2] != SnapMagic[2] or hdr[3] != SnapMagic[3]:
    return err(cowErr(cowCorrupt, "invalid snapshot magic"))
  if crc32(hdr.toOpenArray(0, SnapHdrCrcSpan - 1)) != loadU32(hdr, SnapHdrCrcSpan):
    return err(cowErr(cowBitRot, "snapshot header checksum mismatch"))
  let ver = loadU32(hdr, 4)
  let flags = loadU32(hdr, 8)
  if ver != FormatVersion or flags != 0'u32:
    return err(
      cowErr(
        cowUnsupportedFormat,
        "unsupported snapshot format (version " & $ver & ", flags " & $flags & ")",
      )
    )
  let lastSeq = loadU64(hdr, 20)
  if lastSeq == high(uint64):
    return err(cowErr(cowCorrupt, "corrupted snapshot header"))
  outHdr = SnapshotHeader(lineageId: loadU64(hdr, 12), lastFrameSeq: lastSeq)
  ok()

proc encodeSnapshot*(
    lastFrameSeq: uint64,
    blocks: openArray[seq[byte]],
    entries: openArray[SnapEntry],
    lineageId = 0'u64,
): Result[seq[byte], CowError] =
  ## Encodes a deduplicated point-in-time snapshot with a trailing IEEE CRC32
  ## of the header fields and the body (see `snapshotBodyCrc`). Cloned keys
  ## share one physical block index on disk.
  if lastFrameSeq == high(uint64):
    return err(cowErr(cowInvalidArg, "snapshot sequence number out of valid range"))
  if uint64(blocks.len) > uint64(high(uint32)) or uint64(entries.len) > uint64(high(uint32)):
    return err(cowErr(cowFull, "snapshot exceeds uint32 count limit"))
  var estBytes = uint64(SnapMinSize)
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
  res.putRaw(encodeSnapshotHeader(lineageId, lastFrameSeq))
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
  res.putU32(0'u32)
  storeU32(res, res.len - 4, snapshotBodyCrc(res))
  ok(res)

proc storedSnapshotCrc*(raw: openArray[byte]): uint32 {.inline.} =
  ## Read the checksum of an encoded or already verified snapshot.
  if raw.len >= 4:
    result = loadU32(raw, raw.len - 4)

proc snapshotLineage*(raw: openArray[byte]): uint64 {.inline.} =
  ## Read the lineage ID of an encoded or already verified snapshot.
  if raw.len >= SnapHeaderSize:
    result = loadU64(raw, 12)

proc verifySnapshotCrc*(raw: openArray[byte]): Result[uint32, CowError] =
  ## Check the header and the whole image without allocating a decoded copy
  ## of its blocks.
  var hdr: SnapshotHeader
  let hc = checkSnapshotHeader(raw, hdr)
  if hc.isErr:
    return err(hc.error)
  if raw.len < SnapMinSize:
    return err(cowErr(cowCorrupt, "snapshot truncated"))
  let actualCrc = snapshotBodyCrc(raw)
  if actualCrc != storedSnapshotCrc(raw):
    return err(cowErr(cowBitRot, "snapshot checksum mismatch"))
  ok(actualCrc)

proc decodeSnapshot*(raw: openArray[byte]): Result[DecodedSnapshot, CowError] =
  ## Verifies the header, the whole-file CRC32, and decodes a deduplicated
  ## binary snapshot image. Bounds all counts against remaining bytes before
  ## allocating.
  let checked = verifySnapshotCrc(raw)
  if checked.isErr:
    return err(checked.error)
  var hdr: SnapshotHeader
  discard checkSnapshotHeader(raw, hdr)
  let bodyLen = raw.len - 4
  var pos = SnapHeaderSize
  var blockCountU: uint32
  if not getU32(raw, pos, blockCountU):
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
  ok(
    DecodedSnapshot(
      lineageId: hdr.lineageId,
      lastFrameSeq: hdr.lastFrameSeq,
      blocks: blocks,
      entries: entries,
    )
  )
