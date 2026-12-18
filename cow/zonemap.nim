## Per-segment Zone Maps & Bloom Filters (`cow/zonemap.nim`).
##
## Lightweight Parquet/ClickHouse-style segment pruning for immutable cold
## segments in `cow/segments`:
## * Tracks per-segment `recordCount`, integer min/max range (e.g. timestamps
##   or block heights), lexicographic min/max key range, and named per-field
##   Bloom filters (`topic`, `sender`, `hash`, etc.).
## * Evaluates `ZoneQuery` predicates (range overlap + multi-field `AND` / `IN`
##   Bloom probes) in O(1) RAM per segment to skip 95–99%+ of cold segments
##   before touching disk.
## * Records BOTH `.dat` byte length (`segByteLen`) AND content fingerprint
##   (`segFingerprint`) so appending to a segment OR dropping and rewriting a
##   segment at the identical byte length is detected as stale (`stale = true`)
##   and conservatively scanned (zero false negatives).
## * Serializes compactly and persists atomically via `SegmentStore.writeMeta` /
##   `readMeta` (CRC32-framed, crash-atomic rename + `fsyncDir`).

{.push raises: [].}

import std/[math, sets, tables]
import results
import ./[segments, types]

export results

const
  ZoneMapMagic = [byte('C'), byte('Z'), byte('M'), byte('1')]
  ZoneMapVersion = 1'u32
  # Segment offsets are 32-bit. Mark incomplete maps in the unused high bit
  # of the length so older readers also see a size mismatch and force a scan.
  StaleLengthBit = 1'u64 shl 63
  MaxBloomBits* = 1 shl 28
    ## Upper bound (256 Mbit = 32 MiB) preventing integer wrap/OOM.
  MaxBloomHashes* = 16'u8
    ## Maximum probe hash functions permitted in a `BloomFilter`.
  MinZoneMapRecordBytes = 33
  MinFieldBloomBytes = 13

type
  BloomFilter* = object
    ## Deterministic double-hashed Bloom filter (`64 .. MaxBloomBits` bits, `1..16` hashes).
    numBits*: uint32
    hashCount*: uint8
    bits*: seq[byte]

  FieldBloom* = object
    ## Named per-field Bloom filter attached to a `SegmentZoneMap`.
    field*: string
    filter*: BloomFilter

  SegmentZoneMap* = object
    ## Compact per-segment min/max statistics and Bloom filters for segment pruning.
    segId*: uint64
    segByteLen*: uint64     ## `.dat` byte size when this zone map was built/saved (`0` = untracked).
    segFingerprint*: uint64 ## Content fingerprint from `SegmentStore.segmentFingerprint` (`0` = untracked).
    recordCount*: uint32
    hasIntRange*: bool
    minInt*: int64
    maxInt*: int64
    hasKeyRange*: bool
    minKey*: string
    maxKey*: string
    blooms*: seq[FieldBloom]
    stale*: bool ## Incomplete or outdated statistics force a scan until the map is rebuilt.

  ZoneFieldClause* = object
    ## Single `field IN values` Bloom predicate (matches if ANY value may exist).
    field*: string
    values*: seq[string]

  ZoneQuery* = object
    ## Query predicate evaluated against `SegmentZoneMap`s (ranges + ANDed field clauses).
    hasMinInt*: bool
    minInt*: int64
    hasMaxInt*: bool
    maxInt*: int64
    maxIntExclusive*: bool
    hasMinKey*: bool
    minKey*: string
    hasMaxKey*: bool
    maxKey*: string
    maxKeyExclusive*: bool
    clauses*: seq[ZoneFieldClause] ## All clauses are ANDed together.

# --- Deterministic double-hashing Bloom Filter -------------------------------

func mix64(x: uint64): uint64 {.inline.} =
  var z = x + 0x9E3779B97F4A7C15'u64
  z = (z xor (z shr 30)) * 0xBF58476D1CE4E5B9'u64
  z = (z xor (z shr 27)) * 0x94D049BB133111EB'u64
  z xor (z shr 31)

func hashPair(data: openArray[byte]): tuple[h1, h2: uint64] {.inline.} =
  var a = 0xCBF29CE484222325'u64
  var b = 0x84222325CBF29CE4'u64
  for x in data:
    a = (a xor uint64(x)) * 0x100000001B3'u64
    b = (b xor (uint64(x) + 0x9E'u64)) * 0x00000100000001B3'u64
  let h1 = mix64(a xor uint64(data.len))
  let h2 = mix64(b xor (a shr 17)) or 1'u64
  (h1, h2)

func initBloom*(numBits = 1024, hashCount = 4): BloomFilter =
  ## Initializes an empty Bloom filter with `numBits` bits (clamped to
  ## `64 .. MaxBloomBits`, rounded up to a multiple of 8) and `hashCount`
  ## probes (clamped to `1 .. MaxBloomHashes`).
  let clampedBits = max(64, min(MaxBloomBits, numBits))
  let byteLen = (clampedBits + 7) div 8
  let k = uint8(max(1, min(int(MaxBloomHashes), hashCount)))
  BloomFilter(
    numBits: uint32(byteLen * 8),
    hashCount: k,
    bits: newSeq[byte](byteLen),
  )

func initBloomFor*(expectedItems: int, fpRate = 0.01): BloomFilter =
  ## Sizes a Bloom filter automatically for `expectedItems` at target false-positive
  ## probability `fpRate` (default 1%; capped at `1 shl 24` bits = 2 MiB).
  let n = float64(max(1, expectedItems))
  let safeFp = if classify(fpRate) in {fcNan, fcInf, fcNegInf}: 0.01 else: fpRate
  let p = max(1e-6, min(0.5, safeFp))
  let ln2 = ln(2.0)
  let rawBits = ceil(-n * ln(p) / (ln2 * ln2))
  let clampedBits = int(max(64.0, min(float64(1 shl 24), rawBits)))
  let k = int(round((float64(clampedBits) / n) * ln2))
  initBloom(numBits = clampedBits, hashCount = k)

proc add*(bf: var BloomFilter, data: openArray[byte]) =
  ## Inserts raw byte slice `data` into Bloom filter `bf`.
  if bf.numBits == 0'u32 or bf.hashCount == 0'u8 or bf.bits.len == 0 or
      uint64(bf.bits.len) * 8'u64 < uint64(bf.numBits):
    return
  let (h1, h2) = hashPair(data)
  let m = uint64(bf.numBits)
  for i in 0'u8 ..< bf.hashCount:
    let bitIdx = (h1 + uint64(i) * h2) mod m
    let byteIdx = int(bitIdx shr 3)
    let mask = byte(1'u8 shl (bitIdx and 7'u64))
    bf.bits[byteIdx] = bf.bits[byteIdx] or mask

proc add*(bf: var BloomFilter, s: string) {.inline.} =
  ## Inserts raw string bytes `s` into Bloom filter `bf`.
  if s.len == 0:
    var empty: array[0, byte]
    bf.add(empty)
  else:
    bf.add(s.toOpenArrayByte(0, s.len - 1))

func mightContain*(bf: BloomFilter, data: openArray[byte]): bool =
  ## Returns `false` if `data` is guaranteed absent, or `true` if it may be present.
  ## Conservatively returns `true` for uninitialized or malformed filters.
  if bf.numBits == 0'u32 or bf.hashCount == 0'u8 or bf.bits.len == 0 or
      uint64(bf.bits.len) * 8'u64 < uint64(bf.numBits):
    return true
  let (h1, h2) = hashPair(data)
  let m = uint64(bf.numBits)
  for i in 0'u8 ..< bf.hashCount:
    let bitIdx = (h1 + uint64(i) * h2) mod m
    let byteIdx = int(bitIdx shr 3)
    let mask = byte(1'u8 shl (bitIdx and 7'u64))
    if (bf.bits[byteIdx] and mask) == 0'u8:
      return false
  true

func mightContain*(bf: BloomFilter, s: string): bool {.inline.} =
  ## Returns `false` if `s` is guaranteed absent, or `true` if it may be present.
  if s.len == 0:
    var empty: array[0, byte]
    return bf.mightContain(empty)
  bf.mightContain(s.toOpenArrayByte(0, s.len - 1))

proc merge*(dst: var BloomFilter, other: BloomFilter): Result[void, CowError] =
  ## Bitwise-OR merges `other` into `dst` (both filters must share dimensions).
  if dst.numBits != other.numBits or dst.hashCount != other.hashCount or
      dst.bits.len != other.bits.len:
    return err(cowErr(cowInvalidArg, "cannot merge Bloom filters with different dimensions"))
  for i in 0 ..< dst.bits.len:
    dst.bits[i] = dst.bits[i] or other.bits[i]
  ok()

func setBits*(bf: BloomFilter): int =
  ## Counts populated bits in `bf`.
  for b in bf.bits:
    var v = b
    while v != 0'u8:
      v = v and (v - 1'u8)
      inc result

# --- SegmentZoneMap construction & pruning -----------------------------------

proc initZoneMap*(
    segId: uint64,
    bloomSpecs: openArray[tuple[field: string, expectedItems: int, fpRate: float64]] = [],
): SegmentZoneMap =
  ## Initializes an empty `SegmentZoneMap` for `segId` with optional named Bloom filters.
  ## Duplicate field names in `bloomSpecs` replace the earlier spec rather than
  ## creating duplicate entries.
  result = SegmentZoneMap(segId: segId)
  for spec in bloomSpecs:
    let bf = initBloomFor(spec.expectedItems, spec.fpRate)
    var replaced = false
    for i in 0 ..< result.blooms.len:
      if result.blooms[i].field == spec.field:
        result.blooms[i].filter = bf
        replaced = true
        break
    if not replaced:
      result.blooms.add(FieldBloom(field: spec.field, filter: bf))

proc addBloomField*(zm: var SegmentZoneMap, field: string, filter: BloomFilter) =
  ## Attaches or replaces the Bloom filter for `field` on `zm`.
  for i in 0 ..< zm.blooms.len:
    if zm.blooms[i].field == field:
      zm.blooms[i].filter = filter
      return
  zm.blooms.add(FieldBloom(field: field, filter: filter))

proc observeRecord*(zm: var SegmentZoneMap) {.inline.} =
  ## Increments `zm.recordCount` by 1. Use it only for records that are not
  ## passed to `observeLoc`, which counts them itself.
  inc zm.recordCount

proc observeLoc*(zm: var SegmentZoneMap, loc: SegmentLoc) {.inline.} =
  ## Observe each record in append order, starting at the segment header.
  ## Counts the record in `recordCount` (do not also call `observeRecord`).
  ## A gap or a change of segment makes the map stale until it is rebuilt.
  inc zm.recordCount
  let next = if zm.segByteLen == 0: uint64(SegHeaderSize) else: zm.segByteLen
  if loc.segId != zm.segId or loc.incarnation == 0 or uint64(loc.offset) != next or
      zm.segFingerprint != mixSegmentFingerprint(loc.incarnation, zm.segByteLen, loc.tailTruncCount):
    zm.stale = true
    return
  zm.segByteLen = next + uint64(SegRecordHeaderSize) + uint64(loc.len)
  zm.segFingerprint = mixSegmentFingerprint(loc.incarnation, zm.segByteLen, loc.tailTruncCount)

proc stamp*(zm: var SegmentZoneMap, s: SegmentStore) {.inline.} =
  ## Records the current `.dat` byte size AND content fingerprint of `zm.segId`
  ## atomically from `s`.
  let info = s.segmentDataInfo(zm.segId)
  zm.segByteLen = info.size
  zm.segFingerprint = info.fingerprint

proc observeInt*(zm: var SegmentZoneMap, v: int64) {.inline.} =
  ## Updates `zm`'s `[minInt, maxInt]` range to include `v`.
  if not zm.hasIntRange:
    zm.hasIntRange = true
    zm.minInt = v
    zm.maxInt = v
  else:
    if v < zm.minInt: zm.minInt = v
    if v > zm.maxInt: zm.maxInt = v

proc observeKey*(zm: var SegmentZoneMap, k: string) =
  ## Updates `zm`'s lexicographic `[minKey, maxKey]` range to include `k`.
  if not zm.hasKeyRange:
    zm.hasKeyRange = true
    zm.minKey = k
    zm.maxKey = k
  else:
    if k < zm.minKey: zm.minKey = k
    if k > zm.maxKey: zm.maxKey = k

proc observeField*(zm: var SegmentZoneMap, field: string, value: string) =
  ## Adds string `value` to the Bloom filter registered under `field` (no-op if unregistered).
  for i in 0 ..< zm.blooms.len:
    if zm.blooms[i].field == field:
      zm.blooms[i].filter.add(value)
      return

proc observeField*(zm: var SegmentZoneMap, field: string, value: openArray[byte]) =
  ## Adds binary `value` to the Bloom filter registered under `field` (no-op if unregistered).
  for i in 0 ..< zm.blooms.len:
    if zm.blooms[i].field == field:
      zm.blooms[i].filter.add(value)
      return

func addFieldEq*(q: var ZoneQuery, field, value: string) =
  ## Adds an `AND field == value` Bloom probe to `q`.
  q.clauses.add(ZoneFieldClause(field: field, values: @[value]))

func addFieldIn*(q: var ZoneQuery, field: string, values: openArray[string]) =
  ## Adds an `AND field IN values` Bloom probe to `q`.
  q.clauses.add(ZoneFieldClause(field: field, values: @values))

func addFieldEq*(q: var ZoneQuery, field: string, value: openArray[byte]) =
  ## Adds an `AND field == value` Bloom probe for a binary `value` (the same
  ## bytes that `observeField(zm, field, value)` added).
  q.clauses.add(ZoneFieldClause(field: field, values: @[cowString(value)]))

func addFieldIn*(q: var ZoneQuery, field: string, values: openArray[seq[byte]]) =
  ## Adds an `AND field IN values` Bloom probe for binary `values`.
  var vs = newSeqOfCap[string](values.len)
  for v in values:
    vs.add(cowString(v))
  q.clauses.add(ZoneFieldClause(field: field, values: vs))

func overlapsIntRange*(
    zm: SegmentZoneMap,
    minInt: int64,
    maxInt: int64,
    hasMin = true,
    hasMax = true,
    maxExclusive = false,
): bool =
  ## Returns `true` if `zm`'s observed integer range overlaps `[minInt, maxInt]`
  ## (or `[minInt, maxInt)` when `maxExclusive = true`), or if `zm` has no int range.
  if not zm.hasIntRange:
    return true
  if hasMin and zm.maxInt < minInt:
    return false
  if hasMax:
    if maxExclusive:
      if zm.minInt >= maxInt:
        return false
    else:
      if zm.minInt > maxInt:
        return false
  true

func overlapsKeyRange*(
    zm: SegmentZoneMap,
    minKey: string,
    maxKey: string,
    hasMin = true,
    hasMax = true,
    maxExclusive = false,
): bool =
  ## Returns `true` if `zm`'s observed key range overlaps `[minKey, maxKey]`
  ## (or `[minKey, maxKey)` when `maxExclusive = true`), or if `zm` has no key range.
  if not zm.hasKeyRange:
    return true
  if hasMin and zm.maxKey < minKey:
    return false
  if hasMax:
    if maxExclusive:
      if not (zm.minKey < maxKey):
        return false
    else:
      if zm.minKey > maxKey:
        return false
  true

func mightHaveField*(zm: SegmentZoneMap, field, value: string): bool =
  ## Returns `false` if `field`'s Bloom filter proves `value` is absent, or `true`
  ## if it may exist (or if `field` has no Bloom filter registered).
  for fb in zm.blooms:
    if fb.field == field:
      return fb.filter.mightContain(value)
  true # Conservative when field has no bloom registered.

func mightHaveField*(zm: SegmentZoneMap, field: string, value: openArray[byte]): bool =
  ## Binary overload of `mightHaveField`: `false` only if `field`'s Bloom filter
  ## proves `value` is absent.
  for fb in zm.blooms:
    if fb.field == field:
      return fb.filter.mightContain(value)
  true # Conservative when field has no bloom registered.

func matches*(zm: SegmentZoneMap, q: ZoneQuery): bool =
  ## Returns `false` if segment `zm` is guaranteed to contain zero matching
  ## records (safe to skip without reading disk), or `true` if it must be scanned.
  ## Stale zone maps (`zm.stale == true`) always return `true`.
  if zm.stale:
    return true
  if q.hasMinInt or q.hasMaxInt:
    if not zm.overlapsIntRange(
      q.minInt, q.maxInt, q.hasMinInt, q.hasMaxInt, q.maxIntExclusive
    ):
      return false
  if q.hasMinKey or q.hasMaxKey:
    if not zm.overlapsKeyRange(
      q.minKey, q.maxKey, q.hasMinKey, q.hasMaxKey, q.maxKeyExclusive
    ):
      return false
  for clause in q.clauses:
    if clause.values.len == 0:
      return false
    var foundField = false
    var anyMatch = false
    for fb in zm.blooms:
      if fb.field == clause.field:
        foundField = true
        for v in clause.values:
          if fb.filter.mightContain(v):
            anyMatch = true
            break
        break
    if foundField and not anyMatch:
      return false
  true

func pruneSegments*(maps: openArray[SegmentZoneMap], q: ZoneQuery): seq[uint64] =
  ## Returns the `segId`s of segments that cannot be ruled out by `q`.
  for zm in maps:
    if zm.matches(q):
      result.add(zm.segId)

func isMapStale(zm: SegmentZoneMap, liveSize, liveFp: uint64): bool {.inline.} =
  zm.stale or zm.segByteLen != liveSize or
    (liveFp != 0'u64 and zm.segFingerprint != liveFp)

proc pruneSegments*(
    s: SegmentStore, maps: openArray[SegmentZoneMap], q: ZoneQuery
): seq[uint64] =
  ## Skips dropped segments and includes stale or missing maps conservatively.
  ## Mapped candidates retain input order. Unmapped segments follow in ID order.
  let live = s.segmentDataSnapshot()
  var remaining = initTable[uint64, int](live.len)
  for i, entry in live:
    remaining[entry.segId] = i
  for zm in maps:
    var i: int
    if not remaining.pop(zm.segId, i):
      continue
    if zm.isMapStale(live[i].size, live[i].fingerprint) or zm.matches(q):
      result.add(zm.segId)
  for entry in live:
    if entry.segId in remaining:
      result.add(entry.segId)

func pruneZoneMaps*(maps: openArray[SegmentZoneMap], q: ZoneQuery): seq[SegmentZoneMap] =
  ## Returns the subset of `maps` that cannot be ruled out by `q`.
  for zm in maps:
    if zm.matches(q):
      result.add(zm)

# --- Compact Binary Codec & SegmentStore Persistence -------------------------

proc appendU32LE(dst: var seq[byte], v: uint32) {.inline.} =
  dst.add(byte(v and 0xFF'u32))
  dst.add(byte((v shr 8) and 0xFF'u32))
  dst.add(byte((v shr 16) and 0xFF'u32))
  dst.add(byte((v shr 24) and 0xFF'u32))

proc appendU64LE(dst: var seq[byte], v: uint64) {.inline.} =
  for shift in [0, 8, 16, 24, 32, 40, 48, 56]:
    dst.add(byte((v shr shift) and 0xFF'u64))

proc appendStr(dst: var seq[byte], s: string) =
  dst.appendU32LE(uint32(s.len))
  for ch in s:
    dst.add(byte(ch))

proc readU8(src: openArray[byte], pos: var int): Result[uint8, CowError] =
  if pos + 1 > src.len:
    return err(cowErr(cowCorrupt, "truncated zone map u8"))
  result = ok(src[pos])
  inc pos

proc readU32LE(src: openArray[byte], pos: var int): Result[uint32, CowError] =
  if pos + 4 > src.len:
    return err(cowErr(cowCorrupt, "truncated zone map u32"))
  let v =
    uint32(src[pos]) or
    (uint32(src[pos + 1]) shl 8) or
    (uint32(src[pos + 2]) shl 16) or
    (uint32(src[pos + 3]) shl 24)
  pos += 4
  ok(v)

proc readU64LE(src: openArray[byte], pos: var int): Result[uint64, CowError] =
  if pos + 8 > src.len:
    return err(cowErr(cowCorrupt, "truncated zone map u64"))
  var v = 0'u64
  for i in 0 ..< 8:
    v = v or (uint64(src[pos + i]) shl (i * 8))
  pos += 8
  ok(v)

proc readStr(src: openArray[byte], pos: var int): Result[string, CowError] =
  let nRes = readU32LE(src, pos)
  if nRes.isErr:
    return err(nRes.error)
  if uint64(nRes.value) > uint64(src.len - pos):
    return err(cowErr(cowCorrupt, "truncated zone map string"))
  let n = int(nRes.value)
  var s = newString(n)
  if n > 0:
    copyMem(addr s[0], unsafeAddr src[pos], n)
  pos += n
  ok(s)

proc encodeZoneMaps*(maps: openArray[SegmentZoneMap]): seq[byte] =
  ## Encodes `maps` into a compact little-endian binary payload.
  for b in ZoneMapMagic:
    result.add(b)
  result.appendU32LE(ZoneMapVersion)
  result.appendU32LE(uint32(maps.len))
  for zm in maps:
    result.appendU64LE(zm.segId)
    result.appendU64LE(if zm.stale: zm.segByteLen or StaleLengthBit else: zm.segByteLen)
    result.appendU64LE(zm.segFingerprint)
    result.appendU32LE(zm.recordCount)
    var flags = 0'u8
    if zm.hasIntRange: flags = flags or 1'u8
    if zm.hasKeyRange: flags = flags or 2'u8
    result.add(flags)
    if zm.hasIntRange:
      result.appendU64LE(cast[uint64](zm.minInt))
      result.appendU64LE(cast[uint64](zm.maxInt))
    if zm.hasKeyRange:
      result.appendStr(zm.minKey)
      result.appendStr(zm.maxKey)
    result.appendU32LE(uint32(zm.blooms.len))
    for fb in zm.blooms:
      result.appendStr(fb.field)
      result.appendU32LE(fb.filter.numBits)
      result.add(fb.filter.hashCount)
      result.appendU32LE(uint32(fb.filter.bits.len))
      for b in fb.filter.bits:
        result.add(b)

proc decodeZoneMaps*(data: openArray[byte]): Result[seq[SegmentZoneMap], CowError] =
  ## Decodes and strictly validates a zone map payload produced by `encodeZoneMaps`,
  ## rejecting hostile counts, inverted ranges, invalid Bloom dimensions,
  ## duplicate `segId`s, duplicate Bloom field names, and trailing bytes
  ## (`cowCorrupt`). A correct magic with an unknown version or unknown flag
  ## bits gives `cowUnsupportedFormat`. `loadZoneMaps` reads the payload from a
  ## CRC32-checked `CMET` frame, so a bit flip there gives `cowBitRot` first.
  if data.len < 12:
    return err(cowErr(cowCorrupt, "zone map payload too short"))
  for i in 0 ..< 4:
    if data[i] != ZoneMapMagic[i]:
      return err(cowErr(cowCorrupt, "invalid zone map magic"))
  var pos = 4
  let verRes = readU32LE(data, pos)
  if verRes.isErr:
    return err(verRes.error)
  if verRes.value != ZoneMapVersion:
    return err(cowErr(cowUnsupportedFormat, "unsupported zone map version: " & $verRes.value))
  let countRes = readU32LE(data, pos)
  if countRes.isErr:
    return err(countRes.error)
  let maxMaps = (data.len - pos) div MinZoneMapRecordBytes
  if uint64(countRes.value) > uint64(maxMaps):
    return err(cowErr(cowCorrupt, "zone map count exceeds payload size"))
  let mapCount = int(countRes.value)
  var outMaps = newSeqOfCap[SegmentZoneMap](mapCount)
  var seenSegIds = initHashSet[uint64]()
  for _ in 0 ..< mapCount:
    let segIdRes = readU64LE(data, pos)
    if segIdRes.isErr: return err(segIdRes.error)
    if segIdRes.value in seenSegIds:
      return err(cowErr(cowCorrupt, "duplicate segment ID in zone map payload"))
    seenSegIds.incl(segIdRes.value)
    let segLenRes = readU64LE(data, pos)
    if segLenRes.isErr: return err(segLenRes.error)
    let segFpRes = readU64LE(data, pos)
    if segFpRes.isErr: return err(segFpRes.error)
    let recCountRes = readU32LE(data, pos)
    if recCountRes.isErr: return err(recCountRes.error)
    let flagsRes = readU8(data, pos)
    if flagsRes.isErr: return err(flagsRes.error)
    if (flagsRes.value and (not 3'u8)) != 0'u8:
      return err(cowErr(cowUnsupportedFormat, "unknown flag bits in zone map"))
    var zm = SegmentZoneMap(
      segId: segIdRes.value,
      segByteLen: segLenRes.value and not StaleLengthBit,
      stale: (segLenRes.value and StaleLengthBit) != 0,
      segFingerprint: segFpRes.value,
      recordCount: recCountRes.value,
      hasIntRange: (flagsRes.value and 1'u8) != 0'u8,
      hasKeyRange: (flagsRes.value and 2'u8) != 0'u8,
    )
    if zm.hasIntRange:
      let lo = readU64LE(data, pos)
      if lo.isErr: return err(lo.error)
      let hi = readU64LE(data, pos)
      if hi.isErr: return err(hi.error)
      zm.minInt = cast[int64](lo.value)
      zm.maxInt = cast[int64](hi.value)
      if zm.minInt > zm.maxInt:
        return err(cowErr(cowCorrupt, "zone map int range has min > max"))
    if zm.hasKeyRange:
      let lo = readStr(data, pos)
      if lo.isErr: return err(lo.error)
      let hi = readStr(data, pos)
      if hi.isErr: return err(hi.error)
      zm.minKey = lo.value
      zm.maxKey = hi.value
      if zm.minKey > zm.maxKey:
        return err(cowErr(cowCorrupt, "zone map key range has min > max"))
    let bCountRes = readU32LE(data, pos)
    if bCountRes.isErr: return err(bCountRes.error)
    let maxBlooms = (data.len - pos) div MinFieldBloomBytes
    if uint64(bCountRes.value) > uint64(maxBlooms):
      return err(cowErr(cowCorrupt, "bloom filter count exceeds payload size"))
    let bloomCount = int(bCountRes.value)
    var seenFields = initHashSet[string]()
    for _ in 0 ..< bloomCount:
      let fname = readStr(data, pos)
      if fname.isErr: return err(fname.error)
      if fname.value in seenFields:
        return err(cowErr(cowCorrupt, "duplicate bloom field name in zone map"))
      seenFields.incl(fname.value)
      let nBits = readU32LE(data, pos)
      if nBits.isErr: return err(nBits.error)
      if nBits.value < 64'u32 or nBits.value > uint32(MaxBloomBits) or (nBits.value and 7'u32) != 0'u32:
        return err(cowErr(cowCorrupt, "bloom filter bit count out of valid range"))
      let k = readU8(data, pos)
      if k.isErr: return err(k.error)
      if k.value < 1'u8 or k.value > MaxBloomHashes:
        return err(cowErr(cowCorrupt, "bloom filter hashCount out of valid range (1..16)"))
      let bLenRes = readU32LE(data, pos)
      if bLenRes.isErr: return err(bLenRes.error)
      if uint64(bLenRes.value) > uint64(data.len - pos):
        return err(cowErr(cowCorrupt, "truncated bloom filter bytes in zone map"))
      let bLen = int(bLenRes.value)
      if uint64(bLen) * 8'u64 != uint64(nBits.value):
        return err(cowErr(cowCorrupt, "bloom filter bit length mismatch"))
      var bits = newSeq[byte](bLen)
      if bLen > 0:
        copyMem(addr bits[0], unsafeAddr data[pos], bLen)
      pos += bLen
      zm.blooms.add(
        FieldBloom(
          field: fname.value,
          filter: BloomFilter(numBits: nBits.value, hashCount: k.value, bits: bits),
        )
      )
    outMaps.add(zm)
  if pos != data.len:
    return err(cowErr(cowCorrupt, "trailing garbage bytes in zone map payload"))
  ok(outMaps)

proc validateZoneMaps(maps: openArray[SegmentZoneMap]): Result[void, CowError] =
  var seenSegIds = initHashSet[uint64]()
  for zm in maps:
    if zm.segId in seenSegIds:
      return err(cowErr(cowInvalidArg, "duplicate segment ID in zone maps: " & $zm.segId))
    seenSegIds.incl(zm.segId)
    if zm.hasIntRange and zm.minInt > zm.maxInt:
      return err(cowErr(cowInvalidArg, "zone map int range has min > max for segment " & $zm.segId))
    if zm.hasKeyRange and zm.minKey > zm.maxKey:
      return err(cowErr(cowInvalidArg, "zone map key range has min > max for segment " & $zm.segId))
    var seenFields = initHashSet[string]()
    for fb in zm.blooms:
      if fb.field in seenFields:
        return err(cowErr(cowInvalidArg, "duplicate bloom field name `" & fb.field & "` in zone map"))
      seenFields.incl(fb.field)
      let nBits = fb.filter.numBits
      if nBits < 64'u32 or nBits > uint32(MaxBloomBits) or (nBits and 7'u32) != 0'u32:
        return err(cowErr(cowInvalidArg, "bloom filter bit count out of valid range for field `" & fb.field & "`"))
      let k = fb.filter.hashCount
      if k < 1'u8 or k > MaxBloomHashes:
        return err(cowErr(cowInvalidArg, "bloom filter hashCount out of valid range (1..16) for field `" & fb.field & "`"))
      if uint64(fb.filter.bits.len) * 8'u64 != uint64(nBits):
        return err(cowErr(cowInvalidArg, "bloom filter bit length mismatch for field `" & fb.field & "`"))
  ok()

proc saveZoneMaps*(
    s: SegmentStore,
    maps: openArray[SegmentZoneMap],
    name = "zonemaps",
    sync = true,
): Result[void, CowError] =
  ## Atomically persists segment zone maps into `meta_<name>.meta` on `s`.
  ## Validates all maps upfront (duplicate `segId`s, duplicate Bloom field
  ## names, Bloom dimensions, and `min <= max` invariants) before writing so a
  ## bad call never overwrites an existing valid manifest.
  ## For any map whose `segByteLen` and `segFingerprint` were not yet stamped,
  ## stamps the segment's current `.dat` byte length and content fingerprint;
  ## for maps that called `observeLoc`, preserves their observed `segByteLen`
  ## and stamps `segFingerprint` only when `segByteLen` matches the live size.
  let vr = validateZoneMaps(maps)
  if vr.isErr:
    return vr
  var stamped = newSeqOfCap[SegmentZoneMap](maps.len)
  for zm in maps:
    var copyZm = zm
    if copyZm.stale:
      stamped.add(copyZm)
      continue
    let info = s.segmentDataInfo(copyZm.segId)
    if copyZm.segByteLen == 0'u64 and copyZm.segFingerprint == 0'u64:
      copyZm.segByteLen = info.size
      copyZm.segFingerprint = info.fingerprint
    elif copyZm.segFingerprint == 0'u64 and copyZm.segByteLen == info.size:
      copyZm.segFingerprint = info.fingerprint
    stamped.add(copyZm)
  s.writeMeta(name, encodeZoneMaps(stamped), sync = sync)

proc loadZoneMaps*(
    s: SegmentStore, name = "zonemaps"
): Result[seq[SegmentZoneMap], CowError] =
  ## Loads and CRC32-verifies segment zone maps from `meta_<name>.meta` on `s`,
  ## marking any map whose segment `.dat` byte length or content fingerprint
  ## has changed as `stale = true` (forcing `matches` / `pruneSegments` to
  ## conservatively scan it).
  let raw = s.readMeta(name)
  if raw.isErr:
    return err(raw.error)
  var maps = decodeZoneMaps(raw.value).valueOr: return err(error)
  for i in 0 ..< maps.len:
    let info = s.segmentDataInfo(maps[i].segId)
    if maps[i].isMapStale(info.size, info.fingerprint):
      maps[i].stale = true
  ok(maps)
