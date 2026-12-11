## Lexicographically sortable binary tuple key encoding (`cow/keyenc.nim`).
##
## Encodes composite keys (integers, floats, booleans, variable-length strings /
## byte blobs, and fixed-width hashes) into raw binary `string` keys whose
## bytewise lexicographical order matches the natural tuple order — enabling
## composite primary keys and secondary indexes on `cow.Volume` / `cow.BTree`
## with zero SQL and zero allocations beyond the key buffer.
##
## Variable-length byte/string fields escape every `0x00` byte as `[0x00, 0x01]`
## and terminate with `[0x00, 0x00]`. This encoding is prefix-free and a strict
## order isomorphism for all byte sequences followed by arbitrary trailing bytes
## (`0x00..0xFF`).

{.push raises: [].}

import results
import ./[btree, types]

export results

type
  KeyEncoder* = object
    buf: string

  KeyDecoder* = object
    src: string
    pos: int

func newKeyEncoder*(cap = 32): KeyEncoder =
  KeyEncoder(buf: newStringOfCap(cap))

func len*(e: KeyEncoder): int {.inline.} =
  e.buf.len

func toKey*(e: KeyEncoder): string {.inline.} =
  ## Returns the encoded binary key string.
  e.buf

func clear*(e: var KeyEncoder) {.inline.} =
  e.buf.setLen(0)

func addRaw*(e: var KeyEncoder, raw: string) {.inline.} =
  ## Appends unescaped raw prefix/namespace bytes directly.
  e.buf.add(raw)

func addRaw*(e: var KeyEncoder, raw: openArray[byte]) =
  if raw.len > 0:
    let oldLen = e.buf.len
    e.buf.setLen(oldLen + raw.len)
    copyMem(addr e.buf[oldLen], unsafeAddr raw[0], raw.len)

func addBool*(e: var KeyEncoder, v: bool) {.inline.} =
  e.buf.add(if v: '\x01' else: '\x00')

func addU8*(e: var KeyEncoder, v: uint8) {.inline.} =
  e.buf.add(char(v))

func addU16*(e: var KeyEncoder, v: uint16) {.inline.} =
  e.buf.add(char((v shr 8) and 0xFF'u16))
  e.buf.add(char(v and 0xFF'u16))

func addU32*(e: var KeyEncoder, v: uint32) {.inline.} =
  e.buf.add(char((v shr 24) and 0xFF'u32))
  e.buf.add(char((v shr 16) and 0xFF'u32))
  e.buf.add(char((v shr 8) and 0xFF'u32))
  e.buf.add(char(v and 0xFF'u32))

func addU64*(e: var KeyEncoder, v: uint64) {.inline.} =
  for shift in [56, 48, 40, 32, 24, 16, 8, 0]:
    e.buf.add(char((v shr shift) and 0xFF'u64))

func addDescU64*(e: var KeyEncoder, v: uint64) {.inline.} =
  ## Appends `v` in descending unsigned order (`high(uint64)` sorts first).
  e.addU64(not v)

func addI32*(e: var KeyEncoder, v: int32) {.inline.} =
  ## Appends signed `int32` in ascending order (`low(int32) < 0 < high(int32)`).
  e.addU32(cast[uint32](v) xor 0x8000_0000'u32)

func addI64*(e: var KeyEncoder, v: int64) {.inline.} =
  ## Appends signed `int64` in ascending order (`low(int64) < 0 < high(int64)`).
  e.addU64(cast[uint64](v) xor 0x8000_0000_0000_0000'u64)

func addDescI64*(e: var KeyEncoder, v: int64) {.inline.} =
  ## Appends signed `int64` in descending order (`high(int64)` sorts first).
  e.addU64(not (cast[uint64](v) xor 0x8000_0000_0000_0000'u64))

func float64ToSortableU64(v: float64): uint64 {.inline.} =
  ## IEEE-754 total-order mapping (`-Inf < -1.0 < 0.0 < +1.0 < +Inf`).
  ## Canonicalizes `-0.0` to `+0.0` so equal values share one index key.
  let canon = if v == 0.0: 0.0 else: v
  let bits = cast[uint64](canon)
  if (bits and 0x8000_0000_0000_0000'u64) != 0'u64:
    not bits
  else:
    bits xor 0x8000_0000_0000_0000'u64

func sortableU64ToFloat64(u: uint64): float64 {.inline.} =
  let bits =
    if (u and 0x8000_0000_0000_0000'u64) != 0'u64:
      u xor 0x8000_0000_0000_0000'u64
    else:
      not u
  cast[float64](bits)

func addF64*(e: var KeyEncoder, v: float64) {.inline.} =
  e.addU64(float64ToSortableU64(v))

func addDescF64*(e: var KeyEncoder, v: float64) {.inline.} =
  e.addU64(not float64ToSortableU64(v))

func addFixed*(e: var KeyEncoder, data: openArray[byte]) =
  ## Appends fixed-width binary bytes (such as 32-byte hashes) without escaping.
  e.addRaw(data)

func addBytes*(e: var KeyEncoder, data: openArray[byte]) =
  ## Appends variable-length binary bytes using order-preserving `0x00 -> 0x00 0x01`
  ## escaping and `0x00 0x00` termination.
  for b in data:
    if b == 0x00'u8:
      e.buf.add('\x00')
      e.buf.add('\x01')
    else:
      e.buf.add(char(b))
  e.buf.add('\x00')
  e.buf.add('\x00')

func addString*(e: var KeyEncoder, s: string) =
  ## Appends a variable-length string with order-preserving escaping.
  for ch in s:
    if ch == '\x00':
      e.buf.add('\x00')
      e.buf.add('\x01')
    else:
      e.buf.add(ch)
  e.buf.add('\x00')
  e.buf.add('\x00')

func addDescBytes*(e: var KeyEncoder, data: openArray[byte]) =
  ## Appends variable-length bytes in descending lexicographical order.
  for b in data:
    if b == 0x00'u8:
      e.buf.add('\xFF')
      e.buf.add('\xFE')
    else:
      e.buf.add(char(not b))
  e.buf.add('\xFF')
  e.buf.add('\xFF')

func addDescString*(e: var KeyEncoder, s: string) =
  ## Appends a variable-length string in descending lexicographical order.
  for ch in s:
    if ch == '\x00':
      e.buf.add('\xFF')
      e.buf.add('\xFE')
    else:
      e.buf.add(char(not byte(ch)))
  e.buf.add('\xFF')
  e.buf.add('\xFF')

# --- One-shot convenience encoders -------------------------------------------

func encodeBool*(v: bool): string {.inline.} =
  var e = newKeyEncoder(1)
  e.addBool(v)
  e.toKey()

func encodeU8*(v: uint8): string {.inline.} =
  var e = newKeyEncoder(1)
  e.addU8(v)
  e.toKey()

func encodeU16*(v: uint16): string {.inline.} =
  var e = newKeyEncoder(2)
  e.addU16(v)
  e.toKey()

func encodeU32*(v: uint32): string {.inline.} =
  var e = newKeyEncoder(4)
  e.addU32(v)
  e.toKey()

func encodeU64*(v: uint64): string {.inline.} =
  var e = newKeyEncoder(8)
  e.addU64(v)
  e.toKey()

func encodeDescU64*(v: uint64): string {.inline.} =
  var e = newKeyEncoder(8)
  e.addDescU64(v)
  e.toKey()

func encodeI32*(v: int32): string {.inline.} =
  var e = newKeyEncoder(4)
  e.addI32(v)
  e.toKey()

func encodeI64*(v: int64): string {.inline.} =
  var e = newKeyEncoder(8)
  e.addI64(v)
  e.toKey()

func encodeDescI64*(v: int64): string {.inline.} =
  var e = newKeyEncoder(8)
  e.addDescI64(v)
  e.toKey()

func encodeF64*(v: float64): string {.inline.} =
  var e = newKeyEncoder(8)
  e.addF64(v)
  e.toKey()

func encodeBytes*(data: openArray[byte]): string =
  var e = newKeyEncoder(data.len + 2)
  e.addBytes(data)
  e.toKey()

func encodeString*(s: string): string =
  var e = newKeyEncoder(s.len + 2)
  e.addString(s)
  e.toKey()

func prefixBounds*(
    prefix: string
): tuple[startKey: string, hasStop: bool, stopKey: string] =
  ## Half-open byte range `[startKey, stopKey)` matching all keys starting with `prefix`.
  let (hasStop, stopKey) = prefixStop(prefix)
  (prefix, hasStop, stopKey)

# --- KeyDecoder --------------------------------------------------------------

func newKeyDecoder*(key: string, offset = 0): KeyDecoder =
  KeyDecoder(src: key, pos: max(0, min(offset, key.len)))

func remaining*(d: KeyDecoder): int {.inline.} =
  d.src.len - d.pos

func atEnd*(d: KeyDecoder): bool {.inline.} =
  d.pos >= d.src.len

func readRemaining*(d: var KeyDecoder): string =
  if d.pos >= d.src.len:
    return ""
  result = d.src[d.pos .. ^1]
  d.pos = d.src.len

func skipRaw*(d: var KeyDecoder, expected: string): Result[void, CowError] =
  if d.remaining() < expected.len:
    return err(cowErr(cowCodec, "key shorter than expected prefix"))
  for i in 0 ..< expected.len:
    if d.src[d.pos + i] != expected[i]:
      return err(cowErr(cowCodec, "key prefix mismatch"))
  d.pos += expected.len
  ok()

func readBool*(d: var KeyDecoder): Result[bool, CowError] =
  if d.remaining() < 1:
    return err(cowErr(cowCodec, "truncated bool in key"))
  let b = byte(d.src[d.pos])
  inc d.pos
  if b == 0x00'u8:
    ok(false)
  elif b == 0x01'u8:
    ok(true)
  else:
    err(cowErr(cowCodec, "invalid bool byte in key"))

func readU8*(d: var KeyDecoder): Result[uint8, CowError] =
  if d.remaining() < 1:
    return err(cowErr(cowCodec, "truncated u8 in key"))
  result = ok(uint8(d.src[d.pos]))
  inc d.pos

func readU16*(d: var KeyDecoder): Result[uint16, CowError] =
  if d.remaining() < 2:
    return err(cowErr(cowCodec, "truncated u16 in key"))
  let v = (uint16(byte(d.src[d.pos])) shl 8) or uint16(byte(d.src[d.pos + 1]))
  d.pos += 2
  ok(v)

func readU32*(d: var KeyDecoder): Result[uint32, CowError] =
  if d.remaining() < 4:
    return err(cowErr(cowCodec, "truncated u32 in key"))
  let v =
    (uint32(byte(d.src[d.pos])) shl 24) or
    (uint32(byte(d.src[d.pos + 1])) shl 16) or
    (uint32(byte(d.src[d.pos + 2])) shl 8) or
    uint32(byte(d.src[d.pos + 3]))
  d.pos += 4
  ok(v)

func readU64*(d: var KeyDecoder): Result[uint64, CowError] =
  if d.remaining() < 8:
    return err(cowErr(cowCodec, "truncated u64 in key"))
  var v = 0'u64
  for i in 0 ..< 8:
    v = (v shl 8) or uint64(byte(d.src[d.pos + i]))
  d.pos += 8
  ok(v)

func readDescU64*(d: var KeyDecoder): Result[uint64, CowError] =
  let r = d.readU64()
  if r.isErr:
    return err(r.error)
  ok(not r.value)

func readI32*(d: var KeyDecoder): Result[int32, CowError] =
  let r = d.readU32()
  if r.isErr:
    return err(r.error)
  ok(cast[int32](r.value xor 0x8000_0000'u32))

func readI64*(d: var KeyDecoder): Result[int64, CowError] =
  let r = d.readU64()
  if r.isErr:
    return err(r.error)
  ok(cast[int64](r.value xor 0x8000_0000_0000_0000'u64))

func readDescI64*(d: var KeyDecoder): Result[int64, CowError] =
  let r = d.readU64()
  if r.isErr:
    return err(r.error)
  ok(cast[int64]((not r.value) xor 0x8000_0000_0000_0000'u64))

func readF64*(d: var KeyDecoder): Result[float64, CowError] =
  let r = d.readU64()
  if r.isErr:
    return err(r.error)
  ok(sortableU64ToFloat64(r.value))

func readDescF64*(d: var KeyDecoder): Result[float64, CowError] =
  let r = d.readU64()
  if r.isErr:
    return err(r.error)
  ok(sortableU64ToFloat64(not r.value))

func readFixed*(d: var KeyDecoder, n: int): Result[seq[byte], CowError] =
  if n < 0 or d.remaining() < n:
    return err(cowErr(cowCodec, "truncated fixed bytes in key"))
  var outBytes = newSeq[byte](n)
  if n > 0:
    copyMem(addr outBytes[0], unsafeAddr d.src[d.pos], n)
  d.pos += n
  ok(outBytes)

func readString*(d: var KeyDecoder): Result[string, CowError] =
  var outStr = newStringOfCap(16)
  while d.pos < d.src.len:
    let ch = d.src[d.pos]
    inc d.pos
    if ch == '\x00':
      if d.pos >= d.src.len:
        return err(cowErr(cowCodec, "unterminated escaped string in key"))
      let nextCh = d.src[d.pos]
      inc d.pos
      if nextCh == '\x00':
        return ok(outStr)
      elif nextCh == '\x01':
        outStr.add('\x00')
      else:
        return err(cowErr(cowCodec, "invalid escape byte in key"))
    else:
      outStr.add(ch)
  err(cowErr(cowCodec, "unterminated string in key"))

func readBytes*(d: var KeyDecoder): Result[seq[byte], CowError] =
  let sr = d.readString()
  if sr.isErr:
    return err(sr.error)
  ok(cowBytes(sr.value))

func readDescString*(d: var KeyDecoder): Result[string, CowError] =
  var outStr = newStringOfCap(16)
  while d.pos < d.src.len:
    let b = byte(d.src[d.pos])
    inc d.pos
    if b == 0xFF'u8:
      if d.pos >= d.src.len:
        return err(cowErr(cowCodec, "unterminated descending string in key"))
      let nextB = byte(d.src[d.pos])
      inc d.pos
      if nextB == 0xFF'u8:
        return ok(outStr)
      elif nextB == 0xFE'u8:
        outStr.add('\x00')
      else:
        return err(cowErr(cowCodec, "invalid descending escape byte in key"))
    else:
      outStr.add(char(not b))
  err(cowErr(cowCodec, "unterminated descending string in key"))

func readDescBytes*(d: var KeyDecoder): Result[seq[byte], CowError] =
  let sr = d.readDescString()
  if sr.isErr:
    return err(sr.error)
  ok(cowBytes(sr.value))
