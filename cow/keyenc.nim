## Lexicographically sortable binary tuple key encoding (`cow/keyenc.nim`).
##
## Encodes composite keys (booleans, signed/unsigned integers, IEEE-754 floats,
## variable-length strings / byte blobs, and fixed-width hashes) into raw binary
## `string` keys whose bytewise lexicographical order matches the natural tuple
## order — enabling composite primary keys and secondary indexes on `cow.Volume`
## / `cow.BTree` with zero SQL and zero allocations beyond the key buffer.
##
## Variable-length byte/string fields escape every `0x00` byte as `[0x00, 0x01]`
## and terminate with `[0x00, 0x00]`. This encoding is prefix-free and a strict
## order isomorphism for all byte sequences followed by arbitrary trailing bytes
## (`0x00..0xFF`).
##
## Decoder error contract: every `read*` / `skipRaw` routine on `KeyDecoder`
## leaves `d.pos` unchanged if it returns `err(CowError)`.

{.push raises: [].}

import results
import ./types

export results

type
  KeyEncoder* = object
    ## Incremental builder for lexicographically sortable composite binary keys.
    buf: string

  KeyDecoder* = object
    ## Cursor over a composite key produced by `KeyEncoder`.
    ## Every `read*` / `skipRaw` call preserves `pos` on error.
    src: string
    pos: int

func newKeyEncoder*(cap = 32): KeyEncoder =
  ## Initializes an empty `KeyEncoder` pre-sized to `cap` bytes.
  KeyEncoder(buf: newStringOfCap(cap))

func len*(e: KeyEncoder): int {.inline.} =
  ## Returns the current encoded byte length of `e`.
  e.buf.len

func toKey*(e: KeyEncoder): string {.inline.} =
  ## Returns the encoded binary key string.
  e.buf

func clear*(e: var KeyEncoder) {.inline.} =
  ## Resets `e` to empty while retaining its allocated buffer capacity.
  e.buf.setLen(0)

func addRaw*(e: var KeyEncoder, raw: string) {.inline.} =
  ## Appends unescaped raw prefix/namespace bytes directly.
  e.buf.add(raw)

func addRaw*(e: var KeyEncoder, raw: openArray[byte]) =
  ## Appends unescaped raw byte slice directly.
  if raw.len > 0:
    let oldLen = e.buf.len
    e.buf.setLen(oldLen + raw.len)
    copyMem(addr e.buf[oldLen], unsafeAddr raw[0], raw.len)

func addBool*(e: var KeyEncoder, v: bool) {.inline.} =
  ## Appends a boolean (`false < true`).
  e.buf.add(if v: '\x01' else: '\x00')

func addU8*(e: var KeyEncoder, v: uint8) {.inline.} =
  ## Appends `uint8` in ascending order (`0 < 255`).
  e.buf.add(char(v))

func addDescU8*(e: var KeyEncoder, v: uint8) {.inline.} =
  ## Appends `uint8` in descending order (`255` sorts first).
  e.addU8(not v)

func addU16*(e: var KeyEncoder, v: uint16) {.inline.} =
  ## Appends big-endian `uint16` in ascending order.
  e.buf.add(char((v shr 8) and 0xFF'u16))
  e.buf.add(char(v and 0xFF'u16))

func addDescU16*(e: var KeyEncoder, v: uint16) {.inline.} =
  ## Appends `uint16` in descending order (`high(uint16)` sorts first).
  e.addU16(not v)

func addU32*(e: var KeyEncoder, v: uint32) {.inline.} =
  ## Appends big-endian `uint32` in ascending order.
  e.buf.add(char((v shr 24) and 0xFF'u32))
  e.buf.add(char((v shr 16) and 0xFF'u32))
  e.buf.add(char((v shr 8) and 0xFF'u32))
  e.buf.add(char(v and 0xFF'u32))

func addDescU32*(e: var KeyEncoder, v: uint32) {.inline.} =
  ## Appends `uint32` in descending order (`high(uint32)` sorts first).
  e.addU32(not v)

func addU64*(e: var KeyEncoder, v: uint64) {.inline.} =
  ## Appends big-endian `uint64` in ascending order.
  for shift in [56, 48, 40, 32, 24, 16, 8, 0]:
    e.buf.add(char((v shr shift) and 0xFF'u64))

func addDescU64*(e: var KeyEncoder, v: uint64) {.inline.} =
  ## Appends `uint64` in descending unsigned order (`high(uint64)` sorts first).
  e.addU64(not v)

func addI8*(e: var KeyEncoder, v: int8) {.inline.} =
  ## Appends signed `int8` in ascending order (`low(int8) < 0 < high(int8)`).
  e.addU8(cast[uint8](v) xor 0x80'u8)

func addDescI8*(e: var KeyEncoder, v: int8) {.inline.} =
  ## Appends signed `int8` in descending order (`high(int8)` sorts first).
  e.addU8(not (cast[uint8](v) xor 0x80'u8))

func addI16*(e: var KeyEncoder, v: int16) {.inline.} =
  ## Appends signed `int16` in ascending order (`low(int16) < 0 < high(int16)`).
  e.addU16(cast[uint16](v) xor 0x8000'u16)

func addDescI16*(e: var KeyEncoder, v: int16) {.inline.} =
  ## Appends signed `int16` in descending order (`high(int16)` sorts first).
  e.addU16(not (cast[uint16](v) xor 0x8000'u16))

func addI32*(e: var KeyEncoder, v: int32) {.inline.} =
  ## Appends signed `int32` in ascending order (`low(int32) < 0 < high(int32)`).
  e.addU32(cast[uint32](v) xor 0x8000_0000'u32)

func addDescI32*(e: var KeyEncoder, v: int32) {.inline.} =
  ## Appends signed `int32` in descending order (`high(int32)` sorts first).
  e.addU32(not (cast[uint32](v) xor 0x8000_0000'u32))

func addI64*(e: var KeyEncoder, v: int64) {.inline.} =
  ## Appends signed `int64` in ascending order (`low(int64) < 0 < high(int64)`).
  e.addU64(cast[uint64](v) xor 0x8000_0000_0000_0000'u64)

func addDescI64*(e: var KeyEncoder, v: int64) {.inline.} =
  ## Appends signed `int64` in descending order (`high(int64)` sorts first).
  e.addU64(not (cast[uint64](v) xor 0x8000_0000_0000_0000'u64))

const
  CanonNanF64Bits = 0x7FF8_0000_0000_0000'u64
  CanonNanF32Bits = 0x7FC0_0000'u32

func isNanF64Bits(bits: uint64): bool {.inline.} =
  ((bits and 0x7FF0_0000_0000_0000'u64) == 0x7FF0_0000_0000_0000'u64) and
    ((bits and 0x000F_FFFF_FFFF_FFFF'u64) != 0'u64)

func isNanF32Bits(bits: uint32): bool {.inline.} =
  ((bits and 0x7F80_0000'u32) == 0x7F80_0000'u32) and
    ((bits and 0x007F_FFFF'u32) != 0'u32)

func float32ToSortableU32(v: float32): uint32 {.inline.} =
  ## IEEE-754 total-order mapping (`-Inf < -1.0 < 0.0 < +1.0 < +Inf < NaN`).
  ## Canonicalizes `-0.0` to `+0.0` and all NaNs to one canonical quiet NaN.
  var bits = cast[uint32](v)
  if isNanF32Bits(bits):
    bits = CanonNanF32Bits
  elif bits == 0x8000_0000'u32:
    bits = 0'u32
  if (bits and 0x8000_0000'u32) != 0'u32:
    not bits
  else:
    bits xor 0x8000_0000'u32

func sortableU32ToFloat32(u: uint32): Result[float32, CowError] {.inline.} =
  let bits =
    if (u and 0x8000_0000'u32) != 0'u32:
      u xor 0x8000_0000'u32
    else:
      not u
  if bits == 0x8000_0000'u32:
    return err(cowErr(cowCodec, "non-canonical -0.0 in f32 key"))
  if isNanF32Bits(bits) and bits != CanonNanF32Bits:
    return err(cowErr(cowCodec, "non-canonical NaN in f32 key"))
  ok(cast[float32](bits))

func float64ToSortableU64(v: float64): uint64 {.inline.} =
  ## IEEE-754 total-order mapping (`-Inf < -1.0 < 0.0 < +1.0 < +Inf < NaN`).
  ## Canonicalizes `-0.0` to `+0.0` and all quiet/signaling/signed NaNs to one
  ## canonical pattern sorting strictly after `+Inf`.
  var bits = cast[uint64](v)
  if isNanF64Bits(bits):
    bits = CanonNanF64Bits
  elif bits == 0x8000_0000_0000_0000'u64:
    bits = 0'u64
  if (bits and 0x8000_0000_0000_0000'u64) != 0'u64:
    not bits
  else:
    bits xor 0x8000_0000_0000_0000'u64

func sortableU64ToFloat64(u: uint64): Result[float64, CowError] {.inline.} =
  let bits =
    if (u and 0x8000_0000_0000_0000'u64) != 0'u64:
      u xor 0x8000_0000_0000_0000'u64
    else:
      not u
  if bits == 0x8000_0000_0000_0000'u64:
    return err(cowErr(cowCodec, "non-canonical -0.0 in f64 key"))
  if isNanF64Bits(bits) and bits != CanonNanF64Bits:
    return err(cowErr(cowCodec, "non-canonical NaN in f64 key"))
  ok(cast[float64](bits))

func addF32*(e: var KeyEncoder, v: float32) {.inline.} =
  ## Appends `float32` in canonical ascending total order (`-Inf < 0.0 < +Inf < NaN`).
  e.addU32(float32ToSortableU32(v))

func addDescF32*(e: var KeyEncoder, v: float32) {.inline.} =
  ## Appends `float32` in canonical descending total order (`NaN < +Inf < 0.0 < -Inf`).
  e.addU32(not float32ToSortableU32(v))

func addF64*(e: var KeyEncoder, v: float64) {.inline.} =
  ## Appends `float64` in canonical ascending total order (`-Inf < 0.0 < +Inf < NaN`).
  e.addU64(float64ToSortableU64(v))

func addDescF64*(e: var KeyEncoder, v: float64) {.inline.} =
  ## Appends `float64` in canonical descending total order (`NaN < +Inf < 0.0 < -Inf`).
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
  ## One-shot ascending boolean key encoding.
  var e = newKeyEncoder(1)
  e.addBool(v)
  e.toKey()

func encodeU8*(v: uint8): string {.inline.} =
  ## One-shot ascending `uint8` key encoding.
  var e = newKeyEncoder(1)
  e.addU8(v)
  e.toKey()

func encodeDescU8*(v: uint8): string {.inline.} =
  ## One-shot descending `uint8` key encoding.
  var e = newKeyEncoder(1)
  e.addDescU8(v)
  e.toKey()

func encodeU16*(v: uint16): string {.inline.} =
  ## One-shot ascending `uint16` key encoding.
  var e = newKeyEncoder(2)
  e.addU16(v)
  e.toKey()

func encodeDescU16*(v: uint16): string {.inline.} =
  ## One-shot descending `uint16` key encoding.
  var e = newKeyEncoder(2)
  e.addDescU16(v)
  e.toKey()

func encodeU32*(v: uint32): string {.inline.} =
  ## One-shot ascending `uint32` key encoding.
  var e = newKeyEncoder(4)
  e.addU32(v)
  e.toKey()

func encodeDescU32*(v: uint32): string {.inline.} =
  ## One-shot descending `uint32` key encoding.
  var e = newKeyEncoder(4)
  e.addDescU32(v)
  e.toKey()

func encodeU64*(v: uint64): string {.inline.} =
  ## One-shot ascending `uint64` key encoding.
  var e = newKeyEncoder(8)
  e.addU64(v)
  e.toKey()

func encodeDescU64*(v: uint64): string {.inline.} =
  ## One-shot descending `uint64` key encoding.
  var e = newKeyEncoder(8)
  e.addDescU64(v)
  e.toKey()

func encodeI8*(v: int8): string {.inline.} =
  ## One-shot ascending `int8` key encoding.
  var e = newKeyEncoder(1)
  e.addI8(v)
  e.toKey()

func encodeDescI8*(v: int8): string {.inline.} =
  ## One-shot descending `int8` key encoding.
  var e = newKeyEncoder(1)
  e.addDescI8(v)
  e.toKey()

func encodeI16*(v: int16): string {.inline.} =
  ## One-shot ascending `int16` key encoding.
  var e = newKeyEncoder(2)
  e.addI16(v)
  e.toKey()

func encodeDescI16*(v: int16): string {.inline.} =
  ## One-shot descending `int16` key encoding.
  var e = newKeyEncoder(2)
  e.addDescI16(v)
  e.toKey()

func encodeI32*(v: int32): string {.inline.} =
  ## One-shot ascending `int32` key encoding.
  var e = newKeyEncoder(4)
  e.addI32(v)
  e.toKey()

func encodeDescI32*(v: int32): string {.inline.} =
  ## One-shot descending `int32` key encoding.
  var e = newKeyEncoder(4)
  e.addDescI32(v)
  e.toKey()

func encodeI64*(v: int64): string {.inline.} =
  ## One-shot ascending `int64` key encoding.
  var e = newKeyEncoder(8)
  e.addI64(v)
  e.toKey()

func encodeDescI64*(v: int64): string {.inline.} =
  ## One-shot descending `int64` key encoding.
  var e = newKeyEncoder(8)
  e.addDescI64(v)
  e.toKey()

func encodeF32*(v: float32): string {.inline.} =
  ## One-shot ascending canonical `float32` key encoding.
  var e = newKeyEncoder(4)
  e.addF32(v)
  e.toKey()

func encodeDescF32*(v: float32): string {.inline.} =
  ## One-shot descending canonical `float32` key encoding.
  var e = newKeyEncoder(4)
  e.addDescF32(v)
  e.toKey()

func encodeF64*(v: float64): string {.inline.} =
  ## One-shot ascending canonical `float64` key encoding.
  var e = newKeyEncoder(8)
  e.addF64(v)
  e.toKey()

func encodeDescF64*(v: float64): string {.inline.} =
  ## One-shot descending canonical `float64` key encoding.
  var e = newKeyEncoder(8)
  e.addDescF64(v)
  e.toKey()

func encodeBytes*(data: openArray[byte]): string =
  ## One-shot ascending escaped variable-length byte slice encoding.
  var e = newKeyEncoder(data.len + 2)
  e.addBytes(data)
  e.toKey()

func encodeDescBytes*(data: openArray[byte]): string =
  ## One-shot descending escaped variable-length byte slice encoding.
  var e = newKeyEncoder(data.len + 2)
  e.addDescBytes(data)
  e.toKey()

func encodeString*(s: string): string =
  ## One-shot ascending escaped variable-length string encoding.
  var e = newKeyEncoder(s.len + 2)
  e.addString(s)
  e.toKey()

func encodeDescString*(s: string): string =
  ## One-shot descending escaped variable-length string encoding.
  var e = newKeyEncoder(s.len + 2)
  e.addDescString(s)
  e.toKey()

func prefixBounds*(
    prefix: string
): tuple[startKey: string, hasStop: bool, stopKey: string] =
  ## Half-open byte range `[startKey, stopKey)` matching all keys starting with `prefix`.
  let (hasStop, stopKey) = prefixStop(prefix)
  (prefix, hasStop, stopKey)

# --- KeyDecoder --------------------------------------------------------------

func newKeyDecoder*(key: string, offset = 0): KeyDecoder =
  ## Creates a `KeyDecoder` starting at byte `offset` inside `key`.
  KeyDecoder(src: key, pos: max(0, min(offset, key.len)))

func pos*(d: KeyDecoder): int {.inline.} =
  ## Returns the current byte cursor offset within `d`.
  d.pos

func remaining*(d: KeyDecoder): int {.inline.} =
  ## Returns the number of unread bytes remaining in `d`.
  d.src.len - d.pos

func atEnd*(d: KeyDecoder): bool {.inline.} =
  ## Returns `true` when all bytes of `d` have been consumed.
  d.pos >= d.src.len

func readRemaining*(d: var KeyDecoder): string =
  ## Consumes and returns all remaining unread raw bytes in `d`.
  if d.pos >= d.src.len:
    return ""
  result = d.src[d.pos .. ^1]
  d.pos = d.src.len

func skipRaw*(d: var KeyDecoder, expected: string): Result[void, CowError] =
  ## Verifies and consumes literal prefix `expected`; preserves `pos` on error.
  if d.remaining() < expected.len:
    return err(cowErr(cowCodec, "key shorter than expected prefix"))
  for i in 0 ..< expected.len:
    if d.src[d.pos + i] != expected[i]:
      return err(cowErr(cowCodec, "key prefix mismatch"))
  d.pos += expected.len
  ok()

func readBool*(d: var KeyDecoder): Result[bool, CowError] =
  ## Reads a boolean encoded by `addBool`; preserves `pos` on error.
  if d.remaining() < 1:
    return err(cowErr(cowCodec, "truncated bool in key"))
  let b = byte(d.src[d.pos])
  if b == 0x00'u8:
    inc d.pos
    ok(false)
  elif b == 0x01'u8:
    inc d.pos
    ok(true)
  else:
    err(cowErr(cowCodec, "invalid bool byte in key"))

func readU8*(d: var KeyDecoder): Result[uint8, CowError] =
  ## Reads an ascending `uint8`; preserves `pos` on error.
  if d.remaining() < 1:
    return err(cowErr(cowCodec, "truncated u8 in key"))
  result = ok(uint8(d.src[d.pos]))
  inc d.pos

func readDescU8*(d: var KeyDecoder): Result[uint8, CowError] =
  ## Reads a descending `uint8`; preserves `pos` on error.
  let r = d.readU8()
  if r.isErr:
    return err(r.error)
  ok(not r.value)

func readU16*(d: var KeyDecoder): Result[uint16, CowError] =
  ## Reads an ascending `uint16`; preserves `pos` on error.
  if d.remaining() < 2:
    return err(cowErr(cowCodec, "truncated u16 in key"))
  let v = (uint16(byte(d.src[d.pos])) shl 8) or uint16(byte(d.src[d.pos + 1]))
  d.pos += 2
  ok(v)

func readDescU16*(d: var KeyDecoder): Result[uint16, CowError] =
  ## Reads a descending `uint16`; preserves `pos` on error.
  let r = d.readU16()
  if r.isErr:
    return err(r.error)
  ok(not r.value)

func readU32*(d: var KeyDecoder): Result[uint32, CowError] =
  ## Reads an ascending `uint32`; preserves `pos` on error.
  if d.remaining() < 4:
    return err(cowErr(cowCodec, "truncated u32 in key"))
  let v =
    (uint32(byte(d.src[d.pos])) shl 24) or
    (uint32(byte(d.src[d.pos + 1])) shl 16) or
    (uint32(byte(d.src[d.pos + 2])) shl 8) or
    uint32(byte(d.src[d.pos + 3]))
  d.pos += 4
  ok(v)

func readDescU32*(d: var KeyDecoder): Result[uint32, CowError] =
  ## Reads a descending `uint32`; preserves `pos` on error.
  let r = d.readU32()
  if r.isErr:
    return err(r.error)
  ok(not r.value)

func readU64*(d: var KeyDecoder): Result[uint64, CowError] =
  ## Reads an ascending `uint64`; preserves `pos` on error.
  if d.remaining() < 8:
    return err(cowErr(cowCodec, "truncated u64 in key"))
  var v = 0'u64
  for i in 0 ..< 8:
    v = (v shl 8) or uint64(byte(d.src[d.pos + i]))
  d.pos += 8
  ok(v)

func readDescU64*(d: var KeyDecoder): Result[uint64, CowError] =
  ## Reads a descending `uint64`; preserves `pos` on error.
  let r = d.readU64()
  if r.isErr:
    return err(r.error)
  ok(not r.value)

func readI8*(d: var KeyDecoder): Result[int8, CowError] =
  ## Reads an ascending `int8`; preserves `pos` on error.
  let r = d.readU8()
  if r.isErr:
    return err(r.error)
  ok(cast[int8](r.value xor 0x80'u8))

func readDescI8*(d: var KeyDecoder): Result[int8, CowError] =
  ## Reads a descending `int8`; preserves `pos` on error.
  let r = d.readU8()
  if r.isErr:
    return err(r.error)
  ok(cast[int8]((not r.value) xor 0x80'u8))

func readI16*(d: var KeyDecoder): Result[int16, CowError] =
  ## Reads an ascending `int16`; preserves `pos` on error.
  let r = d.readU16()
  if r.isErr:
    return err(r.error)
  ok(cast[int16](r.value xor 0x8000'u16))

func readDescI16*(d: var KeyDecoder): Result[int16, CowError] =
  ## Reads a descending `int16`; preserves `pos` on error.
  let r = d.readU16()
  if r.isErr:
    return err(r.error)
  ok(cast[int16]((not r.value) xor 0x8000'u16))

func readI32*(d: var KeyDecoder): Result[int32, CowError] =
  ## Reads an ascending `int32`; preserves `pos` on error.
  let r = d.readU32()
  if r.isErr:
    return err(r.error)
  ok(cast[int32](r.value xor 0x8000_0000'u32))

func readDescI32*(d: var KeyDecoder): Result[int32, CowError] =
  ## Reads a descending `int32`; preserves `pos` on error.
  let r = d.readU32()
  if r.isErr:
    return err(r.error)
  ok(cast[int32]((not r.value) xor 0x8000_0000'u32))

func readI64*(d: var KeyDecoder): Result[int64, CowError] =
  ## Reads an ascending `int64`; preserves `pos` on error.
  let r = d.readU64()
  if r.isErr:
    return err(r.error)
  ok(cast[int64](r.value xor 0x8000_0000_0000_0000'u64))

func readDescI64*(d: var KeyDecoder): Result[int64, CowError] =
  ## Reads a descending `int64`; preserves `pos` on error.
  let r = d.readU64()
  if r.isErr:
    return err(r.error)
  ok(cast[int64]((not r.value) xor 0x8000_0000_0000_0000'u64))

func readF32*(d: var KeyDecoder): Result[float32, CowError] =
  ## Reads an ascending canonical `float32` (rejecting non-canonical `-0.0` /
  ## non-canonical NaNs); preserves `pos` on error.
  let startPos = d.pos
  let r = d.readU32()
  if r.isErr:
    return err(r.error)
  let fRes = sortableU32ToFloat32(r.value)
  if fRes.isErr:
    d.pos = startPos
    return err(fRes.error)
  ok(fRes.value)

func readDescF32*(d: var KeyDecoder): Result[float32, CowError] =
  ## Reads a descending canonical `float32`; preserves `pos` on error.
  let startPos = d.pos
  let r = d.readU32()
  if r.isErr:
    return err(r.error)
  let fRes = sortableU32ToFloat32(not r.value)
  if fRes.isErr:
    d.pos = startPos
    return err(fRes.error)
  ok(fRes.value)

func readF64*(d: var KeyDecoder): Result[float64, CowError] =
  ## Reads an ascending canonical `float64` (rejecting non-canonical `-0.0` /
  ## non-canonical NaNs); preserves `pos` on error.
  let startPos = d.pos
  let r = d.readU64()
  if r.isErr:
    return err(r.error)
  let fRes = sortableU64ToFloat64(r.value)
  if fRes.isErr:
    d.pos = startPos
    return err(fRes.error)
  ok(fRes.value)

func readDescF64*(d: var KeyDecoder): Result[float64, CowError] =
  ## Reads a descending canonical `float64`; preserves `pos` on error.
  let startPos = d.pos
  let r = d.readU64()
  if r.isErr:
    return err(r.error)
  let fRes = sortableU64ToFloat64(not r.value)
  if fRes.isErr:
    d.pos = startPos
    return err(fRes.error)
  ok(fRes.value)

func readFixed*(d: var KeyDecoder, n: int): Result[seq[byte], CowError] =
  ## Reads `n` fixed-width raw bytes; preserves `pos` on error.
  if n < 0 or d.remaining() < n:
    return err(cowErr(cowCodec, "truncated fixed bytes in key"))
  var outBytes = newSeq[byte](n)
  if n > 0:
    copyMem(addr outBytes[0], unsafeAddr d.src[d.pos], n)
  d.pos += n
  ok(outBytes)

func readString*(d: var KeyDecoder): Result[string, CowError] =
  ## Reads an ascending escaped string encoded by `addString`; preserves `pos` on error.
  let startPos = d.pos
  var outStr = newStringOfCap(16)
  while d.pos < d.src.len:
    let ch = d.src[d.pos]
    inc d.pos
    if ch == '\x00':
      if d.pos >= d.src.len:
        d.pos = startPos
        return err(cowErr(cowCodec, "unterminated escaped string in key"))
      let nextCh = d.src[d.pos]
      inc d.pos
      if nextCh == '\x00':
        return ok(outStr)
      elif nextCh == '\x01':
        outStr.add('\x00')
      else:
        d.pos = startPos
        return err(cowErr(cowCodec, "invalid escape byte in key"))
    else:
      outStr.add(ch)
  d.pos = startPos
  err(cowErr(cowCodec, "unterminated string in key"))

func readBytes*(d: var KeyDecoder): Result[seq[byte], CowError] =
  ## Reads an ascending escaped byte slice encoded by `addBytes`; preserves `pos` on error.
  let sr = d.readString()
  if sr.isErr:
    return err(sr.error)
  ok(cowBytes(sr.value))

func readDescString*(d: var KeyDecoder): Result[string, CowError] =
  ## Reads a descending escaped string encoded by `addDescString`; preserves `pos` on error.
  let startPos = d.pos
  var outStr = newStringOfCap(16)
  while d.pos < d.src.len:
    let b = byte(d.src[d.pos])
    inc d.pos
    if b == 0xFF'u8:
      if d.pos >= d.src.len:
        d.pos = startPos
        return err(cowErr(cowCodec, "unterminated descending string in key"))
      let nextB = byte(d.src[d.pos])
      inc d.pos
      if nextB == 0xFF'u8:
        return ok(outStr)
      elif nextB == 0xFE'u8:
        outStr.add('\x00')
      else:
        d.pos = startPos
        return err(cowErr(cowCodec, "invalid descending escape byte in key"))
    else:
      outStr.add(char(not b))
  d.pos = startPos
  err(cowErr(cowCodec, "unterminated descending string in key"))

func readDescBytes*(d: var KeyDecoder): Result[seq[byte], CowError] =
  ## Reads a descending escaped byte slice encoded by `addDescBytes`; preserves `pos` on error.
  let sr = d.readDescString()
  if sr.isErr:
    return err(sr.error)
  ok(cowBytes(sr.value))

# --- One-shot whole-key decoders ---------------------------------------------

template defineWholeKeyDecoder(name, reader: untyped, T: typedesc, label: string) =
  func name*(key: string): Result[T, CowError] =
    ## Decodes a key that holds exactly one value encoded by the matching
    ## `encode*` proc. Returns `cowCodec` on truncation, a bad encoding, or
    ## trailing bytes.
    var d = newKeyDecoder(key)
    let r = d.reader()
    if r.isErr:
      return err(r.error)
    if not d.atEnd():
      return err(cowErr(cowCodec, "trailing bytes after " & label & " in key"))
    ok(r.value)

defineWholeKeyDecoder(decodeBool, readBool, bool, "bool")
defineWholeKeyDecoder(decodeU8, readU8, uint8, "u8")
defineWholeKeyDecoder(decodeDescU8, readDescU8, uint8, "u8")
defineWholeKeyDecoder(decodeU16, readU16, uint16, "u16")
defineWholeKeyDecoder(decodeDescU16, readDescU16, uint16, "u16")
defineWholeKeyDecoder(decodeU32, readU32, uint32, "u32")
defineWholeKeyDecoder(decodeDescU32, readDescU32, uint32, "u32")
defineWholeKeyDecoder(decodeU64, readU64, uint64, "u64")
defineWholeKeyDecoder(decodeDescU64, readDescU64, uint64, "u64")
defineWholeKeyDecoder(decodeI8, readI8, int8, "i8")
defineWholeKeyDecoder(decodeDescI8, readDescI8, int8, "i8")
defineWholeKeyDecoder(decodeI16, readI16, int16, "i16")
defineWholeKeyDecoder(decodeDescI16, readDescI16, int16, "i16")
defineWholeKeyDecoder(decodeI32, readI32, int32, "i32")
defineWholeKeyDecoder(decodeDescI32, readDescI32, int32, "i32")
defineWholeKeyDecoder(decodeI64, readI64, int64, "i64")
defineWholeKeyDecoder(decodeDescI64, readDescI64, int64, "i64")
defineWholeKeyDecoder(decodeF32, readF32, float32, "f32")
defineWholeKeyDecoder(decodeDescF32, readDescF32, float32, "f32")
defineWholeKeyDecoder(decodeF64, readF64, float64, "f64")
defineWholeKeyDecoder(decodeDescF64, readDescF64, float64, "f64")
defineWholeKeyDecoder(decodeString, readString, string, "string")
defineWholeKeyDecoder(decodeDescString, readDescString, string, "string")
defineWholeKeyDecoder(decodeBytes, readBytes, seq[byte], "bytes")
defineWholeKeyDecoder(decodeDescBytes, readDescBytes, seq[byte], "bytes")
