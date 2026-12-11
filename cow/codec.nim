## Zero-dependency portable binary codec for Nim value types (`cow/codec.nim`).
##
## Used automatically as the default record serializer by `cow/index.openCollection[T]`
## so callers do not have to hand-write `encode`/`decode` procs for plain Nim
## objects, tuples, enums, strings, arrays, and sequences.
##
## Wire format is little-endian and portable across 32-bit and 64-bit targets
## (`int`/`uint`/`enum` use fixed 64-bit widths; all lengths are bounds-checked
## before allocating). Rejects `ref`, `ptr`, `pointer`, `cstring`, and `proc`
## at compile time to uphold share-nothing value semantics.

{.push raises: [].}

import std/typetraits
import results
import ./types

export results

proc putLE16(dst: var seq[byte], v: uint16) {.inline.} =
  dst.add(byte(v and 0xFF'u16))
  dst.add(byte((v shr 8) and 0xFF'u16))

proc putLE32(dst: var seq[byte], v: uint32) {.inline.} =
  dst.add(byte(v and 0xFF'u32))
  dst.add(byte((v shr 8) and 0xFF'u32))
  dst.add(byte((v shr 16) and 0xFF'u32))
  dst.add(byte((v shr 24) and 0xFF'u32))

proc putLE64(dst: var seq[byte], v: uint64) {.inline.} =
  for shift in [0, 8, 16, 24, 32, 40, 48, 56]:
    dst.add(byte((v shr shift) and 0xFF'u64))

proc getU8(src: openArray[byte], pos: var int): Result[uint8, CowError] {.inline.} =
  if pos + 1 > src.len:
    return err(cowErr(cowCodec, "codec: truncated u8"))
  result = ok(src[pos])
  inc pos

proc getLE16(src: openArray[byte], pos: var int): Result[uint16, CowError] {.inline.} =
  if pos + 2 > src.len:
    return err(cowErr(cowCodec, "codec: truncated u16"))
  let v = uint16(src[pos]) or (uint16(src[pos + 1]) shl 8)
  pos += 2
  ok(v)

proc getLE32(src: openArray[byte], pos: var int): Result[uint32, CowError] {.inline.} =
  if pos + 4 > src.len:
    return err(cowErr(cowCodec, "codec: truncated u32"))
  let v =
    uint32(src[pos]) or
    (uint32(src[pos + 1]) shl 8) or
    (uint32(src[pos + 2]) shl 16) or
    (uint32(src[pos + 3]) shl 24)
  pos += 4
  ok(v)

proc getLE64(src: openArray[byte], pos: var int): Result[uint64, CowError] {.inline.} =
  if pos + 8 > src.len:
    return err(cowErr(cowCodec, "codec: truncated u64"))
  var v = 0'u64
  for i in 0 ..< 8:
    v = v or (uint64(src[pos + i]) shl (i * 8))
  pos += 8
  ok(v)

proc encodeInto*[T](dst: var seq[byte], val: T) {.gcsafe, raises: [].} =
  when T is bool:
    dst.add(if val: 1'u8 else: 0'u8)
  elif T is char:
    dst.add(byte(val))
  elif T is uint8:
    dst.add(val)
  elif T is int8:
    dst.add(cast[uint8](val))
  elif T is uint16:
    dst.putLE16(val)
  elif T is int16:
    dst.putLE16(cast[uint16](val))
  elif T is uint32:
    dst.putLE32(val)
  elif T is int32:
    dst.putLE32(cast[uint32](val))
  elif T is uint64:
    dst.putLE64(val)
  elif T is int64:
    dst.putLE64(cast[uint64](val))
  elif T is int:
    dst.putLE64(cast[uint64](int64(val)))
  elif T is uint:
    dst.putLE64(uint64(val))
  elif T is float32:
    dst.putLE32(cast[uint32](val))
  elif T is float64:
    dst.putLE64(cast[uint64](val))
  elif T is enum:
    dst.putLE64(cast[uint64](int64(ord(val))))
  elif T is string:
    dst.putLE32(uint32(val.len))
    if val.len > 0:
      let oldLen = dst.len
      dst.setLen(oldLen + val.len)
      copyMem(addr dst[oldLen], unsafeAddr val[0], val.len)
  elif T is seq:
    dst.putLE32(uint32(val.len))
    when typeof(val[0]) is byte:
      if val.len > 0:
        let oldLen = dst.len
        dst.setLen(oldLen + val.len)
        copyMem(addr dst[oldLen], unsafeAddr val[0], val.len)
    else:
      for item in val:
        encodeInto(dst, item)
  elif T is array:
    for item in val:
      encodeInto(dst, item)
  elif T is set:
    var cnt = 0'u32
    for _ in val:
      inc cnt
    dst.putLE32(cnt)
    for item in val:
      encodeInto(dst, item)
  elif T is distinct:
    encodeInto(dst, distinctBase(val))
  elif T is object or T is tuple:
    for f in fields(val):
      encodeInto(dst, f)
  else:
    {.error: "cow/codec does not support type `" & $T & "` (use share-nothing value types or provide custom encode/decode)".}

proc decodeFrom*[T](src: openArray[byte], pos: var int, val: var T): Result[void, CowError] {.gcsafe, raises: [].} =
  when T is bool:
    let b = getU8(src, pos).valueOr: return err(error)
    if b == 0'u8:
      val = false
    elif b == 1'u8:
      val = true
    else:
      return err(cowErr(cowCodec, "codec: invalid bool byte"))
    ok()
  elif T is char:
    let b = getU8(src, pos).valueOr: return err(error)
    val = char(b)
    ok()
  elif T is uint8:
    val = getU8(src, pos).valueOr: return err(error)
    ok()
  elif T is int8:
    let b = getU8(src, pos).valueOr: return err(error)
    val = cast[int8](b)
    ok()
  elif T is uint16:
    val = getLE16(src, pos).valueOr: return err(error)
    ok()
  elif T is int16:
    let u = getLE16(src, pos).valueOr: return err(error)
    val = cast[int16](u)
    ok()
  elif T is uint32:
    val = getLE32(src, pos).valueOr: return err(error)
    ok()
  elif T is int32:
    let u = getLE32(src, pos).valueOr: return err(error)
    val = cast[int32](u)
    ok()
  elif T is uint64:
    val = getLE64(src, pos).valueOr: return err(error)
    ok()
  elif T is int64:
    let u = getLE64(src, pos).valueOr: return err(error)
    val = cast[int64](u)
    ok()
  elif T is int:
    let u = getLE64(src, pos).valueOr: return err(error)
    let i64 = cast[int64](u)
    if i64 < int64(low(int)) or i64 > int64(high(int)):
      return err(cowErr(cowCodec, "codec: int out of platform range"))
    val = int(i64)
    ok()
  elif T is uint:
    let u = getLE64(src, pos).valueOr: return err(error)
    if u > uint64(high(uint)):
      return err(cowErr(cowCodec, "codec: uint out of platform range"))
    val = uint(u)
    ok()
  elif T is float32:
    let u = getLE32(src, pos).valueOr: return err(error)
    val = cast[float32](u)
    ok()
  elif T is float64:
    let u = getLE64(src, pos).valueOr: return err(error)
    val = cast[float64](u)
    ok()
  elif T is enum:
    let u = getLE64(src, pos).valueOr: return err(error)
    let ordVal = cast[int64](u)
    if ordVal < int64(ord(low(T))) or ordVal > int64(ord(high(T))):
      return err(cowErr(cowCodec, "codec: enum ordinal out of range"))
    val = T(ordVal)
    ok()
  elif T is string:
    let nU32 = getLE32(src, pos).valueOr: return err(error)
    let n = int(nU32)
    if n < 0 or pos + n > src.len:
      return err(cowErr(cowCodec, "codec: truncated string"))
    val = newString(n)
    if n > 0:
      copyMem(addr val[0], unsafeAddr src[pos], n)
    pos += n
    ok()
  elif T is seq:
    let nU32 = getLE32(src, pos).valueOr: return err(error)
    let n = int(nU32)
    if n < 0 or n > src.len - pos:
      # Even 0-byte elements cannot sensibly exceed remaining payload in typical records;
      # for byte seqs this is exact. Check byte fast-path first.
      when typeof(val[0]) is byte:
        return err(cowErr(cowCodec, "codec: truncated byte seq"))
      else:
        if n < 0 or (sizeof(typeof(val[0])) > 0 and n > src.len - pos):
          return err(cowErr(cowCodec, "codec: truncated seq length"))
    when typeof(val[0]) is byte:
      val = newSeq[byte](n)
      if n > 0:
        copyMem(addr val[0], unsafeAddr src[pos], n)
      pos += n
      ok()
    else:
      val = newSeqOfCap[typeof(val[0])](min(n, 1024))
      for _ in 0 ..< n:
        var elem: typeof(val[0])
        let r = decodeFrom(src, pos, elem)
        if r.isErr:
          return err(r.error)
        val.add(elem)
      ok()
  elif T is array:
    for i in low(val) .. high(val):
      let r = decodeFrom(src, pos, val[i])
      if r.isErr:
        return err(r.error)
    ok()
  elif T is set:
    let nU32 = getLE32(src, pos).valueOr: return err(error)
    let n = int(nU32)
    if n < 0 or n > src.len - pos:
      return err(cowErr(cowCodec, "codec: truncated set length"))
    val = {}
    for _ in 0 ..< n:
      var elem: elementType(val)
      let r = decodeFrom(src, pos, elem)
      if r.isErr:
        return err(r.error)
      val.incl(elem)
    ok()
  elif T is distinct:
    var baseVal: distinctBase(T)
    let r = decodeFrom(src, pos, baseVal)
    if r.isErr:
      return err(r.error)
    val = T(baseVal)
    ok()
  elif T is object or T is tuple:
    for f in fields(val):
      let r = decodeFrom(src, pos, f)
      if r.isErr:
        return err(r.error)
    ok()
  else:
    {.error: "cow/codec does not support type `" & $T & "` (use share-nothing value types or provide custom encode/decode)".}

proc cowEncode*[T](val: T): seq[byte] {.gcsafe, raises: [].} =
  ## Encodes a share-nothing Nim value `val` into portable little-endian bytes.
  result = newSeqOfCap[byte](64)
  encodeInto(result, val)

proc cowDecode*[T](data: openArray[byte]): Result[T, CowError] {.gcsafe, raises: [].} =
  ## Decodes a share-nothing Nim value `T` from bytes produced by `cowEncode`.
  var val: T
  var pos = 0
  let r = decodeFrom(data, pos, val)
  if r.isErr:
    return err(r.error)
  if pos != data.len:
    return err(cowErr(cowCodec, "codec: trailing unread bytes (" & $(data.len - pos) & ")"))
  ok(val)
