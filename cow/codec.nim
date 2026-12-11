## Zero-dependency portable binary codec for Nim value types (`cow/codec.nim`).
##
## Used automatically as the default record serializer by `cow/index.openCollection[T]`
## so callers do not have to hand-write `encode`/`decode` procs for plain Nim
## objects, tuples, enums, sets, strings, arrays, sequences, `Option`/`Opt`,
## `Table`/`OrderedTable`, and `HashSet`/`OrderedSet`.
##
## Wire & safety guarantees:
## * Little-endian and portable across 32-bit and 64-bit targets (`int`, `uint`,
##   and `enum` use fixed 64-bit widths).
## * Enforces strict scalar subrange bounds (`Natural`, `range[a..b]`, `Time`),
##   exact member checks for holey enums, canonical `set` ordering, recursion
##   depth limits (`MaxCodecDepth = 64`), and a decoded memory budget
##   (`DefaultMaxCodecBytes = 64 MiB`) to prevent allocation amplification and
##   stack overflow on untrusted inputs.
## * Rejects `ref`, `ptr`, `pointer`, `cstring`, `proc`, and `case` object
##   variants at compile time (both encode and decode) to uphold share-nothing
##   value semantics.
##
## Schema evolution note: `cow/codec` writes positional fields with no field
## tags or schema header. If you add, remove, or reorder fields on a persisted
## record type, either wrap it in a versioned custom `encode`/`decode` pair or
## migrate records under a new collection namespace.

{.push raises: [].}

import std/[macros, options, sets, tables, typetraits]
import results
import ./types

export results

const
  MaxCodecDepth* = 64
    ## Maximum nested container/object recursion depth permitted by `cowDecode`.
  DefaultMaxCodecBytes* = 64 * 1024 * 1024
    ## Default decoded memory budget (64 MiB) guarding against amplification attacks.

macro isCaseObject(T: typedesc): untyped =
  ## Compile-time check detecting `case` variant branches in an `object` type.
  proc hasRecCase(n: NimNode): bool =
    if n.kind == nnkRecCase:
      return true
    for ch in n:
      if hasRecCase(ch):
        return true
    false
  var impl = getTypeImpl(T)
  if impl.kind == nnkBracketExpr and impl.len >= 2:
    impl = getTypeImpl(impl[1])
  while impl.kind in {nnkSym, nnkDistinctTy}:
    impl = getTypeImpl(impl)
  newLit(hasRecCase(impl))

macro assignHoleyEnum(T: typedesc, ordVal: int64, outVal: untyped): untyped =
  ## Generates an O(1) `case` checking `ordVal` against every declared member
  ## of holey enum `T`, assigning `outVal` and returning `true` iff valid.
  var impl = getTypeImpl(T)
  if impl.kind == nnkBracketExpr and impl.len >= 2:
    impl = getTypeImpl(impl[1])
  while impl.kind in {nnkSym, nnkDistinctTy}:
    impl = getTypeImpl(impl)
  result = newNimNode(nnkCaseStmt)
  result.add(ordVal)
  for i in 1 ..< impl.len:
    let elem = impl[i]
    let sym = if elem.kind == nnkEnumFieldDef: elem[0] else: elem
    result.add(
      nnkOfBranch.newTree(
        newCall(bindSym"int64", newCall(bindSym"ord", sym)),
        nnkStmtList.newTree(
          newAssignment(outVal, sym),
          newLit(true),
        ),
      )
    )
  result.add(nnkElse.newTree(newLit(false)))

proc initCodecVal[T](): T {.inline, gcsafe.} =
  when T is range:
    low(T)
  else:
    default(T)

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
  if pos < 0 or pos > src.len - 1:
    return err(cowErr(cowCodec, "codec: truncated u8"))
  result = ok(src[pos])
  inc pos

proc getLE16(src: openArray[byte], pos: var int): Result[uint16, CowError] {.inline.} =
  if pos < 0 or pos > src.len - 2:
    return err(cowErr(cowCodec, "codec: truncated u16"))
  let v = uint16(src[pos]) or (uint16(src[pos + 1]) shl 8)
  pos += 2
  ok(v)

proc getLE32(src: openArray[byte], pos: var int): Result[uint32, CowError] {.inline.} =
  if pos < 0 or pos > src.len - 4:
    return err(cowErr(cowCodec, "codec: truncated u32"))
  let v =
    uint32(src[pos]) or
    (uint32(src[pos + 1]) shl 8) or
    (uint32(src[pos + 2]) shl 16) or
    (uint32(src[pos + 3]) shl 24)
  pos += 4
  ok(v)

proc getLE64(src: openArray[byte], pos: var int): Result[uint64, CowError] {.inline.} =
  if pos < 0 or pos > src.len - 8:
    return err(cowErr(cowCodec, "codec: truncated u64"))
  var v = 0'u64
  for i in 0 ..< 8:
    v = v or (uint64(src[pos + i]) shl (i * 8))
  pos += 8
  ok(v)

proc chargeBudget(budget: var int, bytes: uint64): Result[void, CowError] {.inline.} =
  if bytes > uint64(budget):
    return err(cowErr(cowCodec, "codec: decoded size exceeds memory budget"))
  budget -= int(bytes)
  ok()

proc u32ToBoundedLen(v: uint32, maxAllowed: int, outLen: var int): bool {.inline.} =
  if maxAllowed < 0 or uint64(v) > uint64(maxAllowed):
    return false
  outLen = int(v)
  true

proc encodeIntoImpl[T](dst: var seq[byte], val: T, depth: int) {.gcsafe, raises: [].} =
  doAssert depth <= MaxCodecDepth, "cow/codec: maximum encoding nesting depth exceeded"
  when T is bool:
    dst.add(if val: 1'u8 else: 0'u8)
  elif T is char:
    dst.add(byte(val))
  elif T is uint8:
    dst.add(uint8(val))
  elif T is int8:
    dst.add(cast[uint8](int8(val)))
  elif T is uint16:
    dst.putLE16(uint16(val))
  elif T is int16:
    dst.putLE16(cast[uint16](int16(val)))
  elif T is uint32:
    dst.putLE32(uint32(val))
  elif T is int32:
    dst.putLE32(cast[uint32](int32(val)))
  elif T is uint64:
    dst.putLE64(uint64(val))
  elif T is int64:
    dst.putLE64(cast[uint64](int64(val)))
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
    doAssert uint64(val.len) <= uint64(high(uint32)), "cow/codec: string length exceeds uint32"
    dst.putLE32(uint32(val.len))
    if val.len > 0:
      let oldLen = dst.len
      dst.setLen(oldLen + val.len)
      copyMem(addr dst[oldLen], unsafeAddr val[0], val.len)
  elif T is seq:
    doAssert uint64(val.len) <= uint64(high(uint32)), "cow/codec: seq length exceeds uint32"
    dst.putLE32(uint32(val.len))
    when typeof(val[0]) is byte:
      if val.len > 0:
        let oldLen = dst.len
        dst.setLen(oldLen + val.len)
        copyMem(addr dst[oldLen], unsafeAddr val[0], val.len)
    else:
      for item in val:
        encodeIntoImpl(dst, item, depth + 1)
  elif T is array:
    for item in val:
      encodeIntoImpl(dst, item, depth + 1)
  elif T is set:
    var cnt = 0'u32
    for _ in val:
      inc cnt
    dst.putLE32(cnt)
    for item in val:
      encodeIntoImpl(dst, item, depth + 1)
  elif T is Option:
    if val.isSome:
      dst.add(1'u8)
      encodeIntoImpl(dst, val.get(), depth + 1)
    else:
      dst.add(0'u8)
  elif T is Opt:
    if val.isSome:
      dst.add(1'u8)
      encodeIntoImpl(dst, val.get(), depth + 1)
    else:
      dst.add(0'u8)
  elif T is Table or T is OrderedTable:
    doAssert uint64(val.len) <= uint64(high(uint32)), "cow/codec: table length exceeds uint32"
    dst.putLE32(uint32(val.len))
    for k, v in val.pairs:
      encodeIntoImpl(dst, k, depth + 1)
      encodeIntoImpl(dst, v, depth + 1)
  elif T is HashSet or T is OrderedSet:
    doAssert uint64(val.len) <= uint64(high(uint32)), "cow/codec: hashset length exceeds uint32"
    dst.putLE32(uint32(val.len))
    for item in val.items:
      encodeIntoImpl(dst, item, depth + 1)
  elif T is distinct:
    encodeIntoImpl(dst, distinctBase(val), depth)
  elif T is object:
    when isCaseObject(T):
      {.error: "cow/codec does not support case object variants (`" & $T & "`); provide custom encode/decode procs".}
    else:
      for f in fields(val):
        encodeIntoImpl(dst, f, depth + 1)
  elif T is tuple:
    for f in fields(val):
      encodeIntoImpl(dst, f, depth + 1)
  else:
    {.error: "cow/codec does not support type `" & $T & "` (use share-nothing value types or provide custom encode/decode)".}

proc decodeTableHelper[K, V](
    src: openArray[byte],
    pos: var int,
    val: var Table[K, V],
    depth: int,
    budget: var int,
): Result[void, CowError] {.gcsafe, raises: [].}

proc decodeOrderedTableHelper[K, V](
    src: openArray[byte],
    pos: var int,
    val: var OrderedTable[K, V],
    depth: int,
    budget: var int,
): Result[void, CowError] {.gcsafe, raises: [].}

proc decodeHashSetHelper[A](
    src: openArray[byte],
    pos: var int,
    val: var HashSet[A],
    depth: int,
    budget: var int,
): Result[void, CowError] {.gcsafe, raises: [].}

proc decodeOrderedSetHelper[A](
    src: openArray[byte],
    pos: var int,
    val: var OrderedSet[A],
    depth: int,
    budget: var int,
): Result[void, CowError] {.gcsafe, raises: [].}

proc decodeFromImpl[T](
    src: openArray[byte], pos: var int, val: var T, depth: int, budget: var int
): Result[void, CowError] {.gcsafe, raises: [].} =
  if depth > MaxCodecDepth:
    return err(cowErr(cowCodec, "codec: maximum nesting depth exceeded"))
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
    let c = char(b)
    if c < low(T) or c > high(T):
      return err(cowErr(cowCodec, "codec: char value out of range"))
    val = T(c)
    ok()
  elif T is uint8:
    let u = getU8(src, pos).valueOr: return err(error)
    if u < uint8(low(T)) or u > uint8(high(T)):
      return err(cowErr(cowCodec, "codec: uint8 value out of range"))
    val = T(u)
    ok()
  elif T is int8:
    let b = getU8(src, pos).valueOr: return err(error)
    let v = cast[int8](b)
    if v < int8(low(T)) or v > int8(high(T)):
      return err(cowErr(cowCodec, "codec: int8 value out of range"))
    val = T(v)
    ok()
  elif T is uint16:
    let u = getLE16(src, pos).valueOr: return err(error)
    if u < uint16(low(T)) or u > uint16(high(T)):
      return err(cowErr(cowCodec, "codec: uint16 value out of range"))
    val = T(u)
    ok()
  elif T is int16:
    let u = getLE16(src, pos).valueOr: return err(error)
    let v = cast[int16](u)
    if v < int16(low(T)) or v > int16(high(T)):
      return err(cowErr(cowCodec, "codec: int16 value out of range"))
    val = T(v)
    ok()
  elif T is uint32:
    let u = getLE32(src, pos).valueOr: return err(error)
    if u < uint32(low(T)) or u > uint32(high(T)):
      return err(cowErr(cowCodec, "codec: uint32 value out of range"))
    val = T(u)
    ok()
  elif T is int32:
    let u = getLE32(src, pos).valueOr: return err(error)
    let v = cast[int32](u)
    if v < int32(low(T)) or v > int32(high(T)):
      return err(cowErr(cowCodec, "codec: int32 value out of range"))
    val = T(v)
    ok()
  elif T is uint64:
    let u = getLE64(src, pos).valueOr: return err(error)
    if u < uint64(low(T)) or u > uint64(high(T)):
      return err(cowErr(cowCodec, "codec: uint64 value out of range"))
    val = T(u)
    ok()
  elif T is int64:
    let u = getLE64(src, pos).valueOr: return err(error)
    let v = cast[int64](u)
    if v < int64(low(T)) or v > int64(high(T)):
      return err(cowErr(cowCodec, "codec: int64 value out of range"))
    val = T(v)
    ok()
  elif T is int:
    let u = getLE64(src, pos).valueOr: return err(error)
    let i64 = cast[int64](u)
    if i64 < int64(low(T)) or i64 > int64(high(T)):
      return err(cowErr(cowCodec, "codec: int value out of range"))
    val = T(i64)
    ok()
  elif T is uint:
    let u = getLE64(src, pos).valueOr: return err(error)
    if u < uint64(low(T)) or u > uint64(high(T)):
      return err(cowErr(cowCodec, "codec: uint value out of range"))
    val = T(u)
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
    when T is HoleyEnum:
      if not assignHoleyEnum(T, ordVal, val):
        return err(cowErr(cowCodec, "codec: invalid holey enum ordinal"))
      ok()
    else:
      if ordVal < int64(ord(low(T))) or ordVal > int64(ord(high(T))):
        return err(cowErr(cowCodec, "codec: enum ordinal out of range"))
      val = T(ordVal)
      ok()
  elif T is string:
    let nU32 = getLE32(src, pos).valueOr: return err(error)
    var n: int
    if not u32ToBoundedLen(nU32, src.len - pos, n):
      return err(cowErr(cowCodec, "codec: truncated string"))
    let cr = chargeBudget(budget, uint64(max(1, n)))
    if cr.isErr:
      return err(cr.error)
    val = newString(n)
    if n > 0:
      copyMem(addr val[0], unsafeAddr src[pos], n)
    pos += n
    ok()
  elif T is seq:
    let nU32 = getLE32(src, pos).valueOr: return err(error)
    type ElemT = typeof(val[0])
    when ElemT is byte:
      var n: int
      if not u32ToBoundedLen(nU32, src.len - pos, n):
        return err(cowErr(cowCodec, "codec: truncated byte seq"))
      let cr = chargeBudget(budget, uint64(max(1, n)))
      if cr.isErr:
        return err(cr.error)
      val = newSeq[byte](n)
      if n > 0:
        copyMem(addr val[0], unsafeAddr src[pos], n)
      pos += n
      ok()
    else:
      const elemCharge = uint64(max(1, sizeof(ElemT)))
      let maxByBudget = uint64(budget) div elemCharge
      if uint64(nU32) > maxByBudget or uint64(nU32) > uint64(high(int)):
        return err(cowErr(cowCodec, "codec: seq length exceeds memory budget"))
      let n = int(nU32)
      if n > 0:
        let cr = chargeBudget(budget, uint64(n) * elemCharge)
        if cr.isErr:
          return err(cr.error)
      val = newSeqOfCap[ElemT](min(n, 1024))
      for _ in 0 ..< n:
        var elem = initCodecVal[ElemT]()
        let r = decodeFromImpl(src, pos, elem, depth + 1, budget)
        if r.isErr:
          return err(r.error)
        val.add(elem)
      ok()
  elif T is array:
    for i in low(val) .. high(val):
      let r = decodeFromImpl(src, pos, val[i], depth + 1, budget)
      if r.isErr:
        return err(r.error)
    ok()
  elif T is set:
    let nU32 = getLE32(src, pos).valueOr: return err(error)
    var n: int
    if not u32ToBoundedLen(nU32, src.len - pos, n):
      return err(cowErr(cowCodec, "codec: truncated set length"))
    let cr = chargeBudget(budget, uint64(max(1, sizeof(T))))
    if cr.isErr:
      return err(cr.error)
    val = {}
    type ElemT = elementType(val)
    var hasPrev = false
    var prevElem = initCodecVal[ElemT]()
    for _ in 0 ..< n:
      var elem = initCodecVal[ElemT]()
      let r = decodeFromImpl(src, pos, elem, depth + 1, budget)
      if r.isErr:
        return err(r.error)
      # Enforce strict ascending order (no duplicates / non-canonical permutations).
      if hasPrev and ord(elem) <= ord(prevElem):
        return err(cowErr(cowCodec, "codec: non-canonical or duplicate set element"))
      hasPrev = true
      prevElem = elem
      val.incl(elem)
    ok()
  elif T is Option:
    let flag = getU8(src, pos).valueOr: return err(error)
    if flag == 0'u8:
      val = none(typeof(val.get()))
      return ok()
    elif flag == 1'u8:
      var inner = initCodecVal[typeof(val.get())]()
      let r = decodeFromImpl(src, pos, inner, depth + 1, budget)
      if r.isErr:
        return err(r.error)
      val = some(inner)
      return ok()
    else:
      return err(cowErr(cowCodec, "codec: invalid Option tag byte"))
  elif T is Opt:
    let flag = getU8(src, pos).valueOr: return err(error)
    if flag == 0'u8:
      val = Opt.none(typeof(val.get()))
      return ok()
    elif flag == 1'u8:
      var inner = initCodecVal[typeof(val.get())]()
      let r = decodeFromImpl(src, pos, inner, depth + 1, budget)
      if r.isErr:
        return err(r.error)
      val = Opt.some(inner)
      return ok()
    else:
      return err(cowErr(cowCodec, "codec: invalid Opt tag byte"))
  elif T is Table:
    decodeTableHelper(src, pos, val, depth, budget)
  elif T is OrderedTable:
    decodeOrderedTableHelper(src, pos, val, depth, budget)
  elif T is HashSet:
    decodeHashSetHelper(src, pos, val, depth, budget)
  elif T is OrderedSet:
    decodeOrderedSetHelper(src, pos, val, depth, budget)
  elif T is distinct:
    var baseVal = initCodecVal[distinctBase(T)]()
    let r = decodeFromImpl(src, pos, baseVal, depth, budget)
    if r.isErr:
      return err(r.error)
    val = T(baseVal)
    ok()
  elif T is object:
    when isCaseObject(T):
      {.error: "cow/codec does not support case object variants (`" & $T & "`); provide custom encode/decode procs".}
    else:
      for f in fields(val):
        let r = decodeFromImpl(src, pos, f, depth + 1, budget)
        if r.isErr:
          return err(r.error)
      ok()
  elif T is tuple:
    for f in fields(val):
      let r = decodeFromImpl(src, pos, f, depth + 1, budget)
      if r.isErr:
        return err(r.error)
    ok()
  else:
    {.error: "cow/codec does not support type `" & $T & "` (use share-nothing value types or provide custom encode/decode)".}

proc decodeTableHelper[K, V](
    src: openArray[byte],
    pos: var int,
    val: var Table[K, V],
    depth: int,
    budget: var int,
): Result[void, CowError] {.gcsafe, raises: [].} =
  let nU32 = getLE32(src, pos).valueOr: return err(error)
  const entryCharge = uint64(max(16, sizeof(K) + sizeof(V) + 8))
  if uint64(nU32) > uint64(budget) div entryCharge or uint64(nU32) > uint64(high(int)):
    return err(cowErr(cowCodec, "codec: table length exceeds memory budget"))
  let n = int(nU32)
  if n > 0:
    let cr = chargeBudget(budget, uint64(n) * entryCharge)
    if cr.isErr:
      return err(cr.error)
  val = initTable[K, V](min(n, 1024))
  for _ in 0 ..< n:
    var k = initCodecVal[K]()
    let rk = decodeFromImpl(src, pos, k, depth + 1, budget)
    if rk.isErr:
      return err(rk.error)
    var v = initCodecVal[V]()
    let rv = decodeFromImpl(src, pos, v, depth + 1, budget)
    if rv.isErr:
      return err(rv.error)
    val[k] = v
  ok()

proc decodeOrderedTableHelper[K, V](
    src: openArray[byte],
    pos: var int,
    val: var OrderedTable[K, V],
    depth: int,
    budget: var int,
): Result[void, CowError] {.gcsafe, raises: [].} =
  let nU32 = getLE32(src, pos).valueOr: return err(error)
  const entryCharge = uint64(max(16, sizeof(K) + sizeof(V) + 8))
  if uint64(nU32) > uint64(budget) div entryCharge or uint64(nU32) > uint64(high(int)):
    return err(cowErr(cowCodec, "codec: table length exceeds memory budget"))
  let n = int(nU32)
  if n > 0:
    let cr = chargeBudget(budget, uint64(n) * entryCharge)
    if cr.isErr:
      return err(cr.error)
  val = initOrderedTable[K, V](min(n, 1024))
  for _ in 0 ..< n:
    var k = initCodecVal[K]()
    let rk = decodeFromImpl(src, pos, k, depth + 1, budget)
    if rk.isErr:
      return err(rk.error)
    var v = initCodecVal[V]()
    let rv = decodeFromImpl(src, pos, v, depth + 1, budget)
    if rv.isErr:
      return err(rv.error)
    val[k] = v
  ok()

proc decodeHashSetHelper[A](
    src: openArray[byte],
    pos: var int,
    val: var HashSet[A],
    depth: int,
    budget: var int,
): Result[void, CowError] {.gcsafe, raises: [].} =
  let nU32 = getLE32(src, pos).valueOr: return err(error)
  const elemCharge = uint64(max(16, sizeof(A) + 8))
  if uint64(nU32) > uint64(budget) div elemCharge or uint64(nU32) > uint64(high(int)):
    return err(cowErr(cowCodec, "codec: hashset length exceeds memory budget"))
  let n = int(nU32)
  if n > 0:
    let cr = chargeBudget(budget, uint64(n) * elemCharge)
    if cr.isErr:
      return err(cr.error)
  val = initHashSet[A](min(n, 1024))
  for _ in 0 ..< n:
    var elem = initCodecVal[A]()
    let r = decodeFromImpl(src, pos, elem, depth + 1, budget)
    if r.isErr:
      return err(r.error)
    val.incl(elem)
  ok()

proc decodeOrderedSetHelper[A](
    src: openArray[byte],
    pos: var int,
    val: var OrderedSet[A],
    depth: int,
    budget: var int,
): Result[void, CowError] {.gcsafe, raises: [].} =
  let nU32 = getLE32(src, pos).valueOr: return err(error)
  const elemCharge = uint64(max(16, sizeof(A) + 8))
  if uint64(nU32) > uint64(budget) div elemCharge or uint64(nU32) > uint64(high(int)):
    return err(cowErr(cowCodec, "codec: hashset length exceeds memory budget"))
  let n = int(nU32)
  if n > 0:
    let cr = chargeBudget(budget, uint64(n) * elemCharge)
    if cr.isErr:
      return err(cr.error)
  val = initOrderedSet[A](min(n, 1024))
  for _ in 0 ..< n:
    var elem = initCodecVal[A]()
    let r = decodeFromImpl(src, pos, elem, depth + 1, budget)
    if r.isErr:
      return err(r.error)
    val.incl(elem)
  ok()

proc encodeInto*[T](dst: var seq[byte], val: T) {.gcsafe, raises: [].} =
  ## Appends the portable little-endian encoding of `val` into `dst`.
  encodeIntoImpl(dst, val, 0)

proc decodeFrom*[T](
    src: openArray[byte],
    pos: var int,
    val: var T,
    maxBytes = DefaultMaxCodecBytes,
): Result[void, CowError] {.gcsafe, raises: [].} =
  ## Decodes a value of type `T` from `src[pos .. ^1]` within `maxBytes` budget.
  var budget = max(0, maxBytes)
  decodeFromImpl(src, pos, val, 0, budget)

proc cowEncode*[T](val: T): seq[byte] {.gcsafe, raises: [].} =
  ## Encodes a share-nothing Nim value `val` into portable little-endian bytes.
  result = newSeqOfCap[byte](64)
  encodeIntoImpl(result, val, 0)

proc cowDecode*[T](
    data: openArray[byte], maxBytes: int
): Result[T, CowError] {.gcsafe, raises: [].} =
  ## Decodes a share-nothing Nim value `T` from bytes produced by `cowEncode`
  ## using an explicit memory budget `maxBytes`.
  var val = initCodecVal[T]()
  var pos = 0
  var budget = max(0, maxBytes)
  let r = decodeFromImpl(data, pos, val, 0, budget)
  if r.isErr:
    return err(r.error)
  if pos != data.len:
    return err(cowErr(cowCodec, "codec: trailing unread bytes (" & $(data.len - pos) & ")"))
  ok(val)

proc cowDecode*[T](data: openArray[byte]): Result[T, CowError] {.gcsafe, raises: [].} =
  ## Decodes a share-nothing Nim value `T` from bytes produced by `cowEncode`
  ## under `DefaultMaxCodecBytes`.
  cowDecode[T](data, DefaultMaxCodecBytes)
