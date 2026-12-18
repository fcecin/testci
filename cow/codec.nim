## Zero-dependency portable binary codec for Nim value types (`cow/codec.nim`).
##
## Used automatically as the default record serializer by `cow/index.openCollection[T]`
## so callers do not have to hand-write `encode`/`decode` procs for plain Nim
## data objects, tuples, enums, sets, strings, arrays, sequences, `Option`/`Opt`,
## `Table`/`OrderedTable`, and `HashSet`/`OrderedSet`.
##
## Wire & safety guarantees:
## * Plain value data objects only: rejects `ref`, `ptr`, `pointer`, `cstring`,
##   `proc`, `{.union.}`, bitfields, direct/inherited `case` object variants,
##   and internal stateful stdlib containers (`CountTable`, `Deque`, `HeapQueue`,
##   `Atomic`, `Lock`, `Cond`, etc.) at compile time on both encode and decode.
## * Little-endian and portable across 32-bit and 64-bit targets (`int`, `uint`,
##   and `enum` use fixed 64-bit widths).
## * Enforces strict scalar subrange bounds (integers, `char`, `enum`, AND
##   `float32`/`float64` ranges including `NaN` rejection under debug, release,
##   and `-d:danger`), exact member checks for holey enums, canonical `set`
##   ordering, duplicate-key rejection in `Table`/`HashSet`, recursion depth
##   limits (`MaxCodecDepth = 64`, ~32 object-in-seq nesting levels), and a
##   strict decoded memory budget (`DefaultMaxCodecBytes = 64 MiB`).
## * Note on `Table`/`HashSet` wire bytes: Nim's unordered hash tables iterate
##   in bucket order, so two equal `Table`/`HashSet` values may encode to
##   different byte orders (`OrderedTable`/`OrderedSet` preserve insertion order).
## * Self-describing named-field object format: plain `object` values encode
##   with a 2-byte header (`0xC0, 0x01`), a `u16` field count, and per-field
##   `[u16 nameLen][name][u8 CowWireTag][u32 valLen][encodedValue]` entries.
##   Adding fields with valid zero defaults, removing fields, or reordering
##   fields on a persisted record type decodes automatically without rewriting
##   existing records (missing fields whose type has no valid zero default, such
##   as `range[1..10]` or holey enums without `0`, are rejected with `cowCodec`).
##   Unknown fields are skipped in O(1) by length prefix, and duplicate wire
##   field names are rejected.
## * Field names match by Nim identifier equivalence (the first character
##   exactly, then ASCII case-insensitive with `_` ignored). Thus a style-only
##   rename (`user_id` to `userId`) keeps the stored value.
## * Each field carries its `CowWireTag`. If the stored tag is not the tag of the
##   target field type (for example `int64` to `uint64`, `float64` or an
##   `enum`), decoding returns `cowCodec` and never reads the bytes as another
##   type. `cowInspectObject` returns the name, tag and raw bytes of each field
##   without the original Nim type definition. A real type change still
##   requires a versioned custom codec or collection migration.

{.push raises: [].}

import std/[atomics, deques, heapqueue, locks, macros, options, rlocks, sets, strutils, tables, times, typetraits]
when compileOption("threads"):
  import std/typedthreads
import results
import ./types

export results

type
  CowWireTag* = enum
    ## Wire type of one self-describing object field. The byte values are part
    ## of the format. A `distinct T` field uses the tag of `T`. `int` and `uint`
    ## use `cwtI64` and `cwtU64`. `set`, `HashSet` and `OrderedSet` use
    ## `cwtSet`. `Table` and `OrderedTable` use `cwtTable`. `Option` and `Opt`
    ## use `cwtOption`.
    cwtBool = 1'u8
    cwtI8 = 2'u8
    cwtI16 = 3'u8
    cwtI32 = 4'u8
    cwtI64 = 5'u8
    cwtU8 = 6'u8
    cwtU16 = 7'u8
    cwtU32 = 8'u8
    cwtU64 = 9'u8
    cwtF32 = 10'u8
    cwtF64 = 11'u8
    cwtChar = 12'u8
    cwtEnum = 13'u8
    cwtString = 14'u8
    cwtSeq = 15'u8
    cwtArray = 16'u8
    cwtSet = 17'u8
    cwtTable = 18'u8
    cwtOption = 19'u8
    cwtObject = 20'u8
    cwtTuple = 21'u8
    cwtTime = 22'u8     ## `std/times.Time` (encoded as an object).
    cwtDuration = 23'u8 ## `std/times.Duration` (encoded as an object).

const
  MaxCodecDepth* = 64
    ## Maximum nested container/object recursion depth permitted by `cowEncodeResult`
    ## and `cowDecode` (note: an object stored inside a `seq` consumes 2 depth levels,
    ## so recursive `object -> seq[object]` chains support up to 32 object levels).
  DefaultMaxCodecBytes* = 64 * 1024 * 1024
    ## Default decoded memory budget (64 MiB) guarding against amplification attacks.

macro codecObjectError(T: typedesc): untyped =
  ## Compile-time validator returning `""` for plain supported value objects or
  ## a descriptive error message for `case` objects (including inherited ones),
  ## `{.union.}` / bitfield objects, or unsupported stateful stdlib containers.
  proc hasPragmaIdent(n: NimNode, target: string): bool =
    if n.kind in {nnkIdent, nnkSym} and eqIdent(n, target):
      return true
    if n.kind == nnkExprColonExpr and n.len >= 1:
      return hasPragmaIdent(n[0], target)
    for ch in n:
      if hasPragmaIdent(ch, target):
        return true
    false

  proc hasDeclPragma(nameNode: NimNode, target: string): bool =
    var cur = nameNode
    if cur.kind == nnkPragmaExpr and cur.len >= 2:
      return hasPragmaIdent(cur[1], target)
    if cur.kind == nnkPostfix and cur.len >= 2:
      cur = cur[1]
      if cur.kind == nnkPragmaExpr and cur.len >= 2:
        return hasPragmaIdent(cur[1], target)
    false

  proc inspectNode(n: NimNode, typeName: string, seen: var seq[string]): string =
    if n.isNil:
      return ""
    case n.kind
    of nnkRecCase:
      return "cow/codec does not support case object variants (`" & typeName & "`); provide custom encode/decode procs"
    of nnkPragmaExpr:
      if n.len >= 2 and (
          hasPragmaIdent(n[1], "union") or
          hasPragmaIdent(n[1], "bitsize") or
          hasPragmaIdent(n[1], "incompleteStruct")
      ):
        return "cow/codec does not support union or bitfield objects (`" & typeName & "`)"
      for ch in n:
        let r = inspectNode(ch, typeName, seen)
        if r.len > 0: return r
    of nnkPragma:
      if hasPragmaIdent(n, "union") or
          hasPragmaIdent(n, "bitsize") or
          hasPragmaIdent(n, "incompleteStruct"):
        return "cow/codec does not support union or bitfield objects (`" & typeName & "`)"
    of nnkOfInherit:
      if n.len >= 1:
        var base = n[0]
        var baseSeen: seq[string]
        while true:
          if base.kind == nnkBracketExpr and base.len >= 1:
            base = base[0]
          if base.kind != nnkSym:
            break
          let bKey = $base & ":" & $base.lineInfoObj().filename & ":" & $base.lineInfoObj().line
          if bKey in baseSeen:
            break
          baseSeen.add(bKey)
          if bKey notin seen:
            seen.add(bKey)
            let bDef = base.getImpl()
            if bDef.kind == nnkTypeDef and bDef.len >= 1:
              if hasDeclPragma(bDef[0], "union") or hasDeclPragma(bDef[0], "incompleteStruct"):
                return "cow/codec does not support union or bitfield objects (`" & typeName & "`)"
              let rDef = inspectNode(bDef, typeName, seen)
              if rDef.len > 0: return rDef
              if bDef.len >= 3 and bDef[2].kind in {nnkSym, nnkBracketExpr}:
                base = bDef[2]
                continue
            let bImpl = getTypeImpl(base)
            let r = inspectNode(bImpl, typeName, seen)
            if r.len > 0: return r
          break
    of nnkObjectTy:
      for ch in n:
        let r = inspectNode(ch, typeName, seen)
        if r.len > 0: return r
    else:
      for ch in n:
        let r = inspectNode(ch, typeName, seen)
        if r.len > 0: return r
    ""

  var tSym = getTypeImpl(T)
  if tSym.kind == nnkBracketExpr and tSym.len >= 2:
    tSym = tSym[1]
  while tSym.kind == nnkDistinctTy:
    tSym = getTypeImpl(tSym)

  var baseSym = tSym
  if baseSym.kind == nnkBracketExpr and baseSym.len >= 1:
    baseSym = baseSym[0]
  let typeName = repr(T)

  proc normPath(p: string): string =
    p.replace('\\', '/')

  proc baseName(p: string): string =
    let s = normPath(p)
    let idx = s.rfind('/')
    if idx >= 0: s[idx + 1 .. ^1] else: s

  proc dirName(p: string): string =
    let s = normPath(p)
    let idx = s.rfind('/')
    if idx >= 0: s[0 .. idx] else: ""

  let sysLibDir = dirName(bindSym("RootObj").lineInfoObj().filename)

  var curSym = baseSym
  var aliasSeen: seq[string]
  while true:
    if curSym.kind == nnkBracketExpr and curSym.len >= 1:
      curSym = curSym[0]
    if curSym.kind != nnkSym:
      break
    let aKey = $curSym & ":" & $curSym.lineInfoObj().filename & ":" & $curSym.lineInfoObj().line
    if aKey in aliasSeen:
      break
    aliasSeen.add(aKey)
    let nm = $curSym
    let def = curSym.getImpl()
    let defNorm = normPath(def.lineInfoObj().filename)
    let defBase = baseName(defNorm)
    let inStdlib = sysLibDir.len > 0 and defNorm.startsWith(sysLibDir)
    if inStdlib and
        nm in ["CountTable", "Deque", "HeapQueue", "Atomic", "AtomicFlag",
               "Lock", "RLock", "Cond", "SysLock", "SysLockObj", "SysCond", "SysCondObj",
               "Channel", "Thread", "File"] and
        defBase in ["tables.nim", "deques.nim", "heapqueue.nim", "atomics.nim",
                    "locks.nim", "rlocks.nim", "channels.nim", "channels_builtin.nim",
                    "typedthreads.nim", "threads.nim", "syncio.nim", "system.nim", "syslocks.nim"]:
      return newLit(
        "cow/codec does not support stateful container/synchronization type `" & typeName &
        "`; use plain data objects or provide custom encode/decode procs"
      )
    # Check declaration pragmas (e.g. `{.union.}`, `{.bitsize.}`) on every chased TypeDef!
    if def.kind == nnkTypeDef and def.len >= 1:
      if hasDeclPragma(def[0], "union") or hasDeclPragma(def[0], "incompleteStruct"):
        return newLit("cow/codec does not support union objects (`" & typeName & "`)")
      var seenDef: seq[string]
      let rDef = inspectNode(def, typeName, seenDef)
      if rDef.len > 0:
        return newLit(rDef)
      if def.len >= 3:
        if def[2].kind in {nnkSym, nnkBracketExpr}:
          curSym = def[2]
          continue
        elif def[2].kind == nnkDistinctTy and def[2].len >= 1:
          curSym = def[2][0]
          continue
    break

  var impl = getTypeImpl(T)
  if impl.kind == nnkBracketExpr and impl.len >= 2:
    impl = getTypeImpl(impl[1])
  while impl.kind in {nnkSym, nnkDistinctTy}:
    impl = getTypeImpl(impl)
  var seen: seq[string]
  let errMsg = inspectNode(impl, typeName, seen)
  if errMsg.len > 0:
    return newLit(errMsg)

  # Reject cross-module inherited private field name shadowing, which would
  # otherwise emit duplicate wire field names rejected on decode.
  if impl.kind == nnkObjectTy:
    proc checkDupFields(n: NimNode, names: var seq[string], tName: string): string =
      if n.isNil:
        return ""
      case n.kind
      of nnkIdentDefs:
        if n.len >= 2:
          for i in 0 ..< n.len - 2:
            var idn = n[i]
            if idn.kind == nnkPragmaExpr and idn.len >= 1:
              idn = idn[0]
            if idn.kind == nnkPostfix and idn.len >= 2:
              idn = idn[1]
            let fn = nimIdentNormalize($idn)
            if fn in names:
              return "cow/codec does not support shadowed inherited field name `" &
                fn & "` in `" & tName & "`"
            names.add(fn)
      of nnkOfInherit:
        if n.len >= 1:
          var bImpl = getTypeImpl(n[0])
          while bImpl.kind in {nnkSym, nnkDistinctTy}:
            bImpl = getTypeImpl(bImpl)
          let r = checkDupFields(bImpl, names, tName)
          if r.len > 0:
            return r
      else:
        for ch in n:
          let r = checkDupFields(ch, names, tName)
          if r.len > 0:
            return r
      ""
    var fNames: seq[string]
    let dupErr = checkDupFields(impl, fNames, typeName)
    if dupErr.len > 0:
      return newLit(dupErr)

  newLit("")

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

proc sanitizeCodecTypeNode(n: NimNode): NimNode {.compileTime.} =
  ## Rewrites `getTypeImpl`'s `array[0 .. -1, E]` AST back to valid `array[0, E]`
  ## so spliced type expressions compile across Nim 2.2.x & 2.4.x.
  if n.isNil:
    return n
  if n.kind == nnkBracketExpr and n.len == 3 and
      n[0].kind in {nnkSym, nnkIdent} and eqIdent(n[0], "array"):
    let idx = n[1]
    var isEmptyArr = false
    if idx.kind == nnkInfix and idx.len == 3 and eqIdent(idx[0], "..") and
        idx[1].kind in nnkIntLit .. nnkUInt64Lit and
        idx[2].kind in nnkIntLit .. nnkUInt64Lit and
        idx[1].intVal > idx[2].intVal:
      isEmptyArr = true
    elif idx.kind == nnkRange and idx.len == 2 and
        idx[0].kind in nnkIntLit .. nnkUInt64Lit and
        idx[1].kind in nnkIntLit .. nnkUInt64Lit and
        idx[0].intVal > idx[1].intVal:
      isEmptyArr = true
    if isEmptyArr:
      return nnkBracketExpr.newTree(n[0], newLit(0), sanitizeCodecTypeNode(n[2]))
  if n.len == 0:
    return n
  result = copyNimNode(n)
  for ch in n:
    result.add(sanitizeCodecTypeNode(ch))

macro codecDistinctBaseType(T: typedesc): typedesc =
  ## Recovers the exact nominal underlying type of `distinct` type `T`,
  ## preserving generic instantiations (e.g. `distinct Table[K, V]`,
  ## `distinct Option[T]`, `distinct Opt[T]`, `distinct Deque[T]`) across Nim 2.2.x & 2.4.x.
  var impl = getTypeImpl(T)
  if impl.kind == nnkBracketExpr and impl.len >= 2 and eqIdent(impl[0], "typeDesc"):
    impl = impl[1]
  var cur = impl
  var seen: seq[string]
  while cur.kind == nnkSym:
    let key = $cur & ":" & $cur.lineInfoObj().filename & ":" & $cur.lineInfoObj().line
    if key in seen:
      break
    seen.add(key)
    let def = cur.getImpl()
    if def.kind == nnkTypeDef and def.len >= 3:
      if def[2].kind == nnkDistinctTy and def[2].len >= 1:
        return sanitizeCodecTypeNode(def[2][0])
      elif def[2].kind in {nnkSym, nnkBracketExpr}:
        cur = def[2]
        continue
    break
  let ti = getTypeImpl(cur)
  if ti.kind == nnkDistinctTy and ti.len >= 1:
    return sanitizeCodecTypeNode(ti[0])
  error("cow/codec: not a distinct type: " & repr(T))

proc initCodecVal[T](): T {.inline, gcsafe.}

macro initObjOrTupleExpr(T: typedesc): untyped =
  var impl = getTypeImpl(T)
  if impl.kind == nnkBracketExpr and impl.len >= 2:
    impl = getTypeImpl(impl[1])
  while impl.kind in {nnkSym, nnkDistinctTy}:
    impl = getTypeImpl(impl)
  if impl.kind == nnkTupleTy:
    result = newNimNode(nnkTupleConstr)
    for ch in impl:
      if ch.kind == nnkIdentDefs and ch.len >= 2:
        let fType = sanitizeCodecTypeNode(ch[^2])
        for i in 0 ..< ch.len - 2:
          result.add(nnkExprColonExpr.newTree(
            ident($ch[i]),
            newCall(nnkBracketExpr.newTree(bindSym"initCodecVal", fType)),
          ))
    return
  if impl.kind == nnkTupleConstr:
    result = newNimNode(nnkTupleConstr)
    for ch in impl:
      result.add(newCall(nnkBracketExpr.newTree(bindSym"initCodecVal", sanitizeCodecTypeNode(ch))))
    return
  proc chName(n: NimNode): string =
    if n.kind == nnkPostfix and n.len >= 2: $n[1]
    elif n.kind == nnkPragmaExpr and n.len >= 1: chName(n[0])
    else: $n
  proc collectFields(n: NimNode, outF: var seq[(string, NimNode)]) =
    if n.isNil: return
    case n.kind
    of nnkIdentDefs:
      if n.len >= 2:
        let fType = sanitizeCodecTypeNode(n[^2])
        for i in 0 ..< n.len - 2:
          outF.add((chName(n[i]), fType))
    of nnkOfInherit:
      if n.len >= 1:
        var bImpl = getTypeImpl(n[0])
        while bImpl.kind in {nnkSym, nnkDistinctTy}:
          bImpl = getTypeImpl(bImpl)
        collectFields(bImpl, outF)
    else:
      for ch in n:
        collectFields(ch, outF)
  var flds: seq[(string, NimNode)]
  collectFields(impl, flds)
  result = newNimNode(nnkObjConstr)
  result.add(T)
  for (fn, ft) in flds:
    result.add(nnkExprColonExpr.newTree(
      ident(fn),
      newCall(nnkBracketExpr.newTree(bindSym"initCodecVal", ft)),
    ))

proc optNoneOf[A](_: typedesc[Opt[A]]): Opt[A] {.inline, gcsafe, raises: [].} =
  ## Zero-initialized `Opt[A]` (`Result[A, void]`) has `oResultPrivate == false`,
  ## avoiding Nim's `requiresInit` check on inactive `vResultPrivate` when `A`
  ## combines `Opt` with non-zero `range` fields.
  discard

proc optionNoneOf[A](_: typedesc[Option[A]]): Option[A] {.inline, gcsafe, raises: [].} =
  ## Zero-initialized `Option[A]` has `has == false` (`none(A)`), avoiding
  ## Nim's `requiresInit` check when `A` combines `Opt` with non-zero `range`.
  discard

proc codecErrResult[T](e: CowError): Result[T, CowError] {.inline, gcsafe, raises: [].} =
  cowErrResult[T](e)

proc initCodecArray[I, E](_: typedesc[array[I, E]]): array[I, E] {.inline, gcsafe.} =
  when len(array[I, E]) > 0:
    for i in low(I) .. high(I):
      result[i] = initCodecVal[E]()

proc codecTypeInfoV2[T](x: T): pointer {.magic: "GetTypeInfoV2", noSideEffect.}

proc initCodecVal[T](): T {.inline, gcsafe.} =
  when T is range:
    when T is bool:
      when false >= bool(low(T)) and false <= bool(high(T)):
        T(false)
      else:
        low(T)
    elif T is char:
      when '\0' >= low(T) and '\0' <= high(T):
        T('\0')
      else:
        low(T)
    elif T is SomeSignedInt:
      when 0'i64 >= int64(low(T)) and 0'i64 <= int64(high(T)):
        T(0)
      else:
        low(T)
    elif T is SomeUnsignedInt:
      when 0'u64 >= uint64(low(T)) and 0'u64 <= uint64(high(T)):
        T(0)
      else:
        low(T)
    elif T is float32:
      when 0.0'f32 >= float32(low(T)) and 0.0'f32 <= float32(high(T)):
        T(0.0'f32)
      else:
        low(T)
    elif T is float64:
      when 0.0'f64 >= float64(low(T)) and 0.0'f64 <= float64(high(T)):
        T(0.0'f64)
      else:
        low(T)
    elif T is enum:
      when ord(low(T)) <= 0 and ord(high(T)) >= 0:
        T(0)
      else:
        low(T)
    else:
      low(T)
  elif T is Opt:
    optNoneOf(T)
  elif T is Option:
    optionNoneOf(T)
  elif T is distinct:
    T(initCodecVal[codecDistinctBaseType(T)]())
  elif T is array:
    initCodecArray(T)
  elif T is object or T is tuple:
    when compiles(initObjOrTupleExpr(T)):
      initObjOrTupleExpr(T)
    elif sizeof(T) == 0:
      default(T)
    else:
      var slot {.align: alignof(T).}: array[sizeof(T), byte]
      var res = move(cast[ptr T](addr slot[0])[])
      when T is RootObj:
        # Stamp exact `PNimTypeV2` (`m_type`) with zero heap allocation and zero
        # `[UnsafeDefault]` / `[ProveInit]` warnings for cross-module private objects.
        cast[ptr pointer](addr res)[] = codecTypeInfoV2(res)
      for f in fields(res):
        f = initCodecVal[typeof(f)]()
      res
  else:
    default(T)

macro isZeroLenArray(T: typedesc): bool =
  ## Compile-time detector for `array[0, E]`, `distinct array[0, E]`, and nested
  ## zero-length arrays (`array[N, array[0, E]]`) across Nim 2.2.x & 2.4.x.
  proc checkArr(n: NimNode, seen: var seq[string]): bool =
    if n.isNil:
      return false
    var cur = n
    if cur.kind == nnkBracketExpr and cur.len >= 2 and eqIdent(cur[0], "typeDesc"):
      cur = cur[1]
    while cur.kind == nnkSym:
      let k = $cur & ":" & $cur.lineInfoObj().filename & ":" & $cur.lineInfoObj().line
      if k in seen:
        return false
      seen.add(k)
      let def = cur.getImpl()
      if def.kind == nnkTypeDef and def.len >= 3:
        if def[2].kind == nnkDistinctTy and def[2].len >= 1:
          cur = def[2][0]
          continue
        elif def[2].kind in {nnkSym, nnkBracketExpr}:
          cur = def[2]
          continue
      cur = getTypeImpl(cur)
      break
    if cur.kind == nnkDistinctTy and cur.len >= 1:
      return checkArr(cur[0], seen)
    if cur.kind == nnkBracketExpr and cur.len == 3 and
        cur[0].kind in {nnkSym, nnkIdent} and eqIdent(cur[0], "array"):
      let idx = cur[1]
      if idx.kind == nnkInfix and idx.len == 3 and eqIdent(idx[0], "..") and
          idx[1].kind in nnkIntLit .. nnkUInt64Lit and
          idx[2].kind in nnkIntLit .. nnkUInt64Lit and
          idx[1].intVal > idx[2].intVal:
        return true
      if idx.kind == nnkRange and idx.len == 2 and
          idx[0].kind in nnkIntLit .. nnkUInt64Lit and
          idx[1].kind in nnkIntLit .. nnkUInt64Lit and
          idx[0].intVal > idx[1].intVal:
        return true
      if idx.kind in nnkIntLit .. nnkUInt64Lit and idx.intVal == 0:
        return true
      return checkArr(cur[2], seen)
    false
  var seen: seq[string]
  newLit(checkArr(getTypeImpl(T), seen))

proc minWireBytes[T](): int {.compileTime.}

proc arrayMinWire[I, E](_: typedesc[array[I, E]]): int {.compileTime.} =
  when len(array[I, E]) == 0:
    0
  else:
    len(array[I, E]) * minWireBytes[E]()

macro sumObjectMinWire(T: typedesc): int =
  ## Sums `minWireBytes[FieldType]()` across all declared and inherited fields of
  ## an object/tuple type `T` at compile time without invoking `default(T)`.
  var impl = getTypeImpl(T)
  if impl.kind == nnkBracketExpr and impl.len >= 2:
    impl = getTypeImpl(impl[1])
  while impl.kind in {nnkSym, nnkDistinctTy}:
    impl = getTypeImpl(impl)
  proc collectFieldTypes(n: NimNode, outTypes: var seq[NimNode]) =
    if n.isNil: return
    case n.kind
    of nnkIdentDefs:
      if n.len >= 2:
        let fType = sanitizeCodecTypeNode(n[^2])
        for i in 0 ..< n.len - 2:
          outTypes.add(fType)
    of nnkTupleConstr:
      for ch in n:
        outTypes.add(sanitizeCodecTypeNode(ch))
    of nnkOfInherit:
      if n.len >= 1:
        var bImpl = getTypeImpl(n[0])
        while bImpl.kind in {nnkSym, nnkDistinctTy}:
          bImpl = getTypeImpl(bImpl)
        collectFieldTypes(bImpl, outTypes)
    else:
      for ch in n:
        collectFieldTypes(ch, outTypes)
  var fTypes: seq[NimNode]
  collectFieldTypes(impl, fTypes)
  result = newLit(0)
  for ft in fTypes:
    result = infix(result, "+", newCall(nnkBracketExpr.newTree(bindSym"minWireBytes", ft)))

proc minWireBytes[T](): int {.compileTime.} =
  ## Guaranteed minimum serialized byte length of any valid value of type `T`.
  ## Terminates for recursive `object -> seq[object]` types because variable-
  ## length containers stop recursion at their 4-byte length prefix (or 1-byte tag).
  when T is bool or T is char or T is uint8 or T is int8:
    1
  elif T is uint16 or T is int16:
    2
  elif T is uint32 or T is int32 or T is float32:
    4
  elif T is uint64 or T is int64 or T is int or T is uint or T is float64 or T is enum:
    8
  elif T is string or T is seq or T is set or T is Table or T is OrderedTable or
      T is HashSet or T is OrderedSet:
    4
  elif T is Option or T is Opt:
    1
  elif T is array:
    arrayMinWire(T)
  elif T is distinct:
    minWireBytes[codecDistinctBaseType(T)]()
  elif T is object:
    4 # Self-describing object header: `[0xC0, 0x01, u16 fieldCount]`
  elif T is tuple:
    sumObjectMinWire(T)
  else:
    1

const
  CodecObjMagic = 0xC0'u8
  CodecObjVersion = 0x01'u8

macro countObjectFields(T: typedesc): int =
  ## Counts all declared and inherited fields of an object type `T`.
  var impl = getTypeImpl(T)
  if impl.kind == nnkBracketExpr and impl.len >= 2:
    impl = getTypeImpl(impl[1])
  while impl.kind in {nnkSym, nnkDistinctTy}:
    impl = getTypeImpl(impl)
  proc countFields(n: NimNode): int =
    if n.isNil: return 0
    case n.kind
    of nnkIdentDefs:
      if n.len >= 2: return n.len - 2
    of nnkOfInherit:
      if n.len >= 1:
        var bImpl = getTypeImpl(n[0])
        while bImpl.kind in {nnkSym, nnkDistinctTy}:
          bImpl = getTypeImpl(bImpl)
        return countFields(bImpl)
    else:
      for ch in n:
        result += countFields(ch)
  newLit(countFields(impl))

macro enumHasZeroOrd(T: typedesc): bool =
  ## Compile-time check whether enum `T` (regular or holey, including negative
  ## tuples, consts, or expressions) has a member with ordinal 0.
  var impl = getTypeImpl(T)
  if impl.kind == nnkBracketExpr and impl.len >= 2:
    impl = getTypeImpl(impl[1])
  while impl.kind in {nnkSym, nnkDistinctTy}:
    impl = getTypeImpl(impl)
  result = newLit(false)
  if impl.kind == nnkEnumTy:
    for i in 1 ..< impl.len:
      let ch = impl[i]
      let sym = if ch.kind == nnkEnumFieldDef: ch[0] else: ch
      let cmp = infix(
        newCall(bindSym"int64", newCall(bindSym"ord", sym)),
        "==",
        newLit(0'i64),
      )
      result = infix(result, "or", cmp)

proc hasValidZeroDefault[T](): bool {.compileTime.}

macro allObjectFieldsHaveZeroDefault(T: typedesc): bool =
  var impl = getTypeImpl(T)
  if impl.kind == nnkBracketExpr and impl.len >= 2:
    impl = getTypeImpl(impl[1])
  while impl.kind in {nnkSym, nnkDistinctTy}:
    impl = getTypeImpl(impl)
  proc collectFieldTypes(n: NimNode, outTypes: var seq[NimNode]) =
    if n.isNil: return
    case n.kind
    of nnkIdentDefs:
      if n.len >= 2:
        let fType = sanitizeCodecTypeNode(n[^2])
        for i in 0 ..< n.len - 2:
          outTypes.add(fType)
    of nnkTupleConstr:
      for ch in n:
        outTypes.add(sanitizeCodecTypeNode(ch))
    of nnkOfInherit:
      if n.len >= 1:
        var bImpl = getTypeImpl(n[0])
        while bImpl.kind in {nnkSym, nnkDistinctTy}:
          bImpl = getTypeImpl(bImpl)
        collectFieldTypes(bImpl, outTypes)
    else:
      for ch in n:
        collectFieldTypes(ch, outTypes)
  var fTypes: seq[NimNode]
  collectFieldTypes(impl, fTypes)
  result = newLit(true)
  for ft in fTypes:
    result = infix(result, "and", newCall(nnkBracketExpr.newTree(bindSym"hasValidZeroDefault", ft)))

proc arrayHasValidZeroDefault[I, E](_: typedesc[array[I, E]]): bool {.compileTime.} =
  when len(array[I, E]) == 0:
    true
  else:
    hasValidZeroDefault[E]()

proc hasValidZeroDefault[T](): bool {.compileTime.} =
  ## Returns true when Nim's zero-initialized default value of `T` is a valid
  ## value of `T` (so a newly-added field absent from older wire payloads can
  ## safely default without violating subrange or holey-enum invariants).
  when T is bool:
    false >= bool(low(T)) and false <= bool(high(T))
  elif T is char:
    '\0' >= low(T) and '\0' <= high(T)
  elif T is SomeSignedInt:
    0'i64 >= int64(low(T)) and 0'i64 <= int64(high(T))
  elif T is SomeUnsignedInt:
    0'u64 >= uint64(low(T)) and 0'u64 <= uint64(high(T))
  elif T is float32:
    when T is range:
      0.0'f32 >= float32(low(T)) and 0.0'f32 <= float32(high(T))
    else:
      true
  elif T is float64:
    when T is range:
      0.0'f64 >= float64(low(T)) and 0.0'f64 <= float64(high(T))
    else:
      true
  elif T is enum:
    when T is range:
      int64(ord(low(T))) <= 0'i64 and int64(ord(high(T))) >= 0'i64
    else:
      enumHasZeroOrd(T)
  elif T is string or T is seq or T is set or T is Option or T is Opt or
      T is Table or T is OrderedTable or T is HashSet or T is OrderedSet:
    true
  elif T is array:
    arrayHasValidZeroDefault(T)
  elif T is distinct:
    hasValidZeroDefault[codecDistinctBaseType(T)]()
  elif T is object or T is tuple:
    allObjectFieldsHaveZeroDefault(T)
  else:
    false

proc containsNan[T](val: T): bool {.gcsafe, raises: [].} =
  ## Recursively checks whether `val` contains any IEEE-754 `NaN` float (catching
  ## `seq[float]` and structs/tuples containing `seq[float]` where Nim's `seq.==`
  ## short-circuits on pointer identity). Compiles to constant `false` for all
  ## non-float scalar types.
  when T is float32 or T is float64:
    not (val == val)
  elif T is bool or T is char or T is SomeInteger or T is enum or T is string or T is set:
    false
  elif T is seq or T is array:
    for item in val:
      if containsNan(item):
        return true
    false
  elif T is Option or T is Opt:
    if val.isSome:
      containsNan(val.get())
    else:
      false
  elif T is Table or T is OrderedTable:
    for k, v in val.pairs:
      if containsNan(k) or containsNan(v):
        return true
    false
  elif T is HashSet or T is OrderedSet:
    for item in val.items:
      if containsNan(item):
        return true
    false
  elif T is distinct:
    containsNan(codecDistinctBaseType(T)(val))
  elif T is object or T is tuple:
    for f in fields(val):
      if containsNan(f):
        return true
    false
  else:
    false

proc nextPow2U64(n: uint64): uint64 {.inline.} =
  var p = 8'u64
  while p < n and p <= (high(uint64) shr 1):
    p = p shl 1
  p

proc hashTableBudgetBytes(n: uint64, slotBytes: uint64): uint64 {.inline.} =
  ## Realistic memory footprint of Nim's open-addressed `Table`/`HashSet`
  ## (matching Nim stdlib `slotsNeeded(n) = nextPowerOfTwo(n + n div 2 + 4)`).
  if n == 0'u64:
    return 0'u64
  if n > high(uint64) div 4'u64:
    return high(uint64)
  let cap = nextPow2U64(n + (n shr 1) + 4'u64)
  if cap > high(uint64) div slotBytes:
    return high(uint64)
  cap * slotBytes

proc seqBudgetCharge(n: uint64, elemSize: int, elemMinWire: int): uint64 {.inline.} =
  let perElem =
    if elemSize == 0 or elemMinWire == 0:
      64'u64
    else:
      uint64(max(1, elemSize))
  if n > high(uint64) div perElem:
    return high(uint64)
  n * perElem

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

proc cowWireTagOf*[T](): CowWireTag {.compileTime.} =
  ## Returns the `CowWireTag` that `cowEncode` writes for a field of type `T`.
  when T is distinct:
    cowWireTagOf[codecDistinctBaseType(T)]()
  elif T is Time:
    cwtTime
  elif T is Duration:
    cwtDuration
  elif T is bool:
    cwtBool
  elif T is char:
    cwtChar
  elif T is uint8:
    cwtU8
  elif T is int8:
    cwtI8
  elif T is uint16:
    cwtU16
  elif T is int16:
    cwtI16
  elif T is uint32:
    cwtU32
  elif T is int32:
    cwtI32
  elif T is uint64 or T is uint:
    cwtU64
  elif T is int64 or T is int:
    cwtI64
  elif T is float32:
    cwtF32
  elif T is float64:
    cwtF64
  elif T is enum:
    cwtEnum
  elif T is string:
    cwtString
  elif T is seq:
    cwtSeq
  elif T is array:
    cwtArray
  elif T is set or T is HashSet or T is OrderedSet:
    cwtSet
  elif T is Table or T is OrderedTable:
    cwtTable
  elif T is Option or T is Opt:
    cwtOption
  elif T is object:
    cwtObject
  elif T is tuple:
    cwtTuple
  else:
    {.error: "cow/codec has no wire tag for type `" & $T & "`".}

func isKnownWireTag(b: uint8): bool {.inline.} =
  b >= uint8(ord(low(CowWireTag))) and b <= uint8(ord(high(CowWireTag)))

func identCharAt(src: openArray[byte], start, len: int, i: var int): int {.inline.} =
  ## Returns the next significant lower-case character at or after `i`
  ## (skipping `_`), or `-1` at the end.
  while i < len and src[start + i] == byte('_'):
    inc i
  if i >= len:
    return -1
  result = int(toLowerAscii(char(src[start + i])))
  inc i

func nimIdentEq(src: openArray[byte], aStart, aLen: int, b: openArray[byte], bStart, bLen: int): bool =
  ## Nim identifier equivalence: the first byte must match exactly, the rest
  ## compares ASCII case-insensitively and ignores `_`.
  if aLen == 0 or bLen == 0:
    return aLen == bLen
  if src[aStart] != b[bStart]:
    return false
  var i = 1
  var j = 1
  while true:
    let ca = identCharAt(src, aStart, aLen, i)
    let cb = identCharAt(b, bStart, bLen, j)
    if ca != cb:
      return false
    if ca < 0:
      return true

func nimIdentEqName(src: openArray[byte], start, len: int, name: string): bool {.inline.} =
  if name.len == 0:
    return len == 0
  nimIdentEq(src, start, len, name.toOpenArrayByte(0, name.len - 1), 0, name.len)

func normIdentBytes(src: openArray[byte], start, len: int): string =
  ## Normalized key for Nim identifier equivalence (see `nimIdentEq`).
  if len == 0:
    return ""
  result = newStringOfCap(len)
  result.add(char(src[start]))
  for i in 1 ..< len:
    let c = char(src[start + i])
    if c != '_':
      result.add(toLowerAscii(c))

proc encodeIntoResultImpl[T](
    dst: var seq[byte], val: T, depth: int, budget: var int, enforceBudget: bool
): Result[void, CowError] {.gcsafe, raises: [].} =
  if depth > MaxCodecDepth:
    return err(cowErr(cowCodec, "codec: maximum encoding nesting depth exceeded"))
  when T is bool:
    dst.add(if val: 1'u8 else: 0'u8)
    ok()
  elif T is char:
    dst.add(byte(val))
    ok()
  elif T is uint8:
    dst.add(uint8(val))
    ok()
  elif T is int8:
    dst.add(cast[uint8](int8(val)))
    ok()
  elif T is uint16:
    dst.putLE16(uint16(val))
    ok()
  elif T is int16:
    dst.putLE16(cast[uint16](int16(val)))
    ok()
  elif T is uint32:
    dst.putLE32(uint32(val))
    ok()
  elif T is int32:
    dst.putLE32(cast[uint32](int32(val)))
    ok()
  elif T is uint64:
    dst.putLE64(uint64(val))
    ok()
  elif T is int64:
    dst.putLE64(cast[uint64](int64(val)))
    ok()
  elif T is int:
    dst.putLE64(cast[uint64](int64(val)))
    ok()
  elif T is uint:
    dst.putLE64(uint64(val))
    ok()
  elif T is float32:
    dst.putLE32(cast[uint32](val))
    ok()
  elif T is float64:
    dst.putLE64(cast[uint64](val))
    ok()
  elif T is enum:
    dst.putLE64(cast[uint64](int64(ord(val))))
    ok()
  elif T is string:
    if uint64(val.len) > uint64(high(uint32)):
      return err(cowErr(cowCodec, "codec: string length exceeds uint32"))
    if enforceBudget:
      let cr = chargeBudget(budget, uint64(max(1, val.len)))
      if cr.isErr: return err(cr.error)
    dst.putLE32(uint32(val.len))
    if val.len > 0:
      let oldLen = dst.len
      dst.setLen(oldLen + val.len)
      copyMem(addr dst[oldLen], unsafeAddr val[0], val.len)
    ok()
  elif T is seq:
    if uint64(val.len) > uint64(high(uint32)):
      return err(cowErr(cowCodec, "codec: seq length exceeds uint32"))
    type ElemT = typeof(val[0])
    when isZeroLenArray(ElemT):
      {.error: "cow/codec does not support seq of zero-length arrays (`" & $T & "`)".}
    elif ElemT is byte and ElemT isnot range:
      if enforceBudget:
        let cr = chargeBudget(budget, uint64(max(1, val.len)))
        if cr.isErr: return err(cr.error)
      dst.putLE32(uint32(val.len))
      if val.len > 0:
        let oldLen = dst.len
        dst.setLen(oldLen + val.len)
        copyMem(addr dst[oldLen], unsafeAddr val[0], val.len)
      ok()
    else:
      if enforceBudget and val.len > 0:
        const minW = minWireBytes[ElemT]()
        let cr = chargeBudget(budget, seqBudgetCharge(uint64(val.len), sizeof(ElemT), minW))
        if cr.isErr: return err(cr.error)
      dst.putLE32(uint32(val.len))
      for item in val:
        let r = encodeIntoResultImpl(dst, item, depth + 1, budget, enforceBudget)
        if r.isErr: return err(r.error)
      ok()
  elif T is array:
    for item in val:
      let r = encodeIntoResultImpl(dst, item, depth + 1, budget, enforceBudget)
      if r.isErr: return err(r.error)
    ok()
  elif T is set:
    if enforceBudget:
      let cr = chargeBudget(budget, uint64(max(1, sizeof(T))))
      if cr.isErr: return err(cr.error)
    var cnt = 0'u32
    for _ in val:
      inc cnt
    dst.putLE32(cnt)
    for item in val:
      let r = encodeIntoResultImpl(dst, item, depth + 1, budget, enforceBudget)
      if r.isErr: return err(r.error)
    ok()
  elif T is Option:
    if val.isSome:
      dst.add(1'u8)
      encodeIntoResultImpl(dst, val.get(), depth + 1, budget, enforceBudget)
    else:
      dst.add(0'u8)
      ok()
  elif T is Opt:
    if val.isSome:
      dst.add(1'u8)
      encodeIntoResultImpl(dst, val.get(), depth + 1, budget, enforceBudget)
    else:
      dst.add(0'u8)
      ok()
  elif T is Table or T is OrderedTable:
    if uint64(val.len) > uint64(high(uint32)):
      return err(cowErr(cowCodec, "codec: table length exceeds uint32"))
    if enforceBudget and val.len > 0:
      for k, v in val.pairs:
        const slotSz = uint64(max(16, sizeof(k) + sizeof(v) + 16))
        let cr = chargeBudget(budget, hashTableBudgetBytes(uint64(val.len), slotSz))
        if cr.isErr: return err(cr.error)
        break
    dst.putLE32(uint32(val.len))
    for k, v in val.pairs:
      let rk = encodeIntoResultImpl(dst, k, depth + 1, budget, enforceBudget)
      if rk.isErr: return err(rk.error)
      if containsNan(k) or not (k == k):
        return err(cowErr(cowCodec, "codec: NaN key not allowed in table"))
      let rv = encodeIntoResultImpl(dst, v, depth + 1, budget, enforceBudget)
      if rv.isErr: return err(rv.error)
    ok()
  elif T is HashSet or T is OrderedSet:
    if uint64(val.len) > uint64(high(uint32)):
      return err(cowErr(cowCodec, "codec: hashset length exceeds uint32"))
    if enforceBudget and val.len > 0:
      for item in val.items:
        const slotSz = uint64(max(16, sizeof(item) + 16))
        let cr = chargeBudget(budget, hashTableBudgetBytes(uint64(val.len), slotSz))
        if cr.isErr: return err(cr.error)
        break
    dst.putLE32(uint32(val.len))
    for item in val.items:
      let r = encodeIntoResultImpl(dst, item, depth + 1, budget, enforceBudget)
      if r.isErr: return err(r.error)
      if containsNan(item) or not (item == item):
        return err(cowErr(cowCodec, "codec: NaN element not allowed in hashset"))
    ok()
  elif T is CountTable or T is Deque or T is HeapQueue or
       T is Atomic or T is AtomicFlag or
       T is Lock or T is Cond or T is RLock or T is system.File:
    {.error: "cow/codec does not support stateful container/synchronization type `" & $T &
      "`; use plain data objects or provide custom encode/decode procs".}
  elif compileOption("threads") and (when compileOption("threads"): T is Thread or (when declared(system.Channel): T is system.Channel else: false) else: false):
    {.error: "cow/codec does not support stateful container/synchronization type `" & $T &
      "`; use plain data objects or provide custom encode/decode procs".}
  elif T is distinct:
    encodeIntoResultImpl(dst, codecDistinctBaseType(T)(val), depth, budget, enforceBudget)
  elif T is object:
    const objErr = codecObjectError(T)
    when objErr.len > 0:
      {.error: objErr.}
    else:
      var fCount = 0
      for _, _ in fieldPairs(val):
        inc fCount
      if fCount > int(high(uint16)):
        return err(cowErr(cowCodec, "codec: object field count exceeds uint16"))
      if enforceBudget and fCount > 32:
        let cr = chargeBudget(budget, hashTableBudgetBytes(uint64(fCount), 32'u64))
        if cr.isErr: return err(cr.error)
      dst.add(CodecObjMagic)
      dst.add(CodecObjVersion)
      dst.putLE16(uint16(fCount))
      for fname, f in fieldPairs(val):
        let fn = fname
        if fn.len > int(high(uint16)):
          return err(cowErr(cowCodec, "codec: object field name exceeds uint16"))
        if enforceBudget and fCount > 32:
          let crName = chargeBudget(budget, uint64(fn.len) + 16'u64)
          if crName.isErr: return err(crName.error)
        dst.putLE16(uint16(fn.len))
        if fn.len > 0:
          let oldLen = dst.len
          dst.setLen(oldLen + fn.len)
          for i in 0 ..< fn.len:
            dst[oldLen + i] = byte(fn[i])
        dst.add(uint8(ord(static(cowWireTagOf[typeof(f)]()))))
        let lenOff = dst.len
        dst.putLE32(0'u32)
        let valStart = dst.len
        let r = encodeIntoResultImpl(dst, f, depth + 1, budget, enforceBudget)
        if r.isErr: return err(r.error)
        let valLen64 = uint64(dst.len - valStart)
        if valLen64 > uint64(high(uint32)):
          return err(cowErr(cowCodec, "codec: object field payload exceeds uint32"))
        let vLen = uint32(valLen64)
        dst[lenOff] = byte(vLen and 0xFF'u32)
        dst[lenOff + 1] = byte((vLen shr 8) and 0xFF'u32)
        dst[lenOff + 2] = byte((vLen shr 16) and 0xFF'u32)
        dst[lenOff + 3] = byte((vLen shr 24) and 0xFF'u32)
      ok()
  elif T is tuple:
    for f in fields(val):
      let r = encodeIntoResultImpl(dst, f, depth + 1, budget, enforceBudget)
      if r.isErr: return err(r.error)
    ok()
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
    if b > 1'u8:
      return err(cowErr(cowCodec, "codec: invalid bool byte"))
    let v = (b == 1'u8)
    if v < bool(low(T)) or v > bool(high(T)):
      return err(cowErr(cowCodec, "codec: bool value out of range"))
    val = T(v)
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
    let f = cast[float32](u)
    when T is range:
      if not (f >= float32(low(T)) and f <= float32(high(T))):
        return err(cowErr(cowCodec, "codec: float32 value out of range"))
      val = T(f)
    else:
      val = f
    ok()
  elif T is float64:
    let u = getLE64(src, pos).valueOr: return err(error)
    let f = cast[float64](u)
    when T is range:
      if not (f >= float64(low(T)) and f <= float64(high(T))):
        return err(cowErr(cowCodec, "codec: float64 value out of range"))
      val = T(f)
    else:
      val = f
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
    when isZeroLenArray(ElemT):
      {.error: "cow/codec does not support seq of zero-length arrays (`" & $T & "`)".}
    elif ElemT is byte and ElemT isnot range:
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
      const minW = minWireBytes[ElemT]()
      when minW > 0:
        let maxByWire = (src.len - pos) div minW
        if uint64(nU32) > uint64(maxByWire):
          return err(cowErr(cowCodec, "codec: truncated seq payload"))
      let charge = seqBudgetCharge(uint64(nU32), sizeof(ElemT), minW)
      if uint64(nU32) > uint64(high(int)) or charge > uint64(budget):
        return err(cowErr(cowCodec, "codec: seq length exceeds memory budget"))
      let n = int(nU32)
      if n > 0:
        let cr = chargeBudget(budget, charge)
        if cr.isErr:
          return err(cr.error)
      val = newSeqOfCap[ElemT](n)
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
      val = optionNoneOf(T)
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
      val = optNoneOf(T)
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
  elif T is CountTable or T is Deque or T is HeapQueue or
       T is Atomic or T is AtomicFlag or
       T is Lock or T is Cond or T is RLock or T is system.File:
    {.error: "cow/codec does not support stateful container/synchronization type `" & $T &
      "`; use plain data objects or provide custom encode/decode procs".}
  elif compileOption("threads") and (when compileOption("threads"): T is Thread or (when declared(system.Channel): T is system.Channel else: false) else: false):
    {.error: "cow/codec does not support stateful container/synchronization type `" & $T &
      "`; use plain data objects or provide custom encode/decode procs".}
  elif T is distinct:
    var baseVal = initCodecVal[codecDistinctBaseType(T)]()
    let r = decodeFromImpl(src, pos, baseVal, depth, budget)
    if r.isErr:
      return err(r.error)
    val = T(baseVal)
    ok()
  elif T is object:
    const objErr = codecObjectError(T)
    when objErr.len > 0:
      {.error: objErr.}
    else:
      let magic = getU8(src, pos).valueOr: return err(error)
      let ver = getU8(src, pos).valueOr: return err(error)
      if magic != CodecObjMagic or ver != CodecObjVersion:
        return err(cowErr(cowCodec, "codec: invalid self-describing object header"))
      let wireCountU = getLE16(src, pos).valueOr: return err(error)
      let wireCount = int(wireCountU)
      if uint64(wireCount) * 7'u64 > uint64(src.len - pos):
        return err(cowErr(cowCodec, "codec: truncated object field list"))
      let useLargeSet = wireCount > 32
      if useLargeSet:
        let cr = chargeBudget(budget, hashTableBudgetBytes(uint64(wireCount), 32'u64))
        if cr.isErr: return err(cr.error)
      const numTargetFields = countObjectFields(T)
      when numTargetFields > 0:
        var seenTarget: array[numTargetFields, bool]
      var seenSmall: array[32, (int, int)]
      var seenSmallLen = 0
      var seenLarge = default(HashSet[string])
      for _ in 0 ..< wireCount:
        let nameLenU = getLE16(src, pos).valueOr: return err(error)
        let nameLen = int(nameLenU)
        if nameLen > src.len - pos:
          return err(cowErr(cowCodec, "codec: truncated object field name"))
        let nameStart = pos
        pos += nameLen
        let wireTag = getU8(src, pos).valueOr: return err(error)
        let valLenU = getLE32(src, pos).valueOr: return err(error)
        if uint64(valLenU) > uint64(src.len - pos):
          return err(cowErr(cowCodec, "codec: truncated object field value"))
        let valLen = int(valLenU)
        let valStart = pos
        let valEnd = pos + valLen
        # Reject duplicate field names on the wire (Nim identifier equivalence).
        if useLargeSet:
          let crName = chargeBudget(budget, uint64(nameLen) + 16'u64)
          if crName.isErr:
            return err(crName.error)
          let nm = normIdentBytes(src, nameStart, nameLen)
          if nm in seenLarge:
            return err(cowErr(cowCodec, "codec: duplicate object field `" & nm & "`"))
          seenLarge.incl(nm)
        else:
          for si in 0 ..< seenSmallLen:
            let prev = seenSmall[si]
            if nimIdentEq(src, prev[0], prev[1], src, nameStart, nameLen):
              return err(cowErr(cowCodec, "codec: duplicate object field"))
          seenSmall[seenSmallLen] = (nameStart, nameLen)
          inc seenSmallLen
        when numTargetFields > 0:
          var fIdx = 0
          for fname, f in fieldPairs(val):
            if nimIdentEqName(src, nameStart, nameLen, fname):
              seenTarget[fIdx] = true
              const expectedTag = uint8(ord(cowWireTagOf[typeof(f)]()))
              if wireTag != expectedTag:
                return err(
                  cowErr(
                    cowCodec,
                    "codec: wire type tag mismatch in field `" & fname & "` (stored " &
                    $wireTag & ", expected " & $expectedTag & ")",
                  )
                )
              var subPos = 0
              let r =
                if valLen > 0:
                  decodeFromImpl(src.toOpenArray(valStart, valEnd - 1), subPos, f, depth + 1, budget)
                else:
                  decodeFromImpl(default(array[0, byte]).toOpenArray(0, -1), subPos, f, depth + 1, budget)
              if r.isErr:
                return err(r.error)
              if subPos != valLen:
                return err(cowErr(cowCodec, "codec: trailing unread bytes in field `" & fname & "`"))
              break
            inc fIdx
        pos = valEnd
      when numTargetFields > 0:
        var fIdx = 0
        for fname, f in fieldPairs(val):
          if not seenTarget[fIdx]:
            when not hasValidZeroDefault[typeof(f)]():
              return err(
                cowErr(cowCodec, "codec: missing required field `" & fname & "` (no valid default)")
              )
            else:
              f = initCodecVal[typeof(f)]()
          inc fIdx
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
  const minW = minWireBytes[K]() + minWireBytes[V]()
  when minW > 0:
    if uint64(nU32) > uint64((src.len - pos) div minW):
      return err(cowErr(cowCodec, "codec: truncated table payload"))
  const slotSz = uint64(max(16, sizeof(K) + sizeof(V) + 16))
  let charge = hashTableBudgetBytes(uint64(nU32), slotSz)
  if uint64(nU32) > uint64(high(int)) or charge > uint64(budget):
    return err(cowErr(cowCodec, "codec: table length exceeds memory budget"))
  let n = int(nU32)
  if n == 0:
    val = default(Table[K, V])
    return ok()
  let cr = chargeBudget(budget, charge)
  if cr.isErr:
    return err(cr.error)
  val = initTable[K, V](n)
  for _ in 0 ..< n:
    var k = initCodecVal[K]()
    let rk = decodeFromImpl(src, pos, k, depth + 1, budget)
    if rk.isErr:
      return err(rk.error)
    if containsNan(k) or not (k == k):
      return err(cowErr(cowCodec, "codec: NaN key not allowed in table"))
    var v = initCodecVal[V]()
    let rv = decodeFromImpl(src, pos, v, depth + 1, budget)
    if rv.isErr:
      return err(rv.error)
    if k in val:
      return err(cowErr(cowCodec, "codec: duplicate key in table"))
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
  const minW = minWireBytes[K]() + minWireBytes[V]()
  when minW > 0:
    if uint64(nU32) > uint64((src.len - pos) div minW):
      return err(cowErr(cowCodec, "codec: truncated ordered table payload"))
  const slotSz = uint64(max(16, sizeof(K) + sizeof(V) + 16))
  let charge = hashTableBudgetBytes(uint64(nU32), slotSz)
  if uint64(nU32) > uint64(high(int)) or charge > uint64(budget):
    return err(cowErr(cowCodec, "codec: table length exceeds memory budget"))
  let n = int(nU32)
  if n == 0:
    val = default(OrderedTable[K, V])
    return ok()
  let cr = chargeBudget(budget, charge)
  if cr.isErr:
    return err(cr.error)
  val = initOrderedTable[K, V](n)
  for _ in 0 ..< n:
    var k = initCodecVal[K]()
    let rk = decodeFromImpl(src, pos, k, depth + 1, budget)
    if rk.isErr:
      return err(rk.error)
    if containsNan(k) or not (k == k):
      return err(cowErr(cowCodec, "codec: NaN key not allowed in ordered table"))
    var v = initCodecVal[V]()
    let rv = decodeFromImpl(src, pos, v, depth + 1, budget)
    if rv.isErr:
      return err(rv.error)
    if k in val:
      return err(cowErr(cowCodec, "codec: duplicate key in ordered table"))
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
  const minW = minWireBytes[A]()
  when minW > 0:
    if uint64(nU32) > uint64((src.len - pos) div minW):
      return err(cowErr(cowCodec, "codec: truncated hashset payload"))
  const slotSz = uint64(max(16, sizeof(A) + 16))
  let charge = hashTableBudgetBytes(uint64(nU32), slotSz)
  if uint64(nU32) > uint64(high(int)) or charge > uint64(budget):
    return err(cowErr(cowCodec, "codec: hashset length exceeds memory budget"))
  let n = int(nU32)
  if n == 0:
    val = default(HashSet[A])
    return ok()
  let cr = chargeBudget(budget, charge)
  if cr.isErr:
    return err(cr.error)
  val = initHashSet[A](n)
  for _ in 0 ..< n:
    var elem = initCodecVal[A]()
    let r = decodeFromImpl(src, pos, elem, depth + 1, budget)
    if r.isErr:
      return err(r.error)
    if containsNan(elem) or not (elem == elem):
      return err(cowErr(cowCodec, "codec: NaN element not allowed in hashset"))
    if elem in val:
      return err(cowErr(cowCodec, "codec: duplicate element in hashset"))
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
  const minW = minWireBytes[A]()
  when minW > 0:
    if uint64(nU32) > uint64((src.len - pos) div minW):
      return err(cowErr(cowCodec, "codec: truncated ordered set payload"))
  const slotSz = uint64(max(16, sizeof(A) + 16))
  let charge = hashTableBudgetBytes(uint64(nU32), slotSz)
  if uint64(nU32) > uint64(high(int)) or charge > uint64(budget):
    return err(cowErr(cowCodec, "codec: hashset length exceeds memory budget"))
  let n = int(nU32)
  if n == 0:
    val = default(OrderedSet[A])
    return ok()
  let cr = chargeBudget(budget, charge)
  if cr.isErr:
    return err(cr.error)
  val = initOrderedSet[A](n)
  for _ in 0 ..< n:
    var elem = initCodecVal[A]()
    let r = decodeFromImpl(src, pos, elem, depth + 1, budget)
    if r.isErr:
      return err(r.error)
    if containsNan(elem) or not (elem == elem):
      return err(cowErr(cowCodec, "codec: NaN element not allowed in ordered set"))
    if elem in val:
      return err(cowErr(cowCodec, "codec: duplicate element in ordered set"))
    val.incl(elem)
  ok()

proc encodeIntoResult*[T](
    dst: var seq[byte], val: T, maxBytes = DefaultMaxCodecBytes
): Result[void, CowError] {.gcsafe, raises: [].} =
  ## Appends the portable little-endian encoding of `val` into `dst`, returning
  ## `err(cowCodec)` instead of aborting if `val` exceeds `MaxCodecDepth` or
  ## `maxBytes` (matching `cowDecode`'s budget accounting). Preserves `dst.len`
  ## on error.
  let startLen = dst.len
  var budget = max(0, maxBytes)
  let r = encodeIntoResultImpl(dst, val, 0, budget, enforceBudget = true)
  if r.isErr:
    dst.setLen(startLen)
    return err(r.error)
  ok()

proc cowEncodeResult*[T](
    val: T, maxBytes = DefaultMaxCodecBytes
): Result[seq[byte], CowError] {.gcsafe, raises: [].} =
  ## Fallible encoder returning `Result[seq[byte], CowError]` under
  ## `MaxCodecDepth` and `maxBytes` decode-equivalent memory budget.
  var outBuf = newSeqOfCap[byte](64)
  let r = encodeIntoResult(outBuf, val, maxBytes = maxBytes)
  if r.isErr:
    return err(r.error)
  ok(outBuf)

proc encodeInto*[T](dst: var seq[byte], val: T) {.gcsafe, raises: [].} =
  ## Appends the portable little-endian encoding of `val` into `dst`.
  ## Raises `AssertionDefect` if `val` exceeds `MaxCodecDepth` (64 levels;
  ## 32 recursive object-in-seq levels), exceeds the 4 GiB wire count limit,
  ## or contains a `NaN` key/element inside a `Table`/`HashSet` — prefer
  ## `encodeIntoResult` / `cowEncodeResult` for untrusted or deeply nested values.
  var dummyBudget = high(int)
  let r = encodeIntoResultImpl(dst, val, 0, dummyBudget, enforceBudget = false)
  doAssert r.isOk, $r.error

proc decodeFrom*[T](
    src: openArray[byte],
    pos: var int,
    val: var T,
    maxBytes = DefaultMaxCodecBytes,
): Result[void, CowError] {.gcsafe, raises: [].} =
  ## Decodes a value of type `T` from `src[pos .. ^1]` within `maxBytes` budget.
  ## On error, `pos` is restored to its value at entry (`val` is unspecified).
  let startPos = pos
  var budget = max(0, maxBytes)
  let r = decodeFromImpl(src, pos, val, 0, budget)
  if r.isErr:
    pos = startPos
    return err(r.error)
  ok()

proc cowEncode*[T](val: T): seq[byte] {.gcsafe, raises: [].} =
  ## Encodes a share-nothing Nim value `val` into portable little-endian bytes.
  ## Raises `AssertionDefect` on `MaxCodecDepth`, 4 GiB wire count overflow, or
  ## `NaN` keys/elements in `Table`/`HashSet` — prefer `cowEncodeResult` for
  ## untrusted, deeply nested, or budget-checked values.
  result = newSeqOfCap[byte](64)
  encodeInto(result, val)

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
    return codecErrResult[T](r.error)
  if pos != data.len:
    return codecErrResult[T](
      cowErr(cowCodec, "codec: trailing unread bytes (" & $(data.len - pos) & ")")
    )
  ok(val)

proc cowDecode*[T](data: openArray[byte]): Result[T, CowError] {.gcsafe, raises: [].} =
  ## Decodes a share-nothing Nim value `T` from bytes produced by `cowEncode`
  ## under `DefaultMaxCodecBytes`.
  cowDecode[T](data, DefaultMaxCodecBytes)

type
  CowFieldRaw* = object
    ## Schema-free inspected field entry returned by `cowInspectObject`.
    name*: string
    tag*: CowWireTag ## Wire type of the field value.
    raw*: seq[byte]

proc cowInspectObject*(
    data: openArray[byte], maxBytes = DefaultMaxCodecBytes
): Result[seq[CowFieldRaw], CowError] {.gcsafe, raises: [].} =
  ## Inspects a self-describing object payload produced by `cowEncode` without
  ## needing the original Nim `object` type definition, returning each field's
  ## name, `CowWireTag`, and raw encoded value bytes. Returns `cowCodec` for an
  ## unknown tag byte or for two names that are the same Nim identifier.
  var pos = 0
  let magic = getU8(data, pos).valueOr: return err(error)
  let ver = getU8(data, pos).valueOr: return err(error)
  if magic != CodecObjMagic or ver != CodecObjVersion:
    return err(cowErr(cowCodec, "codec: invalid self-describing object header"))
  let wireCountU = getLE16(data, pos).valueOr: return err(error)
  let wireCount = int(wireCountU)
  if uint64(wireCount) * 7'u64 > uint64(data.len - pos):
    return err(cowErr(cowCodec, "codec: truncated object field list"))
  var budget = max(0, maxBytes)
  if wireCount > 0:
    let crOut = chargeBudget(
      budget,
      uint64(wireCount) * uint64(sizeof(CowFieldRaw)) +
        hashTableBudgetBytes(uint64(wireCount), 32'u64),
    )
    if crOut.isErr: return err(crOut.error)
  var seen = default(HashSet[string])
  var fieldsOut = newSeqOfCap[CowFieldRaw](wireCount)
  for _ in 0 ..< wireCount:
    let nameLenU = getLE16(data, pos).valueOr: return err(error)
    let nameLen = int(nameLenU)
    if nameLen > data.len - pos:
      return err(cowErr(cowCodec, "codec: truncated object field name"))
    let crName = chargeBudget(budget, uint64(nameLen) + 16'u64)
    if crName.isErr: return err(crName.error)
    var nm = newString(nameLen)
    if nameLen > 0:
      copyMem(addr nm[0], unsafeAddr data[pos], nameLen)
    let normName = normIdentBytes(data, pos, nameLen)
    pos += nameLen
    let tagByte = getU8(data, pos).valueOr: return err(error)
    if not isKnownWireTag(tagByte):
      return err(cowErr(cowCodec, "codec: unknown wire tag " & $tagByte & " in field `" & nm & "`"))
    let valLenU = getLE32(data, pos).valueOr: return err(error)
    if uint64(valLenU) > uint64(data.len - pos):
      return err(cowErr(cowCodec, "codec: truncated object field value"))
    let valLen = int(valLenU)
    let crVal = chargeBudget(budget, uint64(valLen))
    if crVal.isErr: return err(crVal.error)
    if normName in seen:
      return err(cowErr(cowCodec, "codec: duplicate object field `" & nm & "`"))
    seen.incl(normName)
    var rawVal = newSeq[byte](valLen)
    if valLen > 0:
      copyMem(addr rawVal[0], unsafeAddr data[pos], valLen)
    pos += valLen
    fieldsOut.add(CowFieldRaw(name: nm, tag: CowWireTag(tagByte), raw: rawVal))
  if pos != data.len:
    return err(cowErr(cowCodec, "codec: trailing unread bytes (" & $(data.len - pos) & ")"))
  ok(fieldsOut)
