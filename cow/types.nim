## Core binary handle types, typed errors, binary key constructors, and
## metadata for `nim-cow` (`cow/types.nim`).
##
## All handles (`BlockRef`, `SnapId`) are small, fixed-size binary POD structs
## (`supportsCopyMem == true`): zero heap allocations, trivially copyable across
## async futures, state machines, broadcast events, and multi-threaded rings.

{.push raises: [].}

import std/[atomics, locks, macros, rlocks, typetraits]
import results

export results

const CowVersion* = "0.1.0"
  ## Version of the `nim-cow` package and of its on-disk format family.

when not (defined(gcArc) or defined(gcOrc) or defined(gcAtomicArc)):
  {.error: "nim-cow requires --mm:orc, --mm:arc, or --mm:atomicArc (--mm:refc is unsupported)".}

type
  CowErrorKind* = enum
    ## Structured error category returned in `Result[T, CowError]`.
    cowInvalidArg      ## Invalid caller argument (nil handle, bad offset/range/limit, unsafe name).
    cowClosed          ## Operation invoked on a closed volume or segment store.
    cowNotFound        ## Requested key, snapshot, segment, index, or metadata does not exist.
    cowStaleHandle     ## BlockRef or SnapId was invalidated by deletion, patch, close, or crash.
    cowVersionMismatch ## Optimistic CAS `putIfVersion` or `VolumeTx` read-set conflict.
    cowAlreadyLocked   ## Exclusive OS directory lock is held by another handle or process.
    cowFull            ## Quota (`maxBytes` / `maxKeys`), `ENOSPC`, or 4 GiB block/frame/segment limit exceeded.
    cowBitRot          ## Per-block or per-record IEEE CRC32 checksum mismatch on read.
    cowCorrupt         ## Corrupted WAL, snapshot, segment, sidecar index, or zone map on disk.
    cowSeqGap          ## Replication stream gap, out-of-order frame, or snapshot catch-up required.
    cowCodec           ## Binary key/value codec encode or decode failure.
    cowIo              ## Underlying OS filesystem I/O error.
    cowSchemaMismatch  ## Collection declared indexes do not match the stored index catalog.
    cowUnsupportedFormat ## A file or frame has a correct magic and header checksum, but a newer version or unknown flags. Nothing is changed on disk.
    cowReadOnly        ## The store or its filesystem refuses writes (for example `EROFS`).

  CowError* = object
    ## Structured error returned by all fallible `nim-cow` operations.
    kind*: CowErrorKind
    msg*: string

  BlockRef* = object
    ## A 24-byte naturally-aligned generational handle to an immutable byte
    ## block (or zero-copy sub-slice) living in a `Volume`'s Copy-on-Write
    ## libc-backed shared arena (`supportsCopyMem == true`).
    ##
    ## If the underlying block is later reclaimed or mutated in place via
    ## `patch`, `gen` advances (64-bit monotonic counter) and any read through
    ## an older handle fails cleanly with `cowStaleHandle`.
    volId*: uint32
    slot*: uint32
    gen*: uint64
    offset*: uint32
    len*: uint32

  SnapId* = object
    ## A 16-byte handle to a frozen point-in-time MVCC snapshot of a `Volume`
    ## (`supportsCopyMem == true`). All blocks referenced by `SnapId` remain
    ## pinned and immutable until `releaseSnapshot(snap)` is called.
    volId*: uint32
    slot*: uint32
    snap*: uint64

  EntryMeta* = object
    ## Metadata for a live binary key in a `Volume`.
    handle*: BlockRef
    version*: uint64
    size*: uint32
    crc*: uint32
    bindSeq*: uint64
      ## A number that is new for each write of the key (put, patch, clone,
      ## link, and each load at open, `crash()` or a snapshot install). It
      ## never repeats in one open volume, so it changes also when a delete
      ## and a clone give the key its old block and version again. It is not
      ## stored on disk. `putIfEntry` and `VolumeTx` compare it.

  CowStats* = object
    ## Deterministic accounting metrics for observability and simulation checks.
    liveKeys*: int
    liveBlocks*: int
    liveBytes*: uint64
    maxBytes*: uint64
    maxKeys*: uint64
    liveSnapshots*: int
    pinnedScratch*: int
    pendingOps*: int
    pendingBytes*: int64
    writtenFrameSeq*: uint64 ## Last WAL frame written to `wal.cow` (synced or not).
    durableFrameSeq*: uint64 ## Last WAL frame that `fsync` made durable.
    walBaseSeq*: uint64
    walBytes*: int64
    snapshotBytes*: int64
    walSynced*: bool
    walPoisoned*: bool
    lineageId*: uint64 ## Non-zero ID of the database history (`0` only on a nil volume).
    cowCopies*: uint64
    inPlacePatches*: uint64
    reclaimedBlocks*: uint64
    bitRotDetected*: uint64
    crashesSimulated*: uint64

  CowOpKind* {.pure.} = enum
    Put = 1'u8
    Del = 2'u8
    Patch = 3'u8
    DelRange = 4'u8
    Clone = 5'u8

  WalOp* = object
    kind*: CowOpKind
    key*: string
    offset*: int64
    data*: seq[byte]

  WriteBatch* = object
    ## Atomic multi-operation batch committed in one CoW step and sealed into
    ## a single CRC32 WAL frame on `flush()`.
    ops*: seq[WalOp]

static:
  doAssert supportsCopyMem(BlockRef)
  doAssert sizeof(BlockRef) == 24
  doAssert supportsCopyMem(SnapId)
  doAssert sizeof(SnapId) == 16

func cowErr*(kind: CowErrorKind, msg: string): CowError {.inline.} =
  ## Constructs a structured `CowError`.
  CowError(kind: kind, msg: msg)

proc cowErrResult*[T](e: CowError): Result[T, CowError] {.inline, gcsafe, raises: [].} =
  ## Internal helper constructing an error `Result[T, CowError]` without
  ## triggering Nim's `requiresInit` check on inactive `vResultPrivate` when
  ## `T` combines `Opt` with non-zero `range` fields.
  result.eResultPrivate = e

func `$`*(e: CowError): string {.inline.} =
  ## Formats `e` as its human-readable error message.
  e.msg

func isNil*(h: BlockRef): bool {.inline.} =
  ## Returns `true` if `h` is an uninitialized/null `BlockRef`.
  h.volId == 0'u32 or h.gen == 0'u64

func isNil*(s: SnapId): bool {.inline.} =
  ## Returns `true` if `s` is an uninitialized/null `SnapId`.
  s.volId == 0'u32 or s.snap == 0'u64

func slice*(h: BlockRef, a, b: int): Result[BlockRef, CowError] {.inline.} =
  ## Zero-copy sub-slice `a ..< b` of `h` (pure value math; zero allocation).
  if h.isNil:
    return err(cowErr(cowInvalidArg, "cannot slice nil BlockRef"))
  if a < 0 or b < a or uint64(b) > uint64(h.len):
    return err(
      cowErr(
        cowInvalidArg,
        "slice bounds [" & $a & " ..< " & $b & "] out of range 0 ..< " & $h.len,
      )
    )
  ok(
    BlockRef(
      volId: h.volId,
      slot: h.slot,
      gen: h.gen,
      offset: h.offset + uint32(a),
      len: uint32(b - a),
    )
  )

# --- Binary key constructors (sortable, zero UTF-8 assumptions) --------------

func cowKey*(s: string): string {.inline.} =
  ## Binary key from raw Nim `string` bytes (may contain arbitrary binary / `\0`).
  s

func cowKey*(bytes: openArray[byte]): string {.inline.} =
  ## Binary key from an arbitrary byte slice.
  result = newString(bytes.len)
  if bytes.len > 0:
    copyMem(addr result[0], unsafeAddr bytes[0], bytes.len)

func cowKey*(x: uint64): string {.inline.} =
  ## Fixed 8-byte big-endian binary key: sorts in natural numeric order
  ## (`0'u64 < 1'u64 < 256'u64 < high(uint64)`).
  result = newString(8)
  for i in 0 ..< 8:
    result[i] = char((x shr ((7 - i) * 8)) and 0xFF'u64)

func cowKey*(x: int64): string {.inline.} =
  ## Fixed 8-byte order-preserving signed binary key
  ## (`low(int64) < -1 < 0 < 1 < high(int64)`).
  cowKey(cast[uint64](x) xor 0x8000_0000_0000_0000'u64)

func cowKey*(x: uint32): string {.inline.} =
  ## Fixed 4-byte big-endian binary key: sorts in natural numeric order.
  result = newString(4)
  for i in 0 ..< 4:
    result[i] = char((x shr ((3 - i) * 8)) and 0xFF'u32)

func cowKey*[N: static int](a: array[N, byte]): string {.inline.} =
  ## Fixed N-byte binary key (e.g. SHA-256 / BLAKE3 hash / fixed identifier).
  result = newString(N)
  when N > 0:
    copyMem(addr result[0], unsafeAddr a[0], N)

func cowBytes*(s: string): seq[byte] {.inline.} =
  ## Converts raw `string` bytes into `seq[byte]` (avoids name clashes with
  ## `stew/byteutils.toBytes`).
  result = newSeq[byte](s.len)
  if s.len > 0:
    copyMem(addr result[0], unsafeAddr s[0], s.len)

func cowString*(bytes: openArray[byte]): string {.inline.} =
  ## Converts raw `openArray[byte]` into a Nim `string` (avoids name clashes
  ## with `stew/byteutils.fromBytes`).
  result = newString(bytes.len)
  if bytes.len > 0:
    copyMem(addr result[0], unsafeAddr bytes[0], bytes.len)

# --- Compile-time POD validation ---------------------------------------------

proc podTypeError[T](): string {.compileTime.}

proc podArrayError[I, E](_: typedesc[array[I, E]]): string {.compileTime.} =
  podTypeError[E]()

func firstPodError(errs: openArray[string]): string {.compileTime.} =
  for e in errs:
    if e.len > 0:
      return e
  ""

macro podFieldsError(T: typedesc): string =
  ## Collects the type of each field (declared, inherited, tuple or variant)
  ## of `T` and returns the first field error.
  var impl = getTypeImpl(T)
  if impl.kind == nnkBracketExpr and impl.len >= 2:
    impl = getTypeImpl(impl[1])
  while impl.kind in {nnkSym, nnkDistinctTy}:
    impl = getTypeImpl(impl)
  proc collect(n: NimNode, outTypes: var seq[NimNode]) =
    if n.isNil:
      return
    case n.kind
    of nnkIdentDefs:
      if n.len >= 2:
        for i in 0 ..< n.len - 2:
          outTypes.add(n[^2])
    of nnkTupleConstr:
      for ch in n:
        outTypes.add(ch)
    of nnkOfInherit:
      if n.len >= 1:
        var bImpl = getTypeImpl(n[0])
        while bImpl.kind in {nnkSym, nnkDistinctTy}:
          bImpl = getTypeImpl(bImpl)
        collect(bImpl, outTypes)
    else:
      for ch in n:
        collect(ch, outTypes)
  var types: seq[NimNode]
  collect(impl, types)
  var arr = nnkBracket.newTree()
  for t in types:
    arr.add(newCall(nnkBracketExpr.newTree(bindSym"podTypeError", t)))
  if arr.len == 0:
    return newLit("")
  newCall(bindSym"firstPodError", arr)

template derivablePodProbe(T: typedesc): bool =
  ## `true` if a new object type can inherit from `T`, which needs a type
  ## header in `T`. This also finds a root with the `inheritable` pragma.
  compiles((block:
    type CowPodProbe = object of T
    discard))

macro hasOfInherit(T: typedesc): bool =
  ## `true` if the object type `T` inherits from another type. This also
  ## finds a `final` type, which no type can inherit from.
  var impl = getTypeImpl(T)
  if impl.kind == nnkBracketExpr and impl.len >= 2:
    impl = getTypeImpl(impl[1])
  for _ in 0 ..< 64:
    if impl.kind notin {nnkSym, nnkDistinctTy}:
      break
    let next = getTypeImpl(impl)
    if next == impl:
      break
    impl = next
  newLit(impl.kind == nnkObjectTy and impl.len >= 2 and impl[1].kind == nnkOfInherit)

proc podTypeError[T](): string {.compileTime.} =
  when T is distinct:
    podTypeError[distinctBase(T)]()
  elif T is cstring:
    "`" & $T & "` is a C string pointer"
  elif T is pointer or T is ptr:
    "`" & $T & "` is a raw pointer"
  elif T is (proc):
    "`" & $T & "` is a procedure"
  elif T is ref or T is string or T is seq:
    "`" & $T & "` uses the Nim heap"
  elif T is Lock or T is RLock or T is Cond or T is Atomic or T is AtomicFlag:
    "`" & $T & "` is a synchronization object"
  elif T is array:
    podArrayError(T)
  elif T is object:
    when T is RootObj or derivablePodProbe(T) or hasOfInherit(T):
      "`" & $T & "` is an inheritable object type with a hidden type information pointer"
    else:
      podFieldsError(T)
  elif T is tuple:
    podFieldsError(T)
  else:
    ""

proc validatePodType*[T](): string {.compileTime.} =
  ## Returns `""` if the bytes of `T` can be stored and loaded with `putVal` and
  ## `readVal`, or the reason why not. The check is recursive. It refuses
  ## pointers, `cstring`, procedures, `ref`, `string`, `seq`, `File`, locks,
  ## condition variables, atomics and inheritable objects (`object of
  ## RootObj`, the `inheritable` pragma and their `final` children, which
  ## hold a hidden pointer to type information) at any depth, in addition to
  ## types where `supportsCopyMem(T)` is `false`.
  when not supportsCopyMem(T):
    "`" & $T & "` is not a POD type (`supportsCopyMem` is false)"
  else:
    podTypeError[T]()

template requirePodType*(T: typedesc) =
  ## Stops compilation with the `validatePodType` reason if `T` is not a POD type.
  const podErr = validatePodType[T]()
  when podErr.len > 0:
    {.error: "nim-cow putVal/readVal requires a POD type: " & podErr.}

# --- Atomic WriteBatch builder -----------------------------------------------

func len*(b: WriteBatch): int {.inline.} =
  ## Number of staged operations in `b`.
  b.ops.len

func isEmpty*(b: WriteBatch): bool {.inline.} =
  ## Returns `true` if `b` has no staged operation.
  b.ops.len == 0

proc clear*(b: var WriteBatch) {.inline.} =
  ## Removes every staged operation from `b`, so that `b` can be reused.
  b.ops.setLen(0)

proc put*(b: var WriteBatch, key: string, data: openArray[byte]) =
  ## Stages a `Put` operation inside `b`.
  b.ops.add(WalOp(kind: CowOpKind.Put, key: key, data: @data))

proc put*(b: var WriteBatch, key: uint64, data: openArray[byte]) =
  ## Stages a `Put` operation under big-endian binary key `cowKey(key)`.
  b.put(cowKey(key), data)

proc put*(b: var WriteBatch, key: int64, data: openArray[byte]) =
  ## Stages a `Put` operation under signed order-preserving key `cowKey(key)`.
  b.put(cowKey(key), data)

proc put*(b: var WriteBatch, key: string, text: string) =
  ## Stages a `Put` operation with raw string bytes.
  b.ops.add(WalOp(kind: CowOpKind.Put, key: key, data: cowBytes(text)))

proc put*(b: var WriteBatch, key: uint64, text: string) =
  ## Stages a `Put` operation with raw string bytes under big-endian `uint64` key.
  b.ops.add(WalOp(kind: CowOpKind.Put, key: cowKey(key), data: cowBytes(text)))

proc put*(b: var WriteBatch, key: int64, text: string) =
  ## Stages a `Put` operation with raw string bytes under signed `int64` key.
  b.ops.add(WalOp(kind: CowOpKind.Put, key: cowKey(key), data: cowBytes(text)))

proc putVal*[T](b: var WriteBatch, key: string, val: T) =
  ## Stages a `Put` of the raw bytes of POD value `val` (see `validatePodType`).
  requirePodType(T)
  when sizeof(T) == 0:
    var empty: array[0, byte]
    b.put(key, empty)
  else:
    var buf: array[sizeof(T), byte]
    copyMem(addr buf[0], unsafeAddr val, sizeof(T))
    b.put(key, buf)

proc putVal*[T](b: var WriteBatch, key: uint64, val: T) =
  ## Stages a POD `Put` under big-endian `uint64` key `cowKey(key)`.
  b.putVal(cowKey(key), val)

proc putVal*[T](b: var WriteBatch, key: int64, val: T) =
  ## Stages a POD `Put` under signed `int64` key `cowKey(key)`.
  b.putVal(cowKey(key), val)

proc patch*(b: var WriteBatch, key: string, offset: int, delta: openArray[byte]) =
  ## Stages a `Patch` operation at byte `offset` (validated atomically by `commit`).
  b.ops.add(
    WalOp(kind: CowOpKind.Patch, key: key, offset: int64(offset), data: @delta)
  )

proc patch*(b: var WriteBatch, key: uint64, offset: int, delta: openArray[byte]) =
  ## Stages a `Patch` operation under big-endian binary key `cowKey(key)`.
  b.patch(cowKey(key), offset, delta)

proc patch*(b: var WriteBatch, key: int64, offset: int, delta: openArray[byte]) =
  ## Stages a `Patch` operation under signed `int64` key `cowKey(key)`.
  b.patch(cowKey(key), offset, delta)

proc patch*(b: var WriteBatch, key: string, offset: int, delta: string) =
  ## String convenience overload for staging a `Patch` operation inside `b`.
  b.ops.add(
    WalOp(kind: CowOpKind.Patch, key: key, offset: int64(offset), data: cowBytes(delta))
  )

proc patch*(b: var WriteBatch, key: uint64, offset: int, delta: string) =
  ## String convenience overload for staging a `uint64`-keyed `Patch` operation.
  b.patch(cowKey(key), offset, cowBytes(delta))

proc patch*(b: var WriteBatch, key: int64, offset: int, delta: string) =
  ## String convenience overload for staging an `int64`-keyed `Patch` operation.
  b.patch(cowKey(key), offset, cowBytes(delta))

proc clone*(b: var WriteBatch, srcKey, dstKey: string) =
  ## Stages an O(1) Copy-on-Write `reflink` clone from `srcKey` to `dstKey`.
  b.ops.add(WalOp(kind: CowOpKind.Clone, key: srcKey, data: cowBytes(dstKey)))

proc clone*(b: var WriteBatch, srcKey, dstKey: uint64) =
  ## Stages an O(1) `reflink` clone between big-endian `uint64` keys.
  b.clone(cowKey(srcKey), cowKey(dstKey))

proc clone*(b: var WriteBatch, srcKey, dstKey: int64) =
  ## Stages an O(1) `reflink` clone between signed `int64` keys.
  b.clone(cowKey(srcKey), cowKey(dstKey))

proc del*(b: var WriteBatch, key: string) =
  ## Stages a `Del` operation inside `b`.
  b.ops.add(WalOp(kind: CowOpKind.Del, key: key))

proc del*(b: var WriteBatch, key: uint64) =
  ## Stages a `Del` operation under big-endian binary key `cowKey(key)`.
  b.del(cowKey(key))

proc del*(b: var WriteBatch, key: int64) =
  ## Stages a `Del` operation under signed `int64` key `cowKey(key)`.
  b.del(cowKey(key))

proc delRange*(b: var WriteBatch, startKey, stopKey: string, hasStop = true) =
  ## Atomically deletes all keys in half-open byte range `[startKey, stopKey)`
  ## (or `[startKey, +inf)` when `hasStop == false`).
  b.ops.add(
    WalOp(
      kind: CowOpKind.DelRange,
      key: startKey,
      offset: if hasStop: 1'i64 else: 0'i64,
      data: if hasStop: cowBytes(stopKey) else: @[],
    )
  )

proc delRange*(
    b: var WriteBatch,
    startKey = Opt.none(string),
    stopKey = Opt.none(string),
) =
  ## Atomically deletes all keys in half-open byte range `[startKey, stopKey)`
  ## with optional open-ended bounds.
  b.delRange(startKey.get(""), stopKey.get(""), hasStop = stopKey.isSome)

func prefixStop*(prefix: string): tuple[hasStop: bool, stop: string] =
  ## Computes the exclusive upper bound `prefix++` for half-open prefix range
  ## `[prefix, stop)`. If `prefix` is empty or all `0xFF` bytes, `hasStop` is
  ## `false` (open-ended upper bound).
  if prefix.len == 0:
    return (false, "")
  var s = prefix
  var i = s.len - 1
  while i >= 0:
    let b = uint8(s[i])
    if b != 0xFF'u8:
      s[i] = char(b + 1'u8)
      s.setLen(i + 1)
      return (true, s)
    dec i
  (false, "")

proc delPrefix*(b: var WriteBatch, prefix: string) =
  ## Atomically deletes all keys starting with binary `prefix`.
  let (hasStop, stop) = prefixStop(prefix)
  b.delRange(prefix, stop, hasStop = hasStop)
