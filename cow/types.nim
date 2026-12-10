## Core binary handle types, binary key constructors, and metadata for `nim-cow`.
##
## All handles (`BlockRef`, `SnapId`) are small, fixed-size binary POD structs
## (`supportsCopyMem == true`): zero heap allocations, trivially copyable across
## async futures, state machines, broadcast events, and multi-threaded rings.

{.push raises: [].}

import std/typetraits
import results

export results

type
  BlockRef* = object
    ## A 20-byte generational handle to an immutable byte block (or zero-copy
    ## sub-slice) living in a `Volume`'s Copy-on-Write shared-heap arena.
    ##
    ## If the underlying block is later reclaimed and its slot reused, `gen`
    ## mismatches and any read fails cleanly with `"stale block handle"`.
    volId*: uint32
    slot*: uint32
    gen*: uint32
    offset*: uint32
    len*: uint32

  SnapId* = object
    ## A 16-byte handle to a frozen point-in-time MVCC snapshot of a `Volume`.
    ## All blocks referenced by `SnapId` remain pinned and immutable until
    ## `releaseSnapshot(snap)` is called.
    volId*: uint32
    pad: uint32
    snap*: uint64

  EntryMeta* = object
    ## Metadata for a live binary key in a `Volume`.
    handle*: BlockRef
    version*: uint64
    size*: uint32
    crc*: uint32

  CowStats* = object
    ## Deterministic accounting metrics for observability and DST leak checks.
    liveKeys*: int
    liveBlocks*: int
    liveBytes*: uint64
    liveSnapshots*: int
    pinnedScratch*: int
    pendingOps*: int
    durableFrameSeq*: uint64
    walBytes*: int
    snapshotBytes*: int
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

  WalOp* = object
    kind*: CowOpKind
    key*: string
    offset*: uint32
    data*: seq[byte]

  WriteBatch* = object
    ## Atomic multi-operation batch committed in one CoW step and sealed into
    ## a single CRC32 WAL frame on `flush()`.
    ops*: seq[WalOp]

static:
  doAssert supportsCopyMem(BlockRef)
  doAssert sizeof(BlockRef) == 20
  doAssert supportsCopyMem(SnapId)
  doAssert sizeof(SnapId) == 16

func isNil*(h: BlockRef): bool {.inline.} =
  h.volId == 0'u32 or h.gen == 0'u32

func isNil*(s: SnapId): bool {.inline.} =
  s.volId == 0'u32 or s.snap == 0'u64

func slice*(h: BlockRef, a, b: int): Result[BlockRef, string] {.inline.} =
  ## Zero-copy sub-slice `a ..< b` of `h` (pure value math; zero allocation).
  if h.isNil:
    return err("cannot slice nil BlockRef")
  if a < 0 or b < a or b > int(h.len):
    return err("slice bounds [" & $a & " ..< " & $b & "] out of range 0 ..< " & $h.len)
  ok(
    BlockRef(
      volId: h.volId,
      slot: h.slot,
      gen: h.gen,
      offset: h.offset + uint32(a),
      len: uint32(b - a),
    )
  )

# --- Binary key constructors (zero UTF-8 assumptions) ------------------------

func cowKey*(s: string): string {.inline.} =
  ## Binary key from raw Nim `string` bytes (may contain arbitrary binary / `\0`).
  s

func cowKey*(bytes: openArray[byte]): string {.inline.} =
  ## Binary key from an arbitrary byte slice.
  result = newString(bytes.len)
  if bytes.len > 0:
    copyMem(addr result[0], unsafeAddr bytes[0], bytes.len)

func cowKey*(x: uint64): string {.inline.} =
  ## Fixed 8-byte little-endian binary key for an integer ID / inode / seqNo.
  result = newString(8)
  var v = x
  for i in 0 ..< 8:
    result[i] = char(v and 0xFF'u64)
    v = v shr 8

func cowKey*(x: int64): string {.inline.} =
  cowKey(cast[uint64](x))

func cowKey*(x: uint32): string {.inline.} =
  ## Fixed 4-byte little-endian binary key.
  result = newString(4)
  var v = x
  for i in 0 ..< 4:
    result[i] = char(v and 0xFF'u32)
    v = v shr 8

func cowKey*(x: int): string {.inline.} =
  cowKey(int64(x))

func cowKey*[N: static int](a: array[N, byte]): string {.inline.} =
  ## Fixed N-byte binary key (e.g. SHA-256 / BLAKE3 hash / PeerId).
  result = newString(N)
  when N > 0:
    copyMem(addr result[0], unsafeAddr a[0], N)

func toBytes*(s: string): seq[byte] {.inline.} =
  ## Converts raw `string` bytes into `seq[byte]`.
  result = newSeq[byte](s.len)
  if s.len > 0:
    copyMem(addr result[0], unsafeAddr s[0], s.len)

func fromBytes*(bytes: openArray[byte]): string {.inline.} =
  ## Converts raw `openArray[byte]` into a Nim `string`.
  result = newString(bytes.len)
  if bytes.len > 0:
    copyMem(addr result[0], unsafeAddr bytes[0], bytes.len)

# --- Atomic WriteBatch builder -----------------------------------------------

proc put*(b: var WriteBatch, key: string, data: openArray[byte]) =
  b.ops.add(WalOp(kind: CowOpKind.Put, key: key, data: @data))

proc put*(b: var WriteBatch, key: uint64, data: openArray[byte]) =
  b.put(cowKey(key), data)

proc put*(b: var WriteBatch, key: string, text: string) =
  b.ops.add(WalOp(kind: CowOpKind.Put, key: key, data: toBytes(text)))

proc patch*(b: var WriteBatch, key: string, offset: int, delta: openArray[byte]) =
  b.ops.add(
    WalOp(kind: CowOpKind.Patch, key: key, offset: uint32(max(0, offset)), data: @delta)
  )

proc patch*(b: var WriteBatch, key: uint64, offset: int, delta: openArray[byte]) =
  b.patch(cowKey(key), offset, delta)

proc del*(b: var WriteBatch, key: string) =
  b.ops.add(WalOp(kind: CowOpKind.Del, key: key))

proc del*(b: var WriteBatch, key: uint64) =
  b.del(cowKey(key))

proc delRange*(b: var WriteBatch, startKey, stopKey: string, hasStop = true) =
  ## Atomically deletes all keys in half-open byte range `[startKey, stopKey)`
  ## (or `[startKey, +inf)` when `hasStop == false`).
  b.ops.add(
    WalOp(
      kind: CowOpKind.DelRange,
      key: startKey,
      offset: if hasStop: 1'u32 else: 0'u32,
      data: if hasStop: toBytes(stopKey) else: @[],
    )
  )

proc delPrefix*(b: var WriteBatch, prefix: string) =
  ## Atomically deletes all keys starting with binary `prefix`.
  if prefix.len == 0:
    b.delRange("", "", hasStop = false)
    return
  var stop = prefix
  var i = stop.len - 1
  while i >= 0:
    let bv = uint8(stop[i])
    if bv != 0xFF'u8:
      stop[i] = char(bv + 1'u8)
      stop.setLen(i + 1)
      b.delRange(prefix, stop, hasStop = true)
      return
    dec i
  b.delRange(prefix, "", hasStop = false)
