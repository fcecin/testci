## Thread-safe libc-backed Copy-on-Write block arena (`cow/private/arena.nim`).
##
## Physical block bytes and slot tables live directly in libc `calloc`/`realloc`/
## `free` memory — never on a thread-local Nim GC heap — so a 24-byte `BlockRef`
## can be allocated, mutated, read zero-copy, and reclaimed across arbitrary
## ephemeral OS threads even without `-d:useMalloc`.
##
## Each slot carries a monotonic 64-bit generation counter (`gen`) and separates
## logical owners (`logicalRefs`: keys, snapshots, scratch pins) from in-flight
## zero-copy readers (`readerRefs`):
## * As soon as `logicalRefs == 0`, the slot is immediately retired (new reads
##   fail with `cowStaleHandle`).
## * Physical memory is freed only when BOTH `logicalRefs == 0` AND
##   `readerRefs == 0`, so concurrent unlocked readers never see UAF.
## * `patchBlock` mutates in-place when `logicalRefs == 1 and readerRefs == 0`
##   and capacity suffices, advancing `gen` so older `BlockRef`s remain strictly
##   immutable (older handles fail cleanly with `cowStaleHandle`).

{.push raises: [].}

import ../[crc32, types]
import ./cmem

type
  BlockHeader* = object
    cap*: uint32
    len*: uint32
    crc*: uint32
    logicalRefs*: int32
    readerRefs*: int32
    pad: uint32 # Keep header 24 bytes (8-byte aligned payload).

  BlockSlot* = object
    gen*: uint64
    retired*: bool
    countedRetired*: bool
    hdr*: ptr BlockHeader

  BlockArena* = object
    volId*: uint32
    slots*: CVec[BlockSlot]
    freeSlots*: CVec[uint32]
    maxBytes*: uint64
    genBase*: uint64
    maxGen*: uint64
    liveBlocks*: int
    liveBytes*: uint64
    retiredBytes*: uint64
    cowCopies*: uint64
    inPlacePatches*: uint64
    reclaimedBlocks*: uint64

func activeBytes*(arena: BlockArena): uint64 {.inline.} =
  ## Logical quota bytes currently occupied by non-retired live blocks.
  if arena.liveBytes >= arena.retiredBytes:
    arena.liveBytes - arena.retiredBytes
  else:
    0'u64

template dataPtr*(hdr: ptr BlockHeader): ptr UncheckedArray[byte] =
  cast[ptr UncheckedArray[byte]](cast[uint](hdr) + uint(sizeof(BlockHeader)))

func nextGen(g: uint64): uint64 {.inline.} =
  if g == high(uint64) or g == 0'u64:
    1'u64
  else:
    g + 1'u64

proc freeHeader(hdr: ptr BlockHeader) {.inline, gcsafe.} =
  if not hdr.isNil:
    cFree(hdr)

proc reclaimIfDead(arena: var BlockArena, slotIdx: uint32) {.gcsafe.} =
  let idx = int(slotIdx)
  if idx < 0 or idx >= arena.slots.len:
    return
  let hdr = arena.slots[idx].hdr
  if hdr.isNil:
    return
  if hdr.logicalRefs <= 0 and hdr.readerRefs <= 0:
    let sz = uint64(hdr.len)
    if arena.slots[idx].countedRetired:
      arena.slots[idx].countedRetired = false
      if arena.retiredBytes >= sz:
        arena.retiredBytes -= sz
      else:
        arena.retiredBytes = 0'u64
    freeHeader(hdr)
    arena.slots[idx].hdr = nil
    arena.slots[idx].retired = false
    arena.slots[idx].gen = nextGen(arena.slots[idx].gen)
    if arena.slots[idx].gen > arena.maxGen:
      arena.maxGen = arena.slots[idx].gen
    arena.freeSlots.add(slotIdx)
    dec arena.liveBlocks
    if arena.liveBytes >= sz:
      arena.liveBytes -= sz
    else:
      arena.liveBytes = 0
    inc arena.reclaimedBlocks

proc resetAll*(arena: var BlockArena) {.gcsafe.} =
  ## Releases every logical owner in `arena` (used on `crash()` and `close()`),
  ## reclaiming immediately any block with no in-flight readers and advancing
  ## generations so all pre-reset `BlockRef` handles become stale.
  for i in 0 ..< arena.slots.len:
    let hdr = arena.slots[i].hdr
    if not hdr.isNil:
      hdr.logicalRefs = 0
      if not arena.slots[i].retired:
        arena.slots[i].retired = true
      if hdr.readerRefs > 0 and not arena.slots[i].countedRetired:
        arena.slots[i].countedRetired = true
        arena.retiredBytes += uint64(hdr.len)
      arena.reclaimIfDead(uint32(i))

proc retireAndDetach*(arena: var BlockArena) {.gcsafe.} =
  ## Retires every block in `arena` and frees the slot tables while leaving any
  ## in-flight pinned reader `BlockHeader`s alive so `unpinReader` frees them
  ## cleanly after a full arena swap (`recoverFromBuffersLocked`).
  for i in 0 ..< arena.slots.len:
    let hdr = arena.slots[i].hdr
    if not hdr.isNil:
      hdr.logicalRefs = 0
      arena.slots[i].retired = true
      arena.slots[i].countedRetired = false
      if hdr.readerRefs <= 0:
        freeHeader(hdr)
      arena.slots[i].hdr = nil
  arena.slots.freeVec()
  arena.freeSlots.freeVec()
  arena.liveBlocks = 0
  arena.liveBytes = 0'u64
  arena.retiredBytes = 0'u64

proc destroyArena*(arena: var BlockArena) {.gcsafe.} =
  ## Releases all blocks and frees the libc-allocated slot tables.
  arena.retireAndDetach()

proc `=destroy`*(arena: BlockArena) =
  cast[ptr BlockArena](unsafeAddr arena)[].destroyArena()

proc `=copy`*(dest: var BlockArena, src: BlockArena) {.error.}

proc initArena*(volId: uint32, maxBytes: uint64 = 0'u64, genBase: uint64 = 1'u64): BlockArena =
  let base = if genBase == 0'u64: 1'u64 else: genBase
  BlockArena(volId: volId, maxBytes: maxBytes, genBase: base, maxGen: base)

when defined(cowFaultHooks):
  type ArenaAllocFaultHook* = proc(cap: uint64): bool {.gcsafe, raises: [].}
    ## Test hook. Return `true` to make the block allocation of `cap` bytes
    ## fail as if libc `malloc` returned `nil`.

  var gArenaAllocFaultHook: ArenaAllocFaultHook

  proc setArenaAllocFaultHook*(h: ArenaAllocFaultHook) {.gcsafe.} =
    {.cast(gcsafe).}:
      gArenaAllocFaultHook = h

proc tryAllocHeader(cap: uint32, zeroPayload = false): ptr BlockHeader {.gcsafe.} =
  when defined(cowFaultHooks):
    {.cast(gcsafe).}:
      if not gArenaAllocFaultHook.isNil and gArenaAllocFaultHook(uint64(cap)):
        return nil
  let total64 = uint64(sizeof(BlockHeader)) + uint64(cap)
  if total64 > uint64(high(int)):
    return nil
  let p =
    if zeroPayload:
      cTryCalloc(1, int(total64))
    else:
      cTryMalloc(int(total64))
  if p.isNil:
    return nil
  if not zeroPayload:
    zeroMem(p, sizeof(BlockHeader))
  result = cast[ptr BlockHeader](p)
  result.cap = cap

proc assignSlotLocked(arena: var BlockArena, hdr: ptr BlockHeader): uint32 {.inline, gcsafe.} =
  if arena.freeSlots.len > 0:
    result = arena.freeSlots.pop()
    arena.slots[int(result)].hdr = hdr
    arena.slots[int(result)].retired = false
    arena.slots[int(result)].countedRetired = false
  else:
    result = uint32(arena.slots.len)
    let initG = if arena.genBase == 0'u64: 1'u64 else: arena.genBase
    if initG > arena.maxGen:
      arena.maxGen = initG
    arena.slots.add(BlockSlot(gen: initG, retired: false, countedRetired: false, hdr: hdr))

type ReservedBlock* = ptr BlockHeader
  ## Block memory that a caller allocates before a commit. It is not in any
  ## arena yet. A later `allocBlock`, `allocZeroPaddedBlock` or `patchBlock`
  ## call can use it, and then that call cannot fail because `malloc` fails.

proc reserveBlock*(cap: uint64): Result[ReservedBlock, CowError] {.gcsafe.} =
  ## Allocates block memory with capacity `cap`. Returns `cowFull` if the
  ## size is too large or if the memory is not available.
  if cap > uint64(high(uint32)) or cap + uint64(sizeof(BlockHeader)) > uint64(high(int)):
    return err(cowErr(cowFull, "block exceeds maximum 4GB size"))
  let hdr = tryAllocHeader(uint32(cap))
  if hdr.isNil:
    return err(cowErr(cowFull, "cannot allocate block (" & $cap & " bytes)"))
  ok(ReservedBlock(hdr))

proc freeReserved*(r: var ReservedBlock) {.inline, gcsafe.} =
  ## Frees reserved block memory that no operation used.
  if not r.isNil:
    cFree(r)
    r = nil

proc takeReserved(reserved: ptr ReservedBlock, need: uint64): ptr BlockHeader {.inline.} =
  if reserved.isNil or reserved[].isNil or uint64(reserved[].cap) < need:
    return nil
  result = reserved[]
  reserved[] = nil

proc installBlockLocked(
    arena: var BlockArena, hdr: ptr BlockHeader, need: uint64
): BlockRef {.inline, gcsafe.} =
  let slotIdx = arena.assignSlotLocked(hdr)
  inc arena.liveBlocks
  arena.liveBytes += need
  BlockRef(
    volId: arena.volId,
    slot: slotIdx,
    gen: arena.slots[int(slotIdx)].gen,
    offset: 0'u32,
    len: hdr.len,
  )

proc allocBlock*(
    arena: var BlockArena, data: openArray[byte], reserved: ptr ReservedBlock = nil
): Result[BlockRef, CowError] {.gcsafe.} =
  ## Allocates a new immutable libc-backed block with `logicalRefs = 1`.
  ## If `reserved` holds enough memory, the block uses it and skips the quota
  ## check. The batch validation already counted this block.
  let need = uint64(data.len)
  if need > uint64(high(uint32)) or need + uint64(sizeof(BlockHeader)) > uint64(high(int)):
    return err(cowErr(cowFull, "block exceeds maximum 4GB size"))
  var hdr = takeReserved(reserved, need)
  if hdr.isNil:
    let used = arena.activeBytes()
    if arena.maxBytes > 0'u64 and (need > arena.maxBytes or used > arena.maxBytes - need):
      return err(cowErr(cowFull, "volume full (ENOSPC)"))
    hdr = tryAllocHeader(uint32(data.len))
    if hdr.isNil:
      return err(cowErr(cowFull, "cannot allocate block (" & $need & " bytes)"))
  hdr.len = uint32(data.len)
  hdr.logicalRefs = 1
  hdr.readerRefs = 0
  if data.len > 0:
    copyMem(dataPtr(hdr), unsafeAddr data[0], data.len)
  hdr.crc = crc32(data)
  ok(arena.installBlockLocked(hdr, need))

proc allocZeroPaddedBlock*(
    arena: var BlockArena, offset: int64, delta: openArray[byte],
    reserved: ptr ReservedBlock = nil,
): Result[BlockRef, CowError] {.gcsafe.} =
  ## Allocates a zero-padded block of size `offset + delta.len` with `delta`
  ## copied at `offset`, validating bounds and `maxBytes` BEFORE allocating.
  if offset < 0'i64:
    return err(cowErr(cowInvalidArg, "negative patch offset"))
  if offset > int64(high(uint32)):
    return err(cowErr(cowFull, "patched block exceeds maximum 4GB size"))
  let endPos64 = uint64(offset) + uint64(delta.len)
  if endPos64 > uint64(high(uint32)) or endPos64 + uint64(sizeof(BlockHeader)) > uint64(high(int)):
    return err(cowErr(cowFull, "patched block exceeds maximum 4GB size"))
  let totalLen = uint32(endPos64)
  var hdr = takeReserved(reserved, endPos64)
  if hdr.isNil:
    let used = arena.activeBytes()
    if arena.maxBytes > 0'u64 and (endPos64 > arena.maxBytes or used > arena.maxBytes - endPos64):
      return err(cowErr(cowFull, "volume full (ENOSPC)"))
    hdr = tryAllocHeader(totalLen, zeroPayload = false)
    if hdr.isNil:
      return err(cowErr(cowFull, "cannot allocate patched block (" & $endPos64 & " bytes)"))
  hdr.len = totalLen
  hdr.logicalRefs = 1
  hdr.readerRefs = 0
  let dp = dataPtr(hdr)
  if offset > 0'i64:
    zeroMem(dp, int(offset))
  if delta.len > 0:
    copyMem(addr dp[int(offset)], unsafeAddr delta[0], delta.len)
  hdr.crc = crc32(dp, int(totalLen))
  ok(arena.installBlockLocked(hdr, endPos64))

proc retainSlot*(arena: var BlockArena, slotIdx: uint32) {.inline, gcsafe.} =
  let idx = int(slotIdx)
  if idx >= 0 and idx < arena.slots.len:
    let hdr = arena.slots[idx].hdr
    if not hdr.isNil:
      inc hdr.logicalRefs

proc releaseSlot*(arena: var BlockArena, slotIdx: uint32) {.gcsafe.} =
  let idx = int(slotIdx)
  if idx < 0 or idx >= arena.slots.len:
    return
  let hdr = arena.slots[idx].hdr
  if hdr.isNil:
    return
  dec hdr.logicalRefs
  if hdr.logicalRefs <= 0:
    arena.slots[idx].retired = true
    if hdr.readerRefs > 0 and not arena.slots[idx].countedRetired:
      arena.slots[idx].countedRetired = true
      arena.retiredBytes += uint64(hdr.len)
    arena.reclaimIfDead(slotIdx)

proc resolveSlot*(arena: BlockArena, h: BlockRef): Result[ptr BlockHeader, CowError] {.gcsafe.} =
  ## Validates `h` (volume ID, slot bounds, generation, non-retired, slice bounds).
  if h.isNil:
    return err(cowErr(cowInvalidArg, "nil block handle"))
  if h.volId != arena.volId:
    return err(cowErr(cowInvalidArg, "block handle belongs to a different volume"))
  let idx = int(h.slot)
  if idx < 0 or idx >= arena.slots.len:
    return err(cowErr(cowStaleHandle, "stale block handle"))
  let sl = arena.slots[idx]
  if sl.hdr.isNil or sl.retired or sl.gen != h.gen:
    return err(cowErr(cowStaleHandle, "stale block handle"))
  if uint64(h.offset) + uint64(h.len) > uint64(sl.hdr.len):
    return err(cowErr(cowInvalidArg, "block handle slice out of bounds"))
  ok(sl.hdr)

proc pinReader*(
    arena: var BlockArena, h: BlockRef
): Result[tuple[hdr: ptr BlockHeader, slot: uint32, expectedCrc: uint32], CowError] {.gcsafe.} =
  ## Validates `h` and pins `hdr.readerRefs` so the caller can read payload
  ## bytes zero-copy OUTSIDE the volume lock.
  let hdrRes = arena.resolveSlot(h)
  if hdrRes.isErr:
    return err(hdrRes.error)
  let hdr = hdrRes.value
  inc hdr.readerRefs
  ok((hdr, h.slot, hdr.crc))

proc unpinReader*(arena: var BlockArena, slotIdx: uint32, hdr: ptr BlockHeader) {.gcsafe.} =
  ## Releases a reader pin acquired by `pinReader` and reclaims if retired
  ## (including blocks detached from a previous arena swapped out on recovery).
  if not hdr.isNil:
    dec hdr.readerRefs
    if hdr.logicalRefs <= 0 and hdr.readerRefs <= 0:
      let idx = int(slotIdx)
      if idx >= 0 and idx < arena.slots.len and arena.slots[idx].hdr == hdr:
        arena.reclaimIfDead(slotIdx)
      else:
        freeHeader(hdr)

proc patchBlock*(
    arena: var BlockArena,
    oldSlot: uint32,
    offset: int64,
    delta: openArray[byte],
    reserved: ptr ReservedBlock = nil,
): Result[tuple[handle: BlockRef, mutatedInPlace: bool], CowError] {.gcsafe.} =
  ## Copy-on-Write patch of `oldSlot` at `offset` with `delta`:
  ## * If `logicalRefs == 1`, `readerRefs == 0`, and `newLen <= cap`: mutates in
  ##   place with ZERO allocation and advances `gen` so older `BlockRef`s stay
  ##   strictly immutable (`cowStaleHandle`).
  ## * Otherwise: allocates a fresh CoW block, copies unchanged bytes + `delta`,
  ##   releases 1 logical ref on `oldSlot`, and leaves snapshots/readers intact.
  if offset < 0'i64:
    return err(cowErr(cowInvalidArg, "negative patch offset"))
  if offset > int64(high(uint32)):
    return err(cowErr(cowFull, "patched block exceeds maximum 4GB size"))
  let idx = int(oldSlot)
  if idx < 0 or idx >= arena.slots.len or arena.slots[idx].hdr.isNil:
    return err(cowErr(cowNotFound, "cannot patch missing block"))
  let oldHdr = arena.slots[idx].hdr
  let oldLen64 = uint64(oldHdr.len)
  let endPos64 = uint64(offset) + uint64(delta.len)
  let newLen64 = max(oldLen64, endPos64)
  if newLen64 > uint64(high(uint32)) or newLen64 + uint64(sizeof(BlockHeader)) > uint64(high(int)):
    return err(cowErr(cowFull, "patched block exceeds maximum 4GB size"))

  let oldLen = int(oldLen64)
  let newLen = int(newLen64)

  # Fast path: sole unshared owner with unchanged length -> mutate in place!
  if oldHdr.logicalRefs == 1 and oldHdr.readerRefs == 0 and newLen64 == oldLen64:
    let dp = dataPtr(oldHdr)
    let offInt = int(offset)
    if delta.len > 0:
      copyMem(addr dp[offInt], unsafeAddr delta[0], delta.len)
    oldHdr.crc = crc32(dp, newLen)
    # Advance generation so pre-patch BlockRefs fail cleanly with cowStaleHandle!
    arena.slots[idx].gen = nextGen(arena.slots[idx].gen)
    if arena.slots[idx].gen > arena.maxGen:
      arena.maxGen = arena.slots[idx].gen
    inc arena.inPlacePatches
    return ok(
      (
        BlockRef(
          volId: arena.volId,
          slot: oldSlot,
          gen: arena.slots[idx].gen,
          offset: 0'u32,
          len: oldHdr.len,
        ),
        true,
      )
    )

  # Copy-on-Write path: allocate fresh block without touching `oldHdr`.
  var newHdr = takeReserved(reserved, newLen64)
  if newHdr.isNil:
    let used = arena.activeBytes()
    if arena.maxBytes > 0'u64 and (newLen64 > arena.maxBytes or used > arena.maxBytes - newLen64):
      return err(cowErr(cowFull, "volume full (ENOSPC)"))
    newHdr = tryAllocHeader(uint32(newLen64), zeroPayload = (newLen64 > oldLen64))
    if newHdr.isNil:
      return err(cowErr(cowFull, "cannot allocate CoW patched block (" & $newLen64 & " bytes)"))
  elif newLen64 > oldLen64:
    # Reserved memory is not zeroed. Clear the bytes after the old value.
    zeroMem(addr dataPtr(newHdr)[oldLen], newLen - oldLen)
  newHdr.len = uint32(newLen64)
  newHdr.logicalRefs = 1
  newHdr.readerRefs = 0
  let dst = dataPtr(newHdr)
  let src = dataPtr(oldHdr)
  if oldLen > 0:
    copyMem(dst, src, oldLen)
  if delta.len > 0:
    copyMem(addr dst[int(offset)], unsafeAddr delta[0], delta.len)
  newHdr.crc = crc32(dst, newLen)

  inc arena.cowCopies
  let newRef = arena.installBlockLocked(newHdr, newLen64)
  # Drop the writer's logical ref on `oldSlot` (snapshots/clones keep it alive).
  arena.releaseSlot(oldSlot)
  ok((newRef, false))

proc injectBitRot*(arena: var BlockArena, h: BlockRef): Result[void, CowError] {.gcsafe.} =
  ## Test hook: flips 1 bit in the stored block's payload without updating its
  ## CRC32. Must not be called concurrently with active unlocked readers.
  let hdrRes = arena.resolveSlot(h)
  if hdrRes.isErr:
    return err(hdrRes.error)
  let hdr = hdrRes.value
  if hdr.len == 0'u32 or h.len == 0'u32:
    hdr.crc = hdr.crc xor 1'u32
  else:
    let dp = dataPtr(hdr)
    let pos = int(h.offset)
    dp[pos] = dp[pos] xor 0x01'u8
  ok()
