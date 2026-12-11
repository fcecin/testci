## Thread-safe libc-backed Copy-on-Write block arena (`cow/arena.nim`).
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

import ./[crc32, types]
import ./private/cmem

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
    hdr*: ptr BlockHeader

  BlockArena* = object
    volId*: uint32
    slots*: CVec[BlockSlot]
    freeSlots*: CVec[uint32]
    maxBytes*: uint64
    liveBlocks*: int
    liveBytes*: uint64
    cowCopies*: uint64
    inPlacePatches*: uint64
    reclaimedBlocks*: uint64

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
    freeHeader(hdr)
    arena.slots[idx].hdr = nil
    arena.slots[idx].retired = false
    arena.slots[idx].gen = nextGen(arena.slots[idx].gen)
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
      arena.slots[i].retired = true
      arena.reclaimIfDead(uint32(i))

proc destroyArena*(arena: var BlockArena) {.gcsafe.} =
  ## Releases all blocks and frees the libc-allocated slot tables.
  arena.resetAll()
  arena.slots.freeVec()
  arena.freeSlots.freeVec()

proc `=destroy`*(arena: BlockArena) =
  cast[ptr BlockArena](unsafeAddr arena)[].destroyArena()

proc `=copy`*(dest: var BlockArena, src: BlockArena) {.error.}

proc initArena*(volId: uint32, maxBytes: uint64 = 0'u64): BlockArena =
  BlockArena(volId: volId, maxBytes: maxBytes)

proc tryAllocHeader(cap: uint32): ptr BlockHeader {.gcsafe.} =
  let total64 = uint64(sizeof(BlockHeader)) + uint64(cap)
  if total64 > uint64(high(int)):
    return nil
  let p = cTryCalloc(1, int(total64))
  if p.isNil:
    return nil
  result = cast[ptr BlockHeader](p)
  result.cap = cap

proc assignSlotLocked(arena: var BlockArena, hdr: ptr BlockHeader): uint32 {.inline, gcsafe.} =
  if arena.freeSlots.len > 0:
    result = arena.freeSlots.pop()
    arena.slots[int(result)].hdr = hdr
    arena.slots[int(result)].retired = false
  else:
    result = uint32(arena.slots.len)
    arena.slots.add(BlockSlot(gen: 1'u64, retired: false, hdr: hdr))

proc allocBlock*(
    arena: var BlockArena, data: openArray[byte]
): Result[BlockRef, CowError] {.gcsafe.} =
  ## Allocates a new immutable libc-backed block with `logicalRefs = 1`.
  let need = uint64(data.len)
  if need > uint64(high(uint32)) or need + uint64(sizeof(BlockHeader)) > uint64(high(int)):
    return err(cowErr(cowFull, "block exceeds maximum 4GB size"))
  if arena.maxBytes > 0'u64 and (need > arena.maxBytes or arena.liveBytes > arena.maxBytes - need):
    return err(cowErr(cowFull, "volume full (ENOSPC)"))
  let hdr = tryAllocHeader(uint32(data.len))
  if hdr.isNil:
    return err(cowErr(cowFull, "cannot allocate block (" & $need & " bytes)"))
  hdr.len = uint32(data.len)
  hdr.logicalRefs = 1
  hdr.readerRefs = 0
  if data.len > 0:
    copyMem(dataPtr(hdr), unsafeAddr data[0], data.len)
  hdr.crc = crc32(data)

  let slotIdx = arena.assignSlotLocked(hdr)
  inc arena.liveBlocks
  arena.liveBytes += need
  ok(
    BlockRef(
      volId: arena.volId,
      slot: slotIdx,
      gen: arena.slots[int(slotIdx)].gen,
      offset: 0'u32,
      len: uint32(data.len),
    )
  )

proc allocZeroPaddedBlock*(
    arena: var BlockArena, offset: int64, delta: openArray[byte]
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
  if arena.maxBytes > 0'u64 and (endPos64 > arena.maxBytes or arena.liveBytes > arena.maxBytes - endPos64):
    return err(cowErr(cowFull, "volume full (ENOSPC)"))
  let totalLen = uint32(endPos64)
  let hdr = tryAllocHeader(totalLen)
  if hdr.isNil:
    return err(cowErr(cowFull, "cannot allocate patched block (" & $endPos64 & " bytes)"))
  hdr.len = totalLen
  hdr.logicalRefs = 1
  hdr.readerRefs = 0
  let dp = dataPtr(hdr)
  if delta.len > 0:
    copyMem(addr dp[int(offset)], unsafeAddr delta[0], delta.len)
  hdr.crc = crc32(dp, int(totalLen))

  let slotIdx = arena.assignSlotLocked(hdr)
  inc arena.liveBlocks
  arena.liveBytes += endPos64
  ok(
    BlockRef(
      volId: arena.volId,
      slot: slotIdx,
      gen: arena.slots[int(slotIdx)].gen,
      offset: 0'u32,
      len: totalLen,
    )
  )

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
  ## Releases a reader pin acquired by `pinReader` and reclaims if retired.
  if not hdr.isNil:
    dec hdr.readerRefs
    if hdr.logicalRefs <= 0 and hdr.readerRefs <= 0:
      arena.reclaimIfDead(slotIdx)

proc patchBlock*(
    arena: var BlockArena,
    oldSlot: uint32,
    offset: int64,
    delta: openArray[byte],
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

  # Fast path: sole unshared owner with sufficient capacity -> mutate in place!
  if oldHdr.logicalRefs == 1 and oldHdr.readerRefs == 0 and newLen64 <= uint64(oldHdr.cap):
    let growth = newLen64 - oldLen64
    if growth > 0'u64 and arena.maxBytes > 0'u64 and (growth > arena.maxBytes or arena.liveBytes > arena.maxBytes - growth):
      return err(cowErr(cowFull, "volume full (ENOSPC)"))
    let dp = dataPtr(oldHdr)
    let offInt = int(offset)
    if offInt > oldLen:
      zeroMem(addr dp[oldLen], offInt - oldLen)
    if delta.len > 0:
      copyMem(addr dp[offInt], unsafeAddr delta[0], delta.len)
    oldHdr.len = uint32(newLen64)
    arena.liveBytes += growth
    oldHdr.crc = crc32(dp, newLen)
    # Advance generation so pre-patch BlockRefs fail cleanly with cowStaleHandle!
    arena.slots[idx].gen = nextGen(arena.slots[idx].gen)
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
  if arena.maxBytes > 0'u64 and (newLen64 > arena.maxBytes or arena.liveBytes > arena.maxBytes - newLen64):
    return err(cowErr(cowFull, "volume full (ENOSPC)"))
  let newHdr = tryAllocHeader(uint32(newLen64))
  if newHdr.isNil:
    return err(cowErr(cowFull, "cannot allocate CoW patched block (" & $newLen64 & " bytes)"))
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

  let slotIdx = arena.assignSlotLocked(newHdr)
  inc arena.liveBlocks
  arena.liveBytes += newLen64
  inc arena.cowCopies
  let newRef = BlockRef(
    volId: arena.volId,
    slot: slotIdx,
    gen: arena.slots[int(slotIdx)].gen,
    offset: 0'u32,
    len: newHdr.len,
  )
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
  if hdr.len == 0'u32:
    hdr.crc = hdr.crc xor 1'u32
  else:
    let dp = dataPtr(hdr)
    let pos = int(h.offset)
    dp[pos] = dp[pos] xor 0x01'u8
  ok()
