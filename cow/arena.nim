## Thread-safe shared-heap Copy-on-Write block arena (`cow/arena.nim`).
##
## Physical block bytes live in `allocShared0` / `deallocShared` memory — never
## on a thread-local Nim GC heap — so a 20-byte `BlockRef` can be read zero-copy
## from any OS thread while writers mutate via Copy-on-Write.
##
## Each slot carries a monotonic generation counter (`gen`) and separates
## logical owners (`logicalRefs`: keys, snapshots, scratch pins) from in-flight
## zero-copy readers (`readerRefs`):
## * As soon as `logicalRefs == 0`, the slot is immediately retired (new reads
##   fail with `"stale block handle"`).
## * Physical memory is freed only when BOTH `logicalRefs == 0` AND
##   `readerRefs == 0`, so concurrent unlocked readers never see UAF.
## * `patchBlock` mutates in-place when `logicalRefs == 1 and readerRefs == 0`
##   and capacity suffices; otherwise it performs a Copy-on-Write clone.

{.push raises: [].}

import ./[crc32, types]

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
    slots*: seq[BlockSlot]
    freeSlots*: seq[uint32]
    maxBytes*: uint64
    liveBlocks*: int
    liveBytes*: uint64
    cowCopies*: uint64
    inPlacePatches*: uint64
    reclaimedBlocks*: uint64

template dataPtr*(hdr: ptr BlockHeader): ptr UncheckedArray[byte] =
  cast[ptr UncheckedArray[byte]](cast[uint](hdr) + uint(sizeof(BlockHeader)))

proc nextGen(g: uint64): uint64 {.inline.} =
  if g == high(uint64) or g == 0'u64:
    1'u64
  else:
    g + 1'u64

proc initArena*(volId: uint32, maxBytes: uint64 = 0'u64): BlockArena =
  BlockArena(volId: volId, maxBytes: maxBytes)

proc allocHeader(cap: uint32): ptr BlockHeader =
  let total = sizeof(BlockHeader) + int(cap)
  result = cast[ptr BlockHeader](allocShared0(total))
  result.cap = cap

proc freeHeader(hdr: ptr BlockHeader) {.inline.} =
  if not hdr.isNil:
    deallocShared(hdr)

proc reclaimIfDead(arena: var BlockArena, slotIdx: uint32) =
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

proc allocBlock*(
    arena: var BlockArena, data: openArray[byte]
): Result[BlockRef, CowError] =
  ## Allocates a new immutable shared-heap block with `logicalRefs = 1`.
  when sizeof(int) > 4:
    if data.len > int(high(uint32)):
      return err(cowErr(cowFull, "block exceeds maximum 4GB size"))
  let need = uint64(data.len)
  if arena.maxBytes > 0'u64 and arena.liveBytes + need > arena.maxBytes:
    return err(cowErr(cowFull, "volume full (ENOSPC)"))
  let hdr = allocHeader(uint32(data.len))
  hdr.len = uint32(data.len)
  hdr.logicalRefs = 1
  hdr.readerRefs = 0
  if data.len > 0:
    copyMem(dataPtr(hdr), unsafeAddr data[0], data.len)
  hdr.crc = crc32(data)

  var slotIdx: uint32
  if arena.freeSlots.len > 0:
    slotIdx = arena.freeSlots.pop()
    arena.slots[int(slotIdx)].hdr = hdr
    arena.slots[int(slotIdx)].retired = false
  else:
    slotIdx = uint32(arena.slots.len)
    arena.slots.add(BlockSlot(gen: 1'u64, retired: false, hdr: hdr))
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

proc retainSlot*(arena: var BlockArena, slotIdx: uint32) {.inline.} =
  let idx = int(slotIdx)
  if idx >= 0 and idx < arena.slots.len:
    let hdr = arena.slots[idx].hdr
    if not hdr.isNil:
      inc hdr.logicalRefs

proc releaseSlot*(arena: var BlockArena, slotIdx: uint32) =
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

proc resolveSlot*(arena: BlockArena, h: BlockRef): Result[ptr BlockHeader, CowError] =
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
): Result[tuple[hdr: ptr BlockHeader, slot: uint32, expectedCrc: uint32], CowError] =
  ## Validates `h` and pins `hdr.readerRefs` so the caller can read payload
  ## bytes zero-copy OUTSIDE the volume lock.
  let hdrRes = arena.resolveSlot(h)
  if hdrRes.isErr:
    return err(hdrRes.error)
  let hdr = hdrRes.value
  inc hdr.readerRefs
  ok((hdr, h.slot, hdr.crc))

proc unpinReader*(arena: var BlockArena, slotIdx: uint32, hdr: ptr BlockHeader) =
  ## Releases a reader pin acquired by `pinReader` and reclaims if retired.
  if not hdr.isNil:
    dec hdr.readerRefs
    if hdr.logicalRefs <= 0 and hdr.readerRefs <= 0:
      arena.reclaimIfDead(slotIdx)

proc patchBlock*(
    arena: var BlockArena,
    oldSlot: uint32,
    offset: int,
    delta: openArray[byte],
): Result[tuple[handle: BlockRef, mutatedInPlace: bool], CowError] =
  ## Copy-on-Write patch of `oldSlot` at `offset` with `delta`:
  ## * If `logicalRefs == 1`, `readerRefs == 0`, and `newLen <= cap`: mutates in
  ##   place with ZERO allocation.
  ## * Otherwise: allocates a fresh CoW block, copies unchanged bytes + `delta`,
  ##   releases 1 logical ref on `oldSlot`, and leaves snapshots/readers intact.
  if offset < 0:
    return err(cowErr(cowInvalidArg, "negative patch offset"))
  let idx = int(oldSlot)
  if idx < 0 or idx >= arena.slots.len or arena.slots[idx].hdr.isNil:
    return err(cowErr(cowIo, "cannot patch missing block"))
  let oldHdr = arena.slots[idx].hdr
  let oldLen = int(oldHdr.len)
  let endPos = offset + delta.len
  let newLen = max(oldLen, endPos)
  when sizeof(int) > 4:
    if newLen > int(high(uint32)):
      return err(cowErr(cowFull, "patched block exceeds maximum 4GB size"))

  # Fast path: sole unshared owner with sufficient capacity -> mutate in place!
  if oldHdr.logicalRefs == 1 and oldHdr.readerRefs == 0 and newLen <= int(oldHdr.cap):
    let growth = uint64(newLen - oldLen)
    if growth > 0'u64 and arena.maxBytes > 0'u64 and arena.liveBytes + growth > arena.maxBytes:
      return err(cowErr(cowFull, "volume full (ENOSPC)"))
    let dp = dataPtr(oldHdr)
    if offset > oldLen:
      zeroMem(addr dp[oldLen], offset - oldLen)
    if delta.len > 0:
      copyMem(addr dp[offset], unsafeAddr delta[0], delta.len)
    oldHdr.len = uint32(newLen)
    arena.liveBytes += growth
    oldHdr.crc = crc32(dp, newLen)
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
  let need = uint64(newLen)
  if arena.maxBytes > 0'u64 and arena.liveBytes + need > arena.maxBytes:
    return err(cowErr(cowFull, "volume full (ENOSPC)"))
  let newHdr = allocHeader(uint32(newLen))
  newHdr.len = uint32(newLen)
  newHdr.logicalRefs = 1
  newHdr.readerRefs = 0
  let dst = dataPtr(newHdr)
  let src = dataPtr(oldHdr)
  if oldLen > 0:
    copyMem(dst, src, oldLen)
  if delta.len > 0:
    copyMem(addr dst[offset], unsafeAddr delta[0], delta.len)
  newHdr.crc = crc32(dst, newLen)

  var slotIdx: uint32
  if arena.freeSlots.len > 0:
    slotIdx = arena.freeSlots.pop()
    arena.slots[int(slotIdx)].hdr = newHdr
    arena.slots[int(slotIdx)].retired = false
  else:
    slotIdx = uint32(arena.slots.len)
    arena.slots.add(BlockSlot(gen: 1'u64, retired: false, hdr: newHdr))
  inc arena.liveBlocks
  arena.liveBytes += need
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

proc injectBitRot*(arena: var BlockArena, h: BlockRef): Result[void, CowError] =
  ## Flips one bit in the stored block's payload without updating its CRC32
  ## (for testing deterministic bit-rot detection in DST).
  let hdrRes = arena.resolveSlot(h)
  if hdrRes.isErr:
    return err(hdrRes.error)
  let hdr = hdrRes.value
  if hdr.len == 0'u32:
    # For an empty block, corrupt the stored CRC directly so read check fails.
    hdr.crc = hdr.crc xor 1'u32
  else:
    let dp = dataPtr(hdr)
    let pos = int(h.offset)
    dp[pos] = dp[pos] xor 0x01'u8
  ok()

proc resetAll*(arena: var BlockArena) =
  ## Releases every logical owner in `arena` (used on `crash()` and `close()`),
  ## reclaiming immediately any block with no in-flight readers and bumping
  ## generations so all pre-reset `BlockRef` handles become stale.
  for i in 0 ..< arena.slots.len:
    let hdr = arena.slots[i].hdr
    if not hdr.isNil:
      hdr.logicalRefs = 0
      arena.slots[i].retired = true
      arena.reclaimIfDead(uint32(i))
