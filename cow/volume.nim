## `Volume` — Single-level Copy-on-Write persistent shared memory (`cow/volume.nim`).
##
## Unifies three concerns under one radical, bureaucratic OS primitive:
## 1. **Zero-copy shared memory** across programs and OS threads via 20-byte
##    generational POD `BlockRef` handles (backed by `allocShared` blocks).
## 2. **Copy-on-Write MVCC snapshots** (`SnapId`), O(1) `reflink` `clone`, and
##    copy-on-write `patch` (in-place when unshared, CoW clone when shared).
## 3. **`logkv`-style crash-durable persistence** via atomic CRC32-framed WAL
##    (`flush`), atomic compacted snapshots (`save`), clean garbage-tail
##    truncation, replication frame streaming (`exportFrames`/`applyFrames`),
##    and first-class deterministic `crash()` / bit-rot / `ENOSPC` fault hooks.

{.push raises: [].}

import std/[atomics, locks, os, sets, tables, typetraits]
import ./[arena, btree, crc32, fsops, types, wal]
import ./private/cmem

export types, btree, crc32

type
  LiveEntry = object
    slot: uint32
    version: uint64

  SnapEntryRef = object
    handle: BlockRef
    version: uint64

  SnapDataObj = object
    tree: BTree[string, SnapEntryRef]
    releasedByUser: bool
    activeCursors: int
    memRefs: Atomic[int]

  SnapData = ptr SnapDataObj

  VolumeState = object
    id: uint32
    dir: string
    dirLock: DirLock
    lock: Lock
    handleRefs: Atomic[int]
    closed: bool
    verifyOnRead: bool
    autoCompactWalBytes: int
    autoCompactWalRatio: int
    allowTruncateCorruptMidWal: bool
    hasWalFile: bool
    walFile: File
    arena: BlockArena
    entries: BTree[string, LiveEntry]
    snapshots: Table[uint64, SnapData]
    nextSnapId: uint64
    scratchSlots: HashSet[uint32]
    pendingOps: seq[WalOp]
    durableFrameSeq: uint64
    snapSize: int
    walSize: int
    snapBytes: seq[byte] # Only populated in RAM-only mode (`dir == ""`)
    walBytes: seq[byte]  # Only populated in RAM-only mode (`dir == ""`)
    bitRotDetected: uint64
    crashesSimulated: uint64

  Volume* = object
    ## Copyable, thread-safe handle to a shared persistent Copy-on-Write volume.
    raw: ptr VolumeState

# --- Process-global volume registry (zero-GC shared-heap array -> 100% gcsafe) -

type VolRegSlot = object
  id: uint32
  raw: ptr VolumeState

var
  gRegLock: Lock
  gNextVolId: Atomic[uint32]
  gVolData: ptr UncheckedArray[VolRegSlot]
  gVolLen: int
  gVolCap: int

initLock(gRegLock)

proc allocVolId(): uint32 {.gcsafe.} =
  var id = gNextVolId.fetchAdd(1'u32, moRelaxed) + 1'u32
  if id == 0'u32:
    id = gNextVolId.fetchAdd(1'u32, moRelaxed) + 1'u32
  id

proc registerVolume(id: uint32, raw: ptr VolumeState) {.gcsafe.} =
  withLock gRegLock:
    if gVolLen == gVolCap:
      let newCap = if gVolCap == 0: 16 else: gVolCap * 2
      let next = cast[ptr UncheckedArray[VolRegSlot]](
        allocShared0(newCap * sizeof(VolRegSlot))
      )
      if gVolLen > 0:
        copyMem(next, gVolData, gVolLen * sizeof(VolRegSlot))
      if not gVolData.isNil:
        deallocShared(gVolData)
      gVolData = next
      gVolCap = newCap
    gVolData[gVolLen] = VolRegSlot(id: id, raw: raw)
    inc gVolLen

proc unregisterVolume(id: uint32) {.gcsafe.} =
  withLock gRegLock:
    for i in 0 ..< gVolLen:
      if gVolData[i].id == id:
        gVolData[i] = gVolData[gVolLen - 1]
        dec gVolLen
        return

proc closeWalHandleLocked(st: ptr VolumeState) =
  if st.hasWalFile:
    try:
      st.walFile.flushFile()
      st.walFile.close()
    except CatchableError:
      discard
    st.hasWalFile = false

proc retainSnapMem(sd: SnapData) {.inline.} =
  if not sd.isNil:
    discard sd.memRefs.fetchAdd(1, moRelaxed)

proc releaseSnapMem(sd: SnapData) {.gcsafe.} =
  if not sd.isNil:
    if sd.memRefs.fetchSub(1, moAcquireRelease) == 1:
      {.cast(gcsafe).}:
        `=destroy`(sd[])
      deallocShared(sd)

proc clearSnapshotsLocked(st: ptr VolumeState) =
  for sd in st.snapshots.values:
    releaseSnapMem(sd)
  st.snapshots.clear()

proc destroyState(raw: ptr VolumeState) {.gcsafe.} =
  if raw.isNil:
    return
  unregisterVolume(raw.id)
  withLock raw.lock:
    raw.closed = true
    closeWalHandleLocked(raw)
    releaseDirLock(raw.dirLock)
    raw.entries.clear()
    clearSnapshotsLocked(raw)
    raw.scratchSlots.clear()
    raw.pendingOps.setLen(0)
    raw.arena.resetAll()
  deinitLock(raw.lock)
  `=destroy`(raw[])
  deallocShared(raw)

proc `=destroy`*(v: Volume) =
  if not v.raw.isNil:
    if v.raw.handleRefs.fetchSub(1, moAcquireRelease) == 1:
      destroyState(v.raw)

proc `=copy`*(dest: var Volume, src: Volume) =
  if dest.raw == src.raw:
    return
  if not src.raw.isNil:
    discard src.raw.handleRefs.fetchAdd(1, moRelaxed)
  if not dest.raw.isNil:
    if dest.raw.handleRefs.fetchSub(1, moAcquireRelease) == 1:
      destroyState(dest.raw)
  dest.raw = src.raw

proc `=dup`*(src: Volume): Volume =
  if not src.raw.isNil:
    discard src.raw.handleRefs.fetchAdd(1, moRelaxed)
  result.raw = src.raw

func isNil*(v: Volume): bool {.inline.} =
  v.raw.isNil

func id*(v: Volume): uint32 {.inline.} =
  if v.raw.isNil: 0'u32 else: v.raw.id

proc volumeById*(volId: uint32): Result[Volume, CowError] {.gcsafe.} =
  ## Looks up an open `Volume` by its numeric `volId` (thread-safe & gcsafe).
  ## Uses a CAS loop on `handleRefs > 0` so a volume whose last reference just
  ## dropped to 0 can never be resurrected into a use-after-free.
  if volId == 0'u32:
    return err(cowErr(cowInvalidArg, "invalid volume id 0"))
  withLock gRegLock:
    for i in 0 ..< gVolLen:
      if gVolData[i].id == volId:
        let r = gVolData[i].raw
        var cur = r.handleRefs.load(moAcquire)
        while cur > 0:
          if r.handleRefs.compareExchange(cur, cur + 1, moAcquireRelease, moAcquire):
            return ok(Volume(raw: r))
        return err(cowErr(cowIo, "volume #" & $volId & " is closing"))
  err(cowErr(cowIo, "volume #" & $volId & " is not open"))

# --- Disk I/O helpers (isolated, `{.raises: [].}`) ---------------------------

proc snapPath(dir: string): string {.inline.} =
  dir / "snapshot.cow"

proc snapTmpPath(dir: string): string {.inline.} =
  dir / "snapshot.cow.tmp"

proc walPath(dir: string): string {.inline.} =
  dir / "wal.cow"

proc appendWalFrameDiskLocked(
    st: ptr VolumeState, frame: openArray[byte], sync: bool
): Result[void, CowError] =
  let path = walPath(st.dir)
  var createdNew = false
  if not st.hasWalFile:
    createdNew = not fileExists(path)
    try:
      st.walFile = open(path, fmAppend)
      st.hasWalFile = true
    except CatchableError as e:
      return err(cowErr(cowIo, "cannot open WAL `" & path & "` for append: " & e.msg))
  try:
    if frame.len > 0:
      let written = st.walFile.writeBuffer(unsafeAddr frame[0], frame.len)
      if written != frame.len:
        closeWalHandleLocked(st)
        return err(cowErr(cowIo, "short append to `" & path & "`"))
    if sync:
      let sr = syncFileHandle(st.walFile)
      if sr.isErr:
        closeWalHandleLocked(st)
        return err(cowErr(cowIo, "WAL sync failed: " & $sr.error))
      if createdNew:
        let dr = fsyncDir(st.dir)
        if dr.isErr:
          return err(cowErr(cowIo, "WAL dir fsync failed: " & $dr.error))
    else:
      st.walFile.flushFile()
    ok()
  except CatchableError as e:
    closeWalHandleLocked(st)
    err(cowErr(cowIo, "cannot append to `" & path & "`: " & e.msg))

# --- Internal locked operations (caller holds `st.lock`) ---------------------

proc makeHandle(st: ptr VolumeState, slot: uint32): BlockRef {.inline.} =
  let sl = st.arena.slots[int(slot)]
  BlockRef(
    volId: st.id,
    slot: slot,
    gen: sl.gen,
    offset: 0'u32,
    len: sl.hdr.len,
  )

proc applyOpLocked(st: ptr VolumeState, op: WalOp): Result[BlockRef, CowError] =
  case op.kind
  of CowOpKind.Put:
    let hRes = st.arena.allocBlock(op.data)
    if hRes.isErr:
      return err(hRes.error)
    let h = hRes.value
    var ver = 1'u64
    if op.key in st.entries:
      let old = st.entries.getOrDefault(op.key)
      ver = old.version + 1'u64
      st.arena.releaseSlot(old.slot)
    st.entries[op.key] = LiveEntry(slot: h.slot, version: ver)
    ok(h)
  of CowOpKind.Patch:
    if op.key notin st.entries:
      let hRes = st.arena.allocZeroPaddedBlock(op.offset, op.data)
      if hRes.isErr:
        return err(hRes.error)
      let h = hRes.value
      st.entries[op.key] = LiveEntry(slot: h.slot, version: 1'u64)
      return ok(h)
    let old = st.entries.getOrDefault(op.key)
    let pRes = st.arena.patchBlock(old.slot, op.offset, op.data)
    if pRes.isErr:
      return err(pRes.error)
    let newH = pRes.value.handle
    st.entries[op.key] = LiveEntry(slot: newH.slot, version: old.version + 1'u64)
    ok(newH)
  of CowOpKind.Del:
    var old: LiveEntry
    if st.entries.del(op.key, old):
      st.arena.releaseSlot(old.slot)
    ok(BlockRef())
  of CowOpKind.DelRange:
    let hasStop = op.offset != 0'i64
    let stopKey = if hasStop: cowString(op.data) else: ""
    let victims = st.entries.scanRange(
      hasStart = true,
      startKey = op.key,
      hasStop = hasStop,
      stopKey = stopKey,
      reverse = false,
    )
    for item in victims:
      var old: LiveEntry
      if st.entries.del(item[0], old):
        st.arena.releaseSlot(old.slot)
    ok(BlockRef())
  of CowOpKind.Clone:
    let dstKey = cowString(op.data)
    if op.key notin st.entries:
      return err(cowErr(cowNotFound, "source key not found"))
    let srcEnt = st.entries.getOrDefault(op.key)
    st.arena.retainSlot(srcEnt.slot)
    var ver = 1'u64
    if dstKey in st.entries:
      let old = st.entries.getOrDefault(dstKey)
      ver = old.version + 1'u64
      st.arena.releaseSlot(old.slot)
    st.entries[dstKey] = LiveEntry(slot: srcEnt.slot, version: ver)
    ok(makeHandle(st, srcEnt.slot))

proc recoverFromBuffersLocked(
    st: ptr VolumeState,
    snapBuf: openArray[byte],
    walBuf: var seq[byte],
): Result[tuple[recoveredSeq: uint64, truncatedTail: bool], CowError] =
  ## Rebuilds `st.entries` + `st.arena` cleanly from `snapBuf` + `walBuf`.
  st.entries.clear()
  clearSnapshotsLocked(st)
  st.scratchSlots.clear()
  st.pendingOps.setLen(0)
  st.arena.resetAll()
  st.durableFrameSeq = 0'u64
  st.snapSize = snapBuf.len

  if snapBuf.len > 0:
    let snapRes = decodeSnapshot(snapBuf)
    if snapRes.isErr:
      return err(cowErr(snapRes.error.kind, "failed to load snapshot: " & $snapRes.error))
    let dec = snapRes.value
    st.durableFrameSeq = dec.lastFrameSeq
    var blockSlots = newSeqOfCap[uint32](dec.blocks.len)
    var blockUsed = newSeq[bool](dec.blocks.len)
    for b in dec.blocks:
      let hRes = st.arena.allocBlock(b)
      if hRes.isErr:
        return err(cowErr(hRes.error.kind, "failed to load snapshot block: " & $hRes.error))
      blockSlots.add(hRes.value.slot)
    for e in dec.entries:
      let bi = int(e.blockIdx)
      let sl = blockSlots[bi]
      if blockUsed[bi]:
        st.arena.retainSlot(sl)
      else:
        blockUsed[bi] = true
      st.entries[e.key] = LiveEntry(slot: sl, version: e.version)
    for bi in 0 ..< blockSlots.len:
      if not blockUsed[bi]:
        st.arena.releaseSlot(blockSlots[bi])

  var truncated = false
  if walBuf.len > 0:
    let decoded = decodeWalFrames(walBuf, sinceSeq = st.durableFrameSeq)
    if decoded.corruptMiddle and not st.allowTruncateCorruptMidWal:
      return err(cowErr(cowCorrupt,
        "corrupted WAL frame detected in middle of WAL at byte " &
        $decoded.validBytes & " (refusing to silently discard later frames)"
      ))
    truncated = decoded.truncatedTail
    if truncated:
      walBuf.setLen(decoded.validBytes)
    for frame in decoded.frames:
      for op in frame.ops:
        let r = applyOpLocked(st, op)
        if r.isErr:
          return err(cowErr(cowIo, "failed replaying WAL frame #" & $frame.seqNo & ": " & $r.error))
      if frame.seqNo > st.durableFrameSeq:
        st.durableFrameSeq = frame.seqNo

  st.walSize = walBuf.len
  if truncated and st.dir.len > 0:
    # Shrink torn trailing bytes in place via ftruncate (never O_TRUNC valid prefix!).
    closeWalHandleLocked(st)
    let w = truncateFileInPlace(walPath(st.dir), int64(walBuf.len), sync = true)
    if w.isErr:
      return err(w.error)

  ok((st.durableFrameSeq, truncated))

proc saveLocked(st: ptr VolumeState): Result[uint64, CowError] =
  if st.pendingOps.len > 0:
    inc st.durableFrameSeq
    st.pendingOps.setLen(0)
  var snapBlocks = newSeqOfCap[seq[byte]](st.arena.liveBlocks)
  var slotToBlock = initTable[uint32, uint32]()
  var snapEntries = newSeqOfCap[SnapEntry](st.entries.len)
  for k, ent in st.entries.pairs:
    var bIdx: uint32
    if ent.slot in slotToBlock:
      bIdx = slotToBlock.getOrDefault(ent.slot)
    else:
      bIdx = uint32(snapBlocks.len)
      slotToBlock[ent.slot] = bIdx
      let hdr = st.arena.slots[int(ent.slot)].hdr
      var data = newSeq[byte](int(hdr.len))
      if hdr.len > 0'u32:
        copyMem(addr data[0], dataPtr(hdr), int(hdr.len))
      snapBlocks.add(data)
    snapEntries.add(SnapEntry(key: k, version: ent.version, blockIdx: bIdx))
  let encRes = encodeSnapshot(st.durableFrameSeq, snapBlocks, snapEntries)
  if encRes.isErr:
    return err(encRes.error)
  let encoded = encRes.value
  if st.dir.len > 0:
    # 1. Atomically write snapshot.cow.tmp -> fsync -> rename -> fsync(dirfd)
    let w = atomicWriteFile(
      snapTmpPath(st.dir), snapPath(st.dir), encoded, sync = true
    )
    if w.isErr:
      return err(w.error)
    # 2. Only AFTER snapshot rename is durable in the directory, truncate wal.cow!
    closeWalHandleLocked(st)
    if fileExists(walPath(st.dir)):
      let tw = truncateFileInPlace(walPath(st.dir), 0'i64, sync = true)
      if tw.isErr:
        return err(tw.error)
    st.snapBytes.setLen(0)
    st.walBytes.setLen(0)
  else:
    st.snapBytes = encoded
    st.walBytes.setLen(0)
  st.snapSize = encoded.len
  st.walSize = 0
  ok(st.durableFrameSeq)

proc shouldAutoCompactLocked(st: ptr VolumeState): bool {.inline.} =
  if st.autoCompactWalBytes <= 0:
    return false
  let ratioFloor =
    if st.autoCompactWalRatio > 0:
      int(min(st.arena.liveBytes * uint64(st.autoCompactWalRatio), uint64(high(int))))
    else:
      0
  let threshold = max(st.autoCompactWalBytes, ratioFloor)
  st.walSize >= threshold

proc flushLocked(st: ptr VolumeState, sync: bool): Result[uint64, CowError] =
  if st.pendingOps.len == 0:
    return ok(st.durableFrameSeq)
  let nextSeq = st.durableFrameSeq + 1'u64
  let frameRes = encodeWalFrame(nextSeq, st.pendingOps)
  if frameRes.isErr:
    return err(frameRes.error)
  let frame = frameRes.value
  if st.dir.len > 0:
    let a = appendWalFrameDiskLocked(st, frame, sync = sync)
    if a.isErr:
      return err(a.error)
  else:
    let oldLen = st.walBytes.len
    st.walBytes.setLen(oldLen + frame.len)
    copyMem(addr st.walBytes[oldLen], unsafeAddr frame[0], frame.len)
  st.walSize += frame.len
  st.durableFrameSeq = nextSeq
  st.pendingOps.setLen(0)
  if shouldAutoCompactLocked(st):
    let sRes = saveLocked(st)
    if sRes.isErr:
      return err(sRes.error)
  ok(nextSeq)

# --- Public constructors & lifecycle -----------------------------------------

proc openVolume*(
    dir = "",
    maxBytes: uint64 = 0'u64,
    verifyOnRead = true,
    createDir = true,
    deleteData = false,
    autoCompactWalBytes = 0,
    autoCompactWalRatio = 2,
    allowTruncateCorruptMidWal = false,
): Result[Volume, CowError] =
  ## Opens a persistent Copy-on-Write shared memory volume.
  ## * `dir = ""`: RAM-backed persistent volume (uses identical CRC32 WAL &
  ##   snapshot framing in memory — ideal for zero-copy IPC, cross-thread
  ##   sharing, replication, and deterministic simulation testing).
  ## * `dir = "/path/to/dir"`: directory-backed `logkv`-style durable volume
  ##   protected by an exclusive OS directory lock (`<dir>/.lock`), persisting
  ##   `snapshot.cow` + `wal.cow` with `fsync(dirfd)` and in-place `ftruncate`
  ##   torn-tail recovery (does NOT mirror snapshot/WAL files in RAM).
  ## * `autoCompactWalBytes > 0`: automatically runs `save()` after `flush()`
  ##   whenever `walBytes >= max(autoCompactWalBytes, liveBytes * autoCompactWalRatio)`
  ##   so both WAL size and snapshot write amplification stay bounded.
  var dirLock: DirLock
  if dir.len > 0:
    try:
      if deleteData and dirExists(dir):
        removeDir(dir)
      if not dirExists(dir):
        if createDir:
          os.createDir(dir)
        else:
          return err(cowErr(cowNotFound, "volume directory does not exist: `" & dir & "`"))
    except Exception as e:
      return err(cowErr(cowIo, "cannot prepare volume directory `" & dir & "`: " & e.msg))
    let lkRes = acquireDirLock(dir)
    if lkRes.isErr:
      return err(lkRes.error)
    dirLock = lkRes.value

  let volId = allocVolId()
  let raw = createShared(VolumeState)
  raw.id = volId
  raw.dir = dir
  raw.dirLock = dirLock
  raw.verifyOnRead = verifyOnRead
  raw.autoCompactWalBytes = max(0, autoCompactWalBytes)
  raw.autoCompactWalRatio = max(0, autoCompactWalRatio)
  raw.allowTruncateCorruptMidWal = allowTruncateCorruptMidWal
  raw.arena = initArena(volId, maxBytes = maxBytes)
  raw.entries = initBTree[string, LiveEntry]()
  raw.handleRefs.store(1, moRelaxed)
  initLock(raw.lock)

  if dir.len > 0:
    # Clean up any leftover `.tmp` snapshot from a prior crash.
    try:
      if fileExists(snapTmpPath(dir)):
        removeFile(snapTmpPath(dir))
    except Exception:
      discard
    let sRes = readAllBytes(snapPath(dir))
    if sRes.isErr:
      destroyState(raw)
      return err(sRes.error)
    let wRes = readAllBytes(walPath(dir))
    if wRes.isErr:
      destroyState(raw)
      return err(wRes.error)
    var walBuf = wRes.value
    var recErr: CowError
    var hasRecErr = false
    withLock raw.lock:
      let rec = recoverFromBuffersLocked(raw, sRes.value, walBuf)
      if rec.isErr:
        recErr = rec.error
        hasRecErr = true
    if hasRecErr:
      destroyState(raw)
      return err(recErr)

  registerVolume(volId, raw)
  ok(Volume(raw: raw))

proc close*(v: Volume, flushFirst = false) =
  ## Closes `v`, optionally flushing buffered writes first, releases the
  ## directory lock and WAL handle, unregisters `v.id`, and releases all arena
  ## blocks and snapshots. Safe to call more than once.
  if v.raw.isNil:
    return
  unregisterVolume(v.raw.id)
  withLock v.raw.lock:
    if v.raw.closed:
      return
    if flushFirst:
      discard flushLocked(v.raw, sync = true)
    v.raw.closed = true
    closeWalHandleLocked(v.raw)
    releaseDirLock(v.raw.dirLock)
    v.raw.entries.clear()
    clearSnapshotsLocked(v.raw)
    v.raw.scratchSlots.clear()
    v.raw.pendingOps.setLen(0)
    v.raw.arena.resetAll()

proc stats*(v: Volume): CowStats =
  ## Returns a deterministic snapshot of volume accounting metrics.
  if v.raw.isNil:
    return
  withLock v.raw.lock:
    result = CowStats(
      liveKeys: v.raw.entries.len,
      liveBlocks: v.raw.arena.liveBlocks,
      liveBytes: v.raw.arena.liveBytes,
      liveSnapshots: v.raw.snapshots.len,
      pinnedScratch: v.raw.scratchSlots.len,
      pendingOps: v.raw.pendingOps.len,
      durableFrameSeq: v.raw.durableFrameSeq,
      walBytes: v.raw.walSize,
      snapshotBytes: v.raw.snapSize,
      cowCopies: v.raw.arena.cowCopies,
      inPlacePatches: v.raw.arena.inPlacePatches,
      reclaimedBlocks: v.raw.arena.reclaimedBlocks,
      bitRotDetected: v.raw.bitRotDetected,
      crashesSimulated: v.raw.crashesSimulated,
    )

# --- Core KV / Block Mutations (buffered until `flush()` / `save()`) ---------

proc putEx*(
    v: Volume, key: string, data: openArray[byte]
): Result[tuple[handle: BlockRef, replaced: bool], CowError] =
  ## Stores `data` under binary `key`, returning both the new `BlockRef` and
  ## whether an existing key was overwritten (`replaced`).
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    let existed = key in v.raw.entries
    let op = WalOp(kind: CowOpKind.Put, key: key, data: @data)
    let r = applyOpLocked(v.raw, op)
    if r.isErr:
      return err(r.error)
    v.raw.pendingOps.add(op)
    return ok((r.value, existed))

proc put*(v: Volume, key: string, data: openArray[byte]): Result[BlockRef, CowError] =
  ## Stores `data` under binary `key` (copy-on-write; old snapshots stay frozen)
  ## and buffers a `Put` op for the next `flush()`.
  let r = v.putEx(key, data)
  if r.isErr:
    return err(r.error)
  ok(r.value.handle)

proc put*(v: Volume, key: uint64, data: openArray[byte]): Result[BlockRef, CowError] =
  v.put(cowKey(key), data)

proc put*(v: Volume, key: string, text: string): Result[BlockRef, CowError] =
  v.put(key, cowBytes(text))

proc put*(v: Volume, key: uint64, text: string): Result[BlockRef, CowError] =
  v.put(cowKey(key), cowBytes(text))

proc putVal*[T](v: Volume, key: string, val: T): Result[BlockRef, CowError] =
  ## Stores a POD value (`supportsCopyMem(T)`) directly as raw binary bytes.
  static:
    doAssert supportsCopyMem(T), "`putVal` requires a POD type (`supportsCopyMem`)"
  var buf = newSeq[byte](sizeof(T))
  when sizeof(T) > 0:
    copyMem(addr buf[0], unsafeAddr val, sizeof(T))
  v.put(key, buf)

proc putVal*[T](v: Volume, key: uint64, val: T): Result[BlockRef, CowError] =
  v.putVal(cowKey(key), val)

proc putIfVersion*(
    v: Volume, key: string, expectedVersion: uint64, data: openArray[byte]
): Result[EntryMeta, CowError] =
  ## Optimistic Compare-And-Swap write: succeeds only if `key`'s current version
  ## equals `expectedVersion` (use `0` for create-if-absent).
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    let curVer =
      if key in v.raw.entries: v.raw.entries.getOrDefault(key).version
      else: 0'u64
    if curVer != expectedVersion:
      return err(cowErr(cowVersionMismatch,
        "version conflict: expected " & $expectedVersion & ", actual " & $curVer
      ))
    let op = WalOp(kind: CowOpKind.Put, key: key, data: @data)
    let r = applyOpLocked(v.raw, op)
    if r.isErr:
      return err(r.error)
    v.raw.pendingOps.add(op)
    let ent = v.raw.entries.getOrDefault(key)
    let hdr = v.raw.arena.slots[int(ent.slot)].hdr
    return ok(EntryMeta(handle: r.value, version: ent.version, size: hdr.len, crc: hdr.crc))

proc putIfVersion*(
    v: Volume, key: uint64, expectedVersion: uint64, data: openArray[byte]
): Result[EntryMeta, CowError] =
  v.putIfVersion(cowKey(key), expectedVersion, data)

proc patch*(
    v: Volume, key: string, offset: int, delta: openArray[byte]
): Result[BlockRef, CowError] =
  ## Copy-on-Write partial update at `offset`:
  ## * Mutates in place with zero allocation when unshared.
  ## * Clones a new block automatically when shared by a snapshot, clone, or
  ##   concurrent reader.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  if offset < 0:
    return err(cowErr(cowInvalidArg, "negative patch offset"))
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    let op = WalOp(kind: CowOpKind.Patch, key: key, offset: int64(offset), data: @delta)
    let r = applyOpLocked(v.raw, op)
    if r.isErr:
      return err(r.error)
    v.raw.pendingOps.add(op)
    return ok(r.value)

proc patch*(
    v: Volume, key: uint64, offset: int, delta: openArray[byte]
): Result[BlockRef, CowError] =
  v.patch(cowKey(key), offset, delta)

proc clone*(v: Volume, srcKey, dstKey: string): Result[BlockRef, CowError] =
  ## O(1) Copy-on-Write `reflink` clone (`cp --reflink=always`): `dstKey` shares
  ## the exact same physical block as `srcKey` until either key is mutated.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    if srcKey notin v.raw.entries:
      return err(cowErr(cowNotFound, "source key not found"))
    let srcEnt = v.raw.entries.getOrDefault(srcKey)
    let hdr = v.raw.arena.slots[int(srcEnt.slot)].hdr
    # Record a Put WAL op with the block's bytes so WAL replay reproduces dstKey.
    var copyData = newSeq[byte](int(hdr.len))
    if hdr.len > 0'u32:
      copyMem(addr copyData[0], dataPtr(hdr), int(hdr.len))
    v.raw.arena.retainSlot(srcEnt.slot)
    var ver = 1'u64
    if dstKey in v.raw.entries:
      let old = v.raw.entries.getOrDefault(dstKey)
      ver = old.version + 1'u64
      v.raw.arena.releaseSlot(old.slot)
    v.raw.entries[dstKey] = LiveEntry(slot: srcEnt.slot, version: ver)
    v.raw.pendingOps.add(WalOp(kind: CowOpKind.Put, key: dstKey, data: copyData))
    return ok(makeHandle(v.raw, srcEnt.slot))

proc clone*(v: Volume, srcKey, dstKey: uint64): Result[BlockRef, CowError] =
  v.clone(cowKey(srcKey), cowKey(dstKey))

proc del*(v: Volume, key: string): Result[bool, CowError] =
  ## Deletes `key` from the live map. Any snapshot referencing its block keeps
  ## the block pinned until that snapshot is released.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    let existed = key in v.raw.entries
    if existed:
      let op = WalOp(kind: CowOpKind.Del, key: key)
      discard applyOpLocked(v.raw, op)
      v.raw.pendingOps.add(op)
    return ok(existed)

proc del*(v: Volume, key: uint64): Result[bool, CowError] =
  v.del(cowKey(key))

proc delRange*(
    v: Volume, startKey: string, stopKey = "", hasStop = true
): Result[int, CowError] =
  ## Deletes all keys in half-open byte range `[startKey, stopKey)` (or
  ## `[startKey, +inf)` when `hasStop == false`), returning the number of keys
  ## removed, and buffers one atomic `DelRange` WAL op.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    let count = v.raw.entries.countRange(
      hasStart = true, startKey = startKey, hasStop = hasStop, stopKey = stopKey
    )
    if count > 0:
      let op = WalOp(
        kind: CowOpKind.DelRange,
        key: startKey,
        offset: if hasStop: 1'i64 else: 0'i64,
        data: if hasStop: cowBytes(stopKey) else: @[],
      )
      discard applyOpLocked(v.raw, op)
      v.raw.pendingOps.add(op)
    return ok(count)

proc delPrefix*(v: Volume, prefix: string): Result[int, CowError] =
  ## Deletes all keys starting with binary `prefix`, returning how many were removed.
  let (hasStop, stopKey) = prefixStop(prefix)
  v.delRange(prefix, stopKey, hasStop = hasStop)

proc commit*(
    v: Volume, batch: WriteBatch, flushNow = false, sync = true
): Result[void, CowError] =
  ## Applies every op in `batch` atomically under the volume lock (pre-checking
  ## quota so an `ENOSPC` fails cleanly without partial state mutation).
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  if batch.ops.len == 0:
    return ok()
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    if v.raw.arena.maxBytes > 0'u64:
      var addBytes = 0'u64
      for op in batch.ops:
        if op.kind == CowOpKind.Put:
          addBytes += uint64(op.data.len)
        elif op.kind == CowOpKind.Patch:
          let baseLen =
            if op.key in v.raw.entries:
              uint64(v.raw.arena.slots[int(v.raw.entries.getOrDefault(op.key).slot)].hdr.len)
            else:
              0'u64
          addBytes += max(baseLen, uint64(op.offset) + uint64(op.data.len))
      if v.raw.arena.liveBytes + addBytes > v.raw.arena.maxBytes:
        return err(cowErr(cowFull, "volume full (ENOSPC)"))
    if flushNow:
      # Write-before-apply: persist the WAL frame BEFORE mutating live RAM so
      # a disk ENOSPC/EIO error leaves RAM and disk 100% consistent!
      let nextSeq = v.raw.durableFrameSeq + 1'u64
      var combinedOps = newSeqOfCap[WalOp](v.raw.pendingOps.len + batch.ops.len)
      for op in v.raw.pendingOps:
        combinedOps.add(op)
      for op in batch.ops:
        combinedOps.add(op)
      let frameRes = encodeWalFrame(nextSeq, combinedOps)
      if frameRes.isErr:
        return err(frameRes.error)
      let frame = frameRes.value
      if v.raw.dir.len > 0:
        let a = appendWalFrameDiskLocked(v.raw, frame, sync = sync)
        if a.isErr:
          return err(a.error)
      else:
        let oldLen = v.raw.walBytes.len
        v.raw.walBytes.setLen(oldLen + frame.len)
        copyMem(addr v.raw.walBytes[oldLen], unsafeAddr frame[0], frame.len)
      v.raw.walSize += frame.len
      v.raw.durableFrameSeq = nextSeq
      v.raw.pendingOps.setLen(0)
      for op in batch.ops:
        let r = applyOpLocked(v.raw, op)
        if r.isErr:
          return err(r.error)
      if shouldAutoCompactLocked(v.raw):
        let sRes = saveLocked(v.raw)
        if sRes.isErr:
          return err(sRes.error)
      return ok()
    for op in batch.ops:
      let r = applyOpLocked(v.raw, op)
      if r.isErr:
        return err(r.error)
      v.raw.pendingOps.add(op)
    return ok()

# --- Volatile-to-Durable Promotion (zero-copy ingress -> storage) ------------

proc alloc*(v: Volume, data: openArray[byte]): Result[BlockRef, CowError] =
  ## Allocates an anonymous volatile CoW block (never touches the WAL until
  ## promoted via `link()`). Free it with `release()` if not promoted.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    let hRes = v.raw.arena.allocBlock(data)
    if hRes.isErr:
      return err(hRes.error)
    v.raw.scratchSlots.incl(hRes.value.slot)
    return ok(hRes.value)

proc alloc*(v: Volume, text: string): Result[BlockRef, CowError] =
  v.alloc(cowBytes(text))

proc link*(v: Volume, h: BlockRef, key: string): Result[EntryMeta, CowError] =
  ## Promotes a volatile `alloc()`ed block `h` into the persistent KV map under
  ## `key` with ZERO byte copy in RAM, releasing the scratch pin and queueing
  ## a WAL `Put` for the next `flush()`.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    let hdrRes = v.raw.arena.resolveSlot(h)
    if hdrRes.isErr:
      return err(hdrRes.error)
    if h.offset != 0'u32 or h.len != hdrRes.value.len:
      return err(cowErr(cowInvalidArg, "cannot link a sub-slice; link the full BlockRef"))
    let hdr = hdrRes.value
    var walData = newSeq[byte](int(hdr.len))
    if hdr.len > 0'u32:
      copyMem(addr walData[0], dataPtr(hdr), int(hdr.len))
    # Transfer ownership from scratch pin if present; otherwise retain 1 new ref.
    if h.slot in v.raw.scratchSlots:
      v.raw.scratchSlots.excl(h.slot)
    else:
      v.raw.arena.retainSlot(h.slot)
    var ver = 1'u64
    if key in v.raw.entries:
      let old = v.raw.entries.getOrDefault(key)
      ver = old.version + 1'u64
      v.raw.arena.releaseSlot(old.slot)
    v.raw.entries[key] = LiveEntry(slot: h.slot, version: ver)
    v.raw.pendingOps.add(WalOp(kind: CowOpKind.Put, key: key, data: walData))
    return ok(EntryMeta(handle: h, version: ver, size: hdr.len, crc: hdr.crc))

proc link*(v: Volume, h: BlockRef, key: uint64): Result[EntryMeta, CowError] =
  v.link(h, cowKey(key))

proc release*(v: Volume, h: BlockRef): Result[void, CowError] =
  ## Releases an unlinked volatile scratch block allocated by `alloc()`.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    let hdrRes = v.raw.arena.resolveSlot(h)
    if hdrRes.isErr:
      return err(hdrRes.error)
    if h.slot notin v.raw.scratchSlots:
      return err(cowErr(cowStaleHandle, "block handle is not an active scratch allocation"))
    v.raw.scratchSlots.excl(h.slot)
    v.raw.arena.releaseSlot(h.slot)
    return ok()

# --- Lookups, MVCC Snapshots, and Unlocked Zero-Copy Reads -------------------

proc exists*(v: Volume, key: string): bool =
  if v.raw.isNil:
    return false
  withLock v.raw.lock:
    return not v.raw.closed and key in v.raw.entries

proc exists*(v: Volume, key: uint64): bool =
  v.exists(cowKey(key))

proc keys*(v: Volume): seq[string] =
  ## Returns all live keys in lexicographic binary byte order.
  if v.raw.isNil:
    return
  withLock v.raw.lock:
    if v.raw.closed:
      return
    for k in v.raw.entries.keys:
      result.add(k)

proc scanRange*(
    v: Volume,
    startKey = "",
    stopKey = "",
    hasStart = false,
    hasStop = false,
    reverse = false,
    limit = 0,
): Result[seq[tuple[key: string, handle: BlockRef]], CowError] =
  ## Returns `(key, BlockRef)` pairs in half-open byte range `[startKey, stopKey)`
  ## in ascending (`reverse = false`) or descending (`reverse = true`) order.
  ## Set `hasStart = true` / `hasStop = true` to enable bounds, or use
  ## `scanBetween(startKey, stopKey)` / `scanPrefix(prefix)` for bounded ranges.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    let rawItems = v.raw.entries.scanRange(
      hasStart = hasStart,
      startKey = startKey,
      hasStop = hasStop,
      stopKey = stopKey,
      reverse = reverse,
      limit = limit,
    )
    var outItems = newSeqOfCap[tuple[key: string, handle: BlockRef]](rawItems.len)
    for item in rawItems:
      outItems.add((item[0], makeHandle(v.raw, item[1].slot)))
    return ok(outItems)

proc scanBetween*(
    v: Volume,
    startKey, stopKey: string,
    reverse = false,
    limit = 0,
): Result[seq[tuple[key: string, handle: BlockRef]], CowError] =
  ## Returns `(key, BlockRef)` pairs in bounded half-open byte range `[startKey, stopKey)`.
  v.scanRange(
    startKey = startKey,
    stopKey = stopKey,
    hasStart = true,
    hasStop = true,
    reverse = reverse,
    limit = limit,
  )

proc scanPrefix*(
    v: Volume, prefix: string, reverse = false, limit = 0
): Result[seq[tuple[key: string, handle: BlockRef]], CowError] =
  ## Returns all `(key, BlockRef)` pairs starting with binary `prefix` in
  ## ascending or descending byte order.
  let (hasStop, stopKey) = prefixStop(prefix)
  v.scanRange(
    startKey = prefix,
    stopKey = stopKey,
    hasStart = prefix.len > 0,
    hasStop = hasStop,
    reverse = reverse,
    limit = limit,
  )

proc countRange*(
    v: Volume,
    startKey = "",
    stopKey = "",
    hasStart = false,
    hasStop = false,
): Result[int, CowError] =
  ## Counts live keys in half-open byte range `[startKey, stopKey)`.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    return ok(
      v.raw.entries.countRange(
        hasStart = hasStart,
        startKey = startKey,
        hasStop = hasStop,
        stopKey = stopKey,
      )
    )

proc countBetween*(v: Volume, startKey, stopKey: string): Result[int, CowError] =
  ## Counts live keys in bounded half-open byte range `[startKey, stopKey)`.
  v.countRange(startKey = startKey, stopKey = stopKey, hasStart = true, hasStop = true)

proc countPrefix*(v: Volume, prefix: string): Result[int, CowError] =
  let (hasStop, stopKey) = prefixStop(prefix)
  v.countRange(
    startKey = prefix,
    stopKey = stopKey,
    hasStart = prefix.len > 0,
    hasStop = hasStop,
  )

proc stat*(v: Volume, key: string): Result[EntryMeta, CowError] =
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    if key notin v.raw.entries:
      return err(cowErr(cowNotFound, "key not found"))
    let ent = v.raw.entries.getOrDefault(key)
    let hdr = v.raw.arena.slots[int(ent.slot)].hdr
    return ok(
      EntryMeta(
        handle: makeHandle(v.raw, ent.slot),
        version: ent.version,
        size: hdr.len,
        crc: hdr.crc,
      )
    )

proc stat*(v: Volume, key: uint64): Result[EntryMeta, CowError] =
  v.stat(cowKey(key))

proc open*(v: Volume, key: string): Result[BlockRef, CowError] =
  let m = v.stat(key)
  if m.isErr:
    return err(m.error)
  ok(m.value.handle)

proc open*(v: Volume, key: uint64): Result[BlockRef, CowError] =
  v.open(cowKey(key))

proc takeSnapshotLocked(st: ptr VolumeState): tuple[id: uint64, data: SnapData] =
  inc st.nextSnapId
  let sid = st.nextSnapId
  let data = createShared(SnapDataObj)
  data.tree = st.entries.cloneMapped(
    proc(ent: LiveEntry): SnapEntryRef {.gcsafe, raises: [].} =
      st.arena.retainSlot(ent.slot)
      SnapEntryRef(handle: makeHandle(st, ent.slot), version: ent.version)
  )
  data.releasedByUser = false
  data.activeCursors = 0
  data.memRefs.store(1, moRelaxed)
  st.snapshots[sid] = data
  (sid, data)

proc reclaimSnapshotIfUnusedLocked(st: ptr VolumeState, sid: uint64) =
  if sid notin st.snapshots:
    return
  let sd = st.snapshots.getOrDefault(sid)
  if sd.releasedByUser and sd.activeCursors == 0:
    st.snapshots.del(sid)
    sd.tree.forEachRange(
      proc(_: string, ent: SnapEntryRef): bool {.gcsafe, raises: [].} =
        st.arena.releaseSlot(ent.handle.slot)
        true
    )
    releaseSnapMem(sd)

proc snapshot*(v: Volume): Result[SnapId, CowError] =
  ## Takes a Copy-on-Write MVCC snapshot of the entire live volume (zero-copy
  ## O(1) block sharing; structural O(K) B-tree clone supporting O(log K)
  ## point lookups, range scans, and lock-free lazy cursors).
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    let (sid, _) = takeSnapshotLocked(v.raw)
    return ok(SnapId(volId: v.raw.id, snap: sid))

proc releaseSnapshot*(v: Volume, snap: SnapId): Result[void, CowError] =
  ## Releases `snap` and reclaims any CoW blocks no longer referenced elsewhere.
  ## If cursors opened via `openCursorAt` are still live on `snap`, block
  ## reclamation is deferred automatically until the last cursor closes.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  if snap.isNil or snap.volId != v.raw.id:
    return err(cowErr(cowCorrupt, "invalid snapshot handle"))
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    if snap.snap notin v.raw.snapshots:
      return err(cowErr(cowStaleHandle, "stale snapshot handle"))
    let sd = v.raw.snapshots.getOrDefault(snap.snap)
    if sd.releasedByUser:
      return err(cowErr(cowStaleHandle, "stale snapshot handle"))
    sd.releasedByUser = true
    reclaimSnapshotIfUnusedLocked(v.raw, snap.snap)
    return ok()

proc openAt*(v: Volume, snap: SnapId, key: string): Result[BlockRef, CowError] =
  ## Opens `key` as it existed inside frozen MVCC snapshot `snap` in O(log K).
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  if snap.isNil or snap.volId != v.raw.id:
    return err(cowErr(cowCorrupt, "invalid snapshot handle"))
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    if snap.snap notin v.raw.snapshots:
      return err(cowErr(cowStaleHandle, "stale snapshot handle"))
    let sd = v.raw.snapshots.getOrDefault(snap.snap)
    if sd.releasedByUser:
      return err(cowErr(cowStaleHandle, "stale snapshot handle"))
    var ent: SnapEntryRef
    if not sd.tree.tryGet(key, ent):
      return err(cowErr(cowNotFound, "key not found in snapshot"))
    return ok(ent.handle)

proc openAt*(v: Volume, snap: SnapId, key: uint64): Result[BlockRef, CowError] =
  v.openAt(snap, cowKey(key))

proc keysAt*(v: Volume, snap: SnapId): Result[seq[string], CowError] =
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  if snap.isNil or snap.volId != v.raw.id:
    return err(cowErr(cowCorrupt, "invalid snapshot handle"))
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    if snap.snap notin v.raw.snapshots:
      return err(cowErr(cowStaleHandle, "stale snapshot handle"))
    let sd = v.raw.snapshots.getOrDefault(snap.snap)
    if sd.releasedByUser:
      return err(cowErr(cowStaleHandle, "stale snapshot handle"))
    var ks = newSeqOfCap[string](sd.tree.len)
    for k in sd.tree.keys:
      ks.add(k)
    return ok(ks)

proc scanRangeAt*(
    v: Volume,
    snap: SnapId,
    startKey = "",
    stopKey = "",
    hasStart = false,
    hasStop = false,
    reverse = false,
    limit = 0,
): Result[seq[tuple[key: string, handle: BlockRef]], CowError] =
  ## Returns `(key, BlockRef)` pairs in half-open byte range `[startKey, stopKey)`
  ## inside frozen MVCC snapshot `snap`.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  if snap.isNil or snap.volId != v.raw.id:
    return err(cowErr(cowCorrupt, "invalid snapshot handle"))
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    if snap.snap notin v.raw.snapshots:
      return err(cowErr(cowStaleHandle, "stale snapshot handle"))
    let sd = v.raw.snapshots.getOrDefault(snap.snap)
    if sd.releasedByUser:
      return err(cowErr(cowStaleHandle, "stale snapshot handle"))
    let rawItems = sd.tree.scanRange(
      hasStart = hasStart,
      startKey = startKey,
      hasStop = hasStop,
      stopKey = stopKey,
      reverse = reverse,
      limit = limit,
    )
    var outItems = newSeqOfCap[tuple[key: string, handle: BlockRef]](rawItems.len)
    for item in rawItems:
      outItems.add((item[0], item[1].handle))
    return ok(outItems)

proc scanBetweenAt*(
    v: Volume,
    snap: SnapId,
    startKey, stopKey: string,
    reverse = false,
    limit = 0,
): Result[seq[tuple[key: string, handle: BlockRef]], CowError] =
  ## Returns `(key, BlockRef)` pairs in bounded `[startKey, stopKey)` inside `snap`.
  v.scanRangeAt(
    snap,
    startKey = startKey,
    stopKey = stopKey,
    hasStart = true,
    hasStop = true,
    reverse = reverse,
    limit = limit,
  )

proc scanPrefixAt*(
    v: Volume, snap: SnapId, prefix: string, reverse = false, limit = 0
): Result[seq[tuple[key: string, handle: BlockRef]], CowError] =
  let (hasStop, stopKey) = prefixStop(prefix)
  v.scanRangeAt(
    snap,
    startKey = prefix,
    stopKey = stopKey,
    hasStart = prefix.len > 0,
    hasStop = hasStop,
    reverse = reverse,
    limit = limit,
  )

proc countRangeAt*(
    v: Volume,
    snap: SnapId,
    startKey = "",
    stopKey = "",
    hasStart = false,
    hasStop = false,
): Result[int, CowError] =
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  if snap.isNil or snap.volId != v.raw.id:
    return err(cowErr(cowCorrupt, "invalid snapshot handle"))
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    if snap.snap notin v.raw.snapshots:
      return err(cowErr(cowStaleHandle, "stale snapshot handle"))
    let sd = v.raw.snapshots.getOrDefault(snap.snap)
    if sd.releasedByUser:
      return err(cowErr(cowStaleHandle, "stale snapshot handle"))
    return ok(
      sd.tree.countRange(
        hasStart = hasStart,
        startKey = startKey,
        hasStop = hasStop,
        stopKey = stopKey,
      )
    )

proc countPrefixAt*(v: Volume, snap: SnapId, prefix: string): Result[int, CowError] =
  let (hasStop, stopKey) = prefixStop(prefix)
  v.countRangeAt(
    snap,
    startKey = prefix,
    stopKey = stopKey,
    hasStart = prefix.len > 0,
    hasStop = hasStop,
  )

# --- Lazy Seekable Lock-Free Snapshot Cursors --------------------------------

type
  VolumeCursorObj = object
    vol: Volume
    snapId: uint64
    snapData: SnapData # Keeps frozen BTree alive even if vol closes/crashes mid-cursor
    hasStart: bool
    startKey: string
    hasStop: bool
    stopKey: string
    reverse: bool
    cur: BTreeCursor[string, SnapEntryRef]
    closed: bool

  VolumeCursor* = ref VolumeCursorObj
    ## Lazy, O(log N) seekable, lock-free-during-iteration cursor over a
    ## frozen MVCC snapshot of `Volume`. Call `close()` when done (also
    ## reclaimed automatically on GC destroy).

proc close*(c: VolumeCursor) =
  ## Releases the cursor's pin on its snapshot (and reclaims blocks if the
  ## cursor owned the snapshot or the user already released it).
  if c.isNil or c.closed:
    return
  c.closed = true
  c.cur.valid = false
  let sdPtr = c.snapData
  c.snapData = nil
  if not c.vol.raw.isNil:
    withLock c.vol.raw.lock:
      if not c.vol.raw.closed and c.snapId in c.vol.raw.snapshots:
        let sd = c.vol.raw.snapshots.getOrDefault(c.snapId)
        if sd.activeCursors > 0:
          dec sd.activeCursors
        reclaimSnapshotIfUnusedLocked(c.vol.raw, c.snapId)
  releaseSnapMem(sdPtr)

proc `=destroy`(obj: VolumeCursorObj) =
  if not obj.closed and not obj.vol.raw.isNil:
    withLock obj.vol.raw.lock:
      if not obj.vol.raw.closed and obj.snapId in obj.vol.raw.snapshots:
        let sd = obj.vol.raw.snapshots.getOrDefault(obj.snapId)
        if sd.activeCursors > 0:
          dec sd.activeCursors
        reclaimSnapshotIfUnusedLocked(obj.vol.raw, obj.snapId)
  releaseSnapMem(obj.snapData)

proc checkBounds(c: VolumeCursor) {.inline.} =
  if not c.cur.valid:
    return
  let k = c.cur.key()
  if c.hasStart and k < c.startKey:
    c.cur.valid = false
  elif c.hasStop and not (k < c.stopKey):
    c.cur.valid = false

proc initVolumeCursor(
    v: Volume,
    snapId: uint64,
    sd: SnapData,
    startKey: string,
    stopKey: string,
    hasStart: bool,
    hasStop: bool,
    reverse: bool,
): VolumeCursor =
  let c = VolumeCursor(
    vol: v,
    snapId: snapId,
    snapData: sd,
    hasStart: hasStart,
    startKey: startKey,
    hasStop: hasStop,
    stopKey: stopKey,
    reverse: reverse,
    cur: initCursor(sd.tree),
    closed: false,
  )
  if hasStart and hasStop and not (startKey < stopKey):
    c.cur.valid = false
    return c
  if not reverse:
    if hasStart:
      discard c.cur.seek(startKey)
    else:
      discard c.cur.seekFirst()
  else:
    if hasStop:
      discard c.cur.seekLt(stopKey)
    else:
      discard c.cur.seekLast()
  c.checkBounds()
  c

proc openCursorAt*(
    v: Volume,
    snap: SnapId,
    startKey = "",
    stopKey = "",
    hasStart = false,
    hasStop = false,
    reverse = false,
): Result[VolumeCursor, CowError] =
  ## Opens a lazy seekable cursor over `[startKey, stopKey)` inside existing
  ## MVCC snapshot `snap`. Holds no volume lock during iteration or seeks.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  if snap.isNil or snap.volId != v.raw.id:
    return err(cowErr(cowCorrupt, "invalid snapshot handle"))
  var sd: SnapData
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    if snap.snap notin v.raw.snapshots:
      return err(cowErr(cowStaleHandle, "stale snapshot handle"))
    sd = v.raw.snapshots.getOrDefault(snap.snap)
    if sd.releasedByUser:
      return err(cowErr(cowStaleHandle, "stale snapshot handle"))
    inc sd.activeCursors
    retainSnapMem(sd)
  ok(initVolumeCursor(v, snap.snap, sd, startKey, stopKey, hasStart, hasStop, reverse))

proc openBetweenCursorAt*(
    v: Volume,
    snap: SnapId,
    startKey, stopKey: string,
    reverse = false,
): Result[VolumeCursor, CowError] =
  ## Opens a lazy cursor bounded to `[startKey, stopKey)` inside `snap`.
  v.openCursorAt(
    snap,
    startKey = startKey,
    stopKey = stopKey,
    hasStart = true,
    hasStop = true,
    reverse = reverse,
  )

proc openPrefixCursorAt*(
    v: Volume, snap: SnapId, prefix: string, reverse = false
): Result[VolumeCursor, CowError] =
  let (hasStop, stopKey) = prefixStop(prefix)
  v.openCursorAt(
    snap,
    startKey = prefix,
    stopKey = stopKey,
    hasStart = prefix.len > 0,
    hasStop = hasStop,
    reverse = reverse,
  )

proc openCursor*(
    v: Volume,
    startKey = "",
    stopKey = "",
    hasStart = false,
    hasStop = false,
    reverse = false,
): Result[VolumeCursor, CowError] =
  ## Opens a lazy seekable cursor backed by an internal MVCC snapshot that is
  ## automatically released when `cursor.close()` is called.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  var sid: uint64
  var sd: SnapData
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    (sid, sd) = takeSnapshotLocked(v.raw)
    sd.releasedByUser = true # Auto-reclaim as soon as this cursor closes!
    sd.activeCursors = 1
    retainSnapMem(sd)
  ok(initVolumeCursor(v, sid, sd, startKey, stopKey, hasStart, hasStop, reverse))

proc openBetweenCursor*(
    v: Volume,
    startKey, stopKey: string,
    reverse = false,
): Result[VolumeCursor, CowError] =
  ## Opens a lazy snapshot cursor bounded to `[startKey, stopKey)`.
  v.openCursor(
    startKey = startKey,
    stopKey = stopKey,
    hasStart = true,
    hasStop = true,
    reverse = reverse,
  )

proc openPrefixCursor*(
    v: Volume, prefix: string, reverse = false
): Result[VolumeCursor, CowError] =
  let (hasStop, stopKey) = prefixStop(prefix)
  v.openCursor(
    startKey = prefix,
    stopKey = stopKey,
    hasStart = prefix.len > 0,
    hasStop = hasStop,
    reverse = reverse,
  )

func valid*(c: VolumeCursor): bool {.inline.} =
  not c.isNil and not c.closed and c.cur.valid

func key*(c: VolumeCursor): string {.inline.} =
  ## Current key under `c` (caller checks `c.valid()`). Zero lock overhead.
  c.cur.key()

func handle*(c: VolumeCursor): BlockRef {.inline.} =
  ## Current `BlockRef` handle under `c` (caller checks `c.valid()`). Zero lock overhead.
  c.cur.val().handle

proc next*(c: VolumeCursor): bool =
  ## Advances `c` one entry in its configured direction (`O(1)` amortized, zero lock).
  if not c.valid():
    return false
  if not c.reverse:
    discard c.cur.next()
  else:
    discard c.cur.prev()
  c.checkBounds()
  c.cur.valid

proc seek*(c: VolumeCursor, target: string): bool =
  ## Seeks `c` in `O(log N)` within its `[startKey, stopKey)` bounds (zero lock).
  ## * Forward cursor (`reverse = false`): first key `>= max(target, startKey)`.
  ## * Reverse cursor (`reverse = true`): largest key `<= target` (and `< stopKey`).
  if c.isNil or c.closed:
    return false
  if c.hasStart and c.hasStop and not (c.startKey < c.stopKey):
    c.cur.valid = false
    return false
  if not c.reverse:
    let eff =
      if c.hasStart and target < c.startKey: c.startKey
      else: target
    discard c.cur.seek(eff)
  else:
    if c.hasStop and not (target < c.stopKey):
      discard c.cur.seekLt(c.stopKey)
    else:
      if c.cur.seek(target):
        if c.cur.key() != target:
          discard c.cur.prev()
      else:
        discard c.cur.seekLast()
  c.checkBounds()
  c.cur.valid

proc eachRange*(
    v: Volume,
    visitor: proc(key: string, handle: BlockRef): bool {.gcsafe, raises: [].},
    startKey = "",
    stopKey = "",
    hasStart = false,
    hasStop = false,
    reverse = false,
): Result[int, CowError] =
  ## Streams `(key, BlockRef)` entries in `[startKey, stopKey)` over an internal
  ## lock-free MVCC snapshot cursor. Return `false` from `visitor` to stop early.
  let cRes = v.openCursor(
    startKey = startKey,
    stopKey = stopKey,
    hasStart = hasStart,
    hasStop = hasStop,
    reverse = reverse,
  )
  if cRes.isErr:
    return err(cRes.error)
  let c = cRes.value
  defer:
    c.close()
  var visited = 0
  while c.valid():
    inc visited
    if not visitor(c.key(), c.handle()):
      break
    discard c.next()
  ok(visited)

proc eachPrefix*(
    v: Volume,
    prefix: string,
    visitor: proc(key: string, handle: BlockRef): bool {.gcsafe, raises: [].},
    reverse = false,
): Result[int, CowError] =
  let (hasStop, stopKey) = prefixStop(prefix)
  v.eachRange(
    visitor = visitor,
    startKey = prefix,
    stopKey = stopKey,
    hasStart = prefix.len > 0,
    hasStop = hasStop,
    reverse = reverse,
  )

proc readView*(
    v: Volume,
    h: BlockRef,
    visitor: proc(bytes: openArray[byte]) {.gcsafe, raises: [].},
): Result[void, CowError] =
  ## Zero-copy, lock-free-during-read borrow of `h`'s bytes.
  ## Pins the block under `v.lock`, verifies per-block IEEE CRC32 outside the
  ## lock (catching bit-rot!), invokes `visitor`, and unpins in `finally`.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  var pinnedHdr: ptr BlockHeader = nil
  var pinnedSlot: uint32 = 0
  var expectedCrc: uint32 = 0
  var doVerify = false
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    let pinRes = v.raw.arena.pinReader(h)
    if pinRes.isErr:
      return err(pinRes.error)
    pinnedHdr = pinRes.value.hdr
    pinnedSlot = pinRes.value.slot
    expectedCrc = pinRes.value.expectedCrc
    doVerify = v.raw.verifyOnRead

  # Unlocked zero-copy read phase (multiple OS threads run concurrently here!).
  var corrupt = false
  try:
    let dp = dataPtr(pinnedHdr)
    if doVerify:
      let actualCrc = crc32(dp, int(pinnedHdr.len))
      if actualCrc != expectedCrc:
        corrupt = true
    if not corrupt:
      if h.len == 0'u32:
        var empty: array[0, byte]
        visitor(empty)
      else:
        visitor(
          toOpenArray(dp, int(h.offset), int(h.offset) + int(h.len) - 1)
        )
  finally:
    withLock v.raw.lock:
      if corrupt:
        inc v.raw.bitRotDetected
      v.raw.arena.unpinReader(pinnedSlot, pinnedHdr)

  if corrupt:
    return err(cowErr(cowBitRot, "checksum mismatch (bit-rot detected)"))
  ok()

proc readBytes*(v: Volume, h: BlockRef): Result[seq[byte], CowError] =
  var outBuf: seq[byte]
  let r = v.readView(
    h,
    proc(bytes: openArray[byte]) {.gcsafe, raises: [].} =
      outBuf = @bytes,
  )
  if r.isErr:
    return err(r.error)
  ok(outBuf)

proc readString*(v: Volume, h: BlockRef): Result[string, CowError] =
  let b = v.readBytes(h)
  if b.isErr:
    return err(b.error)
  ok(cowString(b.value))

proc readVal*[T](v: Volume, h: BlockRef): Result[T, CowError] =
  ## Reads a POD value (`supportsCopyMem(T)`) directly from `h` with zero
  ## intermediate heap allocation.
  static:
    doAssert supportsCopyMem(T), "`readVal` requires a POD type (`supportsCopyMem`)"
  if int(h.len) != sizeof(T):
    return err(cowErr(cowCorrupt,
      "POD size mismatch: handle has " & $h.len & " bytes, expected " & $sizeof(T)
    ))
  var val: T
  let r = v.readView(
    h,
    proc(bytes: openArray[byte]) {.gcsafe, raises: [].} =
      when sizeof(T) > 0:
        copyMem(addr val, unsafeAddr bytes[0], sizeof(T)),
  )
  if r.isErr:
    return err(r.error)
  ok(val)

# Handle-only convenience reads (auto-resolve `h.volId` across OS threads!)

proc readView*(
    h: BlockRef,
    visitor: proc(bytes: openArray[byte]) {.gcsafe, raises: [].},
): Result[void, CowError] =
  let vr = volumeById(h.volId)
  if vr.isErr:
    return err(vr.error)
  vr.value.readView(h, visitor)

proc readBytes*(h: BlockRef): Result[seq[byte], CowError] =
  let vr = volumeById(h.volId)
  if vr.isErr:
    return err(vr.error)
  vr.value.readBytes(h)

proc readString*(h: BlockRef): Result[string, CowError] =
  let vr = volumeById(h.volId)
  if vr.isErr:
    return err(vr.error)
  vr.value.readString(h)

proc readVal*[T](h: BlockRef): Result[T, CowError] =
  let vr = volumeById(h.volId)
  if vr.isErr:
    return err(vr.error)
  readVal[T](vr.value, h)

# --- Durability (`flush` & `save`), Replication & Time-Travel ----------------

proc flush*(v: Volume, sync = true): Result[uint64, CowError] =
  ## Seals all buffered writes into one atomic CRC32-protected WAL frame.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    return flushLocked(v.raw, sync = sync)

proc save*(v: Volume): Result[uint64, CowError] =
  ## Compacts the entire current live volume into an atomic CRC32 snapshot
  ## (`snapshot.cow.tmp` -> `fsync` -> rename -> `snapshot.cow`) and truncates
  ## the WAL, matching `logkv::Store::save()`.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    return saveLocked(v.raw)

proc exportFrames*(v: Volume, sinceSeq: uint64 = 0'u64): seq[byte] =
  ## Exports raw CRC32-framed WAL bytes for all durable frames after `sinceSeq`
  ## (for leader-follower replication or offline replay).
  if v.raw.isNil:
    return
  withLock v.raw.lock:
    if v.raw.closed:
      return
    if v.raw.dir.len > 0:
      let wRes = readAllBytes(walPath(v.raw.dir))
      if wRes.isErr:
        return
      return sliceWalFramesAfter(wRes.value, sinceSeq).bytes
    return sliceWalFramesAfter(v.raw.walBytes, sinceSeq).bytes

proc exportSnapshot*(v: Volume): seq[byte] =
  ## Exports the latest durable CRC32 snapshot bytes (call `save()` first to
  ## include recent WAL frames).
  if v.raw.isNil:
    return
  withLock v.raw.lock:
    if v.raw.closed:
      return
    if v.raw.dir.len > 0:
      let sRes = readAllBytes(snapPath(v.raw.dir))
      if sRes.isErr:
        return
      return sRes.value
    return v.raw.snapBytes

proc applyFrames*(
    v: Volume,
    raw: openArray[byte],
    stopAtSeq: uint64 = high(uint64),
    persist = true,
): Result[int, CowError] =
  ## Verifies CRC32 and applies WAL frames from `raw` (stopping at `stopAtSeq`
  ## for point-in-time recovery), returning the number of frames applied.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    let decoded = decodeWalFrames(
      raw, sinceSeq = v.raw.durableFrameSeq, stopAtSeq = stopAtSeq
    )
    if decoded.truncatedTail:
      return err(cowErr(cowCorrupt, "corrupted or truncated WAL frame in stream"))
    var applied = 0
    for frame in decoded.frames:
      for op in frame.ops:
        let r = applyOpLocked(v.raw, op)
        if r.isErr:
          return err(cowErr(cowIo, "applyFrames failed at seq #" & $frame.seqNo & ": " & $r.error))
      let encRes = encodeWalFrame(frame.seqNo, frame.ops)
      if encRes.isErr:
        return err(encRes.error)
      let enc = encRes.value
      if v.raw.dir.len > 0:
        if persist:
          let a = appendWalFrameDiskLocked(v.raw, enc, sync = true)
          if a.isErr:
            return err(a.error)
          v.raw.walSize += enc.len
      else:
        let oldLen = v.raw.walBytes.len
        v.raw.walBytes.setLen(oldLen + enc.len)
        copyMem(addr v.raw.walBytes[oldLen], unsafeAddr enc[0], enc.len)
        v.raw.walSize = v.raw.walBytes.len
      v.raw.durableFrameSeq = frame.seqNo
      inc applied
    return ok(applied)

# --- Deterministic Fault Injection (DST / Chaos) -----------------------------

proc injectBitRot*(v: Volume, h: BlockRef): Result[void, CowError] =
  ## Flips 1 bit in `h`'s stored block without updating its CRC32 so the next
  ## read detects bit-rot cleanly.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    return v.raw.arena.injectBitRot(h)

proc crash*(
    v: Volume,
    corruptTail = false,
    extraGarbage: openArray[byte] = [],
): Result[tuple[recoveredSeq: uint64, truncatedTail: bool], CowError] =
  ## Simulates an abrupt power loss & reboot:
  ## 1. Drops ALL unflushed buffered writes (`pendingOps`), volatile `alloc()`
  ##    scratch blocks, and in-memory `SnapId`s.
  ## 2. Optionally injects a torn partial frame (`corruptTail = true`) or custom
  ##    garbage tail bytes into the WAL.
  ## 3. Bumps all slot generations (invalidating pre-crash `BlockRef`s) and
  ##    recovers cleanly from the durable snapshot + surviving CRC32 WAL frames.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    inc v.raw.crashesSimulated
    var tornBytes: seq[byte]
    if corruptTail:
      # Simulate a half-written frame torn midway during power loss.
      var tornRes =
        if v.raw.pendingOps.len > 0:
          encodeWalFrame(v.raw.durableFrameSeq + 1'u64, v.raw.pendingOps)
        else:
          encodeWalFrame(
            v.raw.durableFrameSeq + 1'u64,
            [WalOp(kind: CowOpKind.Put, key: "torn", data: cowBytes("partial-write"))],
          )
      if tornRes.isErr:
        return err(tornRes.error)
      var torn = tornRes.value
      let cut = max(5, torn.len div 2)
      torn.setLen(cut)
      tornBytes = torn
    if v.raw.dir.len > 0:
      if tornBytes.len > 0:
        discard appendWalFrameDiskLocked(v.raw, tornBytes, sync = false)
      if extraGarbage.len > 0:
        discard appendWalFrameDiskLocked(v.raw, extraGarbage, sync = false)
      closeWalHandleLocked(v.raw)
      let sRes = readAllBytes(snapPath(v.raw.dir))
      if sRes.isErr:
        return err(sRes.error)
      let wRes = readAllBytes(walPath(v.raw.dir))
      if wRes.isErr:
        return err(wRes.error)
      var walBuf = wRes.value
      return recoverFromBuffersLocked(v.raw, sRes.value, walBuf)
    else:
      if tornBytes.len > 0:
        let oldLen = v.raw.walBytes.len
        v.raw.walBytes.setLen(oldLen + tornBytes.len)
        copyMem(addr v.raw.walBytes[oldLen], unsafeAddr tornBytes[0], tornBytes.len)
      if extraGarbage.len > 0:
        let oldLen = v.raw.walBytes.len
        v.raw.walBytes.setLen(oldLen + extraGarbage.len)
        copyMem(addr v.raw.walBytes[oldLen], unsafeAddr extraGarbage[0], extraGarbage.len)
      return recoverFromBuffersLocked(v.raw, v.raw.snapBytes, v.raw.walBytes)
