## `Volume` — Single-level Copy-on-Write persistent shared memory (`cow/volume.nim`).
##
## Unifies three concerns under one radical, bureaucratic OS primitive:
## 1. **Zero-copy shared memory** across programs and OS threads via 24-byte
##    generational POD `BlockRef` handles. All shared storage state (arena
##    blocks, persistent CoW B-tree nodes & byte keys, WAL/snapshot buffers,
##    and locks) lives directly in libc `malloc`/`calloc`/`free` memory —
##    zero thread-local Nim GC heap ownership, even without `-d:useMalloc`.
## 2. **True O(1) Copy-on-Write MVCC snapshots** (`SnapId`), O(1) `reflink`
##    `clone`, and copy-on-write `patch` (in-place when unshared with bumped
##    `gen`, CoW clone when shared).
## 3. **Crash-durable persistence** via checked raw-FD CRC32-framed WAL
##    (`flush`), deduplicated atomic snapshots (`save`), rollback-on-ENOSPC,
##    in-place `ftruncate` torn-tail recovery, sequence-checked replication
##    (`exportFrames`/`applyFrames`/`applySnapshot`), and deterministic
##    `crash()` / bit-rot / `ENOSPC` fault hooks.

{.push raises: [].}

import std/[atomics, locks, os, tables, typetraits]
import ./[btree, crc32, types]
import ./private/[arena, cmem, fsops, wal]

export types, crc32
export btree except BTreeOrder, BTreeNodeObj, BTreeNode, BTreeValHook,
  retainNode, releaseNode, releaseNodeCow, clearCow, putCow, delCow,
  ensurePathUniqueCow, initBorrowedCursor

type
  LiveEntry = object
    slot: uint32
    gen: uint64
    version: uint64
    size: uint32

  SnapDataObj = object
    root: BTreeNode[string, LiveEntry]
    count: int
    releasedByUser: bool
    activeCursors: int
    memRefs: Atomic[int]

  SnapData = ptr SnapDataObj

  SnapSlot = object
    id: uint64
    data: SnapData

  NsLockSlot = object
    ns: CBytes
    lock: ptr Lock

  VolumeState = object
    id: uint32
    dir: CBytes
    dirLock: DirLock
    lock: Lock
    handleRefs: Atomic[int]
    closed: bool
    verifyOnRead: bool
    trackWal: bool
    walDirSynced: bool
    autoCompactWalBytes: int
    autoCompactWalRatio: int
    allowTruncateCorruptMidWal: bool
    walFile: OsFile
    arena: BlockArena
    entries: BTree[string, LiveEntry]
    snapshots: CVec[SnapSlot]
    nextSnapId: uint64
    scratchSlots: CVec[uint32]
    pendingOpBuf: CBuf
    pendingOpCount: int
    durableFrameSeq: uint64
    walBaseSeq: uint64
    snapSize: int
    walSize: int
    ramSnap: CBuf
    ramWal: CBuf
    nsLocks: CVec[NsLockSlot]
    bitRotDetected: uint64
    crashesSimulated: uint64

  Volume* = object
    ## Copyable, thread-safe handle to a shared persistent Copy-on-Write volume.
    raw: ptr VolumeState

# --- Arena <-> Persistent CoW BTree value refcount hooks ---------------------

proc arenaRetainEntry(ctx: pointer, ent: LiveEntry) {.gcsafe, raises: [].} =
  cast[ptr BlockArena](ctx)[].retainSlot(ent.slot)

proc arenaReleaseEntry(ctx: pointer, ent: LiveEntry) {.gcsafe, raises: [].} =
  cast[ptr BlockArena](ctx)[].releaseSlot(ent.slot)

# --- Process-global volume registry (100% libc memory, gcsafe) ---------------

type VolRegSlot = object
  id: uint32
  raw: ptr VolumeState

var
  gRegLock: Lock
  gNextVolId: uint32
  gVolData: ptr UncheckedArray[VolRegSlot]
  gVolLen: int
  gVolCap: int

initLock(gRegLock)

proc idInUseLocked(id: uint32): bool {.gcsafe.} =
  for i in 0 ..< gVolLen:
    if gVolData[i].id == id:
      return true
  false

proc allocAndRegisterVolume(raw: ptr VolumeState): uint32 {.gcsafe.} =
  ## Atomically allocates a non-zero, non-colliding `volId` and registers `raw`.
  withLock gRegLock:
    var candidate = gNextVolId + 1'u32
    if candidate == 0'u32:
      candidate = 1'u32
    while idInUseLocked(candidate):
      inc candidate
      if candidate == 0'u32:
        candidate = 1'u32
    gNextVolId = candidate
    if gVolLen == gVolCap:
      let newCap = if gVolCap == 0: 16 else: gVolCap * 2
      let next = cast[ptr UncheckedArray[VolRegSlot]](
        cCalloc(newCap, sizeof(VolRegSlot))
      )
      if gVolLen > 0:
        copyMem(next, gVolData, gVolLen * sizeof(VolRegSlot))
      cFree(gVolData)
      gVolData = next
      gVolCap = newCap
    raw.id = candidate
    raw.arena.volId = candidate
    gVolData[gVolLen] = VolRegSlot(id: candidate, raw: raw)
    inc gVolLen
    return candidate

proc unregisterVolume(id: uint32) {.gcsafe.} =
  if id == 0'u32:
    return
  withLock gRegLock:
    for i in 0 ..< gVolLen:
      if gVolData[i].id == id:
        gVolData[i] = gVolData[gVolLen - 1]
        dec gVolLen
        return

# --- Libc-backed Snapshot & Scratch helpers (caller holds `st.lock`) ---------

proc retainSnapMem(sd: SnapData) {.inline, gcsafe.} =
  if not sd.isNil:
    discard sd.memRefs.fetchAdd(1, moRelaxed)

proc releaseSnapMem(sd: SnapData) {.gcsafe.} =
  if not sd.isNil:
    if sd.memRefs.fetchSub(1, moAcquireRelease) == 1:
      # If `sd.root` is still non-nil (e.g. cursor outlived Volume.close/crash),
      # release the B-tree nodes without touching the already-reset arena.
      if not sd.root.isNil:
        releaseNode(sd.root)
        sd.root = nil
      cFree(sd)

proc findSnapIdxLocked(st: ptr VolumeState, sid: uint64): int {.inline, gcsafe.} =
  for i in 0 ..< st.snapshots.len:
    if st.snapshots[i].id == sid:
      return i
  -1

proc clearSnapshotsLocked(st: ptr VolumeState) {.gcsafe.} =
  for i in 0 ..< st.snapshots.len:
    let sd = st.snapshots[i].data
    # Do NOT clear sd.root here — live cursors on other threads may still be
    # reading sd.root lock-free; releaseSnapMem drops sd.root when memRefs==0!
    releaseSnapMem(sd)
  st.snapshots.clear()

proc scratchContainsLocked(st: ptr VolumeState, slot: uint32): int {.inline, gcsafe.} =
  for i in 0 ..< st.scratchSlots.len:
    if st.scratchSlots[i] == slot:
      return i
  -1

proc scratchInclLocked(st: ptr VolumeState, slot: uint32) {.inline, gcsafe.} =
  if scratchContainsLocked(st, slot) < 0:
    st.scratchSlots.add(slot)

proc scratchExclLocked(st: ptr VolumeState, slot: uint32): bool {.inline, gcsafe.} =
  let idx = scratchContainsLocked(st, slot)
  if idx < 0:
    return false
  st.scratchSlots[idx] = st.scratchSlots[st.scratchSlots.len - 1]
  dec st.scratchSlots.len
  true

proc getOrCreateNsLock*(v: Volume, namespace: string): Result[ptr Lock, CowError] {.gcsafe.} =
  ## Internal: returns a libc-backed `ptr Lock` shared by all `Collection`
  ## handles opened on `(v, namespace)`.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    for i in 0 ..< v.raw.nsLocks.len:
      if eqCBytesStr(v.raw.nsLocks[i].ns, namespace):
        return ok(v.raw.nsLocks[i].lock)
    let lk = cast[ptr Lock](cCalloc(1, sizeof(Lock)))
    initLock(lk[])
    v.raw.nsLocks.add(NsLockSlot(ns: initCBytes(namespace), lock: lk))
    return ok(lk)

# --- Pending WAL op buffer helpers (zero Nim heap in VolumeState) ------------

proc bufPutU32(b: var CBuf, v: uint32) {.inline, gcsafe.} =
  var tmp: array[4, byte]
  tmp[0] = byte(v and 0xFF'u32)
  tmp[1] = byte((v shr 8) and 0xFF'u32)
  tmp[2] = byte((v shr 16) and 0xFF'u32)
  tmp[3] = byte((v shr 24) and 0xFF'u32)
  b.addRaw(addr tmp[0], 4)

proc appendEncodedOp(b: var CBuf, op: WalOp) {.gcsafe.} =
  b.addByte(byte(ord(op.kind)))
  b.bufPutU32(uint32(op.key.len))
  b.addStr(op.key)
  case op.kind
  of CowOpKind.Put, CowOpKind.Clone:
    b.bufPutU32(uint32(op.data.len))
    b.addBytes(op.data)
  of CowOpKind.Patch:
    b.bufPutU32(uint32(op.offset))
    b.bufPutU32(uint32(op.data.len))
    b.addBytes(op.data)
  of CowOpKind.Del:
    discard
  of CowOpKind.DelRange:
    b.bufPutU32(if op.offset != 0'i64: 1'u32 else: 0'u32)
    b.bufPutU32(uint32(op.data.len))
    b.addBytes(op.data)

proc appendRawPutOp(b: var CBuf, key: string, data: openArray[byte]) {.gcsafe.} =
  b.addByte(byte(ord(CowOpKind.Put)))
  b.bufPutU32(uint32(key.len))
  b.addStr(key)
  b.bufPutU32(uint32(data.len))
  b.addBytes(data)

proc appendRawPatchOp(b: var CBuf, key: string, offset: uint32, delta: openArray[byte]) {.gcsafe.} =
  b.addByte(byte(ord(CowOpKind.Patch)))
  b.bufPutU32(uint32(key.len))
  b.addStr(key)
  b.bufPutU32(offset)
  b.bufPutU32(uint32(delta.len))
  b.addBytes(delta)

proc appendRawDelOp(b: var CBuf, key: string) {.gcsafe.} =
  b.addByte(byte(ord(CowOpKind.Del)))
  b.bufPutU32(uint32(key.len))
  b.addStr(key)

proc appendRawCloneOp(b: var CBuf, srcKey, dstKey: string) {.gcsafe.} =
  b.addByte(byte(ord(CowOpKind.Clone)))
  b.bufPutU32(uint32(srcKey.len))
  b.addStr(srcKey)
  b.bufPutU32(uint32(dstKey.len))
  b.addStr(dstKey)

proc appendRawDelRangeOp(b: var CBuf, startKey: string, hasStop: bool, stopKey: string) {.gcsafe.} =
  b.addByte(byte(ord(CowOpKind.DelRange)))
  b.bufPutU32(uint32(startKey.len))
  b.addStr(startKey)
  b.bufPutU32(if hasStop: 1'u32 else: 0'u32)
  if hasStop:
    b.bufPutU32(uint32(stopKey.len))
    b.addStr(stopKey)
  else:
    b.bufPutU32(0'u32)

proc buildWalFrameFromRawOps(
    seqNo: uint64,
    opCount: int,
    part1: ptr UncheckedArray[byte],
    part1Len: int,
    part2: openArray[byte] = [],
): Result[seq[byte], CowError] {.gcsafe.} =
  ## Builds a CRC32-framed WAL frame directly from raw encoded op bytes.
  if uint64(opCount) > uint64(high(uint32)):
    return err(cowErr(cowFull, "WAL frame op count exceeds uint32 limit"))
  let payloadLen64 = 4'u64 + uint64(part1Len) + uint64(part2.len)
  if payloadLen64 > WalMaxPayloadBytes:
    return err(cowErr(cowFull, "WAL frame payload exceeds maximum 4GB limit"))
  let payloadLen = int(payloadLen64)
  let totalLen = WalHeaderSize + payloadLen
  var frame = newSeq[byte](totalLen)
  # Header [0..19]: magic(4) + version(4) + seqNo(8) + payloadLen(4)
  for i in 0 ..< 4:
    frame[i] = WalMagic[i]
  var v = FormatVersion
  for i in 0 ..< 4:
    frame[4 + i] = byte((v shr (i * 8)) and 0xFF'u32)
  for i in 0 ..< 8:
    frame[8 + i] = byte((seqNo shr (i * 8)) and 0xFF'u64)
  let plU32 = uint32(payloadLen64)
  for i in 0 ..< 4:
    frame[16 + i] = byte((plU32 shr (i * 8)) and 0xFF'u32)
  # Payload starts at WalHeaderSize (24): opCount(4) + part1 + part2
  let ocU32 = uint32(opCount)
  for i in 0 ..< 4:
    frame[WalHeaderSize + i] = byte((ocU32 shr (i * 8)) and 0xFF'u32)
  if part1Len > 0:
    copyMem(addr frame[WalHeaderSize + 4], part1, part1Len)
  if part2.len > 0:
    copyMem(addr frame[WalHeaderSize + 4 + part1Len], unsafeAddr part2[0], part2.len)
  # CRC32 over header[0..19] + payload[24 ..< totalLen]
  var crc = crc32Update(0xFFFFFFFF'u32, frame.toOpenArray(0, 19))
  crc = crc32Update(crc, frame.toOpenArray(WalHeaderSize, totalLen - 1))
  let finalCrc = not crc
  for i in 0 ..< 4:
    frame[20 + i] = byte((finalCrc shr (i * 8)) and 0xFF'u32)
  ok(frame)

# --- Lifecycle & handle refcounting ------------------------------------------

proc closeWalHandleLocked(st: ptr VolumeState) {.gcsafe.} =
  closeOsFile(st.walFile)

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
    raw.snapshots.freeVec()
    raw.scratchSlots.freeVec()
    raw.pendingOpBuf.freeBuf()
    raw.pendingOpCount = 0
    raw.ramSnap.freeBuf()
    raw.ramWal.freeBuf()
    raw.arena.destroyArena()
    for i in 0 ..< raw.nsLocks.len:
      freeCBytes(raw.nsLocks[i].ns)
      if not raw.nsLocks[i].lock.isNil:
        deinitLock(raw.nsLocks[i].lock[])
        cFree(raw.nsLocks[i].lock)
    raw.nsLocks.freeVec()
    freeCBytes(raw.dir)
  deinitLock(raw.lock)
  cFree(raw)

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
  ## Returns `true` if `v` is an uninitialized `Volume` handle.
  v.raw.isNil

func id*(v: Volume): uint32 {.inline.} =
  ## Returns the process-local numeric volume identifier (`0` if nil).
  if v.raw.isNil: 0'u32 else: v.raw.id

proc volumeById*(volId: uint32): Result[Volume, CowError] {.gcsafe.} =
  ## Looks up an open `Volume` by its numeric `volId` (thread-safe & gcsafe).
  ## Uses a CAS loop on `handleRefs > 0` so a closing volume can never be
  ## resurrected into a use-after-free.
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
        return err(cowErr(cowClosed, "volume #" & $volId & " is closing"))
  err(cowErr(cowNotFound, "volume #" & $volId & " is not open"))

# --- Disk I/O helpers (checked raw OS descriptors, rollback on error) --------

proc snapPath(dir: string): string {.inline.} =
  dir / "snapshot.cow"

proc snapTmpPath(dir: string): string {.inline.} =
  dir / "snapshot.cow.tmp"

proc walPath(dir: string): string {.inline.} =
  dir / "wal.cow"

proc walTmpPath(dir: string): string {.inline.} =
  dir / "wal.cow.tmp"

proc rollbackWalDiskLocked(st: ptr VolumeState, path: string, preSize: int64) {.gcsafe.} =
  ## Rewinds `wal.cow` back to `preSize` after a failed write or `fsync` so
  ## retries NEVER append behind partial bytes or write duplicate seq frames.
  if st.walFile.open:
    let tr = osTruncate(st.walFile, preSize)
    if tr.isOk:
      discard osSync(st.walFile)
      return
    closeWalHandleLocked(st)
  discard truncateFileInPlace(path, preSize, sync = true)

proc appendWalFrameDiskLocked(
    st: ptr VolumeState, frame: openArray[byte], sync: bool
): Result[void, CowError] {.gcsafe.} =
  let dirStr = st.dir.toString()
  let path = walPath(dirStr)
  if not st.walFile.open:
    let existed = fileExists(path)
    let fRes = openOsFile(path, omAppendCreate)
    if fRes.isErr:
      return err(fRes.error)
    st.walFile = fRes.value
    if not existed:
      st.walDirSynced = false

  let preSize = int64(st.walSize)
  let wRes = osWriteAll(st.walFile, frame)
  if wRes.isErr:
    rollbackWalDiskLocked(st, path, preSize)
    return err(wRes.error)
  if sync:
    let sr = osSync(st.walFile)
    if sr.isErr:
      rollbackWalDiskLocked(st, path, preSize)
      return err(cowErr(sr.error.kind, "WAL sync failed: " & $sr.error))
    if not st.walDirSynced:
      let dr = fsyncDir(dirStr)
      if dr.isErr:
        rollbackWalDiskLocked(st, path, preSize)
        return err(cowErr(dr.error.kind, "WAL dir fsync failed: " & $dr.error))
      st.walDirSynced = true
  ok()

# --- Internal locked operations (caller holds `st.lock`) ---------------------

func entryHandle(volId: uint32, ent: LiveEntry): BlockRef {.inline.} =
  BlockRef(
    volId: volId,
    slot: ent.slot,
    gen: ent.gen,
    offset: 0'u32,
    len: ent.size,
  )

proc applyOpLocked(st: ptr VolumeState, op: WalOp): Result[BlockRef, CowError] {.gcsafe.} =
  let arenaCtx = addr st.arena
  case op.kind
  of CowOpKind.Put:
    let hRes = st.arena.allocBlock(op.data)
    if hRes.isErr:
      return err(hRes.error)
    let h = hRes.value
    var oldEnt: LiveEntry
    let existed = st.entries.tryGet(op.key, oldEnt)
    let ver = if existed: oldEnt.version + 1'u64 else: 1'u64
    var replacedEnt: LiveEntry
    let didReplace = st.entries.putCow(
      op.key,
      LiveEntry(slot: h.slot, gen: h.gen, version: ver, size: h.len),
      replacedEnt,
      arenaCtx,
      arenaRetainEntry,
      arenaReleaseEntry,
    )
    if didReplace:
      st.arena.releaseSlot(replacedEnt.slot)
    ok(h)
  of CowOpKind.Patch:
    var oldEnt: LiveEntry
    if not st.entries.tryGet(op.key, oldEnt):
      let hRes = st.arena.allocZeroPaddedBlock(op.offset, op.data)
      if hRes.isErr:
        return err(hRes.error)
      let h = hRes.value
      var dummy: LiveEntry
      discard st.entries.putCow(
        op.key,
        LiveEntry(slot: h.slot, gen: h.gen, version: 1'u64, size: h.len),
        dummy,
        arenaCtx,
        arenaRetainEntry,
        arenaReleaseEntry,
      )
      return ok(h)
    # CRITICAL: path-copy shared B-tree nodes FIRST so any snapshot sharing this
    # leaf retains its own logicalRef on oldEnt.slot -> patchBlock forces CoW!
    discard st.entries.ensurePathUniqueCow(
      op.key, arenaCtx, arenaRetainEntry, arenaReleaseEntry
    )
    let pRes = st.arena.patchBlock(oldEnt.slot, op.offset, op.data)
    if pRes.isErr:
      return err(pRes.error)
    let newH = pRes.value.handle
    var replacedEnt: LiveEntry
    # Note: patchBlock already released oldEnt.slot if it CoW-cloned, or reused
    # it in-place (with bumped gen), so we MUST NOT release replacedEnt.slot!
    discard st.entries.putCow(
      op.key,
      LiveEntry(slot: newH.slot, gen: newH.gen, version: oldEnt.version + 1'u64, size: newH.len),
      replacedEnt,
      arenaCtx,
      arenaRetainEntry,
      arenaReleaseEntry,
    )
    ok(newH)
  of CowOpKind.Clone:
    let dstKey = cowString(op.data)
    var srcEnt: LiveEntry
    if not st.entries.tryGet(op.key, srcEnt):
      return err(cowErr(cowNotFound, "source key not found"))
    st.arena.retainSlot(srcEnt.slot)
    var oldDst: LiveEntry
    let existed = st.entries.tryGet(dstKey, oldDst)
    let ver = if existed: oldDst.version + 1'u64 else: 1'u64
    var replacedEnt: LiveEntry
    let didReplace = st.entries.putCow(
      dstKey,
      LiveEntry(slot: srcEnt.slot, gen: srcEnt.gen, version: ver, size: srcEnt.size),
      replacedEnt,
      arenaCtx,
      arenaRetainEntry,
      arenaReleaseEntry,
    )
    if didReplace:
      st.arena.releaseSlot(replacedEnt.slot)
    ok(entryHandle(st.id, srcEnt))
  of CowOpKind.Del:
    var oldEnt: LiveEntry
    if st.entries.delCow(op.key, oldEnt, arenaCtx, arenaRetainEntry, arenaReleaseEntry):
      st.arena.releaseSlot(oldEnt.slot)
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
      var oldEnt: LiveEntry
      if st.entries.delCow(item[0], oldEnt, arenaCtx, arenaRetainEntry, arenaReleaseEntry):
        st.arena.releaseSlot(oldEnt.slot)
    ok(BlockRef())

proc recoverFromBuffersLocked(
    st: ptr VolumeState,
    hasSnapFile: bool,
    snapBuf: openArray[byte],
    walBuf: openArray[byte],
    outValidWalLen: var int,
): Result[tuple[recoveredSeq: uint64, truncatedTail: bool], CowError] {.gcsafe.} =
  ## Validates snapshot & WAL FIRST (never destroys live RAM if validation fails
  ## with `corruptMiddle` or a corrupted snapshot), then rebuilds `st.entries`
  ## and `st.arena` cleanly.
  if hasSnapFile and snapBuf.len == 0:
    return err(cowErr(cowCorrupt, "snapshot file is empty (0 bytes)"))

  var decSnap: DecodedSnapshot
  var snapSeq = 0'u64
  if snapBuf.len > 0:
    let snapRes = decodeSnapshot(snapBuf)
    if snapRes.isErr:
      return err(cowErr(snapRes.error.kind, "failed to load snapshot: " & $snapRes.error))
    decSnap = snapRes.value
    snapSeq = decSnap.lastFrameSeq

  var decodedWal: WalDecodeResult
  var truncated = false
  outValidWalLen = walBuf.len
  if walBuf.len > 0:
    decodedWal = decodeWalFrames(walBuf, sinceSeq = snapSeq)
    if decodedWal.corruptMiddle and not st.allowTruncateCorruptMidWal:
      return err(
        cowErr(
          cowCorrupt,
          "corrupted WAL frame detected in middle of WAL at byte " &
          $decodedWal.validBytes & " (refusing to silently discard later frames)",
        )
      )
    # Check snapshot-to-WAL continuity (rejects missing/stale snapshot gaps!).
    if decodedWal.frames.len > 0:
      let expectedFirst = snapSeq + 1'u64
      if decodedWal.frames[0].seqNo != expectedFirst:
        return err(
          cowErr(
            cowCorrupt,
            "WAL continuity gap: expected seq #" & $expectedFirst &
            " after snapshot seq #" & $snapSeq & ", got #" & $decodedWal.frames[0].seqNo,
          )
        )
      for i in 1 ..< decodedWal.frames.len:
        if decodedWal.frames[i].seqNo != decodedWal.frames[i - 1].seqNo + 1'u64:
          return err(
            cowErr(
              cowCorrupt,
              "WAL sequence discontinuity: expected #" &
              $(decodedWal.frames[i - 1].seqNo + 1'u64) & ", got #" &
              $decodedWal.frames[i].seqNo,
            )
          )
    truncated = decodedWal.truncatedTail
    if truncated:
      outValidWalLen = decodedWal.validBytes

  # Validation passed -> now reset live state and replay cleanly!
  st.entries.clear()
  clearSnapshotsLocked(st)
  st.scratchSlots.clear()
  st.pendingOpBuf.clear()
  st.pendingOpCount = 0
  st.arena.resetAll()
  st.durableFrameSeq = snapSeq
  st.walBaseSeq = snapSeq
  st.snapSize = snapBuf.len

  let arenaCtx = addr st.arena
  if snapBuf.len > 0:
    var blockRefs = newSeqOfCap[BlockRef](decSnap.blocks.len)
    var blockUsed = newSeq[bool](decSnap.blocks.len)
    for b in decSnap.blocks:
      let hRes = st.arena.allocBlock(b)
      if hRes.isErr:
        return err(cowErr(hRes.error.kind, "failed to load snapshot block: " & $hRes.error))
      blockRefs.add(hRes.value)
    for e in decSnap.entries:
      let bi = int(e.blockIdx)
      let h = blockRefs[bi]
      if blockUsed[bi]:
        st.arena.retainSlot(h.slot)
      else:
        blockUsed[bi] = true
      var dummy: LiveEntry
      discard st.entries.putCow(
        e.key,
        LiveEntry(slot: h.slot, gen: h.gen, version: e.version, size: h.len),
        dummy,
        arenaCtx,
        arenaRetainEntry,
        arenaReleaseEntry,
      )
    for bi in 0 ..< blockRefs.len:
      if not blockUsed[bi]:
        st.arena.releaseSlot(blockRefs[bi].slot)

  for frame in decodedWal.frames:
    for op in frame.ops:
      let r = applyOpLocked(st, op)
      if r.isErr:
        return err(
          cowErr(r.error.kind, "failed replaying WAL frame #" & $frame.seqNo & ": " & $r.error)
        )
    st.durableFrameSeq = frame.seqNo

  st.walSize = outValidWalLen
  if truncated and st.dir.len > 0:
    closeWalHandleLocked(st)
    let w = truncateFileInPlace(walPath(st.dir.toString()), int64(outValidWalLen), sync = true)
    if w.isErr:
      return err(w.error)

  ok((st.durableFrameSeq, truncated))

proc saveLocked(st: ptr VolumeState): Result[uint64, CowError] {.gcsafe.} =
  ## Atomically writes a deduplicated snapshot BEFORE clearing `pendingOpBuf`
  ## or advancing `durableFrameSeq`, so a disk-full failure loses zero state.
  let targetSeq =
    if st.pendingOpCount > 0: st.durableFrameSeq + 1'u64
    else: st.durableFrameSeq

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

  let encRes = encodeSnapshot(targetSeq, snapBlocks, snapEntries)
  if encRes.isErr:
    return err(encRes.error)
  let encoded = encRes.value

  if st.dir.len > 0:
    let dirStr = st.dir.toString()
    # 1. Write snapshot.cow.tmp -> fsync -> rename -> fsyncDir FIRST!
    let w = atomicWriteFile(snapTmpPath(dirStr), snapPath(dirStr), encoded, sync = true)
    if w.isErr:
      return err(w.error)
    # 2. Snapshot is now durable on disk -> advance seq & clear pendingOps!
    st.durableFrameSeq = targetSeq
    st.walBaseSeq = targetSeq
    st.pendingOpBuf.clear()
    st.pendingOpCount = 0
    st.snapSize = encoded.len
    # 3. Now truncate wal.cow to 0 (if this fails, snapshot is STILL valid and
    #    stale WAL frames <= targetSeq are ignored safely on reopen!).
    closeWalHandleLocked(st)
    let wp = walPath(dirStr)
    if fileExists(wp):
      let tw = truncateFileInPlace(wp, 0'i64, sync = true)
      if tw.isErr:
        return err(tw.error)
      st.walDirSynced = true
    st.walSize = 0
  else:
    st.ramSnap.clear()
    st.ramSnap.addBytes(encoded)
    st.ramWal.clear()
    st.durableFrameSeq = targetSeq
    st.walBaseSeq = targetSeq
    st.pendingOpBuf.clear()
    st.pendingOpCount = 0
    st.snapSize = encoded.len
    st.walSize = 0
  ok(st.durableFrameSeq)

proc shouldAutoCompactLocked(st: ptr VolumeState): bool {.inline, gcsafe.} =
  if st.autoCompactWalBytes <= 0:
    return false
  let ratioFloor =
    if st.autoCompactWalRatio > 0:
      let prod = st.arena.liveBytes * uint64(st.autoCompactWalRatio)
      int(min(prod, uint64(high(int))))
    else:
      0
  let threshold = max(st.autoCompactWalBytes, ratioFloor)
  st.walSize >= threshold

proc flushLocked(st: ptr VolumeState, sync: bool): Result[uint64, CowError] {.gcsafe.} =
  if not st.trackWal:
    return err(cowErr(cowInvalidArg, "WAL tracking is disabled on this RAM volume"))
  if st.pendingOpCount == 0:
    return ok(st.durableFrameSeq)
  let nextSeq = st.durableFrameSeq + 1'u64
  let frameRes = buildWalFrameFromRawOps(
    nextSeq, st.pendingOpCount, st.pendingOpBuf.data, st.pendingOpBuf.len
  )
  if frameRes.isErr:
    return err(frameRes.error)
  let frame = frameRes.value
  if st.dir.len > 0:
    let a = appendWalFrameDiskLocked(st, frame, sync = sync)
    if a.isErr:
      return err(a.error)
  else:
    st.ramWal.addBytes(frame)
  st.walSize += frame.len
  st.durableFrameSeq = nextSeq
  st.pendingOpBuf.clear()
  st.pendingOpCount = 0
  if shouldAutoCompactLocked(st):
    # Frame is already durable; best-effort auto-compaction failure must not
    # falsely report that the durable flush failed.
    discard saveLocked(st)
  ok(nextSeq)

# --- Batch pre-validation (ensures true all-or-nothing atomicity) ------------

proc validateOpsBatchLocked(
    st: ptr VolumeState,
    ops: openArray[WalOp],
    includePendingWal: bool,
): Result[void, CowError] {.gcsafe.} =
  var walBytes64 =
    if includePendingWal: 4'u64 + uint64(st.pendingOpBuf.len)
    else: 4'u64
  var totalOpCount =
    if includePendingWal: uint64(st.pendingOpCount)
    else: 0'u64
  var worstAddBytes = 0'u64
  # Track simulated key state: size >= 0 means key exists with that size; -1 means deleted.
  var simSizes = initTable[string, int64]()
  var deletedRanges: seq[tuple[startKey: string, hasStop: bool, stopKey: string]]

  proc keySimSize(k: string): int64 =
    if k in simSizes:
      return simSizes.getOrDefault(k)
    for dr in deletedRanges:
      if k >= dr.startKey and (not dr.hasStop or k < dr.stopKey):
        return -1'i64
    var ent: LiveEntry
    if st.entries.tryGet(k, ent):
      return int64(ent.size)
    -1'i64

  for op in ops:
    inc totalOpCount
    if totalOpCount > uint64(high(uint32)):
      return err(cowErr(cowFull, "batch op count exceeds uint32 limit"))
    let szRes = opEncodedSize(op)
    if szRes.isErr:
      return err(szRes.error)
    if includePendingWal:
      if szRes.value > WalMaxPayloadBytes or walBytes64 > WalMaxPayloadBytes - szRes.value:
        return err(cowErr(cowFull, "WAL frame payload exceeds maximum 4GB limit"))
      walBytes64 += szRes.value

    case op.kind
    of CowOpKind.Put:
      let need = uint64(op.data.len)
      if need > uint64(high(uint32)) or need + uint64(sizeof(BlockHeader)) > uint64(high(int)):
        return err(cowErr(cowFull, "block exceeds maximum 4GB size"))
      worstAddBytes += need
      simSizes[op.key] = int64(need)
    of CowOpKind.Patch:
      if op.offset < 0'i64:
        return err(cowErr(cowInvalidArg, "negative patch offset"))
      if op.offset > int64(high(uint32)):
        return err(cowErr(cowFull, "patched block exceeds maximum 4GB size"))
      let curSz = keySimSize(op.key)
      let baseLen = if curSz >= 0'i64: uint64(curSz) else: 0'u64
      let endPos = uint64(op.offset) + uint64(op.data.len)
      let newLen = max(baseLen, endPos)
      if newLen > uint64(high(uint32)) or newLen + uint64(sizeof(BlockHeader)) > uint64(high(int)):
        return err(cowErr(cowFull, "patched block exceeds maximum 4GB size"))
      worstAddBytes += newLen
      simSizes[op.key] = int64(newLen)
    of CowOpKind.Clone:
      let srcSz = keySimSize(op.key)
      if srcSz < 0'i64:
        return err(cowErr(cowNotFound, "source key not found"))
      simSizes[cowString(op.data)] = srcSz
    of CowOpKind.Del:
      simSizes[op.key] = -1'i64
    of CowOpKind.DelRange:
      let hasStop = op.offset != 0'i64
      let stopKey = if hasStop: cowString(op.data) else: ""
      deletedRanges.add((op.key, hasStop, stopKey))
      var toMark: seq[string]
      for k in simSizes.keys:
        if k >= op.key and (not hasStop or k < stopKey):
          toMark.add(k)
      for k in toMark:
        simSizes[k] = -1'i64

  if st.arena.maxBytes > 0'u64 and
      (worstAddBytes > st.arena.maxBytes or st.arena.liveBytes > st.arena.maxBytes - worstAddBytes):
    return err(cowErr(cowFull, "volume full (ENOSPC)"))
  ok()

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
    trackWal = true,
): Result[Volume, CowError] =
  ## Opens a persistent Copy-on-Write shared memory volume.
  ## * `dir = ""`: RAM-backed volume (identical CRC32 WAL & snapshot framing in
  ##   memory when `trackWal = true`; set `trackWal = false` for zero-WAL
  ##   in-memory shared-heap use without unbounded `pendingOps` growth).
  ## * `dir = "/path/to/dir"`: directory-backed durable volume protected by an
  ##   exclusive OS directory lock (`<dir>/.lock`), persisting `snapshot.cow` +
  ##   `wal.cow` via checked raw-FD I/O (`fsync`, `fsync(dirfd)`, `ftruncate`).
  ## * `deleteData = true`: acquires `<dir>/.lock` FIRST, then removes only
  ##   `nim-cow`'s own files (`snapshot.cow`, `wal.cow`, `*.tmp`) without
  ##   touching unrelated files or bypassing an active lock.
  ## * `autoCompactWalBytes > 0`: automatically runs `save()` after `flush()`
  ##   whenever `walBytes >= max(autoCompactWalBytes, liveBytes * autoCompactWalRatio)`.
  if dir.len > 0 and not trackWal:
    return err(cowErr(cowInvalidArg, "trackWal=false is only valid for RAM-only volumes"))
  var dirLock: DirLock
  if dir.len > 0:
    try:
      if not dirExists(dir):
        if createDir:
          os.createDir(dir)
        else:
          return err(cowErr(cowNotFound, "volume directory does not exist: `" & dir & "`"))
    except CatchableError as e:
      return err(cowErr(cowIo, "cannot prepare volume directory `" & dir & "`: " & e.msg))
    # CRITICAL: acquire exclusive lock BEFORE deleteData touches any files!
    let lkRes = acquireDirLock(dir)
    if lkRes.isErr:
      return err(lkRes.error)
    dirLock = lkRes.value
    if deleteData:
      for path in [snapPath(dir), snapTmpPath(dir), walPath(dir), walTmpPath(dir)]:
        let ur = unlinkFileSafe(path, syncDir = false)
        if ur.isErr:
          releaseDirLock(dirLock)
          return err(ur.error)
      let dr = fsyncDir(dir)
      if dr.isErr:
        releaseDirLock(dirLock)
        return err(dr.error)

  let raw = cast[ptr VolumeState](cCalloc(1, sizeof(VolumeState)))
  raw.dir = initCBytes(dir)
  raw.dirLock = dirLock
  raw.verifyOnRead = verifyOnRead
  raw.trackWal = trackWal
  raw.autoCompactWalBytes = max(0, autoCompactWalBytes)
  raw.autoCompactWalRatio = max(0, autoCompactWalRatio)
  raw.allowTruncateCorruptMidWal = allowTruncateCorruptMidWal
  raw.arena = initArena(0'u32, maxBytes = maxBytes)
  raw.entries = initBTree[string, LiveEntry]()
  raw.handleRefs.store(1, moRelaxed)
  initLock(raw.lock)
  discard allocAndRegisterVolume(raw)

  if dir.len > 0:
    discard unlinkFileSafe(snapTmpPath(dir), syncDir = false)
    discard unlinkFileSafe(walTmpPath(dir), syncDir = false)
    let sRes = readAllBytesEx(snapPath(dir))
    if sRes.isErr:
      destroyState(raw)
      return err(sRes.error)
    let wRes = readAllBytesEx(walPath(dir))
    if wRes.isErr:
      destroyState(raw)
      return err(wRes.error)
    raw.walDirSynced = wRes.value.exists
    var recErr: CowError
    var hasRecErr = false
    withLock raw.lock:
      var validWalLen = wRes.value.data.len
      let rec = recoverFromBuffersLocked(
        raw, sRes.value.exists, sRes.value.data, wRes.value.data, validWalLen
      )
      if rec.isErr:
        recErr = rec.error
        hasRecErr = true
    if hasRecErr:
      destroyState(raw)
      return err(recErr)

  ok(Volume(raw: raw))

proc close*(v: Volume, flushFirst = false): Result[void, CowError] {.discardable.} =
  ## Closes `v`, optionally flushing buffered writes first (propagating any
  ## flush error while still releasing the lock and memory), unregisters `v.id`,
  ## and releases all arena blocks and snapshots. Safe to call more than once.
  ##
  ## Note: `flushFirst` defaults to `false` (explicit transaction semantics) so
  ## `defer: vol.close()` never commits partial uncommitted writes on error exit.
  if v.raw.isNil:
    return ok()
  unregisterVolume(v.raw.id)
  var flushErr: CowError
  var hadFlushErr = false
  withLock v.raw.lock:
    if v.raw.closed:
      return ok()
    if flushFirst and v.raw.trackWal and v.raw.pendingOpCount > 0:
      let fr = flushLocked(v.raw, sync = true)
      if fr.isErr:
        flushErr = fr.error
        hadFlushErr = true
    v.raw.closed = true
    closeWalHandleLocked(v.raw)
    releaseDirLock(v.raw.dirLock)
    v.raw.entries.clear()
    clearSnapshotsLocked(v.raw)
    v.raw.scratchSlots.clear()
    v.raw.pendingOpBuf.clear()
    v.raw.pendingOpCount = 0
    v.raw.arena.resetAll()
  if hadFlushErr:
    return err(flushErr)
  ok()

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
      pendingOps: v.raw.pendingOpCount,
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
  if uint64(key.len) > uint64(high(uint32)):
    return err(cowErr(cowFull, "key exceeds 4GB limit"))
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    let hRes = v.raw.arena.allocBlock(data)
    if hRes.isErr:
      return err(hRes.error)
    let h = hRes.value
    var oldEnt: LiveEntry
    let existed = v.raw.entries.tryGet(key, oldEnt)
    let ver = if existed: oldEnt.version + 1'u64 else: 1'u64
    var replacedEnt: LiveEntry
    let didReplace = v.raw.entries.putCow(
      key,
      LiveEntry(slot: h.slot, gen: h.gen, version: ver, size: h.len),
      replacedEnt,
      addr v.raw.arena,
      arenaRetainEntry,
      arenaReleaseEntry,
    )
    if didReplace:
      v.raw.arena.releaseSlot(replacedEnt.slot)
    if v.raw.trackWal:
      appendRawPutOp(v.raw.pendingOpBuf, key, data)
      inc v.raw.pendingOpCount
    return ok((h, existed))

proc put*(v: Volume, key: string, data: openArray[byte]): Result[BlockRef, CowError] =
  ## Stores `data` under binary `key` (copy-on-write; old snapshots stay frozen)
  ## and buffers a `Put` op for the next `flush()`.
  let r = v.putEx(key, data)
  if r.isErr:
    return err(r.error)
  ok(r.value.handle)

proc put*(v: Volume, key: uint64, data: openArray[byte]): Result[BlockRef, CowError] =
  ## Stores `data` under sortable 8-byte big-endian key `cowKey(key)`.
  v.put(cowKey(key), data)

proc put*(v: Volume, key: string, text: string): Result[BlockRef, CowError] =
  ## Stores raw bytes of `text` under binary `key`.
  v.put(key, cowBytes(text))

proc put*(v: Volume, key: uint64, text: string): Result[BlockRef, CowError] =
  ## Stores raw bytes of `text` under sortable 8-byte big-endian key `cowKey(key)`.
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
  if uint64(key.len) > uint64(high(uint32)):
    return err(cowErr(cowFull, "key exceeds 4GB limit"))
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    var oldEnt: LiveEntry
    let existed = v.raw.entries.tryGet(key, oldEnt)
    let curVer = if existed: oldEnt.version else: 0'u64
    if curVer != expectedVersion:
      return err(
        cowErr(
          cowVersionMismatch,
          "version conflict: expected " & $expectedVersion & ", actual " & $curVer,
        )
      )
    let hRes = v.raw.arena.allocBlock(data)
    if hRes.isErr:
      return err(hRes.error)
    let h = hRes.value
    let ver = curVer + 1'u64
    var replacedEnt: LiveEntry
    let didReplace = v.raw.entries.putCow(
      key,
      LiveEntry(slot: h.slot, gen: h.gen, version: ver, size: h.len),
      replacedEnt,
      addr v.raw.arena,
      arenaRetainEntry,
      arenaReleaseEntry,
    )
    if didReplace:
      v.raw.arena.releaseSlot(replacedEnt.slot)
    if v.raw.trackWal:
      appendRawPutOp(v.raw.pendingOpBuf, key, data)
      inc v.raw.pendingOpCount
    let hdr = v.raw.arena.slots[int(h.slot)].hdr
    return ok(EntryMeta(handle: h, version: ver, size: hdr.len, crc: hdr.crc))

proc putIfVersion*(
    v: Volume, key: uint64, expectedVersion: uint64, data: openArray[byte]
): Result[EntryMeta, CowError] =
  v.putIfVersion(cowKey(key), expectedVersion, data)

proc patch*(
    v: Volume, key: string, offset: int, delta: openArray[byte]
): Result[BlockRef, CowError] =
  ## Copy-on-Write partial update at `offset`:
  ## * Mutates in place with zero allocation when unshared, advancing `gen` so
  ##   pre-patch `BlockRef` handles stay strictly immutable (`cowStaleHandle`).
  ## * Clones a new block automatically when shared by a snapshot, clone, or
  ##   concurrent reader.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  if offset < 0:
    return err(cowErr(cowInvalidArg, "negative patch offset"))
  if int64(offset) > int64(high(uint32)):
    return err(cowErr(cowFull, "patch offset exceeds 4GB limit"))
  if uint64(key.len) > uint64(high(uint32)):
    return err(cowErr(cowFull, "key exceeds 4GB limit"))
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    let op = WalOp(kind: CowOpKind.Patch, key: key, offset: int64(offset), data: @delta)
    let r = applyOpLocked(v.raw, op)
    if r.isErr:
      return err(r.error)
    if v.raw.trackWal:
      appendRawPatchOp(v.raw.pendingOpBuf, key, uint32(offset), delta)
      inc v.raw.pendingOpCount
    return ok(r.value)

proc patch*(
    v: Volume, key: uint64, offset: int, delta: openArray[byte]
): Result[BlockRef, CowError] =
  v.patch(cowKey(key), offset, delta)

proc clone*(v: Volume, srcKey, dstKey: string): Result[BlockRef, CowError] =
  ## O(1) Copy-on-Write `reflink` clone (`cp --reflink=always`): `dstKey` shares
  ## the exact same physical block as `srcKey` until either key is mutated, and
  ## logs a compact O(1) `Clone` op in the WAL (no payload byte duplication!).
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  if uint64(srcKey.len) > uint64(high(uint32)) or uint64(dstKey.len) > uint64(high(uint32)):
    return err(cowErr(cowFull, "key exceeds 4GB limit"))
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    var srcEnt: LiveEntry
    if not v.raw.entries.tryGet(srcKey, srcEnt):
      return err(cowErr(cowNotFound, "source key not found"))
    v.raw.arena.retainSlot(srcEnt.slot)
    var oldDst: LiveEntry
    let existed = v.raw.entries.tryGet(dstKey, oldDst)
    let ver = if existed: oldDst.version + 1'u64 else: 1'u64
    var replacedEnt: LiveEntry
    let didReplace = v.raw.entries.putCow(
      dstKey,
      LiveEntry(slot: srcEnt.slot, gen: srcEnt.gen, version: ver, size: srcEnt.size),
      replacedEnt,
      addr v.raw.arena,
      arenaRetainEntry,
      arenaReleaseEntry,
    )
    if didReplace:
      v.raw.arena.releaseSlot(replacedEnt.slot)
    if v.raw.trackWal:
      appendRawCloneOp(v.raw.pendingOpBuf, srcKey, dstKey)
      inc v.raw.pendingOpCount
    return ok(entryHandle(v.raw.id, srcEnt))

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
    var oldEnt: LiveEntry
    let existed = v.raw.entries.delCow(
      key, oldEnt, addr v.raw.arena, arenaRetainEntry, arenaReleaseEntry
    )
    if existed:
      v.raw.arena.releaseSlot(oldEnt.slot)
      if v.raw.trackWal:
        appendRawDelOp(v.raw.pendingOpBuf, key)
        inc v.raw.pendingOpCount
    return ok(existed)

proc del*(v: Volume, key: uint64): Result[bool, CowError] =
  v.del(cowKey(key))

proc delRange*(
    v: Volume,
    startKey = Opt.none(string),
    stopKey = Opt.none(string),
): Result[int, CowError] =
  ## Deletes all keys in half-open byte range `[startKey, stopKey)` (omitted
  ## bounds are open-ended), returning the number of keys removed, and buffers
  ## one atomic `DelRange` WAL op.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  let sk = startKey.get("")
  let hasStop = stopKey.isSome
  let ek = if hasStop: stopKey.get() else: ""
  if uint64(sk.len) > uint64(high(uint32)) or uint64(ek.len) > uint64(high(uint32)):
    return err(cowErr(cowFull, "key exceeds 4GB limit"))
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    let count = v.raw.entries.countRange(
      hasStart = startKey.isSome, startKey = sk, hasStop = hasStop, stopKey = ek
    )
    if count > 0:
      let op = WalOp(
        kind: CowOpKind.DelRange,
        key: sk,
        offset: if hasStop: 1'i64 else: 0'i64,
        data: if hasStop: cowBytes(ek) else: @[],
      )
      discard applyOpLocked(v.raw, op)
      if v.raw.trackWal:
        appendRawDelRangeOp(v.raw.pendingOpBuf, sk, hasStop, ek)
        inc v.raw.pendingOpCount
    return ok(count)

proc delRange*(v: Volume, startKey, stopKey: string): Result[int, CowError] =
  ## Deletes all keys in bounded half-open byte range `[startKey, stopKey)`.
  v.delRange(Opt.some(startKey), Opt.some(stopKey))

proc delPrefix*(v: Volume, prefix: string): Result[int, CowError] =
  ## Deletes all keys starting with binary `prefix`, returning how many were removed.
  let (hasStop, stopKey) = prefixStop(prefix)
  v.delRange(
    startKey = if prefix.len > 0: Opt.some(prefix) else: Opt.none(string),
    stopKey = if hasStop: Opt.some(stopKey) else: Opt.none(string),
  )

proc commit*(
    v: Volume, batch: WriteBatch, flushNow = false, sync = true
): Result[void, CowError] =
  ## Applies every op in `batch` atomically under the volume lock. Pre-validates
  ## every op's bounds, source keys, quota, and WAL frame size BEFORE mutating
  ## live RAM or writing to disk.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  if batch.ops.len == 0:
    return ok()
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    if flushNow and not v.raw.trackWal:
      return err(cowErr(cowInvalidArg, "WAL tracking is disabled on this RAM volume"))

    let valRes = validateOpsBatchLocked(v.raw, batch.ops, includePendingWal = v.raw.trackWal)
    if valRes.isErr:
      return err(valRes.error)

    if flushNow:
      # Encode batch ops and persist combined WAL frame BEFORE mutating live RAM!
      var batchBuf: CBuf
      defer: batchBuf.freeBuf()
      for op in batch.ops:
        appendEncodedOp(batchBuf, op)
      let nextSeq = v.raw.durableFrameSeq + 1'u64
      let frameRes = buildWalFrameFromRawOps(
        nextSeq,
        v.raw.pendingOpCount + batch.ops.len,
        v.raw.pendingOpBuf.data,
        v.raw.pendingOpBuf.len,
        batchBuf.asOpenArray(),
      )
      if frameRes.isErr:
        return err(frameRes.error)
      let frame = frameRes.value
      if v.raw.dir.len > 0:
        let a = appendWalFrameDiskLocked(v.raw, frame, sync = sync)
        if a.isErr:
          return err(a.error)
      else:
        v.raw.ramWal.addBytes(frame)
      v.raw.walSize += frame.len
      v.raw.durableFrameSeq = nextSeq
      v.raw.pendingOpBuf.clear()
      v.raw.pendingOpCount = 0
      for op in batch.ops:
        let r = applyOpLocked(v.raw, op)
        if r.isErr:
          return err(r.error)
      if shouldAutoCompactLocked(v.raw):
        discard saveLocked(v.raw)
      return ok()

    for op in batch.ops:
      let r = applyOpLocked(v.raw, op)
      if r.isErr:
        return err(r.error)
      if v.raw.trackWal:
        appendEncodedOp(v.raw.pendingOpBuf, op)
        inc v.raw.pendingOpCount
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
    scratchInclLocked(v.raw, hRes.value.slot)
    return ok(hRes.value)

proc alloc*(v: Volume, text: string): Result[BlockRef, CowError] =
  v.alloc(cowBytes(text))

proc link*(v: Volume, h: BlockRef, key: string): Result[EntryMeta, CowError] =
  ## Promotes a volatile `alloc()`ed block `h` into the persistent KV map under
  ## `key` with ZERO byte copy in RAM, releasing the scratch pin and queueing
  ## a WAL `Put` for the next `flush()`.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  if uint64(key.len) > uint64(high(uint32)):
    return err(cowErr(cowFull, "key exceeds 4GB limit"))
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    let hdrRes = v.raw.arena.resolveSlot(h)
    if hdrRes.isErr:
      return err(hdrRes.error)
    if h.offset != 0'u32 or h.len != hdrRes.value.len:
      return err(cowErr(cowInvalidArg, "cannot link a sub-slice; link the full BlockRef"))
    let hdr = hdrRes.value
    # Transfer ownership from scratch pin if present; otherwise retain 1 new ref.
    if not scratchExclLocked(v.raw, h.slot):
      v.raw.arena.retainSlot(h.slot)
    var oldEnt: LiveEntry
    let existed = v.raw.entries.tryGet(key, oldEnt)
    let ver = if existed: oldEnt.version + 1'u64 else: 1'u64
    var replacedEnt: LiveEntry
    let didReplace = v.raw.entries.putCow(
      key,
      LiveEntry(slot: h.slot, gen: h.gen, version: ver, size: hdr.len),
      replacedEnt,
      addr v.raw.arena,
      arenaRetainEntry,
      arenaReleaseEntry,
    )
    if didReplace:
      v.raw.arena.releaseSlot(replacedEnt.slot)
    if v.raw.trackWal:
      let dp = dataPtr(hdr)
      if hdr.len > 0'u32:
        appendRawPutOp(v.raw.pendingOpBuf, key, dp.toOpenArray(0, int(hdr.len) - 1))
      else:
        var empty: array[0, byte]
        appendRawPutOp(v.raw.pendingOpBuf, key, empty)
      inc v.raw.pendingOpCount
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
    if not scratchExclLocked(v.raw, h.slot):
      return err(cowErr(cowStaleHandle, "block handle is not an active scratch allocation"))
    v.raw.arena.releaseSlot(h.slot)
    return ok()

# --- Lookups, O(1) MVCC Snapshots, and Unlocked Zero-Copy Reads --------------

proc exists*(v: Volume, key: string): bool =
  ## Returns `true` if `key` currently exists in `v` (returns `false` if nil or closed).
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
    startKey = Opt.none(string),
    stopKey = Opt.none(string),
    reverse = false,
    limit = 0,
): Result[seq[tuple[key: string, handle: BlockRef]], CowError] =
  ## Returns `(key, BlockRef)` pairs in half-open byte range `[startKey, stopKey)`
  ## in ascending (`reverse = false`) or descending (`reverse = true`) order.
  ## Omitted bounds are open-ended; pass `scanRange("a", "z")` for bounded ranges.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  if limit < 0:
    return err(cowErr(cowInvalidArg, "negative scan limit"))
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    let rawItems = v.raw.entries.scanRange(
      hasStart = startKey.isSome,
      startKey = startKey.get(""),
      hasStop = stopKey.isSome,
      stopKey = stopKey.get(""),
      reverse = reverse,
      limit = limit,
    )
    var outItems = newSeqOfCap[tuple[key: string, handle: BlockRef]](rawItems.len)
    let vid = v.raw.id
    for item in rawItems:
      outItems.add((item[0], entryHandle(vid, item[1])))
    return ok(outItems)

proc scanRange*(
    v: Volume,
    startKey, stopKey: string,
    reverse = false,
    limit = 0,
): Result[seq[tuple[key: string, handle: BlockRef]], CowError] =
  ## Returns `(key, BlockRef)` pairs in bounded half-open byte range `[startKey, stopKey)`.
  v.scanRange(Opt.some(startKey), Opt.some(stopKey), reverse = reverse, limit = limit)

proc scanBetween*(
    v: Volume,
    startKey, stopKey: string,
    reverse = false,
    limit = 0,
): Result[seq[tuple[key: string, handle: BlockRef]], CowError] =
  ## Alias for bounded `scanRange(startKey, stopKey, reverse, limit)`.
  v.scanRange(Opt.some(startKey), Opt.some(stopKey), reverse = reverse, limit = limit)

proc scanPrefix*(
    v: Volume, prefix: string, reverse = false, limit = 0
): Result[seq[tuple[key: string, handle: BlockRef]], CowError] =
  ## Returns all `(key, BlockRef)` pairs starting with binary `prefix` in
  ## ascending or descending byte order.
  let (hasStop, stopKey) = prefixStop(prefix)
  v.scanRange(
    startKey = if prefix.len > 0: Opt.some(prefix) else: Opt.none(string),
    stopKey = if hasStop: Opt.some(stopKey) else: Opt.none(string),
    reverse = reverse,
    limit = limit,
  )

proc countRange*(
    v: Volume,
    startKey = Opt.none(string),
    stopKey = Opt.none(string),
): Result[int, CowError] =
  ## Counts live keys in half-open byte range `[startKey, stopKey)`.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    return ok(
      v.raw.entries.countRange(
        hasStart = startKey.isSome,
        startKey = startKey.get(""),
        hasStop = stopKey.isSome,
        stopKey = stopKey.get(""),
      )
    )

proc countRange*(v: Volume, startKey, stopKey: string): Result[int, CowError] =
  ## Counts live keys in bounded half-open byte range `[startKey, stopKey)`.
  v.countRange(Opt.some(startKey), Opt.some(stopKey))

proc countBetween*(v: Volume, startKey, stopKey: string): Result[int, CowError] =
  ## Alias for bounded `countRange(startKey, stopKey)`.
  v.countRange(Opt.some(startKey), Opt.some(stopKey))

proc countPrefix*(v: Volume, prefix: string): Result[int, CowError] =
  ## Counts live keys starting with binary `prefix`.
  let (hasStop, stopKey) = prefixStop(prefix)
  v.countRange(
    startKey = if prefix.len > 0: Opt.some(prefix) else: Opt.none(string),
    stopKey = if hasStop: Opt.some(stopKey) else: Opt.none(string),
  )

proc stat*(v: Volume, key: string): Result[EntryMeta, CowError] =
  ## Returns metadata (`BlockRef`, version, byte size, CRC32) for `key`.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    var ent: LiveEntry
    if not v.raw.entries.tryGet(key, ent):
      return err(cowErr(cowNotFound, "key not found"))
    let hdr = v.raw.arena.slots[int(ent.slot)].hdr
    return ok(
      EntryMeta(
        handle: entryHandle(v.raw.id, ent),
        version: ent.version,
        size: hdr.len,
        crc: hdr.crc,
      )
    )

proc stat*(v: Volume, key: uint64): Result[EntryMeta, CowError] =
  v.stat(cowKey(key))

proc open*(v: Volume, key: string): Result[BlockRef, CowError] =
  ## Returns the current immutable `BlockRef` handle for `key`.
  let m = v.stat(key)
  if m.isErr:
    return err(m.error)
  ok(m.value.handle)

proc open*(v: Volume, key: uint64): Result[BlockRef, CowError] =
  v.open(cowKey(key))

proc takeSnapshotLocked(st: ptr VolumeState): tuple[id: uint64, data: SnapData] {.gcsafe.} =
  ## True **O(1)** snapshot: atomically increments the CoW B-tree root refCount!
  inc st.nextSnapId
  let sid = st.nextSnapId
  let data = cast[SnapData](cCalloc(1, sizeof(SnapDataObj)))
  retainNode(st.entries.root)
  data.root = st.entries.root
  data.count = st.entries.len
  data.releasedByUser = false
  data.activeCursors = 0
  data.memRefs.store(1, moRelaxed)
  st.snapshots.add(SnapSlot(id: sid, data: data))
  (sid, data)

proc reclaimSnapshotIfUnusedLocked(st: ptr VolumeState, sid: uint64) {.gcsafe.} =
  let idx = findSnapIdxLocked(st, sid)
  if idx < 0:
    return
  let sd = st.snapshots[idx].data
  if sd.releasedByUser and sd.activeCursors == 0:
    st.snapshots[idx] = st.snapshots[st.snapshots.len - 1]
    dec st.snapshots.len
    let root = sd.root
    sd.root = nil
    releaseNodeCow(root, addr st.arena, arenaReleaseEntry)
    releaseSnapMem(sd)

proc snapshot*(v: Volume): Result[SnapId, CowError] =
  ## Takes a **true O(1)** Copy-on-Write MVCC snapshot of the entire live volume
  ## (one atomic root refcount increment; zero block copies, zero tree cloning).
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    let (sid, _) = takeSnapshotLocked(v.raw)
    return ok(SnapId(volId: v.raw.id, snap: sid))

proc releaseSnapshot*(v: Volume, snap: SnapId): Result[void, CowError] =
  ## Releases `snap` and reclaims any CoW blocks/nodes no longer referenced.
  ## If cursors opened via `openCursorAt` are still live on `snap`, reclamation
  ## is deferred automatically until the last cursor closes.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  if snap.isNil or snap.volId != v.raw.id:
    return err(cowErr(cowInvalidArg, "invalid snapshot handle"))
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    let idx = findSnapIdxLocked(v.raw, snap.snap)
    if idx < 0:
      return err(cowErr(cowStaleHandle, "stale snapshot handle"))
    let sd = v.raw.snapshots[idx].data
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
    return err(cowErr(cowInvalidArg, "invalid snapshot handle"))
  var sd: SnapData
  let vid = v.raw.id
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    let idx = findSnapIdxLocked(v.raw, snap.snap)
    if idx < 0:
      return err(cowErr(cowStaleHandle, "stale snapshot handle"))
    sd = v.raw.snapshots[idx].data
    if sd.releasedByUser:
      return err(cowErr(cowStaleHandle, "stale snapshot handle"))
    inc sd.activeCursors
    retainSnapMem(sd)
  defer:
    withLock v.raw.lock:
      if not v.raw.closed:
        let idx = findSnapIdxLocked(v.raw, snap.snap)
        if idx >= 0:
          let curSd = v.raw.snapshots[idx].data
          if curSd.activeCursors > 0:
            dec curSd.activeCursors
          reclaimSnapshotIfUnusedLocked(v.raw, snap.snap)
    releaseSnapMem(sd)
  # Lock-free O(log N) lookup on the immutable CoW snapshot root!
  var cur = initBorrowedCursor[string, LiveEntry](sd.root)
  if cur.seek(key) and cur.key() == key:
    return ok(entryHandle(vid, cur.val()))
  err(cowErr(cowNotFound, "key not found in snapshot"))

proc openAt*(v: Volume, snap: SnapId, key: uint64): Result[BlockRef, CowError] =
  v.openAt(snap, cowKey(key))

proc keysAt*(v: Volume, snap: SnapId): Result[seq[string], CowError] =
  ## Returns all keys inside frozen MVCC snapshot `snap` in sorted byte order.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  if snap.isNil or snap.volId != v.raw.id:
    return err(cowErr(cowInvalidArg, "invalid snapshot handle"))
  var sd: SnapData
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    let idx = findSnapIdxLocked(v.raw, snap.snap)
    if idx < 0:
      return err(cowErr(cowStaleHandle, "stale snapshot handle"))
    sd = v.raw.snapshots[idx].data
    if sd.releasedByUser:
      return err(cowErr(cowStaleHandle, "stale snapshot handle"))
    inc sd.activeCursors
    retainSnapMem(sd)
  defer:
    withLock v.raw.lock:
      if not v.raw.closed:
        let idx = findSnapIdxLocked(v.raw, snap.snap)
        if idx >= 0:
          let curSd = v.raw.snapshots[idx].data
          if curSd.activeCursors > 0:
            dec curSd.activeCursors
          reclaimSnapshotIfUnusedLocked(v.raw, snap.snap)
    releaseSnapMem(sd)
  var ks = newSeqOfCap[string](sd.count)
  var cur = initBorrowedCursor[string, LiveEntry](sd.root)
  if cur.seekFirst():
    while cur.valid:
      ks.add(cur.key())
      discard cur.next()
  ok(ks)

# --- Lazy Seekable Lock-Free Snapshot Cursors --------------------------------

type
  VolumeCursorObj = object
    vol: Volume
    volId: uint32
    snapId: uint64
    snapData: SnapData # Keeps immutable BTree root alive even if vol closes/crashes mid-cursor
    hasStart: bool
    startKey: string
    hasStop: bool
    stopKey: string
    reverse: bool
    cur: BTreeCursor[string, LiveEntry]
    closed: bool

  VolumeCursor* = ref VolumeCursorObj
    ## Lazy, O(log N) seekable, lock-free-during-iteration cursor over a
    ## frozen O(1) MVCC snapshot of `Volume`. Call `close()` when done (also
    ## reclaimed cleanly on ARC/ORC destruction with zero leaks).

proc close*(c: VolumeCursor) =
  ## Releases the cursor's pin on its snapshot and clears its traversal stack.
  if c.isNil or c.closed:
    return
  c.closed = true
  c.cur.close()
  let sdPtr = c.snapData
  c.snapData = nil
  if not c.vol.raw.isNil:
    withLock c.vol.raw.lock:
      if not c.vol.raw.closed:
        let idx = findSnapIdxLocked(c.vol.raw, c.snapId)
        if idx >= 0:
          let sd = c.vol.raw.snapshots[idx].data
          if sd.activeCursors > 0:
            dec sd.activeCursors
          reclaimSnapshotIfUnusedLocked(c.vol.raw, c.snapId)
  releaseSnapMem(sdPtr)

proc `=destroy`(obj: VolumeCursorObj) =
  if not obj.closed and not obj.vol.raw.isNil:
    withLock obj.vol.raw.lock:
      if not obj.vol.raw.closed:
        let idx = findSnapIdxLocked(obj.vol.raw, obj.snapId)
        if idx >= 0:
          let sd = obj.vol.raw.snapshots[idx].data
          if sd.activeCursors > 0:
            dec sd.activeCursors
          reclaimSnapshotIfUnusedLocked(obj.vol.raw, obj.snapId)
  releaseSnapMem(obj.snapData)
  `=destroy`(obj.cur)
  `=destroy`(obj.startKey)
  `=destroy`(obj.stopKey)
  # Destroy `vol` LAST (after releasing the lock on `obj.vol.raw`)!
  `=destroy`(obj.vol)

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
    volId: v.raw.id,
    snapId: snapId,
    snapData: sd,
    hasStart: hasStart,
    startKey: startKey,
    hasStop: hasStop,
    stopKey: stopKey,
    reverse: reverse,
    cur: initBorrowedCursor[string, LiveEntry](sd.root),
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
    startKey = Opt.none(string),
    stopKey = Opt.none(string),
    reverse = false,
): Result[VolumeCursor, CowError] =
  ## Opens a lazy seekable cursor over `[startKey, stopKey)` inside existing
  ## MVCC snapshot `snap`. Holds no volume lock during iteration or seeks.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  if snap.isNil or snap.volId != v.raw.id:
    return err(cowErr(cowInvalidArg, "invalid snapshot handle"))
  var sd: SnapData
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    let idx = findSnapIdxLocked(v.raw, snap.snap)
    if idx < 0:
      return err(cowErr(cowStaleHandle, "stale snapshot handle"))
    sd = v.raw.snapshots[idx].data
    if sd.releasedByUser:
      return err(cowErr(cowStaleHandle, "stale snapshot handle"))
    inc sd.activeCursors
    retainSnapMem(sd)
  ok(
    initVolumeCursor(
      v,
      snap.snap,
      sd,
      startKey.get(""),
      stopKey.get(""),
      startKey.isSome,
      stopKey.isSome,
      reverse,
    )
  )

proc openCursorAt*(
    v: Volume,
    snap: SnapId,
    startKey, stopKey: string,
    reverse = false,
): Result[VolumeCursor, CowError] =
  ## Opens a lazy cursor bounded to `[startKey, stopKey)` inside `snap`.
  v.openCursorAt(snap, Opt.some(startKey), Opt.some(stopKey), reverse = reverse)

proc openBetweenCursorAt*(
    v: Volume,
    snap: SnapId,
    startKey, stopKey: string,
    reverse = false,
): Result[VolumeCursor, CowError] =
  ## Alias for bounded `openCursorAt(snap, startKey, stopKey, reverse)`.
  v.openCursorAt(snap, Opt.some(startKey), Opt.some(stopKey), reverse = reverse)

proc openPrefixCursorAt*(
    v: Volume, snap: SnapId, prefix: string, reverse = false
): Result[VolumeCursor, CowError] =
  ## Opens a lazy cursor over all keys starting with binary `prefix` inside `snap`.
  let (hasStop, stopKey) = prefixStop(prefix)
  v.openCursorAt(
    snap,
    startKey = if prefix.len > 0: Opt.some(prefix) else: Opt.none(string),
    stopKey = if hasStop: Opt.some(stopKey) else: Opt.none(string),
    reverse = reverse,
  )

proc openCursor*(
    v: Volume,
    startKey = Opt.none(string),
    stopKey = Opt.none(string),
    reverse = false,
): Result[VolumeCursor, CowError] =
  ## Opens a lazy seekable cursor backed by an O(1) internal MVCC snapshot that
  ## is automatically released when `cursor.close()` is called or GC destroys it.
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
  ok(
    initVolumeCursor(
      v,
      sid,
      sd,
      startKey.get(""),
      stopKey.get(""),
      startKey.isSome,
      stopKey.isSome,
      reverse,
    )
  )

proc openCursor*(
    v: Volume,
    startKey, stopKey: string,
    reverse = false,
): Result[VolumeCursor, CowError] =
  ## Opens a lazy snapshot cursor bounded to `[startKey, stopKey)`.
  v.openCursor(Opt.some(startKey), Opt.some(stopKey), reverse = reverse)

proc openBetweenCursor*(
    v: Volume,
    startKey, stopKey: string,
    reverse = false,
): Result[VolumeCursor, CowError] =
  ## Alias for bounded `openCursor(startKey, stopKey, reverse)`.
  v.openCursor(Opt.some(startKey), Opt.some(stopKey), reverse = reverse)

proc openPrefixCursor*(
    v: Volume, prefix: string, reverse = false
): Result[VolumeCursor, CowError] =
  ## Opens a lazy snapshot cursor over all keys starting with binary `prefix`.
  let (hasStop, stopKey) = prefixStop(prefix)
  v.openCursor(
    startKey = if prefix.len > 0: Opt.some(prefix) else: Opt.none(string),
    stopKey = if hasStop: Opt.some(stopKey) else: Opt.none(string),
    reverse = reverse,
  )

func valid*(c: VolumeCursor): bool {.inline.} =
  ## Returns `true` if `c` is open and positioned at a valid entry within bounds.
  not c.isNil and not c.closed and c.cur.valid

func key*(c: VolumeCursor): string {.inline.} =
  ## Current key under `c` (requires `c.valid()`). Zero lock overhead.
  if not c.valid():
    raise newException(IndexDefect, "VolumeCursor is closed or not positioned at a valid entry")
  c.cur.key()

func handle*(c: VolumeCursor): BlockRef {.inline.} =
  ## Current `BlockRef` handle under `c` (requires `c.valid()`). Zero lock overhead.
  if not c.valid():
    raise newException(IndexDefect, "VolumeCursor is closed or not positioned at a valid entry")
  entryHandle(c.volId, c.cur.val())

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

proc scanRangeAt*(
    v: Volume,
    snap: SnapId,
    startKey = Opt.none(string),
    stopKey = Opt.none(string),
    reverse = false,
    limit = 0,
): Result[seq[tuple[key: string, handle: BlockRef]], CowError] =
  ## Returns `(key, BlockRef)` pairs in half-open byte range `[startKey, stopKey)`
  ## inside frozen MVCC snapshot `snap` (lock-free during scan).
  if limit < 0:
    return err(cowErr(cowInvalidArg, "negative scan limit"))
  let cRes = v.openCursorAt(snap, startKey = startKey, stopKey = stopKey, reverse = reverse)
  if cRes.isErr:
    return err(cRes.error)
  let c = cRes.value
  defer: c.close()
  var outItems: seq[tuple[key: string, handle: BlockRef]]
  while c.valid():
    outItems.add((c.key(), c.handle()))
    if limit > 0 and outItems.len >= limit:
      break
    discard c.next()
  ok(outItems)

proc scanRangeAt*(
    v: Volume,
    snap: SnapId,
    startKey, stopKey: string,
    reverse = false,
    limit = 0,
): Result[seq[tuple[key: string, handle: BlockRef]], CowError] =
  ## Returns `(key, BlockRef)` pairs in bounded `[startKey, stopKey)` inside `snap`.
  v.scanRangeAt(snap, Opt.some(startKey), Opt.some(stopKey), reverse = reverse, limit = limit)

proc scanBetweenAt*(
    v: Volume,
    snap: SnapId,
    startKey, stopKey: string,
    reverse = false,
    limit = 0,
): Result[seq[tuple[key: string, handle: BlockRef]], CowError] =
  ## Alias for bounded `scanRangeAt(snap, startKey, stopKey, reverse, limit)`.
  v.scanRangeAt(snap, Opt.some(startKey), Opt.some(stopKey), reverse = reverse, limit = limit)

proc scanPrefixAt*(
    v: Volume, snap: SnapId, prefix: string, reverse = false, limit = 0
): Result[seq[tuple[key: string, handle: BlockRef]], CowError] =
  ## Returns `(key, BlockRef)` pairs starting with `prefix` inside `snap`.
  let (hasStop, stopKey) = prefixStop(prefix)
  v.scanRangeAt(
    snap,
    startKey = if prefix.len > 0: Opt.some(prefix) else: Opt.none(string),
    stopKey = if hasStop: Opt.some(stopKey) else: Opt.none(string),
    reverse = reverse,
    limit = limit,
  )

proc countRangeAt*(
    v: Volume,
    snap: SnapId,
    startKey = Opt.none(string),
    stopKey = Opt.none(string),
): Result[int, CowError] =
  ## Counts keys in `[startKey, stopKey)` inside frozen MVCC snapshot `snap`.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  if snap.isNil or snap.volId != v.raw.id:
    return err(cowErr(cowInvalidArg, "invalid snapshot handle"))
  if startKey.isNone and stopKey.isNone:
    withLock v.raw.lock:
      if v.raw.closed:
        return err(cowErr(cowClosed, "volume is closed"))
      let idx = findSnapIdxLocked(v.raw, snap.snap)
      if idx < 0:
        return err(cowErr(cowStaleHandle, "stale snapshot handle"))
      let sd = v.raw.snapshots[idx].data
      if sd.releasedByUser:
        return err(cowErr(cowStaleHandle, "stale snapshot handle"))
      return ok(sd.count)
  let cRes = v.openCursorAt(snap, startKey = startKey, stopKey = stopKey, reverse = false)
  if cRes.isErr:
    return err(cRes.error)
  let c = cRes.value
  defer: c.close()
  var cnt = 0
  while c.valid():
    inc cnt
    discard c.next()
  ok(cnt)

proc countRangeAt*(
    v: Volume, snap: SnapId, startKey, stopKey: string
): Result[int, CowError] =
  ## Counts keys in bounded `[startKey, stopKey)` inside `snap`.
  v.countRangeAt(snap, Opt.some(startKey), Opt.some(stopKey))

proc countPrefixAt*(v: Volume, snap: SnapId, prefix: string): Result[int, CowError] =
  ## Counts keys starting with `prefix` inside `snap`.
  let (hasStop, stopKey) = prefixStop(prefix)
  v.countRangeAt(
    snap,
    startKey = if prefix.len > 0: Opt.some(prefix) else: Opt.none(string),
    stopKey = if hasStop: Opt.some(stopKey) else: Opt.none(string),
  )

proc eachRange*(
    v: Volume,
    visitor: proc(key: string, handle: BlockRef): bool {.gcsafe, raises: [].},
    startKey = Opt.none(string),
    stopKey = Opt.none(string),
    reverse = false,
): Result[int, CowError] =
  ## Streams `(key, BlockRef)` entries in `[startKey, stopKey)` over an O(1)
  ## internal lock-free MVCC snapshot cursor. Return `false` from `visitor` to stop.
  let cRes = v.openCursor(startKey = startKey, stopKey = stopKey, reverse = reverse)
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

proc eachRange*(
    v: Volume,
    startKey, stopKey: string,
    visitor: proc(key: string, handle: BlockRef): bool {.gcsafe, raises: [].},
    reverse = false,
): Result[int, CowError] =
  ## Streams `(key, BlockRef)` entries in bounded `[startKey, stopKey)`.
  v.eachRange(visitor = visitor, startKey = Opt.some(startKey), stopKey = Opt.some(stopKey), reverse = reverse)

proc eachPrefix*(
    v: Volume,
    prefix: string,
    visitor: proc(key: string, handle: BlockRef): bool {.gcsafe, raises: [].},
    reverse = false,
): Result[int, CowError] =
  ## Streams `(key, BlockRef)` entries starting with binary `prefix`.
  let (hasStop, stopKey) = prefixStop(prefix)
  v.eachRange(
    visitor = visitor,
    startKey = if prefix.len > 0: Opt.some(prefix) else: Opt.none(string),
    stopKey = if hasStop: Opt.some(stopKey) else: Opt.none(string),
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
  ## Copies the bytes of `h` into a `seq[byte]` after verifying its CRC32.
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
  ## Reads `h` as raw string bytes after verifying its CRC32.
  let b = v.readBytes(h)
  if b.isErr:
    return err(b.error)
  ok(cowString(b.value))

proc readVal*[T](v: Volume, h: BlockRef): Result[T, CowError] =
  ## Reads a POD value (`supportsCopyMem(T)`) directly from `h` with zero
  ## intermediate heap allocation.
  static:
    doAssert supportsCopyMem(T), "`readVal` requires a POD type (`supportsCopyMem`)"
  if uint64(h.len) != uint64(sizeof(T)):
    return err(
      cowErr(
        cowCodec,
        "POD size mismatch: handle has " & $h.len & " bytes, expected " & $sizeof(T),
      )
    )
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
  ## Resolves `h.volId` in the process-local registry and borrows `h` zero-copy.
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
  ## Compacts the entire current live volume into an atomic, deduplicated CRC32
  ## snapshot (`snapshot.cow.tmp` -> `fsync` -> rename -> `fsyncDir`) and
  ## truncates the WAL only AFTER the snapshot rename is durable.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    return saveLocked(v.raw)

proc exportFrames*(v: Volume, sinceSeq: uint64 = 0'u64): Result[seq[byte], CowError] =
  ## Exports raw CRC32-framed WAL bytes for all durable frames after `sinceSeq`
  ## (for leader-follower replication or offline replay).
  ## Returns `cowSeqGap` if the leader has already compacted past `sinceSeq`
  ## (caller should synchronize with `exportSnapshot` / `applySnapshot` first).
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    if sinceSeq < v.raw.walBaseSeq:
      return err(
        cowErr(
          cowSeqGap,
          "WAL compacted past sinceSeq #" & $sinceSeq &
          " (walBaseSeq=" & $v.raw.walBaseSeq & "); snapshot catch-up required",
        )
      )
    if sinceSeq > v.raw.durableFrameSeq:
      return err(
        cowErr(
          cowSeqGap,
          "sinceSeq #" & $sinceSeq & " exceeds durableFrameSeq #" & $v.raw.durableFrameSeq,
        )
      )
    if sinceSeq == v.raw.durableFrameSeq:
      return ok(newSeq[byte]())
    if v.raw.dir.len > 0:
      let wRes = readAllBytes(walPath(v.raw.dir.toString()))
      if wRes.isErr:
        return err(wRes.error)
      return ok(sliceWalFramesAfter(wRes.value, sinceSeq).bytes)
    return ok(sliceWalFramesAfter(v.raw.ramWal.asOpenArray(), sinceSeq).bytes)

proc exportSnapshot*(v: Volume): Result[seq[byte], CowError] =
  ## Exports the latest durable CRC32 snapshot bytes (call `save()` first to
  ## include recent WAL frames).
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    if v.raw.dir.len > 0:
      let sp = snapPath(v.raw.dir.toString())
      let sRes = readAllBytesEx(sp)
      if sRes.isErr:
        return err(sRes.error)
      if not sRes.value.exists:
        return ok(newSeq[byte]())
      return ok(sRes.value.data)
    return ok(v.raw.ramSnap.toSeq())

proc applySnapshot*(
    v: Volume, raw: openArray[byte], sync = true
): Result[uint64, CowError] =
  ## Installs a CRC32-verified snapshot image exported from a leader, replacing
  ## the follower's live state and resetting its WAL cleanly for catch-up.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  if raw.len == 0:
    return err(cowErr(cowCorrupt, "snapshot payload is empty"))
  let checkRes = decodeSnapshot(raw)
  if checkRes.isErr:
    return err(checkRes.error)
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    if v.raw.dir.len > 0:
      let dirStr = v.raw.dir.toString()
      let w = atomicWriteFile(snapTmpPath(dirStr), snapPath(dirStr), raw, sync = sync)
      if w.isErr:
        return err(w.error)
      closeWalHandleLocked(v.raw)
      let wp = walPath(dirStr)
      if fileExists(wp):
        let tw = truncateFileInPlace(wp, 0'i64, sync = sync)
        if tw.isErr:
          return err(tw.error)
    else:
      v.raw.ramSnap.clear()
      v.raw.ramSnap.addBytes(raw)
      v.raw.ramWal.clear()
    var validWalLen = 0
    var emptyWal: array[0, byte]
    let rec = recoverFromBuffersLocked(v.raw, true, raw, emptyWal, validWalLen)
    if rec.isErr:
      return err(rec.error)
    return ok(rec.value.recoveredSeq)

proc applyFrames*(
    v: Volume,
    raw: openArray[byte],
    stopAtSeq: uint64 = high(uint64),
    persist = true,
): Result[int, CowError] =
  ## Verifies CRC32 and strict sequence continuity (`seqNo == durableFrameSeq + 1`),
  ## then atomically persists and applies WAL frames from `raw` (stopping at
  ## `stopAtSeq` for point-in-time recovery), returning the number of frames applied.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    if v.raw.dir.len > 0 and not persist:
      return err(cowErr(cowInvalidArg, "persist=false is only valid for RAM-only volumes"))
    if v.raw.pendingOpCount > 0:
      return err(
        cowErr(
          cowInvalidArg,
          "cannot apply replication frames while local unflushed writes are pending",
        )
      )
    if raw.len == 0:
      return ok(0)

    # Decode EVERY frame in the incoming stream (sinceSeq = 0) so we can detect
    # out-of-order, duplicate, or gapped sequence numbers before applying anything!
    let decoded = decodeWalFrames(raw, sinceSeq = 0'u64, stopAtSeq = high(uint64))
    if decoded.truncatedTail or decoded.corruptMiddle:
      return err(cowErr(cowCorrupt, "corrupted or truncated WAL frame in stream"))

    var prevStreamSeq = 0'u64
    var expectedNext = v.raw.durableFrameSeq + 1'u64
    var toApply: seq[WalFrame]
    for frame in decoded.frames:
      if frame.seqNo == 0'u64:
        return err(cowErr(cowSeqGap, "invalid WAL frame sequence number 0"))
      if prevStreamSeq > 0'u64 and frame.seqNo <= prevStreamSeq:
        return err(
          cowErr(
            cowSeqGap,
            "non-monotonic or duplicate WAL frame sequence #" & $frame.seqNo &
            " after #" & $prevStreamSeq,
          )
        )
      prevStreamSeq = frame.seqNo
      if frame.seqNo <= v.raw.durableFrameSeq:
        continue
      if frame.seqNo > stopAtSeq:
        break
      if frame.seqNo != expectedNext:
        return err(
          cowErr(
            cowSeqGap,
            "WAL replication sequence gap: expected #" & $expectedNext &
            ", got #" & $frame.seqNo,
          )
        )
      toApply.add(frame)
      inc expectedNext

    var applied = 0
    for frame in toApply:
      # Validate ALL ops in frame BEFORE persisting or mutating RAM!
      let valRes = validateOpsBatchLocked(v.raw, frame.ops, includePendingWal = false)
      if valRes.isErr:
        return err(
          cowErr(
            valRes.error.kind,
            "applyFrames validation failed at seq #" & $frame.seqNo & ": " & $valRes.error,
          )
        )
      let encRes = encodeWalFrame(frame.seqNo, frame.ops)
      if encRes.isErr:
        return err(encRes.error)
      let enc = encRes.value
      # Write-before-apply: persist BEFORE mutating live RAM!
      if v.raw.dir.len > 0:
        let a = appendWalFrameDiskLocked(v.raw, enc, sync = true)
        if a.isErr:
          return err(a.error)
        v.raw.walSize += enc.len
      elif persist:
        v.raw.ramWal.addBytes(enc)
        v.raw.walSize = v.raw.ramWal.len
      for op in frame.ops:
        let r = applyOpLocked(v.raw, op)
        if r.isErr:
          return err(
            cowErr(r.error.kind, "applyFrames failed at seq #" & $frame.seqNo & ": " & $r.error)
          )
      v.raw.durableFrameSeq = frame.seqNo
      inc applied
    return ok(applied)

# --- Deterministic Fault Injection (Simulation / Chaos) ----------------------

proc injectBitRot*(v: Volume, h: BlockRef): Result[void, CowError] =
  ## Test hook: flips 1 bit in `h`'s stored block without updating its CRC32 so
  ## the next read detects bit-rot cleanly (`cowBitRot`). Must not be called
  ## concurrently with active unlocked readers on the same block.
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
  ## 3. Advances all slot generations (invalidating pre-crash `BlockRef`s) and
  ##    recovers cleanly from the durable snapshot + surviving CRC32 WAL frames.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    inc v.raw.crashesSimulated
    var tornBytes: seq[byte]
    if corruptTail:
      var tornRes =
        if v.raw.pendingOpCount > 0:
          buildWalFrameFromRawOps(
            v.raw.durableFrameSeq + 1'u64,
            v.raw.pendingOpCount,
            v.raw.pendingOpBuf.data,
            v.raw.pendingOpBuf.len,
          )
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
      let dirStr = v.raw.dir.toString()
      if tornBytes.len > 0:
        discard appendWalFrameDiskLocked(v.raw, tornBytes, sync = false)
      if extraGarbage.len > 0:
        discard appendWalFrameDiskLocked(v.raw, extraGarbage, sync = false)
      closeWalHandleLocked(v.raw)
      let sRes = readAllBytesEx(snapPath(dirStr))
      if sRes.isErr:
        return err(sRes.error)
      let wRes = readAllBytes(walPath(dirStr))
      if wRes.isErr:
        return err(wRes.error)
      var validWalLen = wRes.value.len
      return recoverFromBuffersLocked(
        v.raw, sRes.value.exists, sRes.value.data, wRes.value, validWalLen
      )
    else:
      let origWalLen = v.raw.ramWal.len
      if tornBytes.len > 0:
        v.raw.ramWal.addBytes(tornBytes)
      if extraGarbage.len > 0:
        v.raw.ramWal.addBytes(extraGarbage)
      var validWalLen = v.raw.ramWal.len
      let rec = recoverFromBuffersLocked(
        v.raw,
        v.raw.ramSnap.len > 0,
        v.raw.ramSnap.asOpenArray(),
        v.raw.ramWal.asOpenArray(),
        validWalLen,
      )
      if rec.isErr:
        # Keep ramWal rolled back to pre-garbage length if validation rejected it.
        v.raw.ramWal.setLen(origWalLen)
        return err(rec.error)
      v.raw.ramWal.setLen(validWalLen)
      return rec

