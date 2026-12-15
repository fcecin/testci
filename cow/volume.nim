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
  ensurePathUniqueCow, initBorrowedCursor, tryGetCow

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

  CloseState = enum
    csOpen
    csClosing
    csClosed

  VolumeWriteKind* {.pure.} = enum
    ## Kind of mutation that triggered `VolumeHooks.onWrite`.
    Put
    Patch
    Clone
    Del
    DelRange
    Commit
    Link

  VolumeWriteEvent* = object
    ## Stack-allocated snapshot of volume metrics captured atomically right
    ## after a mutation commits to RAM (and before `VolumeHooks.onWrite` runs
    ## outside the volume lock).
    kind*: VolumeWriteKind
    opCount*: int          ## Ops added by this call (e.g. `batch.ops.len` for `Commit`).
    pendingOps*: int       ## Total uncommitted ops buffered for the next `flush()`.
    pendingBytes*: int64   ## Total uncommitted encoded WAL bytes currently buffered.
    durableFrameSeq*: uint64 ## Latest durable WAL frame seq (this write targets `>= durableFrameSeq + 1`).
    walBytes*: int64       ## Current `wal.cow` size in bytes.
    snapshotBytes*: int64  ## Current `snapshot.cow` size in bytes.
    liveBytes*: uint64     ## Current live RAM arena bytes.
    maxBytes*: uint64      ## Configured `maxBytes` quota (`0` = unlimited).
    liveSnapshots*: int    ## Currently pinned `SnapId` snapshots.

  VolumeFlushEvent* = object
    ## Snapshot of durability metrics emitted right after a WAL frame is sealed
    ## by `flush()`, `commit(flushNow = true)`, or `save()`'s pre-flush.
    seqNo*: uint64         ## Durable WAL frame sequence number just sealed.
    opsFlushed*: int       ## Number of ops committed in this WAL frame.
    frameBytes*: int64     ## Encoded CRC32 WAL frame length in bytes.
    walBytes*: int64       ## `wal.cow` byte size immediately after appending this frame.
    snapshotBytes*: int64  ## Current `snapshot.cow` byte size.
    synced*: bool          ## `true` if `fsync` was requested and completed.

  VolumeSaveEvent* = object
    ## Snapshot of compaction metrics emitted right after `save()` (or
    ## automatic WAL compaction during `flush()`) writes a new snapshot.
    seqNo*: uint64         ## Durable sequence number captured in `snapshot.cow`.
    snapshotBytes*: int64  ## New `snapshot.cow` size in bytes.
    liveKeys*: int         ## Live key count in the compacted snapshot.
    liveBlocks*: int       ## Live deduplicated block count in the snapshot.
    liveBytes*: uint64     ## Live RAM arena bytes at snapshot time.
    autoCompacted*: bool   ## `true` if triggered automatically by `autoCompactWalBytes`.

  Volume* = object
    ## Copyable, thread-safe handle to a shared persistent Copy-on-Write volume.
    raw: ptr VolumeState

  VolumeHooks* = object
    ## Bare-metal Layer 0 POD callback table (`supportsCopyMem == true`, zero
    ## Nim GC references) attached once at `openVolume`.
    ##
    ## Every callback runs **outside** the volume's internal lock, so hooks may
    ## freely invoke `v.flush()`, `v.save()`, `v.exportFrames()`, `v.stats()`,
    ## etc. without deadlocking. Compose multiple independent policies with
    ## `VolumeMux` (`cow/hooks.nim`).
    ##
    ## Threading contract: if `onClose` joins a background worker thread owned
    ## by the hook, that worker thread must exit by dropping its handle copy
    ## without calling `v.close()` (otherwise the worker would wait on the
    ## in-progress `close()` that is joining it).
    ctx*: pointer
    onAttach*: proc(ctx: pointer, v: Volume): Result[void, CowError] {.nimcall, gcsafe, raises: [].}
    onWrite*: proc(ctx: pointer, v: Volume, ev: VolumeWriteEvent): Result[void, CowError] {.nimcall, gcsafe, raises: [].}
    onFlush*: proc(ctx: pointer, v: Volume, ev: VolumeFlushEvent) {.nimcall, gcsafe, raises: [].}
    onSave*: proc(ctx: pointer, v: Volume, ev: VolumeSaveEvent) {.nimcall, gcsafe, raises: [].}
    onCrash*: proc(ctx: pointer, v: Volume, recoveredSeq: uint64) {.nimcall, gcsafe, raises: [].}
    onClose*: proc(ctx: pointer, v: Volume): Result[void, CowError] {.nimcall, gcsafe, raises: [].}
    onDestroy*: proc(ctx: pointer) {.nimcall, gcsafe, raises: [].}

  VolumeState = object
    id: uint32
    dir: CBytes
    dirLock: DirLock
    lock: Lock
    closeCond: Cond
    closeState: CloseState
    closingTid: int
    activeHookCalls: int
    hooksClosingDone: bool
    closeFlushRequested: bool
    closeHadErr: bool
    closeErrKind: CowErrorKind
    closeErrMsg: CBytes
    handleRefs: Atomic[int]
    closed: bool
    verifyOnRead: bool
    trackWal: bool
    walDirSynced: bool
    walSynced: bool
    autoCompactWalBytes: int
    autoCompactWalRatio: int
    allowTruncateCorruptMidWal: bool
    walPoisoned: bool
    walFile: OsFile
    arena: BlockArena
    entries: BTree[string, LiveEntry]
    snapshots: CVec[SnapSlot]
    freeSnapSlots: CVec[uint32]
    liveSnapshotCount: int
    nextSnapId: uint64
    scratchSlots: CVec[uint32]
    pendingOpBuf: CBuf
    pendingOpCount: int
    durableFrameSeq: uint64
    walBaseSeq: uint64
    snapSize: int64
    snapCrc: uint32
    walSize: int64
    ramSnap: CBuf
    ramWal: CBuf
    walFrameIndex: CVec[WalFrameIndexEntry]
    nsLocks: CVec[NsLockSlot]
    bitRotDetected: uint64
    crashesSimulated: uint64
    hooks: VolumeHooks

static:
  doAssert supportsCopyMem(VolumeHooks)

func isEmpty*(h: VolumeHooks): bool {.inline.} =
  ## Returns `true` if `h` has no callbacks and a nil `ctx`.
  h.ctx.isNil and h.onAttach.isNil and h.onWrite.isNil and h.onFlush.isNil and
    h.onSave.isNil and h.onCrash.isNil and h.onClose.isNil and h.onDestroy.isNil

proc destroy*(h: var VolumeHooks) {.inline, gcsafe.} =
  ## Idempotently destroys an unconsumed `VolumeHooks` (e.g. a `mux.toHooks()`
  ## or `chainVolumeHooks(...)` value aborted before calling `openVolume`).
  let d = h.onDestroy
  let c = h.ctx
  h = default(VolumeHooks)
  if not d.isNil:
    d(c)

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

proc findSnapLocked(st: ptr VolumeState, slotIdx: uint32, sid: uint64): SnapData {.inline, gcsafe.} =
  ## O(1) indexed lookup in the snapshot slot table.
  let idx = int(slotIdx)
  if idx >= 0 and idx < st.snapshots.len and st.snapshots[idx].id == sid:
    return st.snapshots[idx].data
  nil

proc clearSnapshotsLocked(st: ptr VolumeState) {.gcsafe.} =
  for i in 0 ..< st.snapshots.len:
    let sd = st.snapshots[i].data
    if not sd.isNil:
      # Do NOT clear sd.root here — live cursors on other threads may still be
      # reading sd.root lock-free; releaseSnapMem drops sd.root when memRefs==0!
      releaseSnapMem(sd)
  st.snapshots.clear()
  st.freeSnapSlots.clear()
  st.liveSnapshotCount = 0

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

# (WAL frame framing uses shared `wal.buildWalFrameFromRawOps`.)

# --- Lifecycle & handle refcounting ------------------------------------------

proc destroyVolumeHooks(h: var VolumeHooks) {.inline, gcsafe.} =
  destroy(h)

proc makeWriteEventLocked(
    st: ptr VolumeState, kind: VolumeWriteKind, opCount: int
): VolumeWriteEvent {.inline, gcsafe.} =
  VolumeWriteEvent(
    kind: kind,
    opCount: opCount,
    pendingOps: st.pendingOpCount,
    pendingBytes: int64(st.pendingOpBuf.len),
    durableFrameSeq: st.durableFrameSeq,
    walBytes: st.walSize,
    snapshotBytes: st.snapSize,
    liveBytes: st.arena.liveBytes,
    maxBytes: st.arena.maxBytes,
    liveSnapshots: st.liveSnapshotCount,
  )

proc makeSaveEventLocked(
    st: ptr VolumeState, autoCompacted: bool
): VolumeSaveEvent {.inline, gcsafe.} =
  VolumeSaveEvent(
    seqNo: st.durableFrameSeq,
    snapshotBytes: st.snapSize,
    liveKeys: st.entries.len,
    liveBlocks: st.arena.liveBlocks,
    liveBytes: st.arena.liveBytes,
    autoCompacted: autoCompacted,
  )

proc closeWalHandleLocked(st: ptr VolumeState) {.gcsafe.} =
  closeOsFile(st.walFile)

proc destroyState(raw: ptr VolumeState) {.gcsafe.} =
  if raw.isNil:
    return
  unregisterVolume(raw.id)
  var hooksToDestroy: VolumeHooks
  withLock raw.lock:
    raw.closed = true
    raw.closeState = csClosed
    raw.hooksClosingDone = true
    hooksToDestroy = raw.hooks
    raw.hooks = default(VolumeHooks)
    closeWalHandleLocked(raw)
    releaseDirLock(raw.dirLock)
    raw.entries.clear()
    clearSnapshotsLocked(raw)
    raw.snapshots.freeVec()
    raw.freeSnapSlots.freeVec()
    raw.scratchSlots.freeVec()
    raw.pendingOpBuf.freeBuf()
    raw.pendingOpCount = 0
    raw.ramSnap.freeBuf()
    raw.ramWal.freeBuf()
    raw.walFrameIndex.freeVec()
    raw.arena.destroyArena()
    for i in 0 ..< raw.nsLocks.len:
      freeCBytes(raw.nsLocks[i].ns)
      if not raw.nsLocks[i].lock.isNil:
        deinitLock(raw.nsLocks[i].lock[])
        cFree(raw.nsLocks[i].lock)
    raw.nsLocks.freeVec()
    freeCBytes(raw.closeErrMsg)
    freeCBytes(raw.dir)
  deinitCond(raw.closeCond)
  deinitLock(raw.lock)
  cFree(raw)
  destroyVolumeHooks(hooksToDestroy)

proc closeRawFromDestroy(raw: ptr VolumeState) {.gcsafe.}

proc retainVolumeRef(raw: ptr VolumeState) {.inline, gcsafe.} =
  if not raw.isNil:
    discard raw.handleRefs.fetchAdd(1, moRelaxed)

proc dropVolumeRef(raw: ptr VolumeState) {.gcsafe.} =
  if not raw.isNil:
    if raw.handleRefs.fetchSub(1, moAcquireRelease) == 1:
      var needClose = false
      withLock raw.lock:
        needClose = raw.closeState == csOpen and not raw.hooks.onClose.isNil
      if needClose:
        raw.handleRefs.store(1, moRelease)
        closeRawFromDestroy(raw)
        return
      destroyState(raw)

proc `=destroy`*(v: Volume) =
  dropVolumeRef(v.raw)

proc `=copy`*(dest: var Volume, src: Volume) =
  if dest.raw == src.raw:
    return
  if not src.raw.isNil:
    discard src.raw.handleRefs.fetchAdd(1, moRelaxed)
  dropVolumeRef(dest.raw)
  dest.raw = src.raw

proc `=dup`*(src: Volume): Volume =
  if not src.raw.isNil:
    discard src.raw.handleRefs.fetchAdd(1, moRelaxed)
  result.raw = src.raw

proc tryEnterVolHookLocked(st: ptr VolumeState, allowDuringClosing: bool): bool {.inline, gcsafe.} =
  if st.closeState == csClosed or st.hooksClosingDone:
    return false
  if st.closeState == csClosing and not allowDuringClosing:
    return false
  inc st.activeHookCalls
  true

proc reserveVolHookLocked(st: ptr VolumeState, allowDuringClosing: bool): bool {.inline, gcsafe.} =
  ## Atomically reserves an in-flight hook slot + handle reference while `st.lock`
  ## is STILL held, eliminating any TOCTOU window between releasing `st.lock` and
  ## a racing `close()` entering `csClosing`.
  if tryEnterVolHookLocked(st, allowDuringClosing):
    retainVolumeRef(st)
    return true
  false

proc finishVolHook(raw: ptr VolumeState) {.inline, gcsafe.} =
  tlsPopHookRaw()
  withLock raw.lock:
    dec raw.activeHookCalls
    if raw.closeState == csClosing:
      broadcast(raw.closeCond)
  dropVolumeRef(raw)

proc fireWriteHookReserved(v: Volume, ev: VolumeWriteEvent): Result[void, CowError] {.inline, gcsafe.} =
  let raw = v.raw
  tlsPushHookRaw(raw)
  defer:
    finishVolHook(raw)
  raw.hooks.onWrite(raw.hooks.ctx, v, ev)

proc fireCrashHookReserved(v: Volume, recoveredSeq: uint64) {.inline, gcsafe.} =
  let raw = v.raw
  tlsPushHookRaw(raw)
  defer:
    finishVolHook(raw)
  raw.hooks.onCrash(raw.hooks.ctx, v, recoveredSeq)

func isNil*(v: Volume): bool {.inline.} =
  ## Returns `true` if `v` is an uninitialized `Volume` handle.
  v.raw.isNil

func id*(v: Volume): uint32 {.inline.} =
  ## Returns the process-local numeric volume identifier (`0` if nil).
  if v.raw.isNil: 0'u32 else: v.raw.id

func tracksWal*(v: Volume): bool {.inline.} =
  ## Returns `true` if `v` records WAL frames (`trackWal = true`).
  not v.raw.isNil and v.raw.trackWal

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
  ## If rollback itself fails (e.g. CoW FS ENOSPC on truncate), poisons future
  ## WAL appends until the volume is reopened.
  if st.walFile.open:
    let tr = osTruncate(st.walFile, preSize)
    if tr.isOk:
      if osSync(st.walFile).isOk:
        return
    closeWalHandleLocked(st)
  if truncateFileInPlace(path, preSize, sync = true).isErr:
    st.walPoisoned = true

proc checkSnapshotBaseLocked(
    st: ptr VolumeState, path: string
): Result[void, CowError] =
  # Recovery skips frames covered by a snapshot, so its absence matters too.
  # Check the stored checksum here and the full image on recovery and export.
  let opened = openOsFile(path, omRead)
  if opened.isErr:
    if st.snapSize == 0 and opened.error.kind == cowNotFound:
      return ok()
    return err(opened.error)
  var f = opened.value
  defer: closeOsFile(f)
  if st.snapSize == 0:
    return err(cowErr(cowCorrupt, "unexpected snapshot at " & path))
  let size = osFileSize(f)
  if size.isErr:
    return err(size.error)
  if size.value != st.snapSize:
    return err(cowErr(cowCorrupt, "snapshot size changed at " & path))
  var footer: array[4, byte]
  let read = osPreadExact(f, addr footer[0], footer.len, st.snapSize - footer.len)
  if read.isErr:
    return read
  if storedSnapshotCrc(footer) != st.snapCrc:
    return err(cowErr(cowCorrupt, "snapshot changed at " & path))
  ok()

func walRecoveryError(): CowError =
  cowErr(cowIo, "WAL needs recovery. Call save() or reopen the volume")

proc checkWalFileLocked(
    st: ptr VolumeState, dirStr: string, forAppend: bool
): Result[void, CowError] {.gcsafe.} =
  ## A descriptor can still accept writes and fsync after a rename or unlink.
  ## Open existing logs without creating a replacement for a lost prefix.
  if st.walPoisoned:
    return err(walRecoveryError())
  let base = checkSnapshotBaseLocked(st, snapPath(dirStr))
  if base.isErr:
    return base
  let path = walPath(dirStr)
  if not st.walFile.open:
    let canCreate = forAppend and st.walSize == 0
    let fRes = openOsFile(path, if canCreate: omAppendCreate else: omAppendExisting)
    if fRes.isErr:
      return err(fRes.error)
    st.walFile = fRes.value
    if canCreate:
      st.walDirSynced = false

  let curSz = osFileSize(st.walFile, path)
  if curSz.isErr:
    return err(curSz.error)
  if curSz.value != st.walSize:
    return err(cowErr(cowCorrupt, "WAL file size diverged from tracked offset"))
  if st.walFrameIndex.len > 0:
    let last = st.walFrameIndex[st.walFrameIndex.len - 1]
    var header: array[WalHeaderSize, byte]
    let read = osPreadExact(st.walFile, addr header[0], header.len, last.offset)
    if read.isErr:
      return read
    if not matchesWalHeader(header, last):
      return err(cowErr(cowCorrupt, "last WAL frame changed at " & path))
    when defined(windows):
      # Reading on a synchronous Windows handle changes its file position.
      if forAppend:
        return st.walFile.seekAppendEnd()
  ok()

proc appendWalFrameDiskLocked(
    st: ptr VolumeState, frame: openArray[byte], sync: bool
): Result[void, CowError] {.gcsafe.} =
  let dirStr = st.dir.toString()
  let path = walPath(dirStr)
  let checked = checkWalFileLocked(st, dirStr, forAppend = true)
  if checked.isErr:
    if checked.error.kind in {cowCorrupt, cowNotFound}:
      # Do not append behind a lost prefix. Explicit save can still recover
      # the live state, including any pending operations.
      st.walPoisoned = true
      closeWalHandleLocked(st)
    return checked
  let preSize = st.walSize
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

proc verifyBlockLocked(st: ptr VolumeState, hdr: ptr BlockHeader): Result[void, CowError] =
  # A write must never give damaged bytes a new checksum, even with
  # verifyOnRead disabled.
  if crc32(dataPtr(hdr), int(hdr.len)) != hdr.crc:
    inc st.bitRotDetected
    return err(cowErr(cowBitRot, "checksum mismatch (bit-rot detected)"))
  ok()

proc applyOpTo(
    arena: var BlockArena,
    entries: var BTree[string, LiveEntry],
    volId: uint32,
    op: WalOp,
): Result[BlockRef, CowError] {.gcsafe.} =
  let arenaCtx = addr arena
  case op.kind
  of CowOpKind.Put:
    let hRes = arena.allocBlock(op.data)
    if hRes.isErr:
      return err(hRes.error)
    let h = hRes.value
    var oldEnt: LiveEntry
    let existed = entries.tryGet(op.key, oldEnt)
    let ver = if existed: oldEnt.version + 1'u64 else: 1'u64
    var replacedEnt: LiveEntry
    let didReplace = entries.putCow(
      op.key,
      LiveEntry(slot: h.slot, gen: h.gen, version: ver, size: h.len),
      replacedEnt,
      arenaCtx,
      arenaRetainEntry,
      arenaReleaseEntry,
    )
    if didReplace:
      arena.releaseSlot(replacedEnt.slot)
    ok(h)
  of CowOpKind.Patch:
    var oldEnt: LiveEntry
    if not entries.tryGet(op.key, oldEnt):
      let hRes = arena.allocZeroPaddedBlock(op.offset, op.data)
      if hRes.isErr:
        return err(hRes.error)
      let h = hRes.value
      var dummy: LiveEntry
      discard entries.putCow(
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
    discard entries.ensurePathUniqueCow(
      op.key, arenaCtx, arenaRetainEntry, arenaReleaseEntry
    )
    let pRes = arena.patchBlock(oldEnt.slot, op.offset, op.data)
    if pRes.isErr:
      return err(pRes.error)
    let newH = pRes.value.handle
    var replacedEnt: LiveEntry
    # Note: patchBlock already released oldEnt.slot if it CoW-cloned, or reused
    # it in-place (with bumped gen), so we MUST NOT release replacedEnt.slot!
    discard entries.putCow(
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
    if not entries.tryGet(op.key, srcEnt):
      return err(cowErr(cowNotFound, "source key not found"))
    arena.retainSlot(srcEnt.slot)
    var oldDst: LiveEntry
    let existed = entries.tryGet(dstKey, oldDst)
    let ver = if existed: oldDst.version + 1'u64 else: 1'u64
    var replacedEnt: LiveEntry
    let didReplace = entries.putCow(
      dstKey,
      LiveEntry(slot: srcEnt.slot, gen: srcEnt.gen, version: ver, size: srcEnt.size),
      replacedEnt,
      arenaCtx,
      arenaRetainEntry,
      arenaReleaseEntry,
    )
    if didReplace:
      arena.releaseSlot(replacedEnt.slot)
    ok(entryHandle(volId, srcEnt))
  of CowOpKind.Del:
    var oldEnt: LiveEntry
    if entries.delCow(op.key, oldEnt, arenaCtx, arenaRetainEntry, arenaReleaseEntry):
      arena.releaseSlot(oldEnt.slot)
    ok(BlockRef())
  of CowOpKind.DelRange:
    let hasStop = op.offset != 0'i64
    let stopKey = if hasStop: cowString(op.data) else: ""
    let victims = entries.scanRange(
      hasStart = true,
      startKey = op.key,
      hasStop = hasStop,
      stopKey = stopKey,
      reverse = false,
    )
    for item in victims:
      var oldEnt: LiveEntry
      if entries.delCow(item[0], oldEnt, arenaCtx, arenaRetainEntry, arenaReleaseEntry):
        arena.releaseSlot(oldEnt.slot)
    ok(BlockRef())

proc applyOpLocked(st: ptr VolumeState, op: WalOp): Result[BlockRef, CowError] {.inline, gcsafe.} =
  applyOpTo(st.arena, st.entries, st.id, op)

proc buildStateFromDecoded(
    volId: uint32,
    maxBytes: uint64,
    genBase: uint64,
    hasSnap: bool,
    decSnap: DecodedSnapshot,
    walFrames: openArray[WalFrame],
    outArena: var BlockArena,
    outEntries: var BTree[string, LiveEntry],
    outSeq: var uint64,
): Result[void, CowError] {.gcsafe.} =
  ## Replays decoded snapshot + WAL frames into fresh temporary `(outArena, outEntries)`
  ## so any quota (`cowFull`) or replay error leaves the live volume 100% untouched.
  outArena = initArena(volId, maxBytes = maxBytes, genBase = genBase)
  outEntries = initBTree[string, LiveEntry]()
  outSeq = if hasSnap: decSnap.lastFrameSeq else: 0'u64

  let arenaCtx = addr outArena
  if hasSnap:
    var blockRefs = newSeqOfCap[BlockRef](decSnap.blocks.len)
    var blockUsed = newSeq[bool](decSnap.blocks.len)
    for b in decSnap.blocks:
      let hRes = outArena.allocBlock(b)
      if hRes.isErr:
        outEntries.clear()
        outArena.destroyArena()
        return err(cowErr(hRes.error.kind, "failed to load snapshot block: " & $hRes.error))
      blockRefs.add(hRes.value)
    for e in decSnap.entries:
      let bi = int(e.blockIdx)
      let h = blockRefs[bi]
      if blockUsed[bi]:
        outArena.retainSlot(h.slot)
      else:
        blockUsed[bi] = true
      var dummy: LiveEntry
      let didReplace = outEntries.putCow(
        e.key,
        LiveEntry(slot: h.slot, gen: h.gen, version: e.version, size: h.len),
        dummy,
        arenaCtx,
        arenaRetainEntry,
        arenaReleaseEntry,
      )
      if didReplace:
        outArena.releaseSlot(dummy.slot)
    for bi in 0 ..< blockRefs.len:
      if not blockUsed[bi]:
        outArena.releaseSlot(blockRefs[bi].slot)

  for frame in walFrames:
    for op in frame.ops:
      let r = applyOpTo(outArena, outEntries, volId, op)
      if r.isErr:
        outEntries.clear()
        outArena.destroyArena()
        return err(
          cowErr(r.error.kind, "failed replaying WAL frame #" & $frame.seqNo & ": " & $r.error)
        )
    outSeq = frame.seqNo
  ok()

proc recordWalFrameOffsetLocked(
    st: ptr VolumeState, seqNo: uint64, offset: int64, frame: openArray[byte]
) {.inline, gcsafe.} =
  st.walFrameIndex.add(WalFrameIndexEntry(
    seqNo: seqNo, offset: offset, payloadLen: uint32(frame.len - WalHeaderSize),
    frameCrc: walFrameChecksum(frame)
  ))

proc findWalOffsetLocked(
    st: ptr VolumeState, targetSeq: uint64, outOffset: var int64
): bool {.inline, gcsafe.} =
  var lo = 0
  var hi = st.walFrameIndex.len
  while lo < hi:
    let mid = lo + ((hi - lo) shr 1)
    let s = st.walFrameIndex[mid].seqNo
    if s < targetSeq:
      lo = mid + 1
    else:
      hi = mid
  if lo < st.walFrameIndex.len and st.walFrameIndex[lo].seqNo == targetSeq:
    outOffset = st.walFrameIndex[lo].offset
    return true
  false

proc swapInStateLocked(
    st: ptr VolumeState,
    nextArena: var BlockArena,
    nextEntries: var BTree[string, LiveEntry],
    newSeq: uint64,
    newWalBaseSeq: uint64,
    newSnap: openArray[byte],
    newWalSize: int64,
) {.gcsafe.} =
  ## Atomically installs a fully-built `(nextArena, nextEntries)` into `st`,
  ## retiring old slots safely (leaving any in-flight `readView` pins alive for
  ## `unpinReader` to free with zero UAF or leaks).
  st.entries.clear()
  clearSnapshotsLocked(st)
  st.scratchSlots.clear()
  st.pendingOpBuf.clear()
  st.pendingOpCount = 0
  st.arena.retireAndDetach()
  copyMem(addr st.arena, addr nextArena, sizeof(BlockArena))
  zeroMem(addr nextArena, sizeof(BlockArena))
  st.entries = move(nextEntries)
  st.durableFrameSeq = newSeq
  st.walBaseSeq = newWalBaseSeq
  st.snapSize = int64(newSnap.len)
  st.snapCrc = storedSnapshotCrc(newSnap)
  st.walSize = newWalSize
  st.walPoisoned = false
  st.walSynced = true
  st.walFrameIndex.clear()

proc truncateWalLocked(
    st: ptr VolumeState, wp: string, newLen: int64, sync: bool
): Result[void, CowError] {.gcsafe.} =
  ## Closes any active WAL handle and truncates `wal.cow` to `newLen` bytes,
  ## updating `st.walSize = newLen` and `st.walPoisoned = false` as soon as
  ## `osTruncate` succeeds on disk so a trailing transient `osSync` error cannot
  ## leave `st.walSize` desynced from the truncated file on disk.
  closeWalHandleLocked(st)
  var fRes = openOsFile(wp, omReadWrite)
  if fRes.isErr:
    if fRes.error.kind == cowNotFound and newLen == 0'i64:
      st.walSize = 0'i64
      st.walPoisoned = false
      st.walSynced = true
      st.walFrameIndex.clear()
      return ok()
    return err(fRes.error)
  var f = fRes.value
  let tr = osTruncate(f, newLen)
  if tr.isErr:
    closeOsFile(f)
    return err(tr.error)
  st.walSize = newLen
  st.walPoisoned = false
  if newLen == 0'i64:
    st.walSynced = true
    st.walFrameIndex.clear()
  else:
    if sync:
      st.walSynced = true
    while st.walFrameIndex.len > 0:
      let last = st.walFrameIndex[st.walFrameIndex.len - 1]
      if last.offset + int64(last.length) <= newLen:
        break
      dec st.walFrameIndex.len
  if sync:
    let sr = osSync(f)
    closeOsFile(f)
    if sr.isErr:
      return err(sr.error)
  else:
    closeOsFile(f)
  ok()

proc truncateWalToZeroLocked(
    st: ptr VolumeState, wp: string, sync: bool
): Result[void, CowError] {.inline, gcsafe.} =
  truncateWalLocked(st, wp, 0'i64, sync)

proc recoverFromBuffersLocked(
    st: ptr VolumeState,
    hasSnapFile: bool,
    snapBuf: openArray[byte],
    walBuf: openArray[byte],
    outValidWalLen: var int,
): Result[tuple[recoveredSeq: uint64, truncatedTail: bool], CowError] {.gcsafe.} =
  ## Validates snapshot & WAL and builds the replacement arena/B-tree off-line
  ## FIRST (never destroys live RAM on `corruptMiddle`, corrupt snapshot, or
  ## `maxBytes` overflow!), then atomically swaps it into `st`.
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

  # Build complete replacement state off-line BEFORE touching live `st`!
  var nextArena: BlockArena
  var nextEntries: BTree[string, LiveEntry]
  var builtSeq = 0'u64
  let nextGenBase =
    if st.arena.maxGen == high(uint64): 1'u64
    else: st.arena.maxGen + 1'u64
  let buildRes = buildStateFromDecoded(
    st.id,
    st.arena.maxBytes,
    nextGenBase,
    snapBuf.len > 0,
    decSnap,
    decodedWal.frames,
    nextArena,
    nextEntries,
    builtSeq,
  )
  if buildRes.isErr:
    return err(buildRes.error)

  # Truncate torn tail or pure stale WAL prefix (from a save() crash window).
  if st.dir.len > 0:
    if truncated:
      let w = truncateWalLocked(st, walPath(st.dir.toString()), int64(outValidWalLen), sync = true)
      if w.isErr:
        # If truncation shrank WAL below `st.durableFrameSeq` and trailing `osSync`
        # failed before `swapInStateLocked`, poison the WAL so a subsequent `flush()`
        # cannot write a permanent sequence gap against the stale `durableFrameSeq`.
        if builtSeq != st.durableFrameSeq:
          st.walPoisoned = true
        nextEntries.clear()
        nextArena.destroyArena()
        return err(w.error)
    elif snapSeq > 0'u64 and decodedWal.frames.len == 0 and walBuf.len > 0:
      let w = truncateWalToZeroLocked(st, walPath(st.dir.toString()), sync = true)
      if w.isErr:
        if builtSeq != st.durableFrameSeq:
          st.walPoisoned = true
        nextEntries.clear()
        nextArena.destroyArena()
        return err(w.error)
      outValidWalLen = 0

  swapInStateLocked(
    st,
    nextArena,
    nextEntries,
    builtSeq,
    snapSeq,
    snapBuf,
    int64(outValidWalLen),
  )
  for f in decodedWal.frames:
    if f.fileOffset + int64(f.frameLen) <= int64(outValidWalLen):
      let start = int(f.fileOffset)
      recordWalFrameOffsetLocked(st, f.seqNo, f.fileOffset,
        walBuf.toOpenArray(start, start + f.frameLen - 1))
  ok((st.durableFrameSeq, truncated))

type
  FlushHookInfo = object
    didFlush: bool
    flushEv: VolumeFlushEvent
    didAutoSave: bool
    saveEv: VolumeSaveEvent

  SaveHookInfo = object
    didPreFlush: bool
    preFlushEv: VolumeFlushEvent
    didSave: bool
    saveEv: VolumeSaveEvent

proc flushLocked(
    st: ptr VolumeState,
    sync: bool,
    allowAutoCompact = true,
    outInfo: ptr FlushHookInfo = nil,
): Result[uint64, CowError] {.gcsafe.}

proc saveLocked(
    st: ptr VolumeState,
    autoCompacted = false,
    outInfo: ptr SaveHookInfo = nil,
): Result[uint64, CowError] {.gcsafe.} =
  ## Atomically writes a deduplicated snapshot (`tmp -> fsync -> rename -> fsyncDir -> truncate WAL`).
  ## On directory volumes with pending ops (when WAL is not poisoned), flushes pending
  ## ops to `wal.cow` FIRST so even if `fsyncDir` fails and a subsequent power loss loses
  ## the snapshot rename, the WAL never has a sequence gap.
  if st.pendingOpCount > 0 and st.durableFrameSeq >= high(uint64) - 1'u64:
    return err(cowErr(cowFull, "WAL sequence space exhausted"))
  let canPreFlush =
    uint64(st.pendingOpBuf.len) + 4'u64 <= WalMaxPayloadBytes and
    uint64(st.pendingOpCount) <= uint64(high(uint32))
  if st.dir.len > 0 and st.trackWal and st.pendingOpCount > 0 and
      not st.walPoisoned and canPreFlush:
    var preInfo: FlushHookInfo
    let fr = flushLocked(st, sync = true, allowAutoCompact = false, outInfo = addr preInfo)
    if fr.isErr:
      return err(fr.error)
    if not outInfo.isNil and preInfo.didFlush:
      outInfo.didPreFlush = true
      outInfo.preFlushEv = preInfo.flushEv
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
      # Never replace a good WAL with a new checksum over damaged bytes.
      if crc32(data) != hdr.crc:
        inc st.bitRotDetected
        return err(cowErr(cowBitRot, "block checksum mismatch during snapshot"))
      snapBlocks.add(data)
    snapEntries.add(SnapEntry(key: k, version: ent.version, blockIdx: bIdx))

  let encRes = encodeSnapshot(targetSeq, snapBlocks, snapEntries)
  if encRes.isErr:
    return err(encRes.error)
  let encoded = encRes.value

  if st.dir.len > 0:
    let dirStr = st.dir.toString()
    # 1. Write + fsync snapshot.cow.tmp, then atomically rename -> snapshot.cow.
    let wt = writeAllBytes(snapTmpPath(dirStr), encoded, sync = true)
    if wt.isErr:
      discard unlinkFileSafe(snapTmpPath(dirStr), syncDir = false)
      return err(wt.error)
    let rn = renameFileAtomic(snapTmpPath(dirStr), snapPath(dirStr))
    if rn.isErr:
      return err(rn.error)
    # 2. Rename succeeded: snapshot.cow is live at targetSeq on disk! Advance RAM
    #    sequence & clear pendingOps IMMEDIATELY before fsyncDir, and mark
    #    walDirSynced = false so any later sync flush re-syncs the directory if
    #    fsyncDir fails here.
    st.durableFrameSeq = targetSeq
    st.walBaseSeq = targetSeq
    st.walFrameIndex.clear()
    st.pendingOpBuf.clear()
    st.pendingOpCount = 0
    st.snapSize = int64(encoded.len)
    st.snapCrc = storedSnapshotCrc(encoded)
    st.walDirSynced = false
    if not canPreFlush:
      # Pre-flush was skipped because pendingOpBuf exceeded 4 GiB; poison WAL
      # until truncation clears stale older-seq bytes (preventing sequence gap
      # if fsyncDir fails before truncateWalToZeroLocked).
      st.walPoisoned = true
    if not outInfo.isNil:
      outInfo.didSave = true
      outInfo.saveEv = makeSaveEventLocked(st, autoCompacted = autoCompacted)
    let dr = fsyncDir(dirStr)
    if dr.isErr:
      return err(dr.error)
    # 3. Now truncate wal.cow to 0 (updating walSize/walPoisoned immediately once
    #    osTruncate succeeds so a trailing osSync EIO cannot desync walSize).
    let tw = truncateWalToZeroLocked(st, walPath(dirStr), sync = true)
    if tw.isErr:
      return err(tw.error)
    st.walDirSynced = true
  else:
    st.ramSnap.clear()
    st.ramSnap.addBytes(encoded)
    st.ramWal.clear()
    st.walFrameIndex.clear()
    st.durableFrameSeq = targetSeq
    st.walBaseSeq = targetSeq
    st.pendingOpBuf.clear()
    st.pendingOpCount = 0
    st.snapSize = int64(encoded.len)
    st.snapCrc = storedSnapshotCrc(encoded)
    st.walSize = 0'i64
    if not outInfo.isNil:
      outInfo.didSave = true
      outInfo.saveEv = makeSaveEventLocked(st, autoCompacted = autoCompacted)
  ok(st.durableFrameSeq)

proc shouldAutoCompactLocked(st: ptr VolumeState): bool {.inline, gcsafe.} =
  if st.autoCompactWalBytes <= 0:
    return false
  let ratioFloor =
    if st.autoCompactWalRatio > 0:
      let prod = st.arena.activeBytes() * uint64(st.autoCompactWalRatio)
      int64(min(prod, uint64(high(int64))))
    else:
      0'i64
  let threshold = max(int64(st.autoCompactWalBytes), ratioFloor)
  st.walSize >= threshold

proc hasVolatileFramesLocked(st: ptr VolumeState): bool {.inline.} =
  # RAM replay with persist=false advances the replay position but leaves the
  # snapshot and the WAL index at the last recoverable frame.
  st.dir.len == 0 and st.durableFrameSeq > st.walBaseSeq and
    (st.walFrameIndex.len == 0 or
     st.walFrameIndex[st.walFrameIndex.len - 1].seqNo < st.durableFrameSeq)

func volatileFrameGap(): CowError =
  cowErr(cowSeqGap, "volatile replay is ahead of the WAL; save() or crash() before persisting frames")

proc flushLocked(
    st: ptr VolumeState,
    sync: bool,
    allowAutoCompact = true,
    outInfo: ptr FlushHookInfo = nil,
): Result[uint64, CowError] {.gcsafe.} =
  if not st.trackWal:
    return err(cowErr(cowInvalidArg, "WAL tracking is disabled on this RAM volume"))
  if hasVolatileFramesLocked(st):
    return err(volatileFrameGap())
  if st.pendingOpCount == 0:
    if st.walPoisoned:
      return err(walRecoveryError())
    if sync and st.dir.len > 0 and not st.walSynced:
      let dirStr = st.dir.toString()
      let checked = checkWalFileLocked(st, dirStr, forAppend = false)
      if checked.isErr:
        return err(checked.error)
      let sr = osSync(st.walFile)
      if sr.isErr:
        return err(cowErr(sr.error.kind, "WAL sync failed: " & $sr.error))
      if not st.walDirSynced:
        let dr = fsyncDir(dirStr)
        if dr.isErr:
          return err(cowErr(dr.error.kind, "WAL dir fsync failed: " & $dr.error))
        st.walDirSynced = true
      st.walSynced = true
      if not outInfo.isNil:
        outInfo.didFlush = true
        outInfo.flushEv = VolumeFlushEvent(
          seqNo: st.durableFrameSeq,
          opsFlushed: 0,
          frameBytes: 0'i64,
          walBytes: st.walSize,
          snapshotBytes: st.snapSize,
          synced: true,
        )
    return ok(st.durableFrameSeq)
  if st.durableFrameSeq >= high(uint64) - 1'u64:
    return err(cowErr(cowFull, "WAL sequence space exhausted"))
  let opsFlushed = st.pendingOpCount
  let nextSeq = st.durableFrameSeq + 1'u64
  let frameRes = buildWalFrameFromRawOps(
    nextSeq, opsFlushed, st.pendingOpBuf.data, st.pendingOpBuf.len
  )
  if frameRes.isErr:
    return err(frameRes.error)
  let frame = frameRes.value
  let frameOff =
    if st.dir.len > 0: st.walSize
    else: int64(st.ramWal.len)
  if st.dir.len > 0:
    let a = appendWalFrameDiskLocked(st, frame, sync = sync)
    if a.isErr:
      return err(a.error)
    st.walSynced = sync
  else:
    st.ramWal.addBytes(frame)
  st.walSize += int64(frame.len)
  st.durableFrameSeq = nextSeq
  recordWalFrameOffsetLocked(st, nextSeq, frameOff, frame)
  st.pendingOpBuf.clear()
  st.pendingOpCount = 0
  if not outInfo.isNil:
    outInfo.didFlush = true
    outInfo.flushEv = VolumeFlushEvent(
      seqNo: nextSeq,
      opsFlushed: opsFlushed,
      frameBytes: int64(frame.len),
      walBytes: st.walSize,
      snapshotBytes: st.snapSize,
      synced: sync,
    )
  if allowAutoCompact and shouldAutoCompactLocked(st):
    # Frame is already durable; best-effort auto-compaction failure must not
    # falsely report that the durable flush failed. Report `onSave` whenever
    # snapshot rename made the new snapshot live (even if trailing fsyncDir/truncate failed).
    var saveInfo: SaveHookInfo
    discard saveLocked(st, autoCompacted = true, outInfo = addr saveInfo)
    if not outInfo.isNil and saveInfo.didSave:
      outInfo.didAutoSave = true
      outInfo.saveEv = saveInfo.saveEv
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
  # Track only touched keys. Clones share one descriptor, so we can check the
  # original CRC and model peak allocation before committing any of the ops.
  type SimBlock = ref object
    size: uint64
    owners: int
    base: ptr BlockHeader
  let quota = st.arena.maxBytes
  var used = st.arena.activeBytes()
  var simulated = initTable[string, SimBlock]() # nil means deleted
  var originals = initTable[uint32, SimBlock]()
  var deletedRanges: seq[tuple[startKey: string, hasStop: bool, stopKey: string]]

  proc currentEntry(k: string): SimBlock =
    if k in simulated:
      return simulated.getOrDefault(k)
    for dr in deletedRanges:
      if k >= dr.startKey and (not dr.hasStop or k < dr.stopKey):
        return nil
    var ent: LiveEntry
    var shared = false
    let found =
      if quota > 0 and st.liveSnapshotCount > 0:
        st.entries.tryGetCow(k, ent, shared)
      else:
        st.entries.tryGet(k, ent)
    if not found:
      return nil
    result = originals.getOrDefault(ent.slot)
    if result.isNil:
      let hdr = st.arena.slots[int(ent.slot)].hdr
      result = SimBlock(size: uint64(ent.size), owners: int(hdr.logicalRefs), base: hdr)
      originals[ent.slot] = result
    # The arena only sees the snapshot's reference once the path is copied.
    if shared:
      inc result.owners
    simulated[k] = result

  proc dropOwner(old: SimBlock) =
    if not old.isNil:
      dec old.owners
      if old.owners == 0:
        used -= old.size

  proc replace(k: string, value: SimBlock) =
    if quota > 0:
      dropOwner(currentEntry(k))
    simulated[k] = value

  proc allocate(k: string, size: uint64): bool =
    # Like the arena, allocate before dropping the old reference.
    if quota > 0:
      if size > quota or used > quota - size:
        return false
      used += size
    replace(k, SimBlock(size: size, owners: 1))
    true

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
      if not allocate(op.key, need):
        return err(cowErr(cowFull, "volume full (ENOSPC)"))
    of CowOpKind.Patch:
      if op.offset < 0'i64:
        return err(cowErr(cowInvalidArg, "negative patch offset"))
      if op.offset > int64(high(uint32)):
        return err(cowErr(cowFull, "patched block exceeds maximum 4GB size"))
      let cur = currentEntry(op.key)
      let baseLen = if cur.isNil: 0'u64 else: cur.size
      let endPos = uint64(op.offset) + uint64(op.data.len)
      let newLen = max(baseLen, endPos)
      if newLen > uint64(high(uint32)) or newLen + uint64(sizeof(BlockHeader)) > uint64(high(int)):
        return err(cowErr(cowFull, "patched block exceeds maximum 4GB size"))
      if not cur.isNil and not cur.base.isNil:
        let verified = verifyBlockLocked(st, cur.base)
        if verified.isErr:
          return err(verified.error)
      # Only unshared blocks with no pinned readers can be patched in place.
      if not cur.isNil and cur.owners == 1 and newLen == cur.size and
          (cur.base.isNil or cur.base.readerRefs == 0):
        cur.base = nil
      elif not allocate(op.key, newLen):
        return err(cowErr(cowFull, "volume full (ENOSPC)"))
    of CowOpKind.Clone:
      let src = currentEntry(op.key)
      if src.isNil:
        return err(cowErr(cowNotFound, "source key not found"))
      inc src.owners
      replace(cowString(op.data), src)
    of CowOpKind.Del:
      replace(op.key, nil)
    of CowOpKind.DelRange:
      let hasStop = op.offset != 0'i64
      let stopKey = if hasStop: cowString(op.data) else: ""
      if quota > 0:
        # Include original keys that have not appeared in the batch yet.
        var cur = initBorrowedCursor(st.entries.root)
        discard cur.seek(op.key)
        while cur.valid:
          let k = cur.key()
          if hasStop and k >= stopKey:
            break
          discard currentEntry(k)
          discard cur.next()
      else:
        deletedRanges.add((op.key, hasStop, stopKey))
      for k, entry in simulated.mpairs:
        if k >= op.key and (not hasStop or k < stopKey):
          if quota > 0:
            dropOwner(entry)
          entry = nil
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
    hooks: VolumeHooks = default(VolumeHooks),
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
  ## * `hooks`: optional Layer 0 POD callback table (or `VolumeMux.toHooks()`).
  ##   Ownership transfers immediately on call: if opening or `onAttach` fails,
  ##   `hooks.onDestroy(hooks.ctx)` is guaranteed to run.
  var ownedHooks = hooks
  if dir.len > 0 and not trackWal:
    destroyVolumeHooks(ownedHooks)
    return err(cowErr(cowInvalidArg, "trackWal=false is only valid for RAM-only volumes"))
  var dirLock: DirLock
  if dir.len > 0:
    try:
      if not dirExists(dir):
        if createDir:
          os.createDir(dir)
          discard fsyncDir(parentDir(dir))
        else:
          destroyVolumeHooks(ownedHooks)
          return err(cowErr(cowNotFound, "volume directory does not exist: `" & dir & "`"))
    except CatchableError as e:
      destroyVolumeHooks(ownedHooks)
      return err(cowErr(cowIo, "cannot prepare volume directory `" & dir & "`: " & e.msg))
    # CRITICAL: acquire exclusive lock BEFORE deleteData touches any files!
    let lkRes = acquireDirLock(dir)
    if lkRes.isErr:
      destroyVolumeHooks(ownedHooks)
      return err(lkRes.error)
    dirLock = lkRes.value
    if deleteData:
      for path in [snapPath(dir), snapTmpPath(dir), walPath(dir), walTmpPath(dir)]:
        let ur = unlinkFileSafe(path, syncDir = false)
        if ur.isErr:
          releaseDirLock(dirLock)
          destroyVolumeHooks(ownedHooks)
          return err(ur.error)
      let dr = fsyncDir(dir)
      if dr.isErr:
        releaseDirLock(dirLock)
        destroyVolumeHooks(ownedHooks)
        return err(dr.error)

  let raw = cast[ptr VolumeState](cCalloc(1, sizeof(VolumeState)))
  raw.dir = initCBytes(dir)
  raw.dirLock = dirLock
  raw.verifyOnRead = verifyOnRead
  raw.trackWal = trackWal
  raw.walSynced = true
  raw.autoCompactWalBytes = max(0, autoCompactWalBytes)
  raw.autoCompactWalRatio = max(0, autoCompactWalRatio)
  raw.allowTruncateCorruptMidWal = allowTruncateCorruptMidWal
  raw.hooks = ownedHooks
  ownedHooks = default(VolumeHooks)
  raw.arena = initArena(0'u32, maxBytes = maxBytes)
  raw.entries = initBTree[string, LiveEntry]()
  # Keep handleRefs = 0 until file reads and WAL recovery succeed so `volumeById`
  # can never hand out a handle to a half-opened or failing volume!
  raw.handleRefs.store(0, moRelaxed)
  initLock(raw.lock)
  initCond(raw.closeCond)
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
    raw.walDirSynced = false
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

  raw.handleRefs.store(1, moRelease)
  let vol = Volume(raw: raw)
  if not raw.hooks.onAttach.isNil:
    let ar = raw.hooks.onAttach(raw.hooks.ctx, vol)
    if ar.isErr:
      # Tear down without invoking `onClose` (attach never succeeded); dropping
      # `vol` runs `destroyState` -> `onDestroy(ctx)` once `handleRefs` hits 0.
      unregisterVolume(raw.id)
      withLock raw.lock:
        raw.closed = true
        raw.closeState = csClosed
        raw.hooksClosingDone = true
        closeWalHandleLocked(raw)
        releaseDirLock(raw.dirLock)
        raw.entries.clear()
        clearSnapshotsLocked(raw)
        raw.scratchSlots.clear()
        raw.pendingOpBuf.clear()
        raw.pendingOpCount = 0
        raw.walFrameIndex.clear()
        raw.arena.resetAll()
        broadcast(raw.closeCond)
      return err(ar.error)
    var closedInAttach = false
    withLock raw.lock:
      closedInAttach = raw.closed or raw.closeState != csOpen
    if closedInAttach:
      return err(cowErr(cowClosed, "volume was closed during onAttach"))
  ok(vol)

func needsCloseFlush(st: ptr VolumeState): bool {.inline.} =
  st.trackWal and (st.pendingOpCount > 0 or st.walPoisoned or
    (st.dir.len > 0 and not st.walSynced))

proc close*(v: Volume, flushFirst: bool): Result[void, CowError] {.discardable, gcsafe.} =
  ## Closes `v`, flushing buffered writes before `onClose` when `flushFirst = true`
  ## (so durability/replication hooks observe the final `onFlush`/`onSave`),
  ## waiting for in-flight hook callbacks to drain, invoking `VolumeHooks.onClose`
  ## while `v` is still live, unregistering `v.id`, and releasing all arena blocks,
  ## snapshots, and the directory lock.
  ## Safe to call concurrently or more than once.
  if v.raw.isNil:
    return ok()
  let raw = v.raw
  retainVolumeRef(raw)
  defer:
    dropVolumeRef(raw)
  var runOnClose = false
  var preFlushInfo: FlushHookInfo
  var reservedPreHooks = false
  var flushErr: CowError
  var hadFlushErr = false
  withLock raw.lock:
    if raw.closeState == csClosed:
      if raw.closeHadErr:
        return err(cowErr(raw.closeErrKind, raw.closeErrMsg.toString()))
      return ok()
    if raw.closeState == csClosing:
      if flushFirst:
        raw.closeFlushRequested = true
      when compileOption("threads"):
        if getThreadId() == raw.closingTid:
          return ok()
        while raw.closeState != csClosed:
          wait(raw.closeCond, raw.lock)
      if raw.closeHadErr:
        return err(cowErr(raw.closeErrKind, raw.closeErrMsg.toString()))
      return ok()
    raw.closeState = csClosing
    raw.closeFlushRequested = flushFirst
    when compileOption("threads"):
      raw.closingTid = getThreadId()
    let myDepth = tlsCountHookRaw(raw)
    while raw.activeHookCalls > myDepth:
      wait(raw.closeCond, raw.lock)
    if flushFirst and needsCloseFlush(raw):
      let fr = flushLocked(raw, sync = true, outInfo = addr preFlushInfo)
      if fr.isErr:
        flushErr = fr.error
        hadFlushErr = true
    if (preFlushInfo.didFlush and not raw.hooks.onFlush.isNil) or
        (preFlushInfo.didAutoSave and not raw.hooks.onSave.isNil):
      reservedPreHooks = reserveVolHookLocked(raw, allowDuringClosing = true)
    runOnClose = not raw.hooks.onClose.isNil

  if reservedPreHooks:
    tlsPushHookRaw(raw)
    defer:
      finishVolHook(raw)
    if preFlushInfo.didFlush and not raw.hooks.onFlush.isNil:
      raw.hooks.onFlush(raw.hooks.ctx, v, preFlushInfo.flushEv)
    if preFlushInfo.didAutoSave and not raw.hooks.onSave.isNil:
      raw.hooks.onSave(raw.hooks.ctx, v, preFlushInfo.saveEv)

  var closeErr: CowError
  var hadCloseErr = false
  if runOnClose:
    let cr = raw.hooks.onClose(raw.hooks.ctx, v)
    if cr.isErr:
      closeErr = cr.error
      hadCloseErr = true

  var finalErr: CowError
  var hasFinalErr = false
  withLock raw.lock:
    raw.hooksClosingDone = true
    let myDepth = tlsCountHookRaw(raw)
    while raw.activeHookCalls > myDepth:
      wait(raw.closeCond, raw.lock)
    if (flushFirst or raw.closeFlushRequested) and needsCloseFlush(raw):
      let fr = flushLocked(raw, sync = true)
      if fr.isErr and not hadFlushErr:
        flushErr = fr.error
        hadFlushErr = true
    # Never let a hook close error mask a real WAL durability flushFirst error!
    if hadFlushErr:
      finalErr = flushErr
      hasFinalErr = true
    elif hadCloseErr:
      finalErr = closeErr
      hasFinalErr = true
    if hasFinalErr:
      raw.closeHadErr = true
      raw.closeErrKind = finalErr.kind
      freeCBytes(raw.closeErrMsg)
      raw.closeErrMsg = initCBytes(finalErr.msg)
    raw.closed = true
    closeWalHandleLocked(raw)
    releaseDirLock(raw.dirLock)
    raw.entries.clear()
    clearSnapshotsLocked(raw)
    raw.scratchSlots.clear()
    raw.pendingOpBuf.clear()
    raw.pendingOpCount = 0
    raw.walFrameIndex.clear()
    raw.arena.resetAll()

  unregisterVolume(raw.id)
  withLock raw.lock:
    raw.closeState = csClosed
    broadcast(raw.closeCond)

  if hasFinalErr:
    return err(finalErr)
  ok()

proc closeChecked*(v: Volume, flushFirst = false): Result[void, CowError] {.gcsafe.} =
  ## Non-discardable symmetric sibling of `SegmentStore.closeChecked()`.
  ## Closes `v` (running `onClose` hooks and flushing when `flushFirst = true`)
  ## and returns any durability or critical `onClose` error so callers cannot
  ## silently ignore shutdown failures.
  close(v, flushFirst = flushFirst)

proc close*(v: Volume) =
  ## Closes `v` cleanly (`onClose` hooks still run; if no hooks are attached,
  ## uncommitted pending writes are not flushed), releasing its directory lock,
  ## snapshots, and arena memory.
  ##
  ## Note: intentionally returns `void` and defaults to `flushFirst = false`
  ## (explicit transaction semantics when unhooked) so `defer: vol.close()` or
  ## tail calls in `{.async.}` procs never commit partial work on error exit or
  ## trigger non-void tail-expression issues. Use `closeChecked(flushFirst = ...)`
  ## on graceful shutdown whenever you want compiler-checked error handling.
  discard close(v, flushFirst = false)

proc closeRawFromDestroy(raw: ptr VolumeState) {.gcsafe.} =
  discard close(Volume(raw: raw), flushFirst = false)

proc stats*(v: Volume): CowStats =
  ## Returns a deterministic snapshot of volume accounting metrics.
  if v.raw.isNil:
    return
  withLock v.raw.lock:
    result = CowStats(
      liveKeys: v.raw.entries.len,
      liveBlocks: v.raw.arena.liveBlocks,
      liveBytes: v.raw.arena.liveBytes,
      maxBytes: v.raw.arena.maxBytes,
      liveSnapshots: v.raw.liveSnapshotCount,
      pinnedScratch: v.raw.scratchSlots.len,
      pendingOps: v.raw.pendingOpCount,
      pendingBytes: int64(v.raw.pendingOpBuf.len),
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
  var outHandle: BlockRef
  var outExisted = false
  var writeEv: VolumeWriteEvent
  var reservedWriteHook = false
  withLock v.raw.lock:
    if v.raw.closeState != csOpen:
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
    outHandle = h
    outExisted = existed
    if not v.raw.hooks.onWrite.isNil and reserveVolHookLocked(v.raw, allowDuringClosing = false):
      reservedWriteHook = true
      writeEv = makeWriteEventLocked(v.raw, VolumeWriteKind.Put, 1)
  if reservedWriteHook:
    let hr = fireWriteHookReserved(v, writeEv)
    if hr.isErr:
      return err(hr.error)
  ok((outHandle, outExisted))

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
  var outMeta: EntryMeta
  var writeEv: VolumeWriteEvent
  var reservedWriteHook = false
  withLock v.raw.lock:
    if v.raw.closeState != csOpen:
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
    outMeta = EntryMeta(handle: h, version: ver, size: hdr.len, crc: hdr.crc)
    if not v.raw.hooks.onWrite.isNil and reserveVolHookLocked(v.raw, allowDuringClosing = false):
      reservedWriteHook = true
      writeEv = makeWriteEventLocked(v.raw, VolumeWriteKind.Put, 1)
  if reservedWriteHook:
    let hr = fireWriteHookReserved(v, writeEv)
    if hr.isErr:
      return err(hr.error)
  ok(outMeta)

proc putIfVersion*(
    v: Volume, key: uint64, expectedVersion: uint64, data: openArray[byte]
): Result[EntryMeta, CowError] =
  v.putIfVersion(cowKey(key), expectedVersion, data)

proc putIfVersion*(
    v: Volume, key: string, expectedVersion: uint64, val: string
): Result[EntryMeta, CowError] =
  ## String convenience overload for optimistic Compare-And-Swap `putIfVersion`.
  v.putIfVersion(key, expectedVersion, val.toOpenArrayByte(0, val.len - 1))

proc putIfVersion*(
    v: Volume, key: uint64, expectedVersion: uint64, val: string
): Result[EntryMeta, CowError] =
  ## String convenience overload for `uint64`-keyed `putIfVersion`.
  v.putIfVersion(cowKey(key), expectedVersion, val.toOpenArrayByte(0, val.len - 1))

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
  var outHandle: BlockRef
  var writeEv: VolumeWriteEvent
  var reservedWriteHook = false
  withLock v.raw.lock:
    if v.raw.closeState != csOpen:
      return err(cowErr(cowClosed, "volume is closed"))
    var oldEnt: LiveEntry
    if v.raw.entries.tryGet(key, oldEnt):
      let verified = verifyBlockLocked(v.raw, v.raw.arena.slots[int(oldEnt.slot)].hdr)
      if verified.isErr:
        return err(verified.error)
    let op = WalOp(kind: CowOpKind.Patch, key: key, offset: int64(offset), data: @delta)
    let r = applyOpLocked(v.raw, op)
    if r.isErr:
      return err(r.error)
    if v.raw.trackWal:
      appendRawPatchOp(v.raw.pendingOpBuf, key, uint32(offset), delta)
      inc v.raw.pendingOpCount
    outHandle = r.value
    if not v.raw.hooks.onWrite.isNil and reserveVolHookLocked(v.raw, allowDuringClosing = false):
      reservedWriteHook = true
      writeEv = makeWriteEventLocked(v.raw, VolumeWriteKind.Patch, 1)
  if reservedWriteHook:
    let hr = fireWriteHookReserved(v, writeEv)
    if hr.isErr:
      return err(hr.error)
  ok(outHandle)

proc patch*(
    v: Volume, key: uint64, offset: int, delta: openArray[byte]
): Result[BlockRef, CowError] =
  v.patch(cowKey(key), offset, delta)

proc patch*(
    v: Volume, key: string, offset: int, delta: string
): Result[BlockRef, CowError] =
  ## String convenience overload for Copy-on-Write partial `patch`.
  v.patch(key, offset, delta.toOpenArrayByte(0, delta.len - 1))

proc patch*(
    v: Volume, key: uint64, offset: int, delta: string
): Result[BlockRef, CowError] =
  ## String convenience overload for `uint64`-keyed Copy-on-Write `patch`.
  v.patch(cowKey(key), offset, delta.toOpenArrayByte(0, delta.len - 1))

proc clone*(v: Volume, srcKey, dstKey: string): Result[BlockRef, CowError] =
  ## O(1) Copy-on-Write `reflink` clone (`cp --reflink=always`): `dstKey` shares
  ## the exact same physical block as `srcKey` until either key is mutated, and
  ## logs a compact O(1) `Clone` op in the WAL (no payload byte duplication!).
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  if uint64(srcKey.len) > uint64(high(uint32)) or uint64(dstKey.len) > uint64(high(uint32)):
    return err(cowErr(cowFull, "key exceeds 4GB limit"))
  var outHandle: BlockRef
  var writeEv: VolumeWriteEvent
  var reservedWriteHook = false
  withLock v.raw.lock:
    if v.raw.closeState != csOpen:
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
    outHandle = entryHandle(v.raw.id, srcEnt)
    if not v.raw.hooks.onWrite.isNil and reserveVolHookLocked(v.raw, allowDuringClosing = false):
      reservedWriteHook = true
      writeEv = makeWriteEventLocked(v.raw, VolumeWriteKind.Clone, 1)
  if reservedWriteHook:
    let hr = fireWriteHookReserved(v, writeEv)
    if hr.isErr:
      return err(hr.error)
  ok(outHandle)

proc clone*(v: Volume, srcKey, dstKey: uint64): Result[BlockRef, CowError] =
  v.clone(cowKey(srcKey), cowKey(dstKey))

proc del*(v: Volume, key: string): Result[bool, CowError] =
  ## Deletes `key` from the live map. Any snapshot referencing its block keeps
  ## the block pinned until that snapshot is released.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  var outExisted = false
  var writeEv: VolumeWriteEvent
  var reservedWriteHook = false
  withLock v.raw.lock:
    if v.raw.closeState != csOpen:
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
      if not v.raw.hooks.onWrite.isNil and reserveVolHookLocked(v.raw, allowDuringClosing = false):
        reservedWriteHook = true
        writeEv = makeWriteEventLocked(v.raw, VolumeWriteKind.Del, 1)
    outExisted = existed
  if reservedWriteHook:
    let hr = fireWriteHookReserved(v, writeEv)
    if hr.isErr:
      return err(hr.error)
  ok(outExisted)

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
  var outCount = 0
  var writeEv: VolumeWriteEvent
  var reservedWriteHook = false
  withLock v.raw.lock:
    if v.raw.closeState != csOpen:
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
      if not v.raw.hooks.onWrite.isNil and reserveVolHookLocked(v.raw, allowDuringClosing = false):
        reservedWriteHook = true
        writeEv = makeWriteEventLocked(v.raw, VolumeWriteKind.DelRange, 1)
    outCount = count
  if reservedWriteHook:
    let hr = fireWriteHookReserved(v, writeEv)
    if hr.isErr:
      return err(hr.error)
  ok(outCount)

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
  var writeEv: VolumeWriteEvent
  var flushInfo: FlushHookInfo
  var reservedHooks = false
  var wantWrite = false
  var wantFlush = false
  var wantSave = false
  withLock v.raw.lock:
    if v.raw.closeState != csOpen:
      return err(cowErr(cowClosed, "volume is closed"))
    if flushNow and not v.raw.trackWal:
      return err(cowErr(cowInvalidArg, "WAL tracking is disabled on this RAM volume"))
    if flushNow and hasVolatileFramesLocked(v.raw):
      return err(volatileFrameGap())

    let valRes = validateOpsBatchLocked(v.raw, batch.ops, includePendingWal = v.raw.trackWal)
    if valRes.isErr:
      return err(valRes.error)

    if flushNow:
      if v.raw.durableFrameSeq >= high(uint64) - 1'u64:
        return err(cowErr(cowFull, "WAL sequence space exhausted"))
      # Encode batch ops and persist combined WAL frame BEFORE mutating live RAM!
      var batchBuf: CBuf
      defer: batchBuf.freeBuf()
      for op in batch.ops:
        appendEncodedOp(batchBuf, op)
      let opsFlushed = v.raw.pendingOpCount + batch.ops.len
      let nextSeq = v.raw.durableFrameSeq + 1'u64
      let frameRes = buildWalFrameFromRawOps(
        nextSeq,
        opsFlushed,
        v.raw.pendingOpBuf.data,
        v.raw.pendingOpBuf.len,
        batchBuf.asOpenArray(),
      )
      if frameRes.isErr:
        return err(frameRes.error)
      let frame = frameRes.value
      let frameOff =
        if v.raw.dir.len > 0: v.raw.walSize
        else: int64(v.raw.ramWal.len)
      if v.raw.dir.len > 0:
        let a = appendWalFrameDiskLocked(v.raw, frame, sync = sync)
        if a.isErr:
          return err(a.error)
        v.raw.walSynced = sync
      else:
        v.raw.ramWal.addBytes(frame)
      v.raw.walSize += int64(frame.len)
      v.raw.durableFrameSeq = nextSeq
      recordWalFrameOffsetLocked(v.raw, nextSeq, frameOff, frame)
      v.raw.pendingOpBuf.clear()
      v.raw.pendingOpCount = 0
      for op in batch.ops:
        let r = applyOpLocked(v.raw, op)
        if r.isErr:
          return err(r.error)
      flushInfo.didFlush = true
      flushInfo.flushEv = VolumeFlushEvent(
        seqNo: nextSeq,
        opsFlushed: opsFlushed,
        frameBytes: int64(frame.len),
        walBytes: v.raw.walSize,
        snapshotBytes: v.raw.snapSize,
        synced: sync,
      )
      if shouldAutoCompactLocked(v.raw):
        var saveInfo: SaveHookInfo
        discard saveLocked(v.raw, autoCompacted = true, outInfo = addr saveInfo)
        if saveInfo.didSave:
          flushInfo.didAutoSave = true
          flushInfo.saveEv = saveInfo.saveEv
      if not v.raw.hooks.onWrite.isNil:
        writeEv = makeWriteEventLocked(v.raw, VolumeWriteKind.Commit, batch.ops.len)
    else:
      for op in batch.ops:
        let r = applyOpLocked(v.raw, op)
        if r.isErr:
          return err(r.error)
        if v.raw.trackWal:
          appendEncodedOp(v.raw.pendingOpBuf, op)
          inc v.raw.pendingOpCount
      if not v.raw.hooks.onWrite.isNil:
        writeEv = makeWriteEventLocked(v.raw, VolumeWriteKind.Commit, batch.ops.len)

    wantWrite = not v.raw.hooks.onWrite.isNil
    wantFlush = flushInfo.didFlush and not v.raw.hooks.onFlush.isNil
    wantSave = flushInfo.didAutoSave and not v.raw.hooks.onSave.isNil
    if wantWrite or wantFlush or wantSave:
      reservedHooks = reserveVolHookLocked(v.raw, allowDuringClosing = false)

  if reservedHooks:
    let raw = v.raw
    tlsPushHookRaw(raw)
    defer:
      finishVolHook(raw)
    var hr: Result[void, CowError] = ok()
    if wantWrite:
      hr = raw.hooks.onWrite(raw.hooks.ctx, v, writeEv)
    if wantFlush:
      raw.hooks.onFlush(raw.hooks.ctx, v, flushInfo.flushEv)
    if wantSave:
      raw.hooks.onSave(raw.hooks.ctx, v, flushInfo.saveEv)
    if hr.isErr:
      return err(hr.error)
  ok()

# --- Volatile-to-Durable Promotion (zero-copy ingress -> storage) ------------

proc alloc*(v: Volume, data: openArray[byte]): Result[BlockRef, CowError] =
  ## Allocates an anonymous volatile CoW block (never touches the WAL until
  ## promoted via `link()`). Free it with `release()` if not promoted.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  withLock v.raw.lock:
    if v.raw.closeState != csOpen:
      return err(cowErr(cowClosed, "volume is closed"))
    let hRes = v.raw.arena.allocBlock(data)
    if hRes.isErr:
      return err(hRes.error)
    scratchInclLocked(v.raw, hRes.value.slot)
    return ok(hRes.value)

proc alloc*(v: Volume, text: string): Result[BlockRef, CowError] =
  v.alloc(cowBytes(text))

proc liveKeyForSlotLocked(st: ptr VolumeState, slot: uint32): Opt[string] =
  # Only needed when re-linking an existing handle without its source key.
  # Avoid copying keys while scanning for a matching slot.
  var cur = initBorrowedCursor(st.entries.root)
  discard cur.seekFirst()
  while cur.valid:
    if cur.val().slot == slot:
      return Opt.some(cur.key())
    discard cur.next()
  Opt.none(string)

proc link*(v: Volume, h: BlockRef, key: string): Result[EntryMeta, CowError] =
  ## Promotes a verified block without copying it in RAM. Consumes the scratch
  ## pin on success. Re-linking a live block scans for a source key to log a
  ## WAL `Clone` and preserve sharing on replay. Prefer `clone` if the key is known.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  if uint64(key.len) > uint64(high(uint32)):
    return err(cowErr(cowFull, "key exceeds 4GB limit"))
  var outMeta: EntryMeta
  var writeEv: VolumeWriteEvent
  var reservedWriteHook = false
  withLock v.raw.lock:
    if v.raw.closeState != csOpen:
      return err(cowErr(cowClosed, "volume is closed"))
    let hdrRes = v.raw.arena.resolveSlot(h)
    if hdrRes.isErr:
      return err(hdrRes.error)
    if h.offset != 0'u32 or h.len != hdrRes.value.len:
      return err(cowErr(cowInvalidArg, "cannot link a sub-slice; link the full BlockRef"))
    let hdr = hdrRes.value
    let verified = verifyBlockLocked(v.raw, hdr)
    if verified.isErr:
      return err(verified.error)
    # Scratch and snapshot-only blocks need a Put. A live alias needs a Clone
    # so recovery never has to allocate a second block under the same quota.
    var source = Opt.none(string)
    if not scratchExclLocked(v.raw, h.slot):
      if v.raw.trackWal:
        source = liveKeyForSlotLocked(v.raw, h.slot)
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
      if source.isSome:
        appendRawCloneOp(v.raw.pendingOpBuf, source.get(), key)
      elif hdr.len > 0'u32:
        let dp = dataPtr(hdr)
        appendRawPutOp(v.raw.pendingOpBuf, key, dp.toOpenArray(0, int(hdr.len) - 1))
      else:
        var empty: array[0, byte]
        appendRawPutOp(v.raw.pendingOpBuf, key, empty)
      inc v.raw.pendingOpCount
    outMeta = EntryMeta(handle: h, version: ver, size: hdr.len, crc: hdr.crc)
    if not v.raw.hooks.onWrite.isNil and reserveVolHookLocked(v.raw, allowDuringClosing = false):
      reservedWriteHook = true
      writeEv = makeWriteEventLocked(v.raw, VolumeWriteKind.Link, 1)
  if reservedWriteHook:
    let hr = fireWriteHookReserved(v, writeEv)
    if hr.isErr:
      return err(hr.error)
  ok(outMeta)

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

proc lookup*(v: Volume, key: string): Result[BlockRef, CowError] =
  ## Returns the current immutable `BlockRef` handle for `key` (stateless value, never closed).
  let m = v.stat(key)
  if m.isErr:
    return err(m.error)
  ok(m.value.handle)

proc lookup*(v: Volume, key: uint64): Result[BlockRef, CowError] =
  ## Returns the current immutable `BlockRef` handle for big-endian `uint64` `key`.
  v.lookup(cowKey(key))

proc takeSnapshotLocked(
    st: ptr VolumeState
): tuple[id: uint64, slot: uint32, data: SnapData] {.gcsafe.} =
  ## True **O(1)** snapshot: atomically increments the CoW B-tree root refCount
  ## and stores the entry in an O(1)-indexed slot table!
  inc st.nextSnapId
  let sid = st.nextSnapId
  let data = cast[SnapData](cCalloc(1, sizeof(SnapDataObj)))
  retainNode(st.entries.root)
  data.root = st.entries.root
  data.count = st.entries.len
  data.releasedByUser = false
  data.activeCursors = 0
  data.memRefs.store(1, moRelaxed)
  var slotIdx: uint32
  if st.freeSnapSlots.len > 0:
    slotIdx = st.freeSnapSlots.pop()
    st.snapshots[int(slotIdx)] = SnapSlot(id: sid, data: data)
  else:
    slotIdx = uint32(st.snapshots.len)
    st.snapshots.add(SnapSlot(id: sid, data: data))
  inc st.liveSnapshotCount
  (sid, slotIdx, data)

proc reclaimSnapshotIfUnusedLocked(
    st: ptr VolumeState, slotIdx: uint32, sid: uint64
) {.gcsafe.} =
  let idx = int(slotIdx)
  if idx < 0 or idx >= st.snapshots.len or st.snapshots[idx].id != sid:
    return
  let sd = st.snapshots[idx].data
  if sd.isNil:
    return
  if sd.releasedByUser and sd.activeCursors == 0:
    st.snapshots[idx].id = 0'u64
    st.snapshots[idx].data = nil
    st.freeSnapSlots.add(slotIdx)
    dec st.liveSnapshotCount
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
    let (sid, slotIdx, _) = takeSnapshotLocked(v.raw)
    return ok(SnapId(volId: v.raw.id, slot: slotIdx, snap: sid))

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
    let sd = findSnapLocked(v.raw, snap.slot, snap.snap)
    if sd.isNil or sd.releasedByUser:
      return err(cowErr(cowStaleHandle, "stale snapshot handle"))
    sd.releasedByUser = true
    reclaimSnapshotIfUnusedLocked(v.raw, snap.slot, snap.snap)
    return ok()

proc lookupAt*(v: Volume, snap: SnapId, key: string): Result[BlockRef, CowError] =
  ## Looks up `key` as it existed inside frozen MVCC snapshot `snap` in O(log K).
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  if snap.isNil or snap.volId != v.raw.id:
    return err(cowErr(cowInvalidArg, "invalid snapshot handle"))
  var sd: SnapData
  let vid = v.raw.id
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    sd = findSnapLocked(v.raw, snap.slot, snap.snap)
    if sd.isNil or sd.releasedByUser:
      return err(cowErr(cowStaleHandle, "stale snapshot handle"))
    inc sd.activeCursors
    retainSnapMem(sd)
  defer:
    withLock v.raw.lock:
      if not v.raw.closed:
        let curSd = findSnapLocked(v.raw, snap.slot, snap.snap)
        if not curSd.isNil:
          if curSd.activeCursors > 0:
            dec curSd.activeCursors
          reclaimSnapshotIfUnusedLocked(v.raw, snap.slot, snap.snap)
    releaseSnapMem(sd)
  # Lock-free O(log N) lookup on the immutable CoW snapshot root!
  var cur = initBorrowedCursor[string, LiveEntry](sd.root)
  if cur.seek(key) and cur.key() == key:
    return ok(entryHandle(vid, cur.val()))
  err(cowErr(cowNotFound, "key not found in snapshot"))

proc lookupAt*(v: Volume, snap: SnapId, key: uint64): Result[BlockRef, CowError] =
  ## Looks up big-endian `uint64` `key` inside frozen MVCC snapshot `snap`.
  v.lookupAt(snap, cowKey(key))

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
    sd = findSnapLocked(v.raw, snap.slot, snap.snap)
    if sd.isNil or sd.releasedByUser:
      return err(cowErr(cowStaleHandle, "stale snapshot handle"))
    inc sd.activeCursors
    retainSnapMem(sd)
  defer:
    withLock v.raw.lock:
      if not v.raw.closed:
        let curSd = findSnapLocked(v.raw, snap.slot, snap.snap)
        if not curSd.isNil:
          if curSd.activeCursors > 0:
            dec curSd.activeCursors
          reclaimSnapshotIfUnusedLocked(v.raw, snap.slot, snap.snap)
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
    snapSlot: uint32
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
        let sd = findSnapLocked(c.vol.raw, c.snapSlot, c.snapId)
        if not sd.isNil:
          if sd.activeCursors > 0:
            dec sd.activeCursors
          reclaimSnapshotIfUnusedLocked(c.vol.raw, c.snapSlot, c.snapId)
  releaseSnapMem(sdPtr)

proc `=copy`(dest: var VolumeCursorObj, src: VolumeCursorObj) {.error.}
proc `=dup`(src: VolumeCursorObj): VolumeCursorObj {.error.}

proc `=destroy`(obj: VolumeCursorObj) =
  if not obj.closed and not obj.vol.raw.isNil:
    withLock obj.vol.raw.lock:
      if not obj.vol.raw.closed:
        let sd = findSnapLocked(obj.vol.raw, obj.snapSlot, obj.snapId)
        if not sd.isNil:
          if sd.activeCursors > 0:
            dec sd.activeCursors
          reclaimSnapshotIfUnusedLocked(obj.vol.raw, obj.snapSlot, obj.snapId)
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
    snapSlot: uint32,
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
    snapSlot: snapSlot,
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
    sd = findSnapLocked(v.raw, snap.slot, snap.snap)
    if sd.isNil or sd.releasedByUser:
      return err(cowErr(cowStaleHandle, "stale snapshot handle"))
    inc sd.activeCursors
    retainSnapMem(sd)
  ok(
    initVolumeCursor(
      v,
      snap.slot,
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
  var sSlot: uint32
  var sd: SnapData
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    (sid, sSlot, sd) = takeSnapshotLocked(v.raw)
    sd.releasedByUser = true # Auto-reclaim as soon as this cursor closes!
    sd.activeCursors = 1
    retainSnapMem(sd)
  ok(
    initVolumeCursor(
      v,
      sSlot,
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
      let sd = findSnapLocked(v.raw, snap.slot, snap.snap)
      if sd.isNil or sd.releasedByUser:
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

proc readKeyView*(
    v: Volume,
    key: string,
    visitor: proc(bytes: openArray[byte]) {.gcsafe, raises: [].},
): Result[void, CowError] =
  ## Atomically looks up `key` and pins its block in ONE lock acquisition, then
  ## verifies CRC32 and invokes `visitor` zero-copy outside the volume lock
  ## (never returns `cowStaleHandle` under concurrent overwrites!).
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  var pinnedHdr: ptr BlockHeader = nil
  var pinnedSlot: uint32 = 0
  var expectedCrc: uint32 = 0
  var doVerify = false
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    var ent: LiveEntry
    if not v.raw.entries.tryGet(key, ent):
      return err(cowErr(cowNotFound, "key not found"))
    let h = entryHandle(v.raw.id, ent)
    let pinRes = v.raw.arena.pinReader(h)
    if pinRes.isErr:
      return err(pinRes.error)
    pinnedHdr = pinRes.value.hdr
    pinnedSlot = pinRes.value.slot
    expectedCrc = pinRes.value.expectedCrc
    doVerify = v.raw.verifyOnRead

  var corrupt = false
  try:
    let dp = dataPtr(pinnedHdr)
    if doVerify:
      let actualCrc = crc32(dp, int(pinnedHdr.len))
      if actualCrc != expectedCrc:
        corrupt = true
    if not corrupt:
      if pinnedHdr.len == 0'u32:
        var empty: array[0, byte]
        visitor(empty)
      else:
        visitor(toOpenArray(dp, 0, int(pinnedHdr.len) - 1))
  finally:
    withLock v.raw.lock:
      if corrupt:
        inc v.raw.bitRotDetected
      v.raw.arena.unpinReader(pinnedSlot, pinnedHdr)

  if corrupt:
    return err(cowErr(cowBitRot, "checksum mismatch (bit-rot detected)"))
  ok()

proc readKeyBytes*(v: Volume, key: string): Result[seq[byte], CowError] =
  ## Atomically looks up and reads `key`'s bytes after verifying its CRC32
  ## without TOCTOU `cowStaleHandle` races under concurrent overwrites.
  var outBuf: seq[byte]
  let r = v.readKeyView(
    key,
    proc(bytes: openArray[byte]) {.gcsafe, raises: [].} =
      outBuf = @bytes,
  )
  if r.isErr:
    return err(r.error)
  ok(outBuf)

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

proc readBytes*(v: Volume, key: string): Result[seq[byte], CowError] =
  ## Atomically looks up and reads `key`'s bytes after verifying its CRC32.
  v.readKeyBytes(key)

proc readBytes*(v: Volume, key: uint64): Result[seq[byte], CowError] =
  ## Atomically looks up and reads big-endian `uint64` `key`'s bytes.
  v.readKeyBytes(cowKey(key))

proc readString*(v: Volume, h: BlockRef): Result[string, CowError] =
  ## Reads `h` as raw string bytes after verifying its CRC32.
  let b = v.readBytes(h)
  if b.isErr:
    return err(b.error)
  ok(cowString(b.value))

proc readString*(v: Volume, key: string): Result[string, CowError] =
  ## Atomically looks up and reads `key` as a string after verifying its CRC32.
  let b = v.readKeyBytes(key)
  if b.isErr:
    return err(b.error)
  ok(cowString(b.value))

proc readString*(v: Volume, key: uint64): Result[string, CowError] =
  ## Atomically looks up and reads big-endian `uint64` `key` as a string.
  v.readString(cowKey(key))

proc volErrResult[T](e: CowError): Result[T, CowError] {.inline, gcsafe, raises: [].} =
  ## Avoids Nim's `requiresInit` check on inactive `vResultPrivate` when `T`
  ## combines `Opt` with non-zero `range` fields.
  result.eResultPrivate = e

proc podFromSlot[T](src: ptr byte): T {.inline, gcsafe, raises: [].} =
  ## Copies POD bytes into `result` safely for both fixed-size arrays / `distinct`
  ## arrays (avoiding Nim 2.4.x C array-assignment codegen errors on closure-captured
  ## byte buffers) and `{.requiresInit.}` / `Opt`+`range` structs.
  when T is array or (T is distinct and distinctBase(T) is array):
    copyMem(addr result, src, sizeof(T))
  else:
    result = cast[ptr T](src)[]

proc readVal*[T](v: Volume, h: BlockRef): Result[T, CowError] =
  ## Reads a POD value (`supportsCopyMem(T)`) directly from `h` with zero
  ## intermediate heap allocation.
  static:
    doAssert supportsCopyMem(T), "`readVal` requires a POD type (`supportsCopyMem`)"
  if uint64(h.len) != uint64(sizeof(T)):
    return volErrResult[T](
      cowErr(
        cowCodec,
        "POD size mismatch: handle has " & $h.len & " bytes, expected " & $sizeof(T),
      )
    )
  when sizeof(T) == 0:
    var val: T
    let r = v.readView(
      h,
      proc(bytes: openArray[byte]) {.gcsafe, raises: [].} =
        discard,
    )
    if r.isErr:
      return volErrResult[T](r.error)
    ok(val)
  else:
    var slot {.align: alignof(T).}: array[sizeof(T), byte]
    let r = v.readView(
      h,
      proc(bytes: openArray[byte]) {.gcsafe, raises: [].} =
        copyMem(addr slot[0], unsafeAddr bytes[0], sizeof(T)),
    )
    if r.isErr:
      return volErrResult[T](r.error)
    ok(podFromSlot[T](addr slot[0]))

proc readVal*[T](v: Volume, key: string): Result[T, CowError] =
  ## Atomically looks up `key` and reads a POD value (`supportsCopyMem(T)`)
  ## without TOCTOU `cowStaleHandle` races under concurrent overwrites.
  static:
    doAssert supportsCopyMem(T), "`readVal` requires a POD type (`supportsCopyMem`)"
  var sizeMismatch = false
  var gotLen = 0
  when sizeof(T) == 0:
    var val: T
    let r = v.readKeyView(
      key,
      proc(bytes: openArray[byte]) {.gcsafe, raises: [].} =
        if bytes.len != 0:
          sizeMismatch = true
          gotLen = bytes.len,
    )
    if r.isErr:
      return volErrResult[T](r.error)
    if sizeMismatch:
      return volErrResult[T](
        cowErr(
          cowCodec,
          "POD size mismatch: key has " & $gotLen & " bytes, expected 0",
        )
      )
    ok(val)
  else:
    var slot {.align: alignof(T).}: array[sizeof(T), byte]
    let r = v.readKeyView(
      key,
      proc(bytes: openArray[byte]) {.gcsafe, raises: [].} =
        if bytes.len != sizeof(T):
          sizeMismatch = true
          gotLen = bytes.len
        else:
          copyMem(addr slot[0], unsafeAddr bytes[0], sizeof(T)),
    )
    if r.isErr:
      return volErrResult[T](r.error)
    if sizeMismatch:
      return volErrResult[T](
        cowErr(
          cowCodec,
          "POD size mismatch: key has " & $gotLen & " bytes, expected " & $sizeof(T),
        )
      )
    ok(podFromSlot[T](addr slot[0]))

proc readVal*[T](v: Volume, key: uint64): Result[T, CowError] =
  ## Atomically looks up big-endian `uint64` `key` and reads a POD value.
  readVal[T](v, cowKey(key))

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
    return volErrResult[T](vr.error)
  readVal[T](vr.value, h)

# --- Durability (`flush` & `save`), Replication & Time-Travel ----------------

proc flush*(v: Volume, sync = true): Result[uint64, CowError] =
  ## Seals all buffered writes into one atomic CRC32-protected WAL frame.
  ## If `pendingOps == 0` but earlier `flush(sync = false)` frames have not yet
  ## been synced to disk, `flush(sync = true)` fsyncs `wal.cow` + directory and
  ## emits `onFlush(opsFlushed = 0, synced = true)`.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  var info: FlushHookInfo
  var res: Result[uint64, CowError]
  var reservedHooks = false
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    res = flushLocked(v.raw, sync = sync, outInfo = addr info)
    if (info.didFlush and not v.raw.hooks.onFlush.isNil) or
        (info.didAutoSave and not v.raw.hooks.onSave.isNil):
      reservedHooks = reserveVolHookLocked(v.raw, allowDuringClosing = true)
  if reservedHooks:
    let raw = v.raw
    tlsPushHookRaw(raw)
    defer:
      finishVolHook(raw)
    if info.didFlush and not raw.hooks.onFlush.isNil:
      raw.hooks.onFlush(raw.hooks.ctx, v, info.flushEv)
    if info.didAutoSave and not raw.hooks.onSave.isNil:
      raw.hooks.onSave(raw.hooks.ctx, v, info.saveEv)
  res

proc save*(v: Volume): Result[uint64, CowError] =
  ## Compacts the entire current live volume into an atomic, deduplicated CRC32
  ## snapshot (`snapshot.cow.tmp` -> `fsync` -> rename -> `fsyncDir`) and
  ## truncates the WAL only AFTER the snapshot rename is durable.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  var info: SaveHookInfo
  var res: Result[uint64, CowError]
  var reservedHooks = false
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    res = saveLocked(v.raw, autoCompacted = false, outInfo = addr info)
    if (info.didPreFlush and not v.raw.hooks.onFlush.isNil) or
        (info.didSave and not v.raw.hooks.onSave.isNil):
      reservedHooks = reserveVolHookLocked(v.raw, allowDuringClosing = true)
  if reservedHooks:
    let raw = v.raw
    tlsPushHookRaw(raw)
    defer:
      finishVolHook(raw)
    if info.didPreFlush and not raw.hooks.onFlush.isNil:
      raw.hooks.onFlush(raw.hooks.ctx, v, info.preFlushEv)
    if info.didSave and not raw.hooks.onSave.isNil:
      raw.hooks.onSave(raw.hooks.ctx, v, info.saveEv)
  res

proc exportFramesEx*(
    v: Volume, sinceSeq: uint64 = 0'u64
): Result[tuple[bytes: seq[byte], lastSeq: uint64], CowError] =
  ## Exports raw CRC32-framed WAL bytes for all durable frames after `sinceSeq`,
  ## together with the exact `lastSeq` captured atomically under the volume lock
  ## (avoiding the race of reading `v.stats().durableFrameSeq` after export).
  ##
  ## Uses an in-memory per-frame WAL offset index so incremental shipping reads
  ## only the newly flushed tail (`O(newBytes)` via `pread`) rather than
  ## rescanning `wal.cow` from byte 0. Returns `cowSeqGap` if the leader has
  ## already compacted past `sinceSeq` (caller should synchronize with
  ## `exportSnapshot` / `applySnapshot` first).
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    if v.raw.walPoisoned:
      return err(walRecoveryError())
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
      return ok((newSeq[byte](), v.raw.durableFrameSeq))

    let targetEndSeq = v.raw.durableFrameSeq
    template frameIndex(): untyped =
      v.raw.walFrameIndex.data.toOpenArray(0, v.raw.walFrameIndex.len - 1)
    var startOff = 0'i64
    let haveFastRange =
      v.raw.walFrameIndex.len > 0 and
      v.raw.walFrameIndex[v.raw.walFrameIndex.len - 1].seqNo == targetEndSeq and
      findWalOffsetLocked(v.raw, sinceSeq + 1'u64, startOff)

    if v.raw.dir.len > 0:
      let wp = walPath(v.raw.dir.toString())
      if haveFastRange:
        let lastEntry = v.raw.walFrameIndex[v.raw.walFrameIndex.len - 1]
        let endOff = lastEntry.offset + int64(lastEntry.length)
        if startOff >= 0'i64 and endOff > startOff and endOff <= v.raw.walSize and
            (endOff - startOff) <= int64(high(int)):
          let fRes = openOsFile(wp, omRead)
          if fRes.isErr:
            return err(fRes.error)
          var rf = fRes.value
          defer:
            closeOsFile(rf)
          var tailBuf = newSeq[byte](int(endOff - startOff))
          let pr = osPreadExact(rf, addr tailBuf[0], tailBuf.len, startOff)
          if pr.isOk:
            let sliced = sliceWalFramesAfter(tailBuf, sinceSeq, frameIndex())
            if sliced.bytes.len > 0 and sliced.slicedFirstSeq == sinceSeq + 1'u64 and
                sliced.lastSeq == targetEndSeq:
              return ok((sliced.bytes, sliced.lastSeq))
      let wRes = readAllBytes(wp)
      if wRes.isErr:
        return err(wRes.error)
      let sliced = sliceWalFramesAfter(wRes.value, sinceSeq, frameIndex())
      if sliced.bytes.len == 0 or sliced.slicedFirstSeq != sinceSeq + 1'u64 or
          sliced.lastSeq != targetEndSeq:
        return err(
          cowErr(
            cowSeqGap,
            "WAL does not contain continuous frames starting at #" & $(sinceSeq + 1'u64) &
            "; snapshot catch-up required",
          )
        )
      return ok((sliced.bytes, sliced.lastSeq))

    if haveFastRange:
      let lastEntry = v.raw.walFrameIndex[v.raw.walFrameIndex.len - 1]
      let endOff = lastEntry.offset + int64(lastEntry.length)
      if startOff >= 0'i64 and endOff > startOff and endOff <= int64(v.raw.ramWal.len):
        let sliced = sliceWalFramesAfter(
          v.raw.ramWal.data.toOpenArray(int(startOff), int(endOff) - 1), sinceSeq, frameIndex()
        )
        if sliced.bytes.len > 0 and sliced.slicedFirstSeq == sinceSeq + 1'u64 and
            sliced.lastSeq == targetEndSeq:
          return ok((sliced.bytes, sliced.lastSeq))
    let sliced = sliceWalFramesAfter(v.raw.ramWal.asOpenArray(), sinceSeq, frameIndex())
    if sliced.bytes.len == 0 or sliced.slicedFirstSeq != sinceSeq + 1'u64 or
        sliced.lastSeq != targetEndSeq:
      return err(
        cowErr(
          cowSeqGap,
          "RAM WAL does not contain continuous frames starting at #" & $(sinceSeq + 1'u64) &
          "; snapshot catch-up required",
        )
      )
    return ok((sliced.bytes, sliced.lastSeq))

proc exportFrames*(v: Volume, sinceSeq: uint64 = 0'u64): Result[seq[byte], CowError] =
  ## Exports raw CRC32-framed WAL bytes for all durable frames after `sinceSeq`
  ## (for leader-follower replication or offline replay). Prefer `exportFramesEx`
  ## in continuous shippers so `lastSeq` is captured atomically under lock.
  let r = exportFramesEx(v, sinceSeq = sinceSeq)
  if r.isErr:
    return err(r.error)
  ok(r.value.bytes)

proc exportSnapshot*(v: Volume): Result[seq[byte], CowError] =
  ## Exports the latest durable CRC32 snapshot bytes (call `save()` first to
  ## include recent WAL frames). A missing or changed on-disk image is an
  ## error once a snapshot has been installed.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    if v.raw.dir.len > 0:
      let sp = snapPath(v.raw.dir.toString())
      let sRes = readAllBytesEx(sp, expectedSize = v.raw.snapSize)
      if sRes.isErr:
        return err(sRes.error)
      if not sRes.value.exists:
        if v.raw.snapSize != 0:
          return err(cowErr(cowCorrupt, "missing snapshot at " & sp))
        return ok(newSeq[byte]())
      let checked = verifySnapshotCrc(sRes.value.data)
      if checked.isErr:
        return err(checked.error)
      if checked.value != v.raw.snapCrc:
        return err(cowErr(cowCorrupt, "snapshot changed at " & sp))
      return ok(sRes.value.data)
    return ok(v.raw.ramSnap.toSeq())

proc applySnapshot*(
    v: Volume, raw: openArray[byte], sync = true, allowRollback = false
): Result[uint64, CowError] =
  ## Installs a CRC32-verified snapshot image exported from a leader, replacing
  ## the follower's live state and resetting its WAL cleanly for catch-up.
  ## * Rejects pending local unflushed writes (`cowInvalidArg`) and sequence
  ##   rollbacks (`cowSeqGap`) unless `allowRollback = true`.
  ## * Validates `maxBytes` and builds the replacement arena/B-tree off-line
  ##   BEFORE touching disk or mutating live state.
  ## * On disk: for forward installs (`builtSeq >= durableFrameSeq`), writes & fsyncs
  ##   `snapshot.cow.tmp`, atomically renames `snapshot.cow.tmp -> snapshot.cow`,
  ##   and fsyncs the directory BEFORE truncating `wal.cow` so acknowledged WAL
  ##   frames survive any pre-rename failure or crash; for explicit rollbacks
  ##   (`allowRollback = true`), truncates `wal.cow` before rename so a mid-install
  ##   crash can never combine old WAL frames with the rolled-back snapshot.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  if raw.len == 0:
    return err(cowErr(cowCorrupt, "snapshot payload is empty"))
  let checkRes = decodeSnapshot(raw)
  if checkRes.isErr:
    return err(checkRes.error)
  let decSnap = checkRes.value
  withLock v.raw.lock:
    if v.raw.closeState != csOpen:
      return err(cowErr(cowClosed, "volume is closed"))
    if v.raw.pendingOpCount > 0:
      return err(
        cowErr(
          cowInvalidArg,
          "cannot apply snapshot while local unflushed writes are pending",
        )
      )
    if decSnap.lastFrameSeq < v.raw.durableFrameSeq and not allowRollback:
      return err(
        cowErr(
          cowSeqGap,
          "snapshot seq #" & $decSnap.lastFrameSeq &
          " is older than local durableFrameSeq #" & $v.raw.durableFrameSeq &
          " (pass allowRollback = true to force)",
        )
      )

    # 1. Build complete replacement arena & B-tree off-line BEFORE touching disk!
    var nextArena: BlockArena
    var nextEntries: BTree[string, LiveEntry]
    var builtSeq = 0'u64
    var emptyFrames: array[0, WalFrame]
    let nextGenBase =
      if v.raw.arena.maxGen == high(uint64): 1'u64
      else: v.raw.arena.maxGen + 1'u64
    let buildRes = buildStateFromDecoded(
      v.raw.id,
      v.raw.arena.maxBytes,
      nextGenBase,
      hasSnap = true,
      decSnap = decSnap,
      walFrames = emptyFrames,
      outArena = nextArena,
      outEntries = nextEntries,
      outSeq = builtSeq,
    )
    if buildRes.isErr:
      return err(buildRes.error)

    if v.raw.dir.len > 0:
      let dirStr = v.raw.dir.toString()
      let tmpP = snapTmpPath(dirStr)
      let finalP = snapPath(dirStr)
      let wp = walPath(dirStr)
      let isRollback = decSnap.lastFrameSeq < v.raw.durableFrameSeq
      # 2. Write & fsync snapshot.cow.tmp first (always fsync before rename!).
      let wt = writeAllBytes(tmpP, raw, sync = true)
      if wt.isErr:
        discard unlinkFileSafe(tmpP, syncDir = false)
        nextEntries.clear()
        nextArena.destroyArena()
        return err(wt.error)

      if not isRollback:
        # Forward install (`builtSeq >= durableFrameSeq`): rename snapshot FIRST
        # and truncate WAL AFTER so a rename failure or kill never drops
        # acknowledged WAL frames (reopen safely ignores stale frames <= builtSeq).
        let rn = renameFileAtomic(tmpP, finalP)
        if rn.isErr:
          nextEntries.clear()
          nextArena.destroyArena()
          return err(rn.error)
        let oldWalSize = v.raw.walSize
        let oldWalPoisoned = v.raw.walPoisoned
        swapInStateLocked(
          v.raw, nextArena, nextEntries, builtSeq, builtSeq, raw, oldWalSize
        )
        v.raw.walPoisoned = oldWalPoisoned
        v.raw.walDirSynced = false
        closeWalHandleLocked(v.raw)
        if sync:
          let dr = fsyncDir(dirStr)
          if dr.isErr:
            return err(dr.error)
        let tw = truncateWalToZeroLocked(v.raw, wp, sync = sync)
        if tw.isErr:
          return err(tw.error)
        if sync:
          v.raw.walDirSynced = true
      else:
        # Rollback install (`builtSeq < durableFrameSeq`): truncate & fsync WAL
        # BEFORE renaming snapshot so a crash can never mix the lower-seq snapshot
        # with older higher-seq WAL frames. If sync or rename fails after WAL
        # truncation, repair disk back to the live state via `saveLocked`.
        closeWalHandleLocked(v.raw)
        let tw = truncateFileInPlace(wp, 0'i64, sync = true)
        if tw.isErr and tw.error.kind != cowNotFound:
          discard unlinkFileSafe(tmpP, syncDir = false)
          nextEntries.clear()
          nextArena.destroyArena()
          let rep = saveLocked(v.raw)
          if rep.isErr:
            v.raw.walPoisoned = true
            return err(
              cowErr(
                tw.error.kind,
                $tw.error & " (WAL truncated during rollback repair failure; reopen volume to recover)",
              )
            )
          return err(tw.error)
        let rn = renameFileAtomic(tmpP, finalP)
        if rn.isErr:
          nextEntries.clear()
          nextArena.destroyArena()
          let rep = saveLocked(v.raw)
          if rep.isErr:
            v.raw.walPoisoned = true
            return err(
              cowErr(
                rn.error.kind,
                $rn.error & " (WAL truncated during rollback repair failure; reopen volume to recover)",
              )
            )
          return err(rn.error)
        swapInStateLocked(
          v.raw, nextArena, nextEntries, builtSeq, builtSeq, raw, 0'i64
        )
        v.raw.walDirSynced = false
        if sync:
          let dr = fsyncDir(dirStr)
          if dr.isErr:
            return err(dr.error)
    else:
      v.raw.ramSnap.clear()
      v.raw.ramSnap.addBytes(raw)
      v.raw.ramWal.clear()
      swapInStateLocked(
        v.raw, nextArena, nextEntries, builtSeq, builtSeq, raw, 0'i64
      )
    return ok(builtSeq)

proc applyFrames*(
    v: Volume,
    raw: openArray[byte],
    stopAtSeq: uint64 = high(uint64),
    persist = true,
): Result[int, CowError] =
  ## Verifies CRC32, strict sequence continuity (`seqNo == durableFrameSeq + 1`),
  ## and upfront op/quota validity across the stream, then persists and applies
  ## each WAL frame (stopping at `stopAtSeq` for point-in-time recovery),
  ## returning the number of frames applied. Each frame is individually atomic;
  ## if a disk I/O error occurs mid-stream, the follower stays at an intact prefix.
  ## On RAM volumes, `persist = false` replays without recording the frames.
  ## Before resuming durable writes, use `save()` to keep the replayed state
  ## or `crash()` to return to the last durable state.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  withLock v.raw.lock:
    if v.raw.closeState != csOpen:
      return err(cowErr(cowClosed, "volume is closed"))
    if v.raw.dir.len > 0 and not persist:
      return err(cowErr(cowInvalidArg, "persist=false is only valid for RAM-only volumes"))
    if v.raw.dir.len == 0 and not v.raw.trackWal and persist:
      return err(
        cowErr(
          cowInvalidArg,
          "WAL tracking is disabled on this RAM volume; pass persist = false",
        )
      )
    if v.raw.pendingOpCount > 0:
      return err(
        cowErr(
          cowInvalidArg,
          "cannot apply replication frames while local unflushed writes are pending",
        )
      )
    if raw.len == 0:
      return ok(0)
    if persist and hasVolatileFramesLocked(v.raw):
      return err(volatileFrameGap())

    # Decode EVERY frame in the incoming stream (sinceSeq = 0) so we can detect
    # out-of-order, duplicate, or gapped sequence numbers before applying anything!
    let decoded = decodeWalFrames(raw, sinceSeq = 0'u64, stopAtSeq = high(uint64))
    if decoded.truncatedTail or decoded.corruptMiddle:
      return err(cowErr(cowCorrupt, "corrupted or truncated WAL frame in stream"))

    var prevStreamSeq = 0'u64
    var expectedNext = v.raw.durableFrameSeq + 1'u64
    var toApply: seq[WalFrame]
    for frame in decoded.frames:
      if frame.seqNo == 0'u64 or frame.seqNo == high(uint64):
        return err(cowErr(cowSeqGap, "invalid WAL frame sequence number"))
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

    # Pre-validate ALL frames' ops & encode them BEFORE writing frame #1!
    var allOps: seq[WalOp]
    var encodedFrames = newSeqOfCap[seq[byte]](toApply.len)
    for frame in toApply:
      for op in frame.ops:
        allOps.add(op)
      let encRes = encodeWalFrame(frame.seqNo, frame.ops)
      if encRes.isErr:
        return err(encRes.error)
      encodedFrames.add(encRes.value)
    if allOps.len > 0:
      let preVal = validateOpsBatchLocked(v.raw, allOps, includePendingWal = false)
      if preVal.isErr:
        return err(preVal.error)

    var applied = 0
    for i, frame in toApply:
      let enc = encodedFrames[i]
      let frameOff =
        if v.raw.dir.len > 0: v.raw.walSize
        else: int64(v.raw.ramWal.len)
      # Write-before-apply: persist BEFORE mutating live RAM!
      if v.raw.dir.len > 0:
        let a = appendWalFrameDiskLocked(v.raw, enc, sync = true)
        if a.isErr:
          return err(a.error)
        v.raw.walSynced = true
        v.raw.walSize += int64(enc.len)
        recordWalFrameOffsetLocked(v.raw, frame.seqNo, frameOff, enc)
      elif persist:
        v.raw.ramWal.addBytes(enc)
        v.raw.walSize = int64(v.raw.ramWal.len)
        recordWalFrameOffsetLocked(v.raw, frame.seqNo, frameOff, enc)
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
  var res: Result[tuple[recoveredSeq: uint64, truncatedTail: bool], CowError]
  var reservedCrashHook = false
  withLock v.raw.lock:
    if v.raw.closeState != csOpen:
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
      closeWalHandleLocked(v.raw)
      if tornBytes.len > 0 or extraGarbage.len > 0:
        var fRes = openOsFile(walPath(dirStr), omAppendCreate)
        if fRes.isOk:
          var f = fRes.value
          if tornBytes.len > 0:
            discard osWriteAll(f, tornBytes)
          if extraGarbage.len > 0:
            discard osWriteAll(f, extraGarbage)
          closeOsFile(f)
      let sRes = readAllBytesEx(snapPath(dirStr))
      if sRes.isErr:
        return err(sRes.error)
      let wRes = readAllBytes(walPath(dirStr))
      if wRes.isErr:
        return err(wRes.error)
      var validWalLen = wRes.value.len
      res = recoverFromBuffersLocked(
        v.raw, sRes.value.exists, sRes.value.data, wRes.value, validWalLen
      )
    else:
      let origWalLen = v.raw.ramWal.len
      if tornBytes.len > 0:
        v.raw.ramWal.addBytes(tornBytes)
      if extraGarbage.len > 0:
        v.raw.ramWal.addBytes(extraGarbage)
      var validWalLen = v.raw.ramWal.len
      res = recoverFromBuffersLocked(
        v.raw,
        v.raw.ramSnap.len > 0,
        v.raw.ramSnap.asOpenArray(),
        v.raw.ramWal.asOpenArray(),
        validWalLen,
      )
      if res.isErr:
        # Keep ramWal rolled back to pre-garbage length if validation rejected it.
        v.raw.ramWal.setLen(origWalLen)
        return res
      v.raw.ramWal.setLen(validWalLen)
    if res.isOk and not v.raw.hooks.onCrash.isNil:
      reservedCrashHook = reserveVolHookLocked(v.raw, allowDuringClosing = false)
  if reservedCrashHook:
    fireCrashHookReserved(v, res.value.recoveredSeq)
  res

