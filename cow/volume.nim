## `Volume` — Copy-on-Write persistent shared memory (`cow/volume.nim`).
##
## Provides an embedded, off-GC, single-process persistent key-value store:
## 1. **Shared libc memory across OS threads:** 24-byte generational POD
##    `BlockRef` handles and 16-byte `SnapId` handles. All shared storage state
##    (arena blocks, persistent CoW B-tree nodes & byte keys, WAL buffers, and
##    locks) lives in libc `malloc`/`calloc`/`free` memory — no thread-local
##    Nim GC heap ownership, even without `-d:useMalloc`.
## 2. **O(1) MVCC snapshots, clones, and OCC transactions:** `snapshot()` shares
##    immutable B-tree roots in O(1); `clone` shares physical blocks in O(1);
##    `patch` mutates in place when unshared (advancing `gen`) or copies on
##    write when shared; `beginTx`/`transact` provide serializable multi-key
##    optimistic transactions with ABA-free read-set checks.
## 3. **Crash-durable raw-FD persistence:** checked OS-descriptor CRC32 WAL
##    (`flush`, `commit(flushNow = true)`, or `syncOnWrite = true` WAL-before-RAM),
##    streaming non-blocking CoW snapshots (`save`) with atomic WAL tail
##    compaction, streaming disk recovery (`openVolume`), rollback + fsync-error
##    poisoning, single-leader log shipping (`exportFramesEx`/`applyFrames`/
##    `applySnapshot`), and deterministic `crash()` / `injectBitRot()` helpers.

{.push raises: [].}

import std/[atomics, locks, os, tables, typetraits]
from std/strutils import toHex, toLowerAscii
import ./[btree, codec, crc32, types]
import ./private/[arena, cmem, fsops, ids, wal]

export crc32
export types except cowErrResult
export btree except BTreeOrder, BTreeNodeObj, BTreeNode, BTreeValHook, rootNode,
  retainNode, releaseNode, releaseNodeCow, clearCow, putCow, delCow,
  ensurePathUniqueCow, initBorrowedCursor, tryGetCow,
  scanRangeNode, keysNode, countRangeNode

type
  LiveEntry = object
    slot: uint32
    size: uint32
    gen: uint64
    version: uint64
    bindSeq: uint64 ## New for each write of the key. It never repeats in a volume.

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

  TxReadEntry = object
    existed: bool
    version: uint64
    slot: uint32
    gen: uint64
    bindSeq: uint64

  GroupCommitKind = enum
    gckPut
    gckDel
    gckBatch
    gckTx
    gckFlush

  GroupCommitReq = object
    next: ptr GroupCommitReq
    kind: GroupCommitKind
    keyPtr: ptr UncheckedArray[char]
    keyLen: int
    dataPtr: ptr UncheckedArray[byte]
    dataLen: int
    opsPtr: ptr UncheckedArray[WalOp]
    opsLen: int
    txSnap: SnapId
    txReadSet: ptr Table[string, TxReadEntry]
    checkEpoch: bool    ## `gckBatch`: refuse the batch if `stateEpoch != expectEpoch`.
    expectEpoch: uint64
    allowDuringClosing: bool
    accepted: bool
    noOp: bool
    dependedOnBatch: bool
    done: bool
    hasErr: bool
    errKind: CowErrorKind
    errMsg: CBytes
    outHandle: BlockRef
    outExisted: bool
    outSeq: uint64
    txSnapReclaimed: bool
    reservedWriteHook: bool
    stagedOff: int ## Index of this request's first reserved block in the leader's staging list.
    writeEv: VolumeWriteEvent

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
    writtenFrameSeq*: uint64 ## Last WAL frame written (this write targets `>= writtenFrameSeq + 1`).
    durableFrameSeq*: uint64 ## Last WAL frame that `fsync` made durable (`<= writtenFrameSeq`).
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
    ## `VolumeMux` (`cow/hooks.nim`). Note that hooks triggered during a
    ## `Collection[T]` mutation still execute inside that collection's
    ## per-namespace write lock and must not re-enter mutating `Collection`
    ## methods or `openCollection` on the same `(Volume, namespace)`.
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
    writeLock: Lock ## Outer lock serializing writers, disk WAL/snapshot I/O, crash, and close teardown.
    lock: Lock      ## Inner state lock protecting in-memory B-tree, arena, snapshots, and stats.
    closeCond: Cond
    saveCond: Cond
    when compileOption("threads"):
      gcLock: Lock  ## Leaf lock protecting multi-writer group-commit queue (never nested with writeLock/lock).
      gcCond: Cond
      gcLeaderActive: bool
      gcPrevBatchSize: int
      gcHead: ptr GroupCommitReq
      gcTail: ptr GroupCommitReq
    savingInProgress: bool
    stateEpoch: uint64
    closeState: CloseState
    closingOrClosed: Atomic[bool]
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
    verifyExternalChanges: bool
    trackWal: bool
    syncOnWrite: bool
    walDirSynced: bool
    walSynced: bool ## `true` iff `syncedFrameSeq == writtenFrameSeq` on disk.
    autoCompactWalBytes: int64
    autoCompactWalRatio: int
    autoCompactFailedAtWalBytes: int64
    maxKeys: uint64
    allowTruncateCorruptMidWal: bool
    walPoisoned: bool
    rollbackPending: bool ## A two-phase snapshot install passed its commit point but did not finish.
    readOnly: bool ## Set once at open; never changes.
    snapFromRollback: bool ## Read-only open loaded a committed `rollback.cow` (in memory only).
    walFile: OsFile
    arena: BlockArena
    entries: BTree[string, LiveEntry]
    snapshots: CVec[SnapSlot]
    freeSnapSlots: CVec[uint32]
    liveSnapshotCount: int
    activeRootPins: int
    nextSnapId: uint64
    scratchSlots: CVec[uint32]
    pendingOpBuf: CBuf
    pendingOpCount: int
    writtenFrameSeq: uint64 ## Last WAL frame written to `wal.cow` (or the RAM WAL).
    syncedFrameSeq: uint64  ## Last WAL frame that `fsync` made durable.
    lineageId: uint64       ## Non-zero ID of this database history.
    walBaseSeq: uint64
    snapSize: int64
    snapCrc: uint32
    snapLineage: uint64     ## Lineage ID in the header of the base snapshot (`0` if none).
    walSize: int64
    ramSnap: CBuf
    ramWal: CBuf
    walFrameIndex: CVec[WalFrameIndexEntry]
    nsLocks: CVec[NsLockSlot]
    bitRotDetected: uint64
    crashesSimulated: uint64
    nextBindSeq: uint64 ## Last `LiveEntry.bindSeq`. Only a `writeLock` holder changes it.
    hooks: VolumeHooks

static:
  doAssert supportsCopyMem(VolumeHooks)

func volReadOnlyErr(): CowError {.inline.} =
  cowErr(cowReadOnly, "volume is open read-only")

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

proc takeBindSeq(counter: ptr uint64): uint64 {.inline, gcsafe.} =
  ## Returns a new bind sequence number. The caller holds `writeLock`. A
  ## replacement state continues the same counter, so a number never repeats
  ## in one volume, also after `crash()` or a snapshot install.
  inc counter[]
  counter[]

func readEntryStillLive(
    expected: TxReadEntry, liveExisted: bool, liveEnt: LiveEntry
): bool {.inline.} =
  ## Returns `true` if the key still has the entry that a transaction read.
  ## `bindSeq` is new for each write, so a delete followed by a clone of the
  ## same block back to the key (same version, slot and gen) is a conflict.
  liveExisted == expected.existed and
    (not liveExisted or (
      liveEnt.version == expected.version and liveEnt.slot == expected.slot and
      liveEnt.gen == expected.gen and liveEnt.bindSeq == expected.bindSeq))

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
    writtenFrameSeq: st.writtenFrameSeq,
    durableFrameSeq: st.syncedFrameSeq,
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
    seqNo: st.writtenFrameSeq,
    snapshotBytes: st.snapSize,
    liveKeys: st.entries.len,
    liveBlocks: st.arena.liveBlocks,
    liveBytes: st.arena.liveBytes,
    autoCompacted: autoCompacted,
  )

proc closeWalHandleLocked(st: ptr VolumeState) {.gcsafe.} =
  closeOsFile(st.walFile)

proc markWalSyncedLocked(st: ptr VolumeState) {.inline, gcsafe.} =
  ## Records that `fsync` made every written WAL frame durable.
  st.walSynced = true
  st.syncedFrameSeq = st.writtenFrameSeq

proc markWalWrittenLocked(st: ptr VolumeState, seqNo: uint64, synced: bool) {.inline, gcsafe.} =
  ## Records a new WAL frame. RAM volumes have no `fsync`, so their frames are
  ## durable for the life of the volume as soon as they are written.
  st.writtenFrameSeq = seqNo
  if synced or st.dir.len == 0:
    markWalSyncedLocked(st)
  else:
    st.walSynced = false

proc destroyState(raw: ptr VolumeState) {.gcsafe.} =
  if raw.isNil:
    return
  unregisterVolume(raw.id)
  var hooksToDestroy: VolumeHooks
  withLock raw.lock:
    raw.closed = true
    raw.closeState = csClosed
    raw.closingOrClosed.store(true, moRelease)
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
  when compileOption("threads"):
    deinitCond(raw.gcCond)
    deinitLock(raw.gcLock)
  deinitCond(raw.saveCond)
  deinitCond(raw.closeCond)
  deinitLock(raw.lock)
  deinitLock(raw.writeLock)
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
    if raw.closeState != csOpen:
      broadcast(raw.closeCond)
  dropVolumeRef(raw)

when compileOption("threads"):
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

proc isClosed*(v: Volume): bool =
  ## Returns `true` if `v` is nil, closing, or closed.
  v.raw.isNil or v.raw.closingOrClosed.load(moAcquire)

proc dir*(v: Volume): string =
  ## Returns the absolute volume directory (`""` for a RAM volume or a nil handle).
  if v.raw.isNil: "" else: v.raw.dir.toString()

func isReadOnly*(v: Volume): bool {.inline.} =
  ## Returns `true` if `v` was opened with `readOnly = true`.
  not v.raw.isNil and v.raw.readOnly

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

proc acquireWriteLockWaitSave(raw: ptr VolumeState) {.gcsafe.} =
  ## Acquires `raw.writeLock` after ensuring no `saveNonBlocking` is in flight.
  ## Waits on `raw.saveCond` strictly WITHOUT holding `raw.writeLock` so an
  ## in-flight streaming save can always finish Phase 3 without deadlocking.
  while true:
    withLock raw.lock:
      while raw.savingInProgress:
        wait(raw.saveCond, raw.lock)
    acquire(raw.writeLock)
    var retry = false
    withLock raw.lock:
      if raw.savingInProgress:
        retry = true
    if not retry:
      return
    release(raw.writeLock)

proc rollbackWalDiskIo(
    walFile: var OsFile, path: string, preSize: int64, outPoisoned: var bool
) {.gcsafe.} =
  ## Rewinds `wal.cow` back to `preSize` after a failed write or `fsync` without
  ## touching `VolumeState` fields read under `st.lock`. Caller holds `st.writeLock`.
  if walFile.open:
    let tr = osTruncate(walFile, preSize)
    if tr.isOk:
      if osSync(walFile).isOk:
        return
      # fsyncgate: never retry fsync on a fresh fd after an osSync error!
      outPoisoned = true
      closeOsFile(walFile)
      return
    closeOsFile(walFile)
  if truncateFileInPlace(path, preSize, sync = true).isErr:
    outPoisoned = true

proc rollbackWalDiskLocked(st: ptr VolumeState, path: string, preSize: int64) {.gcsafe.} =
  var poisoned = false
  rollbackWalDiskIo(st.walFile, path, preSize, poisoned)
  if poisoned:
    st.walPoisoned = true
    st.walSynced = false

type SnapBase = object
  ## Identity of the snapshot file that the live state uses as its base.
  size: int64       ## Image size in bytes (`0` if no snapshot exists).
  crc: uint32       ## Stored footer CRC32.
  lineageId: uint64 ## Lineage ID in the snapshot header.
  lastSeq: uint64   ## `lastFrameSeq` in the snapshot header.

func snapBaseLocked(st: ptr VolumeState): SnapBase {.inline.} =
  ## The header of the base snapshot holds `walBaseSeq` as its `lastFrameSeq`.
  SnapBase(size: st.snapSize, crc: st.snapCrc, lineageId: st.snapLineage, lastSeq: st.walBaseSeq)

proc checkSnapshotBaseIo(path: string, base: SnapBase): Result[void, CowError] =
  # Recovery skips frames covered by a snapshot, so its absence matters too.
  # Check the stored checksum and the header identity here, and the full
  # image on recovery and export.
  let opened = openOsFile(path, omRead)
  if opened.isErr:
    if base.size == 0 and opened.error.kind == cowNotFound:
      return ok()
    return err(opened.error)
  var f = opened.value
  defer: closeOsFile(f)
  if base.size == 0:
    return err(cowErr(cowCorrupt, "unexpected snapshot at " & path))
  let size = osFileSize(f)
  if size.isErr:
    return err(size.error)
  if size.value != base.size or base.size < int64(SnapMinSize):
    return err(cowErr(cowCorrupt, "snapshot size changed at " & path))
  var footer: array[4, byte]
  let read = osPreadExact(f, addr footer[0], footer.len, base.size - footer.len)
  if read.isErr:
    return read
  if storedSnapshotCrc(footer) != base.crc:
    return err(cowErr(cowCorrupt, "snapshot changed at " & path))
  var hdrBytes: array[SnapHeaderSize, byte]
  let hr = osPreadExact(f, addr hdrBytes[0], hdrBytes.len, 0'i64)
  if hr.isErr:
    return hr
  var hdr: SnapshotHeader
  if checkSnapshotHeader(hdrBytes, hdr).isErr or hdr.lineageId != base.lineageId or
      hdr.lastFrameSeq != base.lastSeq:
    return err(cowErr(cowCorrupt, "snapshot header changed at " & path))
  ok()

proc checkSnapshotBaseLocked(
    st: ptr VolumeState, path: string
): Result[void, CowError] {.inline.} =
  checkSnapshotBaseIo(path, snapBaseLocked(st))

func walRecoveryError(): CowError =
  cowErr(cowIo, "WAL needs recovery. Call save() or reopen the volume")

proc checkWalFileIo(
    walFile: var OsFile,
    walDirSynced: var bool,
    dirStr: string,
    snapBase: SnapBase,
    walSize: int64,
    hasLastFrame: bool,
    lastFrame: WalFrameIndexEntry,
    forAppend: bool,
    verifyExternal = true,
): Result[void, CowError] {.gcsafe.} =
  ## Pure disk verification touching only `walFile` (owned by `writeLock`) and
  ## local snapshots so callers can execute it with `st.lock` unlocked.
  ##
  ## With `forAppend = false`, an empty log (`walSize = 0`) with no `wal.cow`
  ## is not an error. Then `walFile` stays closed, and the caller has no WAL
  ## data to sync.
  if verifyExternal:
    let base = checkSnapshotBaseIo(snapPath(dirStr), snapBase)
    if base.isErr:
      return base
  let path = walPath(dirStr)
  if not walFile.open:
    if forAppend and walSize == 0 and walDirSynced:
      let fRes = openOsFile(path, omAppendExisting)
      if fRes.isOk:
        walFile = fRes.value
      elif fRes.error.kind == cowNotFound:
        let cRes = openOsFile(path, omAppendCreate)
        if cRes.isErr:
          return err(cRes.error)
        walFile = cRes.value
        walDirSynced = false
      else:
        return err(fRes.error)
    else:
      let canCreate = forAppend and walSize == 0
      let fRes = openOsFile(path, if canCreate: omAppendCreate else: omAppendExisting)
      if fRes.isErr:
        if not forAppend and walSize == 0 and fRes.error.kind == cowNotFound:
          return ok()
        return err(fRes.error)
      walFile = fRes.value
      if canCreate:
        walDirSynced = false

  if not verifyExternal:
    return ok()

  let curSz = osFileSize(walFile, path)
  if curSz.isErr:
    return err(curSz.error)
  if curSz.value != walSize:
    return err(cowErr(cowCorrupt, "WAL file size diverged from tracked offset"))
  if hasLastFrame:
    var header: array[WalHeaderSize, byte]
    let read = osPreadExact(walFile, addr header[0], header.len, lastFrame.offset)
    if read.isErr:
      return read
    if not matchesWalHeader(header, lastFrame):
      return err(cowErr(cowCorrupt, "last WAL frame changed at " & path))
    when defined(windows):
      # Reading on a synchronous Windows handle changes its file position.
      if forAppend:
        return walFile.seekAppendEnd()
  ok()

proc checkWalFileLocked(
    st: ptr VolumeState, dirStr: string, forAppend: bool
): Result[void, CowError] {.gcsafe.} =
  ## A descriptor can still accept writes and fsync after a rename or unlink.
  ## Open existing logs without creating a replacement for a lost prefix.
  if st.walPoisoned:
    return err(walRecoveryError())
  var dirSynced = st.walDirSynced
  let hasLast = st.walFrameIndex.len > 0
  let lastEnt = if hasLast: st.walFrameIndex[st.walFrameIndex.len - 1] else: default(WalFrameIndexEntry)
  let r = checkWalFileIo(
    st.walFile, dirSynced, dirStr, snapBaseLocked(st), st.walSize,
    hasLast, lastEnt, forAppend = forAppend, verifyExternal = st.verifyExternalChanges
  )
  st.walDirSynced = dirSynced
  r

proc appendWalFrameDiskUnderWriteLock(
    st: ptr VolumeState, frame: openArray[byte], sync: bool
): Result[void, CowError] {.gcsafe.} =
  ## Executes disk WAL checks, `osWriteAll`, `osSync`, and `fsyncDir` while
  ## holding `st.writeLock` with `st.lock` UNLOCKED so concurrent readers never
  ## stall behind disk `fsync()`.
  var dirStr = ""
  var snapBase: SnapBase
  var walSize = 0'i64
  var dirSynced = false
  var verifyExt = false
  var hasLast = false
  var lastEnt: WalFrameIndexEntry
  withLock st.lock:
    if st.walPoisoned:
      return err(walRecoveryError())
    dirStr = st.dir.toString()
    snapBase = snapBaseLocked(st)
    walSize = st.walSize
    dirSynced = st.walDirSynced
    verifyExt = st.verifyExternalChanges
    hasLast = st.walFrameIndex.len > 0
    if hasLast:
      lastEnt = st.walFrameIndex[st.walFrameIndex.len - 1]

  let path = walPath(dirStr)
  let checked = checkWalFileIo(
    st.walFile, dirSynced, dirStr, snapBase, walSize,
    hasLast, lastEnt, forAppend = true, verifyExternal = verifyExt
  )
  if checked.isErr:
    withLock st.lock:
      st.walDirSynced = dirSynced
      if checked.error.kind in {cowCorrupt, cowNotFound}:
        st.walPoisoned = true
        closeWalHandleLocked(st)
    return checked

  if sync and not dirSynced:
    # Sync directory entry BEFORE writing frame bytes so an `fsyncDir` error
    # (e.g. EROFS/EIO) leaves zero frame bytes written and needs zero rollback.
    let dr = fsyncDir(dirStr)
    if dr.isErr:
      withLock st.lock:
        st.walDirSynced = false
      return err(cowErr(dr.error.kind, "WAL dir fsync failed: " & $dr.error))
    dirSynced = true

  let wRes = osWriteAll(st.walFile, frame)
  if wRes.isErr:
    var poisoned = false
    rollbackWalDiskIo(st.walFile, path, walSize, poisoned)
    withLock st.lock:
      st.walDirSynced = dirSynced
      if poisoned:
        st.walPoisoned = true
        st.walSynced = false
    return err(wRes.error)

  if sync:
    let sr = osSync(st.walFile)
    if sr.isErr:
      # fsyncgate (Linux): after an fsync error, dirty pages from earlier
      # unflushed writes may have been evicted and the fd error cleared so a
      # second fsync can falsely return 0. Always poison & close the WAL fd.
      var poisoned = true
      rollbackWalDiskIo(st.walFile, path, walSize, poisoned)
      closeOsFile(st.walFile)
      withLock st.lock:
        st.walDirSynced = dirSynced
        st.walPoisoned = true
        st.walSynced = false
      return err(cowErr(sr.error.kind, "WAL sync failed: " & $sr.error))

  withLock st.lock:
    st.walDirSynced = dirSynced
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
      # fsyncgate (Linux): after an fsync error, dirty pages from earlier
      # unflushed writes may have been evicted and the fd error cleared so a
      # second fsync can falsely return 0. Always poison & close the WAL fd.
      rollbackWalDiskLocked(st, path, preSize)
      st.walPoisoned = true
      st.walSynced = false
      closeWalHandleLocked(st)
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
    bindSeq: ptr uint64,
    maxKeys: uint64 = 0'u64,
    reserved: ptr ReservedBlock = nil,
): Result[BlockRef, CowError] {.gcsafe.} =
  ## Applies `op` to `(arena, entries)`. Each new entry takes a bind sequence
  ## number from `bindSeq`. If `reserved` holds block memory from
  ## `stageOpAllocs`, a new value block uses it, so the op cannot fail because
  ## `malloc` fails.
  let arenaCtx = addr arena
  case op.kind
  of CowOpKind.Put:
    var oldEnt: LiveEntry
    let existed = entries.tryGet(op.key, oldEnt)
    if not existed and maxKeys > 0'u64 and uint64(entries.len) >= maxKeys:
      return err(cowErr(cowFull, "volume maxKeys quota exceeded (ENOSPC)"))
    let hRes = arena.allocBlock(op.data, reserved)
    if hRes.isErr:
      return err(hRes.error)
    let h = hRes.value
    let ver = if existed: oldEnt.version + 1'u64 else: 1'u64
    var replacedEnt: LiveEntry
    let didReplace = entries.putCow(
      op.key,
      LiveEntry(slot: h.slot, gen: h.gen, version: ver, size: h.len, bindSeq: takeBindSeq(bindSeq)),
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
      if maxKeys > 0'u64 and uint64(entries.len) >= maxKeys:
        return err(cowErr(cowFull, "volume maxKeys quota exceeded (ENOSPC)"))
      let hRes = arena.allocZeroPaddedBlock(op.offset, op.data, reserved)
      if hRes.isErr:
        return err(hRes.error)
      let h = hRes.value
      var dummy: LiveEntry
      discard entries.putCow(
        op.key,
        LiveEntry(slot: h.slot, gen: h.gen, version: 1'u64, size: h.len, bindSeq: takeBindSeq(bindSeq)),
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
    let pRes = arena.patchBlock(oldEnt.slot, op.offset, op.data, reserved)
    if pRes.isErr:
      return err(pRes.error)
    let newH = pRes.value.handle
    var replacedEnt: LiveEntry
    # Note: patchBlock already released oldEnt.slot if it CoW-cloned, or reused
    # it in-place (with bumped gen), so we MUST NOT release replacedEnt.slot!
    discard entries.putCow(
      op.key,
      LiveEntry(
        slot: newH.slot, gen: newH.gen, version: oldEnt.version + 1'u64, size: newH.len,
        bindSeq: takeBindSeq(bindSeq),
      ),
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
    var oldDst: LiveEntry
    let existed = entries.tryGet(dstKey, oldDst)
    if not existed and maxKeys > 0'u64 and uint64(entries.len) >= maxKeys:
      return err(cowErr(cowFull, "volume maxKeys quota exceeded (ENOSPC)"))
    arena.retainSlot(srcEnt.slot)
    let ver = if existed: oldDst.version + 1'u64 else: 1'u64
    var replacedEnt: LiveEntry
    let didReplace = entries.putCow(
      dstKey,
      LiveEntry(
        slot: srcEnt.slot, gen: srcEnt.gen, version: ver, size: srcEnt.size,
        bindSeq: takeBindSeq(bindSeq),
      ),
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

proc applyOpLocked(
    st: ptr VolumeState, op: WalOp, reserved: ptr ReservedBlock = nil
): Result[BlockRef, CowError] {.inline, gcsafe.} =
  applyOpTo(st.arena, st.entries, st.id, op, addr st.nextBindSeq, st.maxKeys, reserved)

proc freeStaged(staged: var seq[ReservedBlock]) {.gcsafe.} =
  ## Frees every reserved block that no op used.
  for i in 0 ..< staged.len:
    freeReserved(staged[i])

proc stageOpAllocs(
    sizes: openArray[int64], staged: var seq[ReservedBlock]
): Result[void, CowError] {.gcsafe.} =
  ## Reserves one block for each `sizes[i] >= 0` and appends one entry for each
  ## size to `staged` (`nil` for a negative size). On failure, frees the blocks
  ## that this call reserved and returns `cowFull`. Callers run it before any
  ## WAL write or RAM change, so a failure changes nothing.
  let base = staged.len
  staged.setLen(base + sizes.len)
  for i, sz in sizes:
    if sz >= 0'i64:
      let r = reserveBlock(uint64(sz))
      if r.isErr:
        for j in base ..< staged.len:
          freeReserved(staged[j])
        staged.setLen(base)
        return err(cowErr(cowFull, "cannot reserve batch memory: " & $r.error))
      staged[base + i] = r.value
  ok()

proc stagedAt(staged: var seq[ReservedBlock], i: int): ptr ReservedBlock {.inline.} =
  if i >= 0 and i < staged.len: addr staged[i] else: nil

proc applyPatchDirectLocked(
    st: ptr VolumeState, key: string, offset: int64, delta: openArray[byte],
    reserved: ptr ReservedBlock = nil,
): Result[BlockRef, CowError] {.gcsafe.} =
  ## Zero-allocation-on-delta direct patch helper (avoids `@delta` copy).
  let arenaCtx = addr st.arena
  var oldEnt: LiveEntry
  if not st.entries.tryGet(key, oldEnt):
    let hRes = st.arena.allocZeroPaddedBlock(offset, delta, reserved)
    if hRes.isErr:
      return err(hRes.error)
    let h = hRes.value
    var dummy: LiveEntry
    discard st.entries.putCow(
      key,
      LiveEntry(
        slot: h.slot, gen: h.gen, version: 1'u64, size: h.len,
        bindSeq: takeBindSeq(addr st.nextBindSeq),
      ),
      dummy,
      arenaCtx,
      arenaRetainEntry,
      arenaReleaseEntry,
    )
    return ok(h)
  discard st.entries.ensurePathUniqueCow(
    key, arenaCtx, arenaRetainEntry, arenaReleaseEntry
  )
  let pRes = st.arena.patchBlock(oldEnt.slot, offset, delta, reserved)
  if pRes.isErr:
    return err(pRes.error)
  let newH = pRes.value.handle
  var replacedEnt: LiveEntry
  discard st.entries.putCow(
    key,
    LiveEntry(
      slot: newH.slot, gen: newH.gen, version: oldEnt.version + 1'u64, size: newH.len,
      bindSeq: takeBindSeq(addr st.nextBindSeq),
    ),
    replacedEnt,
    arenaCtx,
    arenaRetainEntry,
    arenaReleaseEntry,
  )
  ok(newH)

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
    bindSeq: ptr uint64,
    maxKeys: uint64 = 0'u64,
): Result[void, CowError] {.gcsafe.} =
  ## Replays decoded snapshot + WAL frames into fresh temporary `(outArena, outEntries)`
  ## so any quota (`cowFull`) or replay error leaves the live volume 100% untouched.
  ## Each entry takes a new bind sequence number from `bindSeq`.
  if hasSnap and maxKeys > 0'u64 and uint64(decSnap.entries.len) > maxKeys:
    return err(cowErr(cowFull, "volume maxKeys quota exceeded (ENOSPC)"))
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
        LiveEntry(
          slot: h.slot, gen: h.gen, version: e.version, size: h.len,
          bindSeq: takeBindSeq(bindSeq),
        ),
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
      let r = applyOpTo(outArena, outEntries, volId, op, bindSeq, maxKeys)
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
    frameCrc: walFrameChecksum(frame), lineageId: walFrameLineage(frame)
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
    newSnapSize: int64,
    newSnapCrc: uint32,
    newSnapLineage: uint64,
    newWalSize: int64,
) {.gcsafe.} =
  ## Atomically installs a fully-built `(nextArena, nextEntries)` into `st`,
  ## retiring old slots safely (leaving any in-flight `readView` pins alive for
  ## `unpinReader` to free with zero UAF or leaks).
  inc st.stateEpoch
  st.activeRootPins = 0
  st.entries.clear()
  clearSnapshotsLocked(st)
  st.scratchSlots.clear()
  st.pendingOpBuf.clear()
  st.pendingOpCount = 0
  st.arena.retireAndDetach()
  copyMem(addr st.arena, addr nextArena, sizeof(BlockArena))
  zeroMem(addr nextArena, sizeof(BlockArena))
  st.entries = move(nextEntries)
  st.writtenFrameSeq = newSeq
  st.walBaseSeq = newWalBaseSeq
  st.snapSize = newSnapSize
  st.snapCrc = newSnapCrc
  st.snapLineage = newSnapLineage
  st.walSize = newWalSize
  st.walPoisoned = false
  markWalSyncedLocked(st)
  st.autoCompactFailedAtWalBytes = 0'i64
  st.walFrameIndex.clear()

proc truncateWalLocked(
    st: ptr VolumeState, wp: string, newLen: int64, sync: bool
): Result[void, CowError] {.gcsafe.} =
  ## Closes any active WAL handle and truncates `wal.cow` to `newLen` bytes,
  ## updating `st.walSize = newLen` as soon as `osTruncate` succeeds on disk
  ## and clearing `st.walPoisoned` / marking `st.walSynced = true` only after
  ## `osSync` succeeds when `sync = true`.
  closeWalHandleLocked(st)
  var fRes = openOsFile(wp, omReadWrite)
  if fRes.isErr:
    if fRes.error.kind == cowNotFound and newLen == 0'i64:
      st.walSize = 0'i64
      st.walPoisoned = false
      markWalSyncedLocked(st)
      st.walFrameIndex.clear()
      return ok()
    return err(fRes.error)
  var f = fRes.value
  let tr = osTruncate(f, newLen)
  if tr.isErr:
    closeOsFile(f)
    return err(tr.error)
  st.walSize = newLen
  if newLen == 0'i64:
    st.walFrameIndex.clear()
  else:
    while st.walFrameIndex.len > 0:
      let last = st.walFrameIndex[st.walFrameIndex.len - 1]
      if last.offset + int64(last.length) <= newLen:
        break
      dec st.walFrameIndex.len
  if sync:
    let sr = osSync(f)
    closeOsFile(f)
    if sr.isErr:
      st.walPoisoned = true
      st.walSynced = false
      return err(sr.error)
    st.walPoisoned = false
    markWalSyncedLocked(st)
  else:
    closeOsFile(f)
    if newLen == 0'i64:
      st.walPoisoned = false
    st.walSynced = false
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
    if decodedWal.unsupported:
      return err(cowErr(cowUnsupportedFormat, "WAL holds a frame with an unsupported format"))
    if decodedWal.mixedLineage or (
        decodedWal.lineageId != 0'u64 and decSnap.lineageId != 0'u64 and
        decodedWal.lineageId != decSnap.lineageId):
      return err(cowErr(cowCorrupt, "WAL and snapshot belong to different database histories"))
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
    addr st.nextBindSeq,
    maxKeys = st.maxKeys,
  )
  if buildRes.isErr:
    return err(buildRes.error)

  # Truncate torn tail or pure stale WAL prefix (from a save() crash window).
  if st.dir.len > 0:
    if truncated:
      let w = truncateWalLocked(st, walPath(st.dir.toString()), int64(outValidWalLen), sync = true)
      if w.isErr:
        # If truncation shrank WAL below `st.writtenFrameSeq` and trailing `osSync`
        # failed before `swapInStateLocked`, poison the WAL so a subsequent `flush()`
        # cannot write a permanent sequence gap against the stale `durableFrameSeq`.
        if builtSeq != st.writtenFrameSeq:
          st.walPoisoned = true
        nextEntries.clear()
        nextArena.destroyArena()
        return err(w.error)
    elif snapSeq > 0'u64 and decodedWal.frames.len == 0 and walBuf.len > 0:
      let w = truncateWalToZeroLocked(st, walPath(st.dir.toString()), sync = true)
      if w.isErr:
        if builtSeq != st.writtenFrameSeq:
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
    int64(snapBuf.len),
    storedSnapshotCrc(snapBuf),
    decSnap.lineageId,
    int64(outValidWalLen),
  )
  if decSnap.lineageId != 0'u64:
    st.lineageId = decSnap.lineageId
  elif decodedWal.lineageId != 0'u64:
    st.lineageId = decodedWal.lineageId
  elif st.lineageId == 0'u64:
    st.lineageId = newRandomId64()
  for f in decodedWal.frames:
    if f.fileOffset + int64(f.frameLen) <= int64(outValidWalLen):
      let start = int(f.fileOffset)
      recordWalFrameOffsetLocked(st, f.seqNo, f.fileOffset,
        walBuf.toOpenArray(start, start + f.frameLen - 1))
  ok((st.writtenFrameSeq, truncated))

# --- Streaming Disk Snapshot Writer, Reader & Streaming WAL Recovery ---------

const StreamBufCap = 65536

type
  SnapStreamWriter = object
    file: OsFile
    buf: seq[byte]
    crc: uint32
    written: int64

  SnapStreamReader = object
    file: OsFile
    filePos: int64
    limit: int64
    buf: seq[byte]
    bufPos: int
    bufLen: int
    trackCrc: bool ## Accumulate `crc` over every byte that `readExact` delivers.
    crc: uint32

  ScanWalDiskResult = enum
    swdClean
    swdFoundValid
    swdIoErr

proc initSnapStreamWriter(f: OsFile): SnapStreamWriter {.gcsafe.} =
  SnapStreamWriter(
    file: f,
    buf: newSeqOfCap[byte](StreamBufCap),
    crc: 0xFFFFFFFF'u32,
    written: 0'i64,
  )

proc flushStreamBuf(w: var SnapStreamWriter): Result[void, CowError] {.gcsafe.} =
  if w.buf.len == 0:
    return ok()
  let wr = osWriteAll(w.file, w.buf)
  w.buf.setLen(0)
  wr

proc writeRaw(
    w: var SnapStreamWriter, src: ptr UncheckedArray[byte], n: int
): Result[void, CowError] {.gcsafe.} =
  if n <= 0:
    return ok()
  w.crc = crc32Update(w.crc, src, n)
  w.written += int64(n)
  if w.buf.len + n <= StreamBufCap:
    let oldLen = w.buf.len
    w.buf.setLen(oldLen + n)
    copyMem(addr w.buf[oldLen], src, n)
    return ok()
  let fl = w.flushStreamBuf()
  if fl.isErr:
    return fl
  if n >= StreamBufCap:
    return osWriteAll(w.file, toOpenArray(src, 0, n - 1))
  w.buf.setLen(n)
  copyMem(addr w.buf[0], src, n)
  ok()

proc writeBytes(w: var SnapStreamWriter, data: openArray[byte]): Result[void, CowError] {.inline, gcsafe.} =
  if data.len == 0:
    return ok()
  w.writeRaw(cast[ptr UncheckedArray[byte]](unsafeAddr data[0]), data.len)

proc writeStr(w: var SnapStreamWriter, s: string): Result[void, CowError] {.inline, gcsafe.} =
  if s.len == 0:
    return ok()
  w.writeRaw(cast[ptr UncheckedArray[byte]](unsafeAddr s[0]), s.len)

proc writeU32(w: var SnapStreamWriter, v: uint32): Result[void, CowError] {.inline, gcsafe.} =
  var tmp: array[4, byte]
  tmp[0] = byte(v and 0xFF'u32)
  tmp[1] = byte((v shr 8) and 0xFF'u32)
  tmp[2] = byte((v shr 16) and 0xFF'u32)
  tmp[3] = byte((v shr 24) and 0xFF'u32)
  w.writeBytes(tmp)

proc writeU64(w: var SnapStreamWriter, v: uint64): Result[void, CowError] {.inline, gcsafe.} =
  var tmp: array[8, byte]
  for i in 0 ..< 8:
    tmp[i] = byte((v shr (i * 8)) and 0xFF'u64)
  w.writeBytes(tmp)

proc writeSnapHeader(
    w: var SnapStreamWriter, hdr: array[SnapHeaderSize, byte]
): Result[void, CowError] {.gcsafe.} =
  ## Writes the snapshot header. It must be the first write of the image. The
  ## footer CRC covers the header fields and not the header CRC.
  let r = w.writeBytes(hdr)
  w.crc = snapCrcSeed(hdr)
  r

proc finishAndGetCrc(w: var SnapStreamWriter): Result[uint32, CowError] {.gcsafe.} =
  let finalCrc = not w.crc
  if w.buf.len + 4 > StreamBufCap:
    let fl = w.flushStreamBuf()
    if fl.isErr:
      return err(fl.error)
  let oldLen = w.buf.len
  w.buf.setLen(oldLen + 4)
  w.buf[oldLen] = byte(finalCrc and 0xFF'u32)
  w.buf[oldLen + 1] = byte((finalCrc shr 8) and 0xFF'u32)
  w.buf[oldLen + 2] = byte((finalCrc shr 16) and 0xFF'u32)
  w.buf[oldLen + 3] = byte((finalCrc shr 24) and 0xFF'u32)
  w.written += 4'i64
  let fl = w.flushStreamBuf()
  if fl.isErr:
    return err(fl.error)
  ok(finalCrc)

proc initSnapStreamReader(f: OsFile, limit: int64, trackCrc = false): SnapStreamReader {.gcsafe.} =
  SnapStreamReader(
    file: f,
    filePos: 0'i64,
    limit: limit,
    buf: newSeq[byte](StreamBufCap),
    bufPos: 0,
    bufLen: 0,
    trackCrc: trackCrc,
    crc: 0xFFFFFFFF'u32,
  )

func remaining(r: SnapStreamReader): int64 {.inline.} =
  (r.limit - r.filePos) + int64(r.bufLen - r.bufPos)

proc readExact(r: var SnapStreamReader, dst: ptr byte, n: int): Result[void, CowError] {.gcsafe.} =
  if n < 0 or int64(n) > r.remaining():
    return err(cowErr(cowCorrupt, "truncated snapshot"))
  if n == 0:
    return ok()
  let dstArr = cast[ptr UncheckedArray[byte]](dst)
  var got = 0
  let avail = r.bufLen - r.bufPos
  if avail > 0:
    let take = min(avail, n)
    copyMem(addr dstArr[0], addr r.buf[r.bufPos], take)
    r.bufPos += take
    got += take
  while got < n:
    let need = n - got
    if need >= StreamBufCap:
      let pr = osPreadExact(r.file, addr dstArr[got], need, r.filePos)
      if pr.isErr:
        return err(pr.error)
      r.filePos += int64(need)
      got += need
    else:
      let want = int(min(int64(StreamBufCap), r.limit - r.filePos))
      if want <= 0:
        return err(cowErr(cowCorrupt, "truncated snapshot"))
      let pr = osPreadExact(r.file, addr r.buf[0], want, r.filePos)
      if pr.isErr:
        return err(pr.error)
      r.filePos += int64(want)
      r.bufPos = 0
      r.bufLen = want
      let take = min(want, need)
      copyMem(addr dstArr[got], addr r.buf[0], take)
      r.bufPos = take
      got += take
  if r.trackCrc:
    r.crc = crc32Update(r.crc, dstArr, n)
  ok()

proc readU32(r: var SnapStreamReader): Result[uint32, CowError] {.inline, gcsafe.} =
  var tmp: array[4, byte]
  let rr = r.readExact(addr tmp[0], 4)
  if rr.isErr:
    return err(rr.error)
  ok(
    uint32(tmp[0]) or
    (uint32(tmp[1]) shl 8) or
    (uint32(tmp[2]) shl 16) or
    (uint32(tmp[3]) shl 24)
  )

proc readU64(r: var SnapStreamReader): Result[uint64, CowError] {.inline, gcsafe.} =
  var tmp: array[8, byte]
  let rr = r.readExact(addr tmp[0], 8)
  if rr.isErr:
    return err(rr.error)
  var v = 0'u64
  for i in 0 ..< 8:
    v = v or (uint64(tmp[i]) shl (i * 8))
  ok(v)

proc streamReadSnapshotHeader(
    f: OsFile,
    fileLen: int64,
    outHdr: var SnapshotHeader,
    outBytes: var array[SnapHeaderSize, byte],
): Result[void, CowError] {.gcsafe.} =
  ## Reads and checks the snapshot header before the footer CRC, so that a
  ## snapshot from a newer format gives `cowUnsupportedFormat`, not bit-rot.
  if fileLen < int64(SnapHeaderSize):
    return err(cowErr(cowCorrupt, "snapshot truncated"))
  let hr = osPreadExact(f, addr outBytes[0], SnapHeaderSize, 0'i64)
  if hr.isErr:
    return err(hr.error)
  checkSnapshotHeader(outBytes, outHdr)

proc streamVerifySnapshotFile(
    f: OsFile, fileLen: int64, outCrc: var uint32, outHdr: var SnapshotHeader
): Result[void, CowError] {.gcsafe.} =
  ## Verifies the header and the footer IEEE CRC32 of `snapshot.cow` using a
  ## single 64 KiB buffer (zero whole-file allocation). The CRC continues from
  ## the header bytes that this proc checked, so the two reads cannot see two
  ## different headers.
  var hdrBytes: array[SnapHeaderSize, byte]
  let hc = streamReadSnapshotHeader(f, fileLen, outHdr, hdrBytes)
  if hc.isErr:
    return hc
  if fileLen < int64(SnapMinSize):
    return err(cowErr(cowCorrupt, "snapshot truncated"))
  var buf = newSeq[byte](StreamBufCap)
  let bodyLen = fileLen - 4'i64
  var pos = int64(SnapHeaderSize)
  var crc = snapCrcSeed(hdrBytes)
  while pos < bodyLen:
    let n = int(min(bodyLen - pos, int64(buf.len)))
    let pr = osPreadExact(f, addr buf[0], n, pos)
    if pr.isErr:
      return err(pr.error)
    crc = crc32Update(crc, buf.toOpenArray(0, n - 1))
    pos += int64(n)
  var footer: array[4, byte]
  let fr = osPreadExact(f, addr footer[0], 4, bodyLen)
  if fr.isErr:
    return err(fr.error)
  let storedCrc = storedSnapshotCrc(footer)
  if (not crc) != storedCrc:
    return err(cowErr(cowBitRot, "snapshot checksum mismatch"))
  outCrc = storedCrc
  ok()

func platformLimitError(what: string): CowError =
  ## A valid image that this build cannot hold in memory (a 32-bit `int`) is
  ## not damage, so it is `cowUnsupportedFormat` and never `cowCorrupt`.
  cowErr(cowUnsupportedFormat, "failed to load snapshot: " & what & " exceeds this platform's size limit")

proc streamLoadSnapshotInto(
    f: OsFile,
    fileLen: int64,
    outArena: var BlockArena,
    outEntries: var BTree[string, LiveEntry],
    outSeq: var uint64,
    bindSeq: ptr uint64,
    maxKeys: uint64 = 0'u64,
    outBodyCrc: ptr uint32 = nil,
): Result[void, CowError] {.gcsafe.} =
  ## Streams a CRC-verified `snapshot.cow` directly into `(outArena, outEntries)`
  ## using a 64 KiB read buffer + single reusable block buffer (zero whole-file
  ## `seq[byte]` or `DecodedSnapshot` duplication!). With `outBodyCrc`, it
  ## also returns the CRC32 of the bytes it loaded, so a caller can detect a
  ## file that changed after its verification pass.
  let bodyLen = fileLen - 4'i64
  var rd = initSnapStreamReader(f, bodyLen, trackCrc = not outBodyCrc.isNil)
  var hdrBytes: array[SnapHeaderSize, byte]
  let hr = rd.readExact(addr hdrBytes[0], SnapHeaderSize)
  if hr.isErr:
    return err(cowErr(cowCorrupt, "failed to load snapshot: " & $hr.error))
  var hdr: SnapshotHeader
  let hc = checkSnapshotHeader(hdrBytes, hdr)
  if hc.isErr:
    return err(cowErr(hc.error.kind, "failed to load snapshot: " & $hc.error))
  # The footer CRC covers the header fields and not the header CRC.
  rd.crc = snapCrcSeed(hdrBytes)
  let bcRes = rd.readU32()
  if bcRes.isErr:
    return err(cowErr(cowCorrupt, "failed to load snapshot: corrupted snapshot header"))
  let maxBlocks = rd.remaining() div 4'i64
  if int64(bcRes.value) > maxBlocks:
    return err(cowErr(cowCorrupt, "failed to load snapshot: snapshot block count exceeds payload size"))
  if uint64(bcRes.value) > uint64(high(int)):
    return err(platformLimitError("snapshot block count"))
  let blockCount = int(bcRes.value)

  var blockRefs = newSeqOfCap[BlockRef](blockCount)
  var blockUsed = newSeq[bool](blockCount)
  var blkBuf: seq[byte]
  for _ in 0 ..< blockCount:
    let vlRes = rd.readU32()
    if vlRes.isErr:
      return err(cowErr(cowCorrupt, "failed to load snapshot: corrupted snapshot block"))
    let vLen64 = int64(vlRes.value)
    if vLen64 > rd.remaining():
      return err(cowErr(cowCorrupt, "failed to load snapshot: corrupted snapshot block"))
    if uint64(vlRes.value) > uint64(high(int)):
      return err(platformLimitError("snapshot block"))
    let vLen = int(vlRes.value)
    blkBuf.setLen(vLen)
    if vLen > 0:
      let br = rd.readExact(addr blkBuf[0], vLen)
      if br.isErr:
        return err(br.error)
    let hRes = outArena.allocBlock(blkBuf)
    if hRes.isErr:
      return err(cowErr(hRes.error.kind, "failed to load snapshot block: " & $hRes.error))
    blockRefs.add(hRes.value)
  blkBuf.setLen(0)

  let ecRes = rd.readU32()
  if ecRes.isErr:
    return err(cowErr(cowCorrupt, "failed to load snapshot: corrupted snapshot entry count"))
  let maxEntries = rd.remaining() div 16'i64
  if int64(ecRes.value) > maxEntries:
    return err(cowErr(cowCorrupt, "failed to load snapshot: snapshot entry count exceeds payload size"))
  if uint64(ecRes.value) > uint64(high(int)):
    return err(platformLimitError("snapshot entry count"))
  let entryCount = int(ecRes.value)
  if maxKeys > 0'u64 and uint64(entryCount) > maxKeys:
    return err(cowErr(cowFull, "snapshot exceeds volume maxKeys quota (ENOSPC)"))

  let arenaCtx = addr outArena
  for _ in 0 ..< entryCount:
    let klRes = rd.readU32()
    if klRes.isErr:
      return err(cowErr(cowCorrupt, "failed to load snapshot: corrupted snapshot entry"))
    let kLen64 = int64(klRes.value)
    if kLen64 > rd.remaining():
      return err(cowErr(cowCorrupt, "failed to load snapshot: corrupted snapshot entry"))
    if uint64(klRes.value) > uint64(high(int)):
      return err(platformLimitError("snapshot key"))
    let kLen = int(klRes.value)
    var key = newString(kLen)
    if kLen > 0:
      let kr = rd.readExact(cast[ptr byte](addr key[0]), kLen)
      if kr.isErr:
        return err(kr.error)
    let verEntry = rd.readU64()
    if verEntry.isErr:
      return err(cowErr(cowCorrupt, "failed to load snapshot: corrupted snapshot entry"))
    let biRes = rd.readU32()
    if biRes.isErr or uint64(biRes.value) >= uint64(blockCount):
      return err(cowErr(cowCorrupt, "failed to load snapshot: corrupted snapshot entry"))
    if outEntries.contains(key):
      return err(cowErr(cowCorrupt, "failed to load snapshot: duplicate key in snapshot"))
    let bi = int(biRes.value)
    let h = blockRefs[bi]
    if blockUsed[bi]:
      outArena.retainSlot(h.slot)
    else:
      blockUsed[bi] = true
    var dummy: LiveEntry
    let didReplace = outEntries.putCow(
      key,
      LiveEntry(
        slot: h.slot, gen: h.gen, version: verEntry.value, size: h.len,
        bindSeq: takeBindSeq(bindSeq),
      ),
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

  if rd.remaining() != 0'i64:
    return err(cowErr(cowCorrupt, "failed to load snapshot: snapshot trailing bytes"))
  outSeq = hdr.lastFrameSeq
  if not outBodyCrc.isNil:
    outBodyCrc[] = not rd.crc
  ok()

proc isValidWalFrameAtDisk(
    f: OsFile, fileLen, pos: int64, minSeq: uint64
): ScanWalDiskResult {.gcsafe.} =
  ## Returns `swdFoundValid` for an intact frame at `pos` with `seqNo >= minSeq`,
  ## or for a frame from a newer format whose header CRC is correct.
  if pos < 0'i64 or pos > fileLen - int64(WalHeaderSize):
    return swdClean
  var hdr: array[WalHeaderSize, byte]
  let hr = osPreadUpTo(f, addr hdr[0], WalHeaderSize, pos)
  if hr.isErr:
    return swdIoErr
  if hr.value < WalHeaderSize:
    return swdClean
  var h: WalHeader
  case checkWalHeader(hdr, h)
  of whcBad:
    return swdClean
  of whcUnsupported:
    return swdFoundValid
  of whcValid:
    discard
  if h.seqNo < minSeq:
    return swdClean
  let payloadStart = pos + int64(WalHeaderSize)
  let frameEnd = payloadStart + int64(h.payloadLen)
  if frameEnd > fileLen:
    return swdClean
  if uint64(h.payloadLen) > WalMaxPayloadBytes:
    # A complete frame that this build cannot hold in memory still proves
    # that later data exists.
    return swdFoundValid
  let payLen = int(h.payloadLen)
  var pay = newSeq[byte](payLen)
  if payLen > 0:
    let pr = osPreadUpTo(f, addr pay[0], payLen, payloadStart)
    if pr.isErr:
      return swdIoErr
    if pr.value < payLen:
      return swdClean
  var c = walFrameCrcSeed(hdr)
  if payLen > 0:
    c = crc32Update(c, pay)
  if (not c) == h.frameCrc and validateOpsPayload(pay, 0, payLen) != wocMalformed:
    return swdFoundValid
  swdClean

proc hasValidWalFrameAfterDisk(
    f: OsFile, fileLen, startPos: int64, lastValidSeq, sinceSeq: uint64
): ScanWalDiskResult {.gcsafe.} =
  ## Streaming bounded-O(N) disk scan for any intact WAL frame after `startPos`
  ## with `seqNo >= max(lastValidSeq + 2, sinceSeq + 1)`, or for any frame from
  ## a newer format with a correct header CRC. Conservatively returns
  ## `swdFoundValid` if the CRC scan budget is exhausted.
  if startPos < 0'i64 or startPos > fileLen - int64(WalHeaderSize):
    return swdClean
  const ChunkSize = 1024 * 1024
  let bufCap = int(min(fileLen - startPos, int64(ChunkSize)))
  var chunk = newSeq[byte](bufCap)
  var budget = max(65536'i64, fileLen * 2'i64)
  let seqAfterLast =
    if lastValidSeq <= high(uint64) - 2'u64: lastValidSeq + 2'u64
    else: high(uint64)
  let seqAfterSnap =
    if sinceSeq < high(uint64): sinceSeq + 1'u64
    else: high(uint64)
  let minNextSeq = max(seqAfterLast, seqAfterSnap)
  var fileOff = startPos
  while fileOff <= fileLen - int64(WalHeaderSize):
    let readLen = int(min(fileLen - fileOff, int64(bufCap)))
    let pr = osPreadUpTo(f, addr chunk[0], readLen, fileOff)
    if pr.isErr:
      return swdIoErr
    let got = pr.value
    if got < WalHeaderSize:
      break
    let limit = got - WalHeaderSize
    var i = 0
    while i <= limit:
      if chunk[i] == WalMagic[0] and chunk[i + 1] == WalMagic[1] and
          chunk[i + 2] == WalMagic[2] and chunk[i + 3] == WalMagic[3]:
        # Header checks are bounded by the input size (the magic cannot
        # overlap itself). The budget bounds the payload CRC work only.
        var h: WalHeader
        case checkWalHeader(chunk.toOpenArray(i, i + WalHeaderSize - 1), h)
        of whcUnsupported:
          return swdFoundValid
        of whcBad:
          discard
        of whcValid:
          let candOff = fileOff + int64(i)
          let frameEnd = candOff + int64(WalHeaderSize) + int64(h.payloadLen)
          if h.seqNo >= minNextSeq and frameEnd <= fileLen:
            let work = int64(WalHdrCrcSpan) + int64(h.payloadLen)
            if work > budget:
              return swdFoundValid
            budget -= work
            let rv = isValidWalFrameAtDisk(f, fileLen, candOff, minNextSeq)
            if rv != swdClean:
              return rv
      inc i
    if got < bufCap or readLen < bufCap:
      break
    fileOff += int64(bufCap - (WalHeaderSize - 1))
  swdClean

proc rollbackPath(dir: string): string {.inline.} =
  dir / "rollback.cow"

proc rollbackTmpPath(dir: string): string {.inline.} =
  dir / "rollback.cow.tmp"

proc baseSnapPath(st: ptr VolumeState, dir: string): string {.inline.} =
  ## The snapshot file that the in-memory state was loaded from or saved to.
  ## A read-only open of a committed install reads `rollback.cow`.
  if st.snapFromRollback: rollbackPath(dir) else: snapPath(dir)

proc probeRollbackIo(dirStr: string): Result[bool, CowError] {.gcsafe.} =
  ## Read-only check for a committed two-phase install. Returns `true` if a
  ## valid `rollback.cow` exists. Changes nothing on disk.
  let opened = openOsFile(rollbackPath(dirStr), omRead)
  if opened.isErr:
    if opened.error.kind == cowNotFound:
      return ok(false)
    return err(opened.error)
  var rf = opened.value
  defer: closeOsFile(rf)
  let szRes = osFileSize(rf)
  if szRes.isErr:
    return err(szRes.error)
  var crc = 0'u32
  var hdr: SnapshotHeader
  let vr = streamVerifySnapshotFile(rf, szRes.value, crc, hdr)
  if vr.isErr:
    return err(cowErr(vr.error.kind, "pending rollback snapshot is not valid: " & $vr.error))
  ok(true)

proc finishPendingRollbackIo(
    dirStr: string, nameDurable = false
): Result[bool, CowError] {.gcsafe.} =
  ## Completes an `applySnapshot` install that passed its commit point (a
  ## `rollback.cow`) before a crash or an error. Returns `true` if it
  ## installed a snapshot. Removes a `rollback.cow.tmp`, which never passed the
  ## commit point.
  ##
  ## Set `nameDurable = true` only if a `fsyncDir` after the rename to
  ## `rollback.cow` succeeded. Otherwise this proc syncs the directory before
  ## it empties `wal.cow`, because a power loss must not keep the empty WAL
  ## and lose the `rollback.cow` name. A failed rename keeps `rollback.cow`,
  ## because it holds the committed state.
  let tmpDel = unlinkFileSafe(rollbackTmpPath(dirStr), syncDir = false)
  if tmpDel.isErr:
    return err(tmpDel.error)
  let rp = rollbackPath(dirStr)
  let opened = openOsFile(rp, omRead)
  if opened.isErr:
    if opened.error.kind == cowNotFound:
      return ok(false)
    return err(opened.error)
  var rf = opened.value
  let szRes = osFileSize(rf)
  if szRes.isErr:
    closeOsFile(rf)
    return err(szRes.error)
  var crc = 0'u32
  var hdr: SnapshotHeader
  let vr = streamVerifySnapshotFile(rf, szRes.value, crc, hdr)
  closeOsFile(rf)
  if vr.isErr:
    return err(cowErr(vr.error.kind, "pending rollback snapshot is not valid: " & $vr.error))
  if not nameDurable:
    let ds = fsyncDir(dirStr)
    if ds.isErr:
      return err(ds.error)
  # The WAL belongs to the history that the install replaces. Empty it first,
  # then rename. A crash between the two steps repeats both steps on reopen.
  let wt = truncateFileInPlace(walPath(dirStr), 0'i64, sync = true)
  if wt.isErr and wt.error.kind != cowNotFound:
    return err(wt.error)
  let rn = renameFileAtomic(rp, snapPath(dirStr), unlinkSrcOnErr = false)
  if rn.isErr:
    return err(rn.error)
  let dr = fsyncDir(dirStr)
  if dr.isErr:
    return err(dr.error)
  ok(true)

proc recoverFromDiskLocked(
    st: ptr VolumeState, dirStr: string
): Result[tuple[recoveredSeq: uint64, truncatedTail: bool], CowError] {.gcsafe.} =
  ## Streaming disk recovery: finishes a pending `rollback.cow` install, loads
  ## `snapshot.cow` and replays `wal.cow` frame-by-frame into fresh temporary
  ## `(nextArena, nextEntries)` without buffering entire files in RAM, then
  ## atomically swaps into `st`.
  ##
  ## A file or frame from a newer format, or a WAL frame from another database
  ## history, stops recovery with an error before any file changes.
  ##
  ## A read-only volume changes nothing on disk: it loads a committed
  ## `rollback.cow` (and ignores the WAL of the replaced history), stops at a
  ## torn WAL tail in memory, and syncs nothing.
  let readOnly = st.readOnly
  var sp = snapPath(dirStr)
  let wp = walPath(dirStr)

  var fromRollback = false
  if readOnly:
    let probe = probeRollbackIo(dirStr)
    if probe.isErr:
      return err(probe.error)
    fromRollback = probe.value
    if fromRollback:
      sp = rollbackPath(dirStr)
  else:
    let pending = finishPendingRollbackIo(dirStr)
    if pending.isErr:
      return err(pending.error)
  st.rollbackPending = false

  var nextArena = initArena(
    st.id,
    maxBytes = st.arena.maxBytes,
    genBase = if st.arena.maxGen == high(uint64): 1'u64 else: st.arena.maxGen + 1'u64,
  )
  var nextEntries = initBTree[string, LiveEntry]()
  var installed = false
  defer:
    if not installed:
      nextEntries.clear()
      nextArena.destroyArena()

  var snapSeq = 0'u64
  var snapSize = 0'i64
  var snapCrc = 0'u32
  var snapLineage = 0'u64
  let sfRes = openOsFile(sp, omRead)
  if sfRes.isErr:
    if sfRes.error.kind != cowNotFound:
      return err(sfRes.error)
  else:
    var sf = sfRes.value
    defer: closeOsFile(sf)
    let szRes = osFileSize(sf)
    if szRes.isErr:
      return err(szRes.error)
    if szRes.value == 0'i64:
      return err(cowErr(cowCorrupt, "snapshot file is empty (0 bytes)"))
    var snapHdr: SnapshotHeader
    let vr = streamVerifySnapshotFile(sf, szRes.value, snapCrc, snapHdr)
    if vr.isErr:
      return err(cowErr(vr.error.kind, "failed to load snapshot: " & $vr.error))
    let lr = streamLoadSnapshotInto(
      sf, szRes.value, nextArena, nextEntries, snapSeq, addr st.nextBindSeq, st.maxKeys
    )
    if lr.isErr:
      return err(lr.error)
    snapSize = szRes.value
    snapLineage = snapHdr.lineageId

  var builtSeq = snapSeq
  var validWalLen = 0'i64
  var walFileLen = 0'i64
  var truncated = false
  var corruptMiddle = false
  var walLineage = 0'u64
  var builtFrameIndex: seq[WalFrameIndexEntry]

  # A committed install replaces the history of the WAL, so its frames do not apply.
  let wfRes =
    if fromRollback: Result[OsFile, CowError].err(cowErr(cowNotFound, "WAL of the replaced history"))
    else: openOsFile(wp, omRead)
  if wfRes.isErr:
    if wfRes.error.kind != cowNotFound:
      return err(wfRes.error)
  else:
    var wf = wfRes.value
    defer: closeOsFile(wf)
    let wszRes = osFileSize(wf)
    if wszRes.isErr:
      return err(wszRes.error)
    walFileLen = wszRes.value
    validWalLen = walFileLen
    if walFileLen > 0'i64:
      var pos = 0'i64
      var lastSeenSeq = 0'u64
      var prevAppliedSeq = snapSeq
      var hdr: array[WalHeaderSize, byte]
      var payBuf: seq[byte]
      validWalLen = 0'i64
      while pos < walFileLen:
        let frameStart = pos
        if pos + int64(WalHeaderSize) > walFileLen:
          truncated = true
          break
        let hr = osPreadExact(wf, addr hdr[0], WalHeaderSize, pos)
        if hr.isErr:
          return err(hr.error)
        var h: WalHeader
        let hc = checkWalHeader(hdr, h)
        if hc == whcUnsupported:
          return err(
            cowErr(
              cowUnsupportedFormat,
              "WAL frame at byte " & $frameStart & " has unsupported format (version " &
              $h.version & ", flags " & $h.flags & ")",
            )
          )
        if hc == whcBad:
          truncated = true
          let scan = hasValidWalFrameAfterDisk(wf, walFileLen, frameStart + 1'i64, lastSeenSeq, snapSeq)
          if scan == swdIoErr:
            return err(cowErr(cowIo, "I/O error scanning WAL tail"))
          corruptMiddle = scan == swdFoundValid
          break
        let payloadStart = pos + int64(WalHeaderSize)
        let frameEnd = payloadStart + int64(h.payloadLen)
        if frameEnd > walFileLen:
          # Header CRC passed -> proven torn tail!
          truncated = true
          corruptMiddle = false
          break
        if uint64(h.payloadLen) > WalMaxPayloadBytes:
          # The frame is complete on disk, but this build cannot hold it.
          return err(
            cowErr(
              cowUnsupportedFormat,
              "WAL frame #" & $h.seqNo & " payload of " & $h.payloadLen &
              " bytes exceeds this platform's limit",
            )
          )
        let payLen = int(h.payloadLen)
        payBuf.setLen(payLen)
        if payLen > 0:
          let pr = osPreadExact(wf, addr payBuf[0], payLen, payloadStart)
          if pr.isErr:
            return err(pr.error)
        var c = walFrameCrcSeed(hdr)
        if payLen > 0:
          c = crc32Update(c, payBuf)
        if (not c) != h.frameCrc:
          truncated = true
          if frameEnd < walFileLen:
            let seqAfterLast =
              if lastSeenSeq <= high(uint64) - 2'u64: lastSeenSeq + 2'u64
              else: high(uint64)
            let seqAfterSnap =
              if snapSeq < high(uint64): snapSeq + 1'u64
              else: high(uint64)
            let minNext = max(seqAfterLast, seqAfterSnap)
            let rv = isValidWalFrameAtDisk(wf, walFileLen, frameEnd, minNext)
            if rv == swdIoErr:
              return err(cowErr(cowIo, "I/O error scanning WAL tail"))
            if rv == swdFoundValid:
              corruptMiddle = true
            else:
              let scan = hasValidWalFrameAfterDisk(wf, walFileLen, frameEnd, lastSeenSeq, snapSeq)
              if scan == swdIoErr:
                return err(cowErr(cowIo, "I/O error scanning WAL tail"))
              corruptMiddle = scan == swdFoundValid
          break
        var ops: seq[WalOp]
        let oc = decodeWalFrameOps(payBuf, 0, payLen, ops)
        if oc == wocUnsupported:
          return err(
            cowErr(cowUnsupportedFormat, "WAL frame #" & $h.seqNo & " has an unsupported op kind")
          )
        if oc == wocMalformed:
          truncated = true
          if frameEnd < walFileLen:
            let scan = hasValidWalFrameAfterDisk(wf, walFileLen, frameEnd, lastSeenSeq, snapSeq)
            if scan == swdIoErr:
              return err(cowErr(cowIo, "I/O error scanning WAL tail"))
            corruptMiddle = scan == swdFoundValid
          break
        if h.lineageId != 0'u64:
          if (walLineage != 0'u64 and h.lineageId != walLineage) or
              (snapLineage != 0'u64 and h.lineageId != snapLineage):
            return err(
              cowErr(
                cowCorrupt,
                "WAL frame #" & $h.seqNo & " belongs to another database history (lineage " &
                $h.lineageId & ", expected " & $(if snapLineage != 0'u64: snapLineage else: walLineage) & ")",
              )
            )
          walLineage = h.lineageId
        pos = frameEnd
        validWalLen = pos
        if h.seqNo > lastSeenSeq:
          lastSeenSeq = h.seqNo
        if h.seqNo > snapSeq:
          let expectedNext = prevAppliedSeq + 1'u64
          if h.seqNo != expectedNext:
            return err(
              cowErr(
                cowCorrupt,
                "WAL continuity gap: expected seq #" & $expectedNext &
                " after seq #" & $prevAppliedSeq & ", got #" & $h.seqNo,
              )
            )
          for op in ops:
            let ar = applyOpTo(nextArena, nextEntries, st.id, op, addr st.nextBindSeq, st.maxKeys)
            if ar.isErr:
              return err(
                cowErr(ar.error.kind, "failed replaying WAL frame #" & $h.seqNo & ": " & $ar.error)
              )
          prevAppliedSeq = h.seqNo
          builtSeq = h.seqNo
          builtFrameIndex.add(
            WalFrameIndexEntry(
              seqNo: h.seqNo,
              offset: frameStart,
              payloadLen: h.payloadLen,
              frameCrc: h.frameCrc,
              lineageId: h.lineageId,
            )
          )
    closeOsFile(wf)

  if corruptMiddle and not st.allowTruncateCorruptMidWal:
    return err(
      cowErr(
        cowCorrupt,
        "corrupted WAL frame detected in middle of WAL at byte " &
        $validWalLen & " (refusing to silently discard later frames)",
      )
    )

  var dirSynced = false
  if readOnly:
    # Keep every byte on disk. The in-memory WAL length stops at the last
    # valid frame, so a torn tail is never exported or scrubbed.
    discard
  elif truncated:
    # Cut the torn tail on disk only. `swapInStateLocked` below sets the WAL
    # size and the durable sequence after the directory sync. If that sync
    # fails, `st` must not show the recovered frames as durable.
    closeWalHandleLocked(st)
    let w = truncateFileInPlace(wp, validWalLen, sync = true)
    if w.isErr:
      # The length of `wal.cow` is not known now. A failed `fsync` can also
      # drop dirty pages of earlier frames (fsyncgate). Block WAL writes until
      # `save()` or a reopen writes a new log.
      st.walPoisoned = true
      return err(w.error)
  elif snapSeq > 0'u64 and builtFrameIndex.len == 0 and walFileLen > 0'i64:
    # Every WAL frame is older than the snapshot. Make the snapshot name
    # durable before the WAL that also holds those frames goes away.
    let dr = fsyncDir(dirStr)
    if dr.isErr:
      return err(dr.error)
    dirSynced = true
    let w = truncateWalToZeroLocked(st, wp, sync = true)
    if w.isErr:
      if builtSeq != st.writtenFrameSeq:
        st.walPoisoned = true
      return err(w.error)
    validWalLen = 0'i64
  elif walFileLen > 0'i64:
    # A process crash can leave frames that were written with `sync = false`
    # in the page cache only. Sync them now, so that every recovered frame is
    # durable before export or replication can use it.
    closeWalHandleLocked(st)
    let syncRes = openOsFile(wp, omReadWrite)
    if syncRes.isErr:
      return err(syncRes.error)
    var syncF = syncRes.value
    let sr = osSync(syncF)
    closeOsFile(syncF)
    if sr.isErr:
      return err(cowErr(sr.error.kind, "WAL sync failed during recovery: " & $sr.error))
  if not readOnly and not dirSynced and (snapSize > 0'i64 or walFileLen > 0'i64):
    # A crash can leave the name of `wal.cow` or `snapshot.cow` not durable.
    # The state below marks each recovered frame durable, so sync the
    # directory first.
    let dr = fsyncDir(dirStr)
    if dr.isErr:
      if truncated and (builtSeq != st.writtenFrameSeq or validWalLen != st.walSize):
        # `wal.cow` is shorter now, and the live state does not agree with
        # it. An append at the old offset would leave a gap in the log.
        st.walPoisoned = true
      return err(dr.error)
    dirSynced = true

  swapInStateLocked(
    st,
    nextArena,
    nextEntries,
    builtSeq,
    snapSeq,
    snapSize,
    snapCrc,
    snapLineage,
    validWalLen,
  )
  installed = true
  st.snapFromRollback = fromRollback
  if readOnly:
    st.walDirSynced = true
    # A read-only open syncs nothing, so a recovered WAL frame is possibly
    # not durable. Only the snapshot is the durable baseline.
    # `exportFramesEx(includeUnsynced = true)` still gives every frame.
    st.syncedFrameSeq = snapSeq
    st.walSynced = builtSeq == snapSeq
  elif dirSynced:
    st.walDirSynced = true
  if snapLineage != 0'u64:
    st.lineageId = snapLineage
  elif walLineage != 0'u64:
    st.lineageId = walLineage
  elif st.lineageId == 0'u64:
    st.lineageId = newRandomId64()
  for entry in builtFrameIndex:
    if entry.offset + int64(entry.length) <= validWalLen:
      st.walFrameIndex.add(entry)
  ok((st.writtenFrameSeq, truncated))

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
    outNeedAutoCompact: ptr bool = nil,
): Result[uint64, CowError] {.gcsafe.}

proc flushUnderWriteLock(
    st: ptr VolumeState,
    sync: bool,
    allowAutoCompact = true,
    outInfo: ptr FlushHookInfo = nil,
    outNeedAutoCompact: ptr bool = nil,
    allowClosingFromHook = false,
): Result[uint64, CowError] {.gcsafe.}

proc writeSnapshotStreamingLocked(
    st: ptr VolumeState,
    targetSeq: uint64,
    tmpPath: string,
    outSnapSize: var int64,
    outSnapCrc: var uint32,
): Result[void, CowError] {.gcsafe.} =
  ## Streams a deduplicated snapshot directly from `(st.entries, st.arena)` to
  ## `tmpPath` via a 64 KiB rolling-CRC buffer (`osSync`ed before closing),
  ## avoiding full-volume `seq[byte]` copies. Caller holds `st.lock`.
  if targetSeq == high(uint64):
    return err(cowErr(cowInvalidArg, "snapshot sequence number out of valid range"))
  let entryCount = st.entries.len
  if uint64(entryCount) > uint64(high(uint32)):
    return err(cowErr(cowFull, "snapshot exceeds uint32 count limit"))

  var slotOrder = newSeqOfCap[uint32](st.arena.liveBlocks)
  var slotToBlock = initTable[uint32, uint32]()
  var cur = initBorrowedCursor(st.entries.rootNode)
  if cur.seekFirst():
    while cur.valid:
      let slot = cur.val().slot
      if slot notin slotToBlock:
        let bIdx = uint32(slotOrder.len)
        slotToBlock[slot] = bIdx
        slotOrder.add(slot)
      discard cur.next()
  if uint64(slotOrder.len) > uint64(high(uint32)):
    return err(cowErr(cowFull, "snapshot exceeds uint32 count limit"))

  let fRes = openOsFile(tmpPath, omWriteTruncCreate)
  if fRes.isErr:
    return err(fRes.error)
  var f = fRes.value
  var w = initSnapStreamWriter(f)
  var okStream = false
  defer:
    if not okStream:
      closeOsFile(f)
      discard unlinkFileSafe(tmpPath, syncDir = false)

  var wr = w.writeSnapHeader(encodeSnapshotHeader(st.lineageId, targetSeq))
  if wr.isErr: return wr
  wr = w.writeU32(uint32(slotOrder.len))
  if wr.isErr: return wr

  for slot in slotOrder:
    let hdr = st.arena.slots[int(slot)].hdr
    let dp = dataPtr(hdr)
    if crc32(dp, int(hdr.len)) != hdr.crc:
      inc st.bitRotDetected
      return err(cowErr(cowBitRot, "block checksum mismatch during snapshot"))
    wr = w.writeU32(hdr.len)
    if wr.isErr: return wr
    wr = w.writeRaw(dp, int(hdr.len))
    if wr.isErr: return wr

  wr = w.writeU32(uint32(entryCount))
  if wr.isErr: return wr
  var cur2 = initBorrowedCursor(st.entries.rootNode)
  if cur2.seekFirst():
    while cur2.valid:
      let k = cur2.key()
      let ent = cur2.val()
      if uint64(k.len) > uint64(high(uint32)):
        return err(cowErr(cowFull, "snapshot key exceeds 4GB limit"))
      wr = w.writeU32(uint32(k.len))
      if wr.isErr: return wr
      wr = w.writeStr(k)
      if wr.isErr: return wr
      wr = w.writeU64(ent.version)
      if wr.isErr: return wr
      wr = w.writeU32(slotToBlock.getOrDefault(ent.slot))
      if wr.isErr: return wr
      discard cur2.next()

  let crcRes = w.finishAndGetCrc()
  if crcRes.isErr:
    return err(crcRes.error)
  let sr = osSync(f)
  if sr.isErr:
    return sr
  closeOsFile(f)
  okStream = true
  outSnapSize = w.written
  outSnapCrc = crcRes.value
  ok()

proc truncateWalZeroUnderWriteLock(
    st: ptr VolumeState, wp: string, sync: bool
): Result[void, CowError] {.gcsafe.} =
  ## Truncates `wal.cow` to 0 bytes under `st.writeLock` with `st.lock` UNLOCKED
  ## during disk syscalls so readers never stall on `ftruncate`/`fsync`.
  closeOsFile(st.walFile)
  var fRes = openOsFile(wp, omReadWrite)
  if fRes.isErr:
    if fRes.error.kind == cowNotFound:
      withLock st.lock:
        st.walSize = 0'i64
        st.walPoisoned = false
        markWalSyncedLocked(st)
        st.walFrameIndex.clear()
      return ok()
    return err(fRes.error)
  var f = fRes.value
  let tr = osTruncate(f, 0'i64)
  if tr.isErr:
    closeOsFile(f)
    return err(tr.error)
  withLock st.lock:
    st.walSize = 0'i64
    st.walFrameIndex.clear()
  if sync:
    let sr = osSync(f)
    closeOsFile(f)
    if sr.isErr:
      withLock st.lock:
        st.walPoisoned = true
        st.walSynced = false
      return err(sr.error)
    withLock st.lock:
      st.walPoisoned = false
      markWalSyncedLocked(st)
  else:
    closeOsFile(f)
    withLock st.lock:
      st.walPoisoned = false
      st.walSynced = false
  ok()

proc compactWalTailUnderWriteLock(
    st: ptr VolumeState, dirStr: string, snapSeq: uint64
): Result[void, CowError] {.gcsafe.} =
  ## Atomically rewrites `wal.cow` via `wal.cow.tmp` keeping only frames with
  ## `seqNo > snapSeq` under `st.writeLock` with `st.lock` UNLOCKED across all
  ## disk copy / `osSync` / `rename` / `fsyncDir` syscalls.
  var startOff = 0'i64
  var curWalSize = 0'i64
  withLock st.lock:
    if st.walPoisoned:
      return err(walRecoveryError())
    if not findWalOffsetLocked(st, snapSeq + 1'u64, startOff):
      return err(cowErr(cowIo, "cannot locate post-snapshot WAL frame offset for compaction"))
    curWalSize = st.walSize
  if startOff < 0'i64 or startOff > curWalSize:
    return err(cowErr(cowCorrupt, "tracked WAL offset out of bounds during compaction"))
  let tailLen = curWalSize - startOff
  let wp = walPath(dirStr)
  let wtmp = walTmpPath(dirStr)
  closeOsFile(st.walFile)

  let srcRes = openOsFile(wp, omRead)
  if srcRes.isErr:
    return err(srcRes.error)
  var srcF = srcRes.value
  defer: closeOsFile(srcF)

  let dstRes = openOsFile(wtmp, omWriteTruncCreate)
  if dstRes.isErr:
    return err(dstRes.error)
  var dstF = dstRes.value
  var chunk = newSeq[byte](StreamBufCap)
  var off = startOff
  var rem = tailLen
  while rem > 0'i64:
    let n = int(min(rem, int64(chunk.len)))
    let pr = osPreadExact(srcF, addr chunk[0], n, off)
    if pr.isErr:
      closeOsFile(dstF)
      discard unlinkFileSafe(wtmp, syncDir = false)
      return err(pr.error)
    let wr = osWriteAll(dstF, chunk.toOpenArray(0, n - 1))
    if wr.isErr:
      closeOsFile(dstF)
      discard unlinkFileSafe(wtmp, syncDir = false)
      return err(wr.error)
    off += int64(n)
    rem -= int64(n)
  let sr = osSync(dstF)
  closeOsFile(dstF)
  # Close `srcF` BEFORE atomic rename over `wp` (required on Windows!).
  closeOsFile(srcF)
  if sr.isErr:
    discard unlinkFileSafe(wtmp, syncDir = false)
    return err(sr.error)
  let rn = renameFileAtomic(wtmp, wp)
  if rn.isErr:
    return err(rn.error)
  withLock st.lock:
    st.walSize = tailLen
    st.walPoisoned = false
    var dstIdx = 0
    for i in 0 ..< st.walFrameIndex.len:
      if st.walFrameIndex[i].seqNo > snapSeq:
        var e = st.walFrameIndex[i]
        e.offset -= startOff
        st.walFrameIndex[dstIdx] = e
        inc dstIdx
    st.walFrameIndex.len = dstIdx
  let dr = fsyncDir(dirStr)
  if dr.isErr:
    withLock st.lock:
      st.walDirSynced = false
    return err(dr.error)
  withLock st.lock:
    st.walDirSynced = true
    # The new WAL file and its name are durable now. It holds every frame
    # after `snapSeq`, so every written frame is durable.
    markWalSyncedLocked(st)
  ok()

proc saveLocked(
    st: ptr VolumeState,
    autoCompacted = false,
    outInfo: ptr SaveHookInfo = nil,
): Result[uint64, CowError] {.gcsafe.} =
  ## Locked streaming snapshot writer (used for RAM-only volumes, poisoned-WAL
  ## healing, >4 GiB pending-op fallback, and `close()` final auto-compact).
  if st.pendingOpCount > 0 and st.writtenFrameSeq >= high(uint64) - 1'u64:
    return err(cowErr(cowFull, "WAL sequence space exhausted"))
  let canPreFlush =
    uint64(st.pendingOpBuf.len) + 4'u64 <= WalMaxPayloadBytes and
    uint64(st.pendingOpCount) <= uint64(high(uint32))
  var preFlushSkipped = not canPreFlush
  if st.dir.len > 0 and st.trackWal and st.pendingOpCount > 0 and
      not st.walPoisoned and canPreFlush:
    var preInfo: FlushHookInfo
    let fr = flushLocked(st, sync = true, allowAutoCompact = false, outInfo = addr preInfo)
    if fr.isErr:
      if st.walPoisoned:
        preFlushSkipped = true
      else:
        return err(fr.error)
    elif not outInfo.isNil and preInfo.didFlush:
      outInfo.didPreFlush = true
      outInfo.preFlushEv = preInfo.flushEv
  let targetSeq =
    if st.pendingOpCount > 0: st.writtenFrameSeq + 1'u64
    else: st.writtenFrameSeq

  if st.dir.len > 0:
    let dirStr = st.dir.toString()
    if st.rollbackPending:
      # Finish a committed two-phase snapshot install first, so that its
      # `rollback.cow` cannot replace this newer snapshot on the next open.
      let fin = finishPendingRollbackIo(dirStr)
      if fin.isErr:
        return err(fin.error)
      st.rollbackPending = false
    var snapBytes = 0'i64
    var snapCrc = 0'u32
    let ws = writeSnapshotStreamingLocked(st, targetSeq, snapTmpPath(dirStr), snapBytes, snapCrc)
    if ws.isErr:
      return err(ws.error)
    let rn = renameFileAtomic(snapTmpPath(dirStr), snapPath(dirStr))
    if rn.isErr:
      return err(rn.error)
    st.writtenFrameSeq = targetSeq
    # The snapshot name is not durable yet. The WAL truncate below (or a later
    # `flush(sync = true)` after an error) makes `targetSeq` durable.
    st.walSynced = false
    st.walBaseSeq = targetSeq
    st.walFrameIndex.clear()
    st.pendingOpBuf.clear()
    st.pendingOpCount = 0
    st.snapSize = snapBytes
    st.snapCrc = snapCrc
    st.snapLineage = st.lineageId
    st.walDirSynced = false
    if preFlushSkipped:
      st.walPoisoned = true
    if not outInfo.isNil:
      outInfo.didSave = true
      outInfo.saveEv = makeSaveEventLocked(st, autoCompacted = autoCompacted)
    let dr = fsyncDir(dirStr)
    if dr.isErr:
      return err(dr.error)
    let tw = truncateWalToZeroLocked(st, walPath(dirStr), sync = true)
    if tw.isErr:
      return err(tw.error)
    st.walDirSynced = true
    st.autoCompactFailedAtWalBytes = 0'i64
    return ok(st.writtenFrameSeq)

  # RAM-only volume: encode in memory.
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
      if crc32(data) != hdr.crc:
        inc st.bitRotDetected
        return err(cowErr(cowBitRot, "block checksum mismatch during snapshot"))
      snapBlocks.add(data)
    snapEntries.add(SnapEntry(key: k, version: ent.version, blockIdx: bIdx))

  let encRes = encodeSnapshot(targetSeq, snapBlocks, snapEntries, lineageId = st.lineageId)
  if encRes.isErr:
    return err(encRes.error)
  let encoded = encRes.value
  st.ramSnap.clear()
  st.ramSnap.addBytes(encoded)
  st.ramWal.clear()
  st.walFrameIndex.clear()
  st.writtenFrameSeq = targetSeq
  markWalSyncedLocked(st)
  st.walBaseSeq = targetSeq
  st.pendingOpBuf.clear()
  st.pendingOpCount = 0
  st.snapSize = int64(encoded.len)
  st.snapCrc = storedSnapshotCrc(encoded)
  st.snapLineage = st.lineageId
  st.walSize = 0'i64
  st.autoCompactFailedAtWalBytes = 0'i64
  if not outInfo.isNil:
    outInfo.didSave = true
    outInfo.saveEv = makeSaveEventLocked(st, autoCompacted = autoCompacted)
  ok(st.writtenFrameSeq)

proc shouldAutoCompactLocked(st: ptr VolumeState): bool {.inline, gcsafe.}

proc takeSnapshotLocked(
    st: ptr VolumeState
): tuple[id: uint64, slot: uint32, data: SnapData] {.gcsafe.}

proc reclaimSnapshotIfUnusedLocked(
    st: ptr VolumeState, slotIdx: uint32, sid: uint64
) {.gcsafe.}

proc isVolClosedForCallerLocked(st: ptr VolumeState): bool {.inline, gcsafe.} =
  if st.closed:
    return true
  when compileOption("threads"):
    if st.closeState == csClosing and
        getThreadId() != st.closingTid and not tlsInHookRaw(st):
      return true
  false

type SnapStreamResult = object
  bytes: int64      ## Image size in bytes.
  crc: uint32       ## Stored image CRC32 (footer).
  liveBytes: uint64 ## Payload bytes of the deduplicated blocks.
  blocks: int       ## Deduplicated blocks in the image.
  keys: int         ## Keys in the image.

proc streamPinnedSnapshotIo(
    raw: ptr VolumeState,
    sd: SnapData,
    snapSeq, snapLineage, startEpoch: uint64,
    tmpPath: string,
    sync: bool,
    createMode = omWriteTruncCreate,
): Result[SnapStreamResult, CowError] {.gcsafe.} =
  ## Streams the pinned internal snapshot `sd` as a CRC32-framed `CSNP` image
  ## to `tmpPath` (`fsync`ed when `sync = true`) through a 64 KiB buffer. It
  ## holds no volume lock except brief 64-block reader pins, checks every block
  ## CRC32 (`cowBitRot`), and fails with `cowIo` if a `crash()` or snapshot
  ## install swaps the state. It opens `tmpPath` with `createMode`. On error
  ## after the open, it removes `tmpPath`. The caller keeps `sd` pinned
  ## (`activeCursors` and `retainSnapMem`).
  if snapSeq == high(uint64):
    return err(cowErr(cowInvalidArg, "snapshot sequence number out of valid range"))
  let liveKeys = sd.count
  if uint64(liveKeys) > uint64(high(uint32)):
    return err(cowErr(cowFull, "snapshot exceeds uint32 count limit"))

  # Pass 1 (unlocked): walk immutable CoW B-tree root to deduplicate block slots.
  var slotOrder = newSeqOfCap[tuple[slot: uint32, gen: uint64]](min(liveKeys, 4096))
  var slotToBlock = initTable[uint32, uint32]()
  var cur = initBorrowedCursor[string, LiveEntry](sd.root)
  if cur.seekFirst():
    while cur.valid:
      let ent = cur.val()
      if ent.slot notin slotToBlock:
        let bIdx = uint32(slotOrder.len)
        slotToBlock[ent.slot] = bIdx
        slotOrder.add((ent.slot, ent.gen))
      discard cur.next()
  if uint64(slotOrder.len) > uint64(high(uint32)):
    return err(cowErr(cowFull, "snapshot exceeds uint32 count limit"))

  let fRes = openOsFile(tmpPath, createMode)
  if fRes.isErr:
    return err(fRes.error)
  var f = fRes.value
  var w = initSnapStreamWriter(f)
  var okStream = false
  defer:
    if not okStream:
      closeOsFile(f)
      discard unlinkFileSafe(tmpPath, syncDir = false)

  var wr = w.writeSnapHeader(encodeSnapshotHeader(snapLineage, snapSeq))
  if wr.isErr: return err(wr.error)
  wr = w.writeU32(uint32(slotOrder.len))
  if wr.isErr: return err(wr.error)

  # Pass 2 (unlocked I/O & CRC32 with batched 64-block reader pins).
  const PinBatch = 64
  var snapLiveBytes = 0'u64
  var idx = 0
  while idx < slotOrder.len:
    let batchLen = min(PinBatch, slotOrder.len - idx)
    var pinned: array[PinBatch, tuple[slot: uint32, hdr: ptr BlockHeader]]
    var pinErr: CowError
    var hasPinErr = false
    withLock raw.lock:
      if raw.closed:
        pinErr = cowErr(cowClosed, "volume is closed")
        hasPinErr = true
      elif raw.stateEpoch != startEpoch:
        pinErr = cowErr(cowIo, "volume state changed during snapshot")
        hasPinErr = true
      else:
        var pinnedCount = 0
        for b in 0 ..< batchLen:
          let item = slotOrder[idx + b]
          let si = int(item.slot)
          if si < 0 or si >= raw.arena.slots.len:
            pinErr = cowErr(cowIo, "snapshot block slot unavailable")
            hasPinErr = true
            break
          let sl = raw.arena.slots[si]
          if sl.hdr.isNil or sl.retired or sl.gen != item.gen:
            pinErr = cowErr(cowIo, "snapshot block invalidated during save")
            hasPinErr = true
            break
          inc sl.hdr.readerRefs
          pinned[pinnedCount] = (item.slot, sl.hdr)
          inc pinnedCount
        if hasPinErr:
          for u in 0 ..< pinnedCount:
            raw.arena.unpinReader(pinned[u].slot, pinned[u].hdr)
    if hasPinErr:
      return err(pinErr)

    var bitRot = false
    var batchWriteErr: CowError
    var hasBatchWriteErr = false
    for b in 0 ..< batchLen:
      let hdr = pinned[b].hdr
      let dp = dataPtr(hdr)
      if crc32(dp, int(hdr.len)) != hdr.crc:
        bitRot = true
        break
      snapLiveBytes += uint64(hdr.len)
      wr = w.writeU32(hdr.len)
      if wr.isErr:
        batchWriteErr = wr.error
        hasBatchWriteErr = true
        break
      wr = w.writeRaw(dp, int(hdr.len))
      if wr.isErr:
        batchWriteErr = wr.error
        hasBatchWriteErr = true
        break

    withLock raw.lock:
      if bitRot:
        inc raw.bitRotDetected
      for b in 0 ..< batchLen:
        raw.arena.unpinReader(pinned[b].slot, pinned[b].hdr)

    if bitRot:
      return err(cowErr(cowBitRot, "block checksum mismatch during snapshot"))
    if hasBatchWriteErr:
      return err(batchWriteErr)
    idx += batchLen

  # Pass 3 (unlocked): stream sorted keys & metadata directly from immutable CoW root.
  wr = w.writeU32(uint32(liveKeys))
  if wr.isErr: return err(wr.error)
  var cur2 = initBorrowedCursor[string, LiveEntry](sd.root)
  if cur2.seekFirst():
    while cur2.valid:
      let k = cur2.key()
      let ent = cur2.val()
      if uint64(k.len) > uint64(high(uint32)):
        return err(cowErr(cowFull, "snapshot key exceeds 4GB limit"))
      wr = w.writeU32(uint32(k.len))
      if wr.isErr: return err(wr.error)
      wr = w.writeStr(k)
      if wr.isErr: return err(wr.error)
      wr = w.writeU64(ent.version)
      if wr.isErr: return err(wr.error)
      wr = w.writeU32(slotToBlock.getOrDefault(ent.slot))
      if wr.isErr: return err(wr.error)
      discard cur2.next()

  let crcRes = w.finishAndGetCrc()
  if crcRes.isErr:
    return err(crcRes.error)
  if sync:
    let sr = osSync(f)
    if sr.isErr:
      return err(sr.error)
  closeOsFile(f)
  okStream = true
  ok(SnapStreamResult(
    bytes: w.written,
    crc: crcRes.value,
    liveBytes: snapLiveBytes,
    blocks: slotOrder.len,
    keys: liveKeys,
  ))

proc saveNonBlocking(
    v: Volume, autoCompacted = false, outInfo: ptr SaveHookInfo = nil
): Result[uint64, CowError] {.gcsafe.} =
  ## Non-blocking streaming Copy-on-Write snapshot compaction for directory
  ## volumes. Pins an O(1) internal MVCC snapshot under `v.lock` and streams
  ## `snapshot.cow.tmp` + `osSync` completely unlocked (using 64-block batched
  ## reader pins and a 64 KiB rolling-CRC buffer) so concurrent readers,
  ## writers, and `flush()` calls never stall on disk compaction.
  let raw = v.raw
  retainVolumeRef(raw)
  defer:
    dropVolumeRef(raw)

  var snapSeq = 0'u64
  var snapLineage = 0'u64
  var startEpoch = 0'u64
  var dirStr = ""
  var snapSid = 0'u64
  var snapSlot = 0'u32
  var sd: SnapData = nil
  var useLockedFallback = false
  var fallbackRes: Result[uint64, CowError]

  acquireWriteLockWaitSave(raw)
  block phase1:
    defer:
      release(raw.writeLock)
    var doPreFlush = false
    var isRam = false
    withLock raw.lock:
      if raw.closed or raw.hooksClosingDone or isVolClosedForCallerLocked(raw):
        return err(cowErr(cowClosed, "volume is closed"))
      if autoCompacted and not shouldAutoCompactLocked(raw):
        return ok(raw.writtenFrameSeq)
      if raw.dir.len == 0:
        isRam = true
        fallbackRes = saveLocked(raw, autoCompacted = autoCompacted, outInfo = outInfo)
      elif raw.pendingOpCount > 0 and raw.writtenFrameSeq >= high(uint64) - 1'u64:
        return err(cowErr(cowFull, "WAL sequence space exhausted"))
      else:
        let canPreFlush =
          uint64(raw.pendingOpBuf.len) + 4'u64 <= WalMaxPayloadBytes and
          uint64(raw.pendingOpCount) <= uint64(high(uint32))
        doPreFlush = raw.trackWal and raw.pendingOpCount > 0 and not raw.walPoisoned and canPreFlush
    if isRam:
      return fallbackRes
    if doPreFlush:
      var preInfo: FlushHookInfo
      let fr = flushUnderWriteLock(raw, sync = true, allowAutoCompact = false, outInfo = addr preInfo)
      if fr.isErr:
        var poisonedNow = false
        withLock raw.lock:
          poisonedNow = raw.walPoisoned
        if poisonedNow:
          useLockedFallback = true
        else:
          return err(fr.error)
      elif not outInfo.isNil and preInfo.didFlush:
        outInfo.didPreFlush = true
        outInfo.preFlushEv = preInfo.flushEv
    withLock raw.lock:
      if useLockedFallback or raw.walPoisoned or raw.pendingOpCount > 0:
        fallbackRes = saveLocked(raw, autoCompacted = autoCompacted, outInfo = outInfo)
        useLockedFallback = true
      else:
        raw.savingInProgress = true
        snapSeq = raw.writtenFrameSeq
        snapLineage = raw.lineageId
        startEpoch = raw.stateEpoch
        dirStr = raw.dir.toString()
        (snapSid, snapSlot, sd) = takeSnapshotLocked(raw)
        sd.releasedByUser = true
        sd.activeCursors = 1
        retainSnapMem(sd)

  if useLockedFallback:
    return fallbackRes

  defer:
    withLock raw.lock:
      if not raw.closed:
        let curSd = findSnapLocked(raw, snapSlot, snapSid)
        if not curSd.isNil:
          if curSd.activeCursors > 0:
            dec curSd.activeCursors
          reclaimSnapshotIfUnusedLocked(raw, snapSlot, snapSid)
      raw.savingInProgress = false
      broadcast(raw.saveCond)
    releaseSnapMem(sd)

  let streamed = streamPinnedSnapshotIo(
    raw, sd, snapSeq, snapLineage, startEpoch, snapTmpPath(dirStr), sync = true
  )
  if streamed.isErr:
    return err(streamed.error)
  let tmpPath = snapTmpPath(dirStr)
  let snapCrc = streamed.value.crc
  let snapBytes = streamed.value.bytes
  let liveKeys = streamed.value.keys
  let snapLiveBytes = streamed.value.liveBytes
  let snapBlocks = streamed.value.blocks

  # Final atomic rename + WAL compaction under lock.
  # Phase 3: serialize against writers under `writeLock`, keeping `raw.lock`
  # UNLOCKED across rename / `fsyncDir` / WAL truncation or tail compaction so
  # concurrent readers never stall!
  withLock raw.writeLock:
    var curDurableSeq = 0'u64
    withLock raw.lock:
      if raw.closed:
        discard unlinkFileSafe(tmpPath, syncDir = false)
        return err(cowErr(cowClosed, "volume is closed"))
      if raw.stateEpoch != startEpoch or raw.lineageId != snapLineage:
        discard unlinkFileSafe(tmpPath, syncDir = false)
        return err(cowErr(cowIo, "volume state changed during snapshot"))
      if raw.writtenFrameSeq != snapSeq and raw.walPoisoned:
        # A concurrent writer poisoned the WAL tail after `snapSeq`; refuse to
        # compact or unpoison unverified tail frames. A subsequent `save()` will
        # snapshot the latest state and replace `wal.cow` cleanly.
        discard unlinkFileSafe(tmpPath, syncDir = false)
        return err(walRecoveryError())
      curDurableSeq = raw.writtenFrameSeq
    let rn = renameFileAtomic(tmpPath, snapPath(dirStr))
    if rn.isErr:
      return err(rn.error)
    withLock raw.lock:
      raw.walBaseSeq = snapSeq
      raw.snapSize = snapBytes
      raw.snapCrc = snapCrc
      raw.snapLineage = snapLineage
      raw.walDirSynced = false
      if not outInfo.isNil:
        outInfo.didSave = true
        outInfo.saveEv = VolumeSaveEvent(
          seqNo: snapSeq,
          snapshotBytes: snapBytes,
          liveKeys: liveKeys,
          liveBlocks: snapBlocks,
          liveBytes: snapLiveBytes,
          autoCompacted: autoCompacted,
        )
    let dr = fsyncDir(dirStr)
    if dr.isErr:
      return err(dr.error)
    if curDurableSeq == snapSeq:
      let tw = truncateWalZeroUnderWriteLock(raw, walPath(dirStr), sync = true)
      if tw.isErr:
        return err(tw.error)
      withLock raw.lock:
        raw.walDirSynced = true
        raw.autoCompactFailedAtWalBytes = 0'i64
    else:
      let cw = compactWalTailUnderWriteLock(raw, dirStr, snapSeq)
      if cw.isErr:
        return err(cw.error)
      withLock raw.lock:
        raw.autoCompactFailedAtWalBytes = 0'i64
  ok(snapSeq)

proc shouldAutoCompactLocked(st: ptr VolumeState): bool {.inline, gcsafe.} =
  if st.autoCompactWalBytes <= 0:
    return false
  let step = st.autoCompactWalBytes
  let ratioFloor =
    if st.autoCompactWalRatio > 0:
      let r = uint64(st.autoCompactWalRatio)
      let active = st.arena.activeBytes()
      if active > uint64(high(int64)) div r:
        high(int64)
      else:
        int64(active * r)
    else:
      0'i64
  let threshold = max(step, ratioFloor)
  if st.walSize < threshold:
    return false
  if st.autoCompactFailedAtWalBytes > 0'i64:
    let nextRetry =
      if st.autoCompactFailedAtWalBytes > high(int64) - step: high(int64)
      else: st.autoCompactFailedAtWalBytes + step
    if st.walSize < nextRetry:
      return false
  true

proc hasVolatileFramesLocked(st: ptr VolumeState): bool {.inline.} =
  # RAM replay with persist=false advances the replay position but leaves the
  # snapshot and the WAL index at the last recoverable frame.
  st.dir.len == 0 and st.writtenFrameSeq > st.walBaseSeq and
    (st.walFrameIndex.len == 0 or
     st.walFrameIndex[st.walFrameIndex.len - 1].seqNo < st.writtenFrameSeq)

func replacedStateError(): CowError =
  cowErr(cowVersionMismatch, "the volume state was replaced (crash or snapshot install) after the batch was read")

func volatileFrameGap(): CowError =
  cowErr(cowSeqGap, "volatile replay is ahead of the WAL; save() or crash() before persisting frames")

proc flushLocked(
    st: ptr VolumeState,
    sync: bool,
    allowAutoCompact = true,
    outInfo: ptr FlushHookInfo = nil,
    outNeedAutoCompact: ptr bool = nil,
): Result[uint64, CowError] {.gcsafe.} =
  if not st.trackWal:
    return err(cowErr(cowInvalidArg, "WAL tracking is disabled on this RAM volume"))
  if hasVolatileFramesLocked(st):
    return err(volatileFrameGap())
  if st.pendingOpCount == 0:
    if st.walPoisoned:
      return err(walRecoveryError())
    let needDirSync = not st.walDirSynced and (st.snapSize > 0 or st.walSize > 0)
    if sync and st.dir.len > 0 and (not st.walSynced or needDirSync):
      let dirStr = st.dir.toString()
      if not st.walSynced:
        let checked = checkWalFileLocked(st, dirStr, forAppend = false)
        if checked.isErr:
          return err(checked.error)
        if not st.walFile.open:
          # The log is empty and `wal.cow` does not exist (for example after a
          # forward `applySnapshot` whose directory sync failed). No WAL data
          # needs a sync. Only the directory can hold changes that are not
          # durable.
          st.walDirSynced = false
        else:
          let sr = osSync(st.walFile)
          if sr.isErr:
            # fsyncgate: on Linux, a failed fsync clears dirty-page writeback errors
            # on the fd so a blind retry can falsely return 0. Poison WAL and close
            # the handle so recovery must write a fresh file via save() or reopen.
            st.walPoisoned = true
            closeWalHandleLocked(st)
            return err(cowErr(sr.error.kind, "WAL sync failed: " & $sr.error))
        # The frames are durable only after the directory sync below.
      elif st.verifyExternalChanges:
        let base = checkSnapshotBaseLocked(st, snapPath(dirStr))
        if base.isErr:
          return err(base.error)
      if not st.walDirSynced:
        let dr = fsyncDir(dirStr)
        if dr.isErr:
          return err(cowErr(dr.error.kind, "WAL dir fsync failed: " & $dr.error))
        st.walDirSynced = true
      # The WAL data and the directory entries are durable now.
      markWalSyncedLocked(st)
      if not outInfo.isNil:
        outInfo.didFlush = true
        outInfo.flushEv = VolumeFlushEvent(
          seqNo: st.writtenFrameSeq,
          opsFlushed: 0,
          frameBytes: 0'i64,
          walBytes: st.walSize,
          snapshotBytes: st.snapSize,
          synced: true,
        )
    return ok(st.writtenFrameSeq)
  if st.writtenFrameSeq >= high(uint64) - 1'u64:
    return err(cowErr(cowFull, "WAL sequence space exhausted"))
  let opsFlushed = st.pendingOpCount
  let nextSeq = st.writtenFrameSeq + 1'u64
  let frameRes = buildWalFrameFromRawOps(
    nextSeq, st.lineageId, opsFlushed, st.pendingOpBuf.data, st.pendingOpBuf.len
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
  else:
    st.ramWal.addBytes(frame)
  st.walSize += int64(frame.len)
  markWalWrittenLocked(st, nextSeq, sync)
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
    if not outNeedAutoCompact.isNil:
      outNeedAutoCompact[] = true
    else:
      var saveInfo: SaveHookInfo
      let sr = saveLocked(st, autoCompacted = true, outInfo = addr saveInfo)
      if sr.isErr:
        st.autoCompactFailedAtWalBytes = st.walSize
      else:
        st.autoCompactFailedAtWalBytes = 0'i64
      if not outInfo.isNil and saveInfo.didSave:
        outInfo.didAutoSave = true
        outInfo.saveEv = saveInfo.saveEv
  ok(nextSeq)

proc flushUnderWriteLock(
    st: ptr VolumeState,
    sync: bool,
    allowAutoCompact = true,
    outInfo: ptr FlushHookInfo = nil,
    outNeedAutoCompact: ptr bool = nil,
    allowClosingFromHook = false,
): Result[uint64, CowError] {.gcsafe.} =
  ## Caller holds `st.writeLock` and NOT `st.lock`. Releases `st.lock` across
  ## all disk WAL write/`osSync`/`fsyncDir` syscalls so readers never stall.
  var isDisk = false
  var dirStr = ""
  var emptySyncOnly = false
  var needWalSync = false
  var needDirSync = false
  var snapBase: SnapBase
  var walSize = 0'i64
  var walDirSynced = false
  var verifyExt = false
  var hasLast = false
  var lastEnt: WalFrameIndexEntry
  var opsFlushed = 0
  var nextSeq = 0'u64
  var frame: seq[byte]

  withLock st.lock:
    if st.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    if not allowClosingFromHook and isVolClosedForCallerLocked(st):
      return err(cowErr(cowClosed, "volume is closing"))
    if not st.trackWal:
      return err(cowErr(cowInvalidArg, "WAL tracking is disabled on this RAM volume"))
    if hasVolatileFramesLocked(st):
      return err(volatileFrameGap())
    isDisk = st.dir.len > 0
    if st.pendingOpCount == 0:
      if st.walPoisoned:
        return err(walRecoveryError())
      let nds = not st.walDirSynced and (st.snapSize > 0 or st.walSize > 0)
      if not (sync and isDisk and (not st.walSynced or nds)):
        return ok(st.writtenFrameSeq)
      emptySyncOnly = true
      dirStr = st.dir.toString()
      needWalSync = not st.walSynced
      needDirSync = not st.walDirSynced
      snapBase = snapBaseLocked(st)
      walSize = st.walSize
      walDirSynced = st.walDirSynced
      verifyExt = st.verifyExternalChanges
      hasLast = st.walFrameIndex.len > 0
      if hasLast:
        lastEnt = st.walFrameIndex[st.walFrameIndex.len - 1]
    else:
      if st.writtenFrameSeq >= high(uint64) - 1'u64:
        return err(cowErr(cowFull, "WAL sequence space exhausted"))
      opsFlushed = st.pendingOpCount
      nextSeq = st.writtenFrameSeq + 1'u64
      let frameRes = buildWalFrameFromRawOps(
        nextSeq, st.lineageId, opsFlushed, st.pendingOpBuf.data, st.pendingOpBuf.len
      )
      if frameRes.isErr:
        return err(frameRes.error)
      frame = frameRes.value
      if not isDisk:
        let frameOff = int64(st.ramWal.len)
        st.ramWal.addBytes(frame)
        st.walSize += int64(frame.len)
        markWalWrittenLocked(st, nextSeq, synced = true)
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
          if not outNeedAutoCompact.isNil:
            outNeedAutoCompact[] = true
          else:
            var saveInfo: SaveHookInfo
            let sr = saveLocked(st, autoCompacted = true, outInfo = addr saveInfo)
            if sr.isErr:
              st.autoCompactFailedAtWalBytes = st.walSize
            else:
              st.autoCompactFailedAtWalBytes = 0'i64
            if not outInfo.isNil and saveInfo.didSave:
              outInfo.didAutoSave = true
              outInfo.saveEv = saveInfo.saveEv
        return ok(nextSeq)

  if emptySyncOnly:
    if needWalSync:
      let checked = checkWalFileIo(
        st.walFile, walDirSynced, dirStr, snapBase, walSize,
        hasLast, lastEnt, forAppend = false, verifyExternal = verifyExt
      )
      if checked.isErr:
        withLock st.lock:
          st.walDirSynced = walDirSynced
        return err(checked.error)
      if not st.walFile.open:
        # The log is empty and `wal.cow` does not exist. No WAL data needs a
        # sync. Only the directory can hold changes that are not durable.
        walDirSynced = false
      else:
        let sr = osSync(st.walFile)
        if sr.isErr:
          closeOsFile(st.walFile)
          withLock st.lock:
            st.walDirSynced = walDirSynced
            st.walPoisoned = true
          return err(cowErr(sr.error.kind, "WAL sync failed: " & $sr.error))
      # The frames are durable only after the directory sync below.
      withLock st.lock:
        st.walDirSynced = walDirSynced
    elif verifyExt:
      let base = checkSnapshotBaseIo(snapPath(dirStr), snapBase)
      if base.isErr:
        return err(base.error)
    if needDirSync or not walDirSynced:
      let dr = fsyncDir(dirStr)
      if dr.isErr:
        return err(cowErr(dr.error.kind, "WAL dir fsync failed: " & $dr.error))
      withLock st.lock:
        st.walDirSynced = true
    var curSeq = 0'u64
    withLock st.lock:
      # The WAL data and the directory entries are durable now.
      markWalSyncedLocked(st)
      curSeq = st.writtenFrameSeq
      if not outInfo.isNil:
        outInfo.didFlush = true
        outInfo.flushEv = VolumeFlushEvent(
          seqNo: st.writtenFrameSeq,
          opsFlushed: 0,
          frameBytes: 0'i64,
          walBytes: st.walSize,
          snapshotBytes: st.snapSize,
          synced: true,
        )
    return ok(curSeq)

  # Disk non-empty flush with `st.lock` UNLOCKED across write/fsync/fsyncDir!
  let a = appendWalFrameDiskUnderWriteLock(st, frame, sync = sync)
  if a.isErr:
    return err(a.error)
  withLock st.lock:
    let frameOff = st.walSize
    st.walSize += int64(frame.len)
    markWalWrittenLocked(st, nextSeq, sync)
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
      if not outNeedAutoCompact.isNil:
        outNeedAutoCompact[] = true
      else:
        var saveInfo: SaveHookInfo
        let sr = saveLocked(st, autoCompacted = true, outInfo = addr saveInfo)
        if sr.isErr:
          st.autoCompactFailedAtWalBytes = st.walSize
        else:
          st.autoCompactFailedAtWalBytes = 0'i64
        if not outInfo.isNil and saveInfo.didSave:
          outInfo.didAutoSave = true
          outInfo.saveEv = saveInfo.saveEv
  ok(nextSeq)

# --- Batch pre-validation (ensures true all-or-nothing atomicity) ------------

proc validateOpsBatchLocked(
    st: ptr VolumeState,
    ops: openArray[WalOp],
    includePendingWal: bool,
    outWorstAlloc: ptr uint64 = nil,
    outAllocSizes: ptr seq[int64] = nil,
): Result[void, CowError] {.gcsafe.} =
  ## Checks that every op in `ops` can apply, in order, before anything changes.
  ## `outAllocSizes` receives, for each op, the size of the new value block that
  ## the op can allocate (`-1` for none). A `Patch` always gets its full new
  ## size, because a reader or a snapshot can force a copy at apply time.
  if not outAllocSizes.isNil:
    outAllocSizes[].setLen(ops.len)
    for i in 0 ..< ops.len:
      outAllocSizes[][i] = -1'i64
  var walBytes64 =
    if includePendingWal: 4'u64 + uint64(st.pendingOpBuf.len)
    else: 4'u64
  var totalOpCount =
    if includePendingWal: uint64(st.pendingOpCount)
    else: 0'u64
  var worstAlloc = 0'u64
  template addWorstAlloc(n: uint64) =
    if n >= high(uint64) - worstAlloc:
      worstAlloc = high(uint64)
    else:
      worstAlloc += n
  let quota = st.arena.maxBytes
  let keyQuota = st.maxKeys
  if quota == 0'u64 and keyQuota == 0'u64:
    var needsSim = false
    for op in ops:
      if op.kind in {CowOpKind.Patch, CowOpKind.Clone}:
        needsSim = true
        break
    if not needsSim:
      for opIdx, op in ops:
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
        if op.kind == CowOpKind.Put:
          let need = uint64(op.data.len)
          if need > uint64(high(uint32)) or need + uint64(sizeof(BlockHeader)) > uint64(high(int)):
            return err(cowErr(cowFull, "block exceeds maximum 4GB size"))
          addWorstAlloc(need)
          if not outAllocSizes.isNil:
            outAllocSizes[][opIdx] = int64(need)
      if not outWorstAlloc.isNil:
        outWorstAlloc[] = worstAlloc
      return ok()
  # Track only touched keys. Clones share one descriptor, so we can check the
  # original CRC and model peak allocation before committing any of the ops.
  type SimBlock = ref object
    size: uint64
    owners: int
    base: ptr BlockHeader
  var used = st.arena.activeBytes()
  var liveKeyCount = uint64(st.entries.len)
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
      if quota > 0 and (st.liveSnapshotCount > 0 or st.activeRootPins > 0):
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

  proc replace(k: string, value: SimBlock): bool =
    if quota > 0 or keyQuota > 0:
      let old = currentEntry(k)
      if keyQuota > 0:
        if old.isNil and not value.isNil:
          if liveKeyCount >= keyQuota:
            return false
          inc liveKeyCount
        elif not old.isNil and value.isNil:
          dec liveKeyCount
      if quota > 0:
        dropOwner(old)
    simulated[k] = value
    true

  proc allocate(k: string, size: uint64): bool =
    # Like the arena, allocate before dropping the old reference.
    if keyQuota > 0:
      if currentEntry(k).isNil and liveKeyCount >= keyQuota:
        return false
    if quota > 0:
      if size > quota or used > quota - size:
        return false
      used += size
    discard replace(k, SimBlock(size: size, owners: 1))
    true

  for opIdx, op in ops:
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
      addWorstAlloc(need)
      if not outAllocSizes.isNil:
        outAllocSizes[][opIdx] = int64(need)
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
      addWorstAlloc(newLen)
      if not outAllocSizes.isNil:
        outAllocSizes[][opIdx] = int64(newLen)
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
      let dstK = cowString(op.data)
      if keyQuota > 0 and currentEntry(dstK).isNil and liveKeyCount >= keyQuota:
        return err(cowErr(cowFull, "volume maxKeys quota exceeded (ENOSPC)"))
      inc src.owners
      discard replace(dstK, src)
    of CowOpKind.Del:
      discard replace(op.key, nil)
    of CowOpKind.DelRange:
      let hasStop = op.offset != 0'i64
      let stopKey = if hasStop: cowString(op.data) else: ""
      if quota > 0 or keyQuota > 0:
        # Include original keys that have not appeared in the batch yet.
        var cur = initBorrowedCursor(st.entries.rootNode)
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
          if not entry.isNil and keyQuota > 0:
            dec liveKeyCount
          if quota > 0:
            dropOwner(entry)
          entry = nil
  if not outWorstAlloc.isNil:
    outWorstAlloc[] = worstAlloc
  ok()

# --- Public constructors & lifecycle -----------------------------------------

proc openVolume*(
    dir = "",
    maxBytes: uint64 = 0'u64,
    maxKeys: uint64 = 0'u64,
    verifyOnRead = true,
    createDir = true,
    deleteData = false,
    autoCompactWalBytes = 0'i64,
    autoCompactWalRatio = 2,
    allowTruncateCorruptMidWal = false,
    trackWal = true,
    syncOnWrite = false,
    hooks: VolumeHooks = default(VolumeHooks),
    verifyExternalChanges = false,
    readOnly = false,
): Result[Volume, CowError] =
  ## Opens a persistent Copy-on-Write shared memory volume.
  ## * `dir = ""`: RAM-backed volume (identical CRC32 WAL & snapshot framing in
  ##   memory when `trackWal = true`; set `trackWal = false` for zero-WAL
  ##   in-memory shared-heap use without unbounded `pendingOps` growth).
  ## * `dir = "/path/to/dir"`: directory-backed durable volume protected by an
  ##   exclusive OS directory lock (`<dir>/.lock`), persisting `snapshot.cow` +
  ##   `wal.cow` via checked raw-FD I/O (`fsync`, `fsync(dirfd)`, `ftruncate`).
  ## * `maxBytes > 0`: hard ceiling on live `BlockArena` payload bytes (`cowFull`).
  ## * `maxKeys > 0`: hard ceiling on live key count (including 0-byte values and
  ##   `Collection[T]` secondary-index entries; enforced on writes, batches,
  ##   `applySnapshot`, and reopen).
  ## * A non-empty `dir` is made absolute (`absolutePath`, or
  ##   `GetFullPathNameW` on Windows) before any directory creation, locking or
  ##   deletion. With `createDir = true`, missing ancestors are created and
  ##   their parents are synced (`fsyncDir` errors are returned). If a sync
  ##   fails, the open removes the empty directories that it made. While the
  ##   volume holds no data, each open with `createDir = true` syncs the parent
  ##   of `dir` again, so a retry after a failed sync is durable.
  ## * `deleteData = true`: acquires `<dir>/.lock` FIRST, then removes only
  ##   `nim-cow`'s own files (`snapshot.cow`, `wal.cow`, `rollback.cow`,
  ##   `*.tmp`) without touching unrelated files or bypassing an active lock.
  ##   The volume then starts a new history with a new `lineageId`.
  ## * `autoCompactWalBytes > 0`: automatically runs non-blocking streaming
  ##   `save()` after `flush()` whenever
  ##   `walBytes >= max(autoCompactWalBytes, liveBytes * autoCompactWalRatio)`.
  ## * `syncOnWrite = true`: strict WAL-before-RAM mode — every write
  ##   (`put`, `putIfVersion`, `patch`, `clone`, `del`, `delRange`, `link`,
  ##   `commit`) persists and `fsync`s its WAL frame BEFORE mutating live RAM,
  ##   preventing ghost RAM writes on `ENOSPC`/`EIO` and multi-thread dirty reads.
  ## * `verifyExternalChanges = true`: opt-in live per-flush external-file
  ##   tamper checks (`snapshot.cow` footer CRC and `wal.cow` size/last-frame
  ##   header re-verification on every `flush()` / `syncOnWrite`) for hostile
  ##   directories. Default `false` relies on exclusive `<dir>/.lock`, per-frame
  ##   CRC32, and open/recovery/export checks for low-syscall flush throughput.
  ## * `readOnly = true`: opens an existing directory without any change on
  ##   disk, so it works on a read-only mount. It never creates `<dir>/.lock`.
  ##   It takes a shared lock on an existing `.lock`, so a running writer gives
  ##   `cowAlreadyLocked`. If `.lock` does not exist, it takes no lock, so a
  ##   writer that opens the directory later is not blocked. Thus do not open
  ##   a writer on a directory (for example a copy of `snapshot.cow` without
  ##   `.lock`) while a read-only handle reads it. It removes no `*.tmp` file,
  ##   loads a committed
  ##   `rollback.cow` in memory without the rename, and stops at a torn WAL
  ##   tail in memory without a truncate or `fsync`. Every mutating call
  ##   (`put`, `del`, `commit`, `beginTx`, `flush`, `save`, `applyFrames`,
  ##   `applySnapshot`, `crash`, ...) returns `cowReadOnly`. Reads, snapshots,
  ##   cursors, `verify`, `backupTo` and the exports work. `dir` must name an
  ##   existing directory (else `cowNotFound`, and `createDir` has no effect).
  ##   `deleteData = true` or `syncOnWrite = true` gives `cowInvalidArg`.
  ## * `hooks`: optional Layer 0 POD callback table (or `VolumeMux.toHooks()`).
  ##   Ownership transfers immediately on call: if opening or `onAttach` fails,
  ##   `hooks.onDestroy(hooks.ctx)` is guaranteed to run.
  var ownedHooks = hooks
  if readOnly:
    var bad = ""
    if dir.len == 0:
      bad = "readOnly = true requires a volume directory"
    elif deleteData:
      bad = "readOnly = true cannot be combined with deleteData = true"
    elif syncOnWrite:
      bad = "readOnly = true cannot be combined with syncOnWrite = true"
    if bad.len > 0:
      destroyVolumeHooks(ownedHooks)
      return err(cowErr(cowInvalidArg, bad))
  if dir.len > 0 and not trackWal:
    destroyVolumeHooks(ownedHooks)
    return err(cowErr(cowInvalidArg, "trackWal=false is only valid for RAM-only volumes"))
  if syncOnWrite and not trackWal:
    destroyVolumeHooks(ownedHooks)
    return err(cowErr(cowInvalidArg, "syncOnWrite=true requires trackWal=true"))
  let dirRes = resolveStoreDir(dir)
  if dirRes.isErr:
    destroyVolumeHooks(ownedHooks)
    return err(dirRes.error)
  let absDir = dirRes.value
  var dirLock: DirLock
  if absDir.len > 0 and readOnly:
    if not dirExists(absDir):
      destroyVolumeHooks(ownedHooks)
      return err(cowErr(cowNotFound, "volume directory does not exist: `" & absDir & "`"))
    let lkRes = acquireDirLockShared(absDir)
    if lkRes.isErr:
      destroyVolumeHooks(ownedHooks)
      return err(lkRes.error)
    dirLock = lkRes.value
  elif absDir.len > 0:
    if not dirExists(absDir):
      if not createDir:
        destroyVolumeHooks(ownedHooks)
        return err(cowErr(cowNotFound, "volume directory does not exist: `" & absDir & "`"))
      let cr = createDirDurable(absDir)
      if cr.isErr:
        destroyVolumeHooks(ownedHooks)
        return err(cowErr(cr.error.kind, "cannot prepare volume directory: " & $cr.error))
    # CRITICAL: acquire exclusive lock BEFORE deleteData touches any files!
    let lkRes = acquireDirLock(absDir)
    if lkRes.isErr:
      destroyVolumeHooks(ownedHooks)
      return err(lkRes.error)
    dirLock = lkRes.value
    if deleteData:
      for path in [snapPath(absDir), snapTmpPath(absDir), walPath(absDir), walTmpPath(absDir),
                   rollbackPath(absDir), rollbackTmpPath(absDir)]:
        let ur = unlinkFileSafe(path, syncDir = false)
        if ur.isErr:
          releaseDirLock(dirLock)
          destroyVolumeHooks(ownedHooks)
          return err(ur.error)
      let dr = fsyncDir(absDir)
      if dr.isErr:
        releaseDirLock(dirLock)
        destroyVolumeHooks(ownedHooks)
        return err(dr.error)

  let raw = cast[ptr VolumeState](cCalloc(1, sizeof(VolumeState)))
  raw.dir = initCBytes(absDir)
  raw.dirLock = dirLock
  raw.verifyOnRead = verifyOnRead
  raw.verifyExternalChanges = verifyExternalChanges
  raw.trackWal = trackWal
  raw.syncOnWrite = syncOnWrite
  raw.readOnly = readOnly
  raw.walSynced = true
  raw.autoCompactWalBytes = if readOnly: 0'i64 else: max(0'i64, autoCompactWalBytes)
  raw.autoCompactWalRatio = max(0, autoCompactWalRatio)
  raw.maxKeys = maxKeys
  raw.allowTruncateCorruptMidWal = allowTruncateCorruptMidWal
  raw.hooks = ownedHooks
  ownedHooks = default(VolumeHooks)
  raw.arena = initArena(0'u32, maxBytes = maxBytes)
  raw.entries = initBTree[string, LiveEntry]()
  # Keep handleRefs = 0 until file reads and WAL recovery succeed so `volumeById`
  # can never hand out a handle to a half-opened or failing volume!
  raw.handleRefs.store(0, moRelaxed)
  initLock(raw.writeLock)
  initLock(raw.lock)
  initCond(raw.closeCond)
  initCond(raw.saveCond)
  when compileOption("threads"):
    initLock(raw.gcLock)
    initCond(raw.gcCond)
  discard allocAndRegisterVolume(raw)

  if absDir.len > 0:
    if not readOnly:
      discard unlinkFileSafe(snapTmpPath(absDir), syncDir = false)
      discard unlinkFileSafe(walTmpPath(absDir), syncDir = false)
    raw.walDirSynced = false
    var recErr: CowError
    var hasRecErr = false
    withLock raw.lock:
      let rec = recoverFromDiskLocked(raw, absDir)
      if rec.isErr:
        recErr = rec.error
        hasRecErr = true
    if hasRecErr:
      destroyState(raw)
      return err(recErr)
    if createDir and not readOnly and raw.snapSize == 0'i64 and raw.walSize == 0'i64:
      # An earlier open can fail at the parent sync after it made the
      # directory. Then the directory exists, but its name is possibly not
      # durable. The volume holds no data yet, so sync the parent again.
      let parent = parentDir(absDir)
      let dr = fsyncDir(if parent.len > 0: parent else: ".")
      if dr.isErr:
        destroyState(raw)
        return err(cowErr(dr.error.kind, "cannot sync the parent of the volume directory: " & $dr.error))
  else:
    raw.lineageId = newRandomId64()

  raw.handleRefs.store(1, moRelease)
  let vol = Volume(raw: raw)
  if not raw.hooks.onAttach.isNil:
    let ar = raw.hooks.onAttach(raw.hooks.ctx, vol)
    if ar.isErr:
      # Tear down without invoking `onClose` (attach never succeeded); drain any
      # reserved hooks spawned during `onAttach` before clearing state/arena,
      # then dropping `vol` runs `destroyState` -> `onDestroy(ctx)` at ref 0.
      unregisterVolume(raw.id)
      acquireWriteLockWaitSave(raw)
      withLock raw.lock:
        raw.closed = true
        if raw.closeState == csOpen:
          raw.closeState = csClosing
          when compileOption("threads"):
            raw.closingTid = getThreadId()
        raw.closingOrClosed.store(true, moRelease)
        raw.hooksClosingDone = true
        broadcast(raw.closeCond)
      release(raw.writeLock)
      withLock raw.lock:
        let myDepth = tlsCountHookRaw(raw)
        while raw.activeHookCalls > myDepth:
          wait(raw.closeCond, raw.lock)
      acquireWriteLockWaitSave(raw)
      defer:
        release(raw.writeLock)
      withLock raw.lock:
        closeWalHandleLocked(raw)
        releaseDirLock(raw.dirLock)
        raw.entries.clear()
        clearSnapshotsLocked(raw)
        raw.scratchSlots.clear()
        raw.pendingOpBuf.clear()
        raw.pendingOpCount = 0
        raw.walFrameIndex.clear()
        raw.arena.resetAll()
        raw.closeState = csClosed
        broadcast(raw.closeCond)
      return err(ar.error)
    var closedInAttach = false
    withLock raw.lock:
      closedInAttach = raw.closed or raw.closeState != csOpen
    if closedInAttach:
      return err(cowErr(cowClosed, "volume was closed during onAttach"))
  ok(vol)

proc enterExternalHookScope*(v: Volume) {.inline, gcsafe.} =
  ## Internal helper used by `VolumeMux` around live `onAttach`/`onClose` so
  ## callbacks invoking `v.close()` concurrently with another closer are
  ## recognized as re-entrant without skewing `activeHookCalls` drain counts.
  if not v.raw.isNil:
    tlsPushHookRaw(v.raw, counted = false)

proc leaveExternalHookScope*(v: Volume) {.inline, gcsafe.} =
  ## Pairs with `enterExternalHookScope`.
  if not v.raw.isNil:
    tlsPopHookRaw()

func needsCloseFlush(st: ptr VolumeState): bool {.inline.} =
  not st.readOnly and st.trackWal and (st.pendingOpCount > 0 or st.walPoisoned or
    (st.dir.len > 0 and (not st.walSynced or
      (not st.walDirSynced and (st.snapSize > 0 or st.walSize > 0)))))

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
  while true:
    withLock raw.lock:
      if raw.closeState == csClosed:
        if raw.closeHadErr:
          return err(cowErr(raw.closeErrKind, raw.closeErrMsg.toString()))
        return ok()
      if raw.closeState == csClosing:
        if flushFirst:
          raw.closeFlushRequested = true
        when compileOption("threads"):
          if getThreadId() == raw.closingTid or tlsInHookRaw(raw):
            return ok()
          while raw.closeState != csClosed:
            wait(raw.closeCond, raw.lock)
        if raw.closeHadErr:
          return err(cowErr(raw.closeErrKind, raw.closeErrMsg.toString()))
        return ok()
    # Transition csOpen -> csClosing under writeLock -> lock so any in-flight
    # writer holding writeLock (including unlocked osSync writers) finishes its
    # RAM commit and reserves its post-mutation hooks BEFORE csClosing is set
    # or onClose runs. Never wait on condvars while holding writeLock.
    var wonClose = false
    withLock raw.writeLock:
      withLock raw.lock:
        if raw.closeState == csOpen:
          raw.closeState = csClosing
          raw.closingOrClosed.store(true, moRelease)
          raw.closeFlushRequested = flushFirst
          when compileOption("threads"):
            raw.closingTid = getThreadId()
          wonClose = true
    if wonClose:
      break
  withLock raw.lock:
    let myDepth = tlsCountHookRaw(raw)
    while raw.activeHookCalls > myDepth:
      wait(raw.closeCond, raw.lock)

  if flushFirst:
    acquireWriteLockWaitSave(raw)
    block preFlushBlock:
      defer:
        release(raw.writeLock)
      var doPreFlush = false
      withLock raw.lock:
        doPreFlush = needsCloseFlush(raw)
      if doPreFlush:
        let fr = flushUnderWriteLock(raw, sync = true, outInfo = addr preFlushInfo)
        if fr.isErr:
          flushErr = fr.error
          hadFlushErr = true
      withLock raw.lock:
        if (preFlushInfo.didFlush and not raw.hooks.onFlush.isNil) or
            (preFlushInfo.didAutoSave and not raw.hooks.onSave.isNil):
          reservedPreHooks = reserveVolHookLocked(raw, allowDuringClosing = true)
        runOnClose = not raw.hooks.onClose.isNil
  else:
    withLock raw.lock:
      while raw.savingInProgress:
        wait(raw.saveCond, raw.lock)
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
  acquireWriteLockWaitSave(raw)
  block finalCloseBlock:
    defer:
      release(raw.writeLock)
    var doFinalFlush = false
    withLock raw.lock:
      doFinalFlush = (flushFirst or raw.closeFlushRequested) and needsCloseFlush(raw)
    if doFinalFlush:
      let fr = flushUnderWriteLock(raw, sync = true)
      if fr.isErr and not hadFlushErr:
        flushErr = fr.error
        hadFlushErr = true
    withLock raw.lock:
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
      maxKeys: v.raw.maxKeys,
      liveSnapshots: v.raw.liveSnapshotCount,
      pinnedScratch: v.raw.scratchSlots.len,
      pendingOps: v.raw.pendingOpCount,
      pendingBytes: int64(v.raw.pendingOpBuf.len),
      writtenFrameSeq: v.raw.writtenFrameSeq,
      durableFrameSeq: v.raw.syncedFrameSeq,
      walBaseSeq: v.raw.walBaseSeq,
      walBytes: v.raw.walSize,
      snapshotBytes: v.raw.snapSize,
      walSynced: v.raw.walSynced,
      walPoisoned: v.raw.walPoisoned,
      lineageId: v.raw.lineageId,
      cowCopies: v.raw.arena.cowCopies,
      inPlacePatches: v.raw.arena.inPlacePatches,
      reclaimedBlocks: v.raw.arena.reclaimedBlocks,
      bitRotDetected: v.raw.bitRotDetected,
      crashesSimulated: v.raw.crashesSimulated,
    )

# --- Core KV / Block Mutations (buffered unless `syncOnWrite = true`) --------

proc prepareSyncOnWriteFrameLocked(
    st: ptr VolumeState,
    opBuf: var CBuf,
    opCount: int,
    outFrame: var seq[byte],
    outOpsFlushed: var int,
    outNextSeq: var uint64,
): Result[void, CowError] {.gcsafe.} =
  if not st.trackWal:
    return err(cowErr(cowInvalidArg, "WAL tracking is disabled on this RAM volume"))
  if hasVolatileFramesLocked(st):
    return err(volatileFrameGap())
  if st.writtenFrameSeq >= high(uint64) - 1'u64:
    return err(cowErr(cowFull, "WAL sequence space exhausted"))
  outOpsFlushed = st.pendingOpCount + opCount
  outNextSeq = st.writtenFrameSeq + 1'u64
  let frameRes = buildWalFrameFromRawOps(
    outNextSeq,
    st.lineageId,
    outOpsFlushed,
    st.pendingOpBuf.data,
    st.pendingOpBuf.len,
    opBuf.asOpenArray(),
  )
  if frameRes.isErr:
    return err(frameRes.error)
  outFrame = frameRes.value
  ok()

proc finishSyncOnWriteMetaLocked(
    st: ptr VolumeState,
    frame: openArray[byte],
    opsFlushed: int,
    nextSeq: uint64,
    sync: bool,
    outFlush: var FlushHookInfo,
    outNeedAutoCompact: var bool,
) {.gcsafe.} =
  let frameOff = st.walSize
  st.walSize += int64(frame.len)
  markWalWrittenLocked(st, nextSeq, sync)
  recordWalFrameOffsetLocked(st, nextSeq, frameOff, frame)
  st.pendingOpBuf.clear()
  st.pendingOpCount = 0
  outFlush.didFlush = true
  outFlush.flushEv = VolumeFlushEvent(
    seqNo: nextSeq,
    opsFlushed: opsFlushed,
    frameBytes: int64(frame.len),
    walBytes: st.walSize,
    snapshotBytes: st.snapSize,
    synced: sync,
  )
  outNeedAutoCompact = shouldAutoCompactLocked(st)

proc persistSyncOnWriteLocked(
    st: ptr VolumeState,
    opBuf: var CBuf,
    opCount: int,
    sync: bool,
    outFlush: var FlushHookInfo,
    outNeedAutoCompact: var bool,
): Result[void, CowError] {.gcsafe.} =
  ## Persists `pendingOpBuf + opBuf` into one atomic CRC32 WAL frame BEFORE
  ## mutating live RAM (true WAL-before-RAM for `syncOnWrite = true` and
  ## `commit(flushNow = true)`). Caller holds `st.lock`.
  if not st.trackWal:
    return err(cowErr(cowInvalidArg, "WAL tracking is disabled on this RAM volume"))
  if hasVolatileFramesLocked(st):
    return err(volatileFrameGap())
  if st.writtenFrameSeq >= high(uint64) - 1'u64:
    return err(cowErr(cowFull, "WAL sequence space exhausted"))
  let opsFlushed = st.pendingOpCount + opCount
  let nextSeq = st.writtenFrameSeq + 1'u64
  let frameRes = buildWalFrameFromRawOps(
    nextSeq,
    st.lineageId,
    opsFlushed,
    st.pendingOpBuf.data,
    st.pendingOpBuf.len,
    opBuf.asOpenArray(),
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
  else:
    st.ramWal.addBytes(frame)
  st.walSize += int64(frame.len)
  markWalWrittenLocked(st, nextSeq, sync)
  recordWalFrameOffsetLocked(st, nextSeq, frameOff, frame)
  st.pendingOpBuf.clear()
  st.pendingOpCount = 0
  outFlush.didFlush = true
  outFlush.flushEv = VolumeFlushEvent(
    seqNo: nextSeq,
    opsFlushed: opsFlushed,
    frameBytes: int64(frame.len),
    walBytes: st.walSize,
    snapshotBytes: st.snapSize,
    synced: sync,
  )
  outNeedAutoCompact = shouldAutoCompactLocked(st)
  ok()

proc reservePostMutationHooksLocked(
    st: ptr VolumeState,
    needAutoCompact: bool,
    wantWrite: bool,
    didFlush: bool,
    allowDuringClosing = false,
): bool {.inline, gcsafe.} =
  let wantAny =
    wantWrite or
    (didFlush and not st.hooks.onFlush.isNil) or
    (needAutoCompact and (not st.hooks.onSave.isNil or not st.hooks.onFlush.isNil))
  if wantAny:
    return reserveVolHookLocked(st, allowDuringClosing = allowDuringClosing)
  false

proc hookDispatchAllowed(raw: ptr VolumeState): bool {.inline, gcsafe.} =
  withLock raw.lock:
    result = not raw.hooksClosingDone and not raw.closed

proc runPostMutationAutoCompactAndHooks(
    v: Volume,
    needAutoCompact: bool,
    reservedHooks: bool,
    wantWrite: bool,
    writeEv: VolumeWriteEvent,
    flushInfoInit: FlushHookInfo,
): Result[void, CowError] {.gcsafe.} =
  var flushInfo = flushInfoInit
  var hasPreFlush = false
  var preFlushEv: VolumeFlushEvent
  let raw = v.raw
  if reservedHooks:
    tlsPushHookRaw(raw)
    defer:
      finishVolHook(raw)
    var hr: Result[void, CowError] = ok()
    if wantWrite:
      hr = raw.hooks.onWrite(raw.hooks.ctx, v, writeEv)
    if flushInfo.didFlush and not raw.hooks.onFlush.isNil and hookDispatchAllowed(raw):
      raw.hooks.onFlush(raw.hooks.ctx, v, flushInfo.flushEv)
    if needAutoCompact and hookDispatchAllowed(raw):
      var saveInfo: SaveHookInfo
      let sr = saveNonBlocking(v, autoCompacted = true, outInfo = addr saveInfo)
      if sr.isErr:
        withLock raw.lock:
          raw.autoCompactFailedAtWalBytes = raw.walSize
      if saveInfo.didPreFlush:
        hasPreFlush = true
        preFlushEv = saveInfo.preFlushEv
      if saveInfo.didSave:
        flushInfo.didAutoSave = true
        flushInfo.saveEv = saveInfo.saveEv
    if hasPreFlush and not raw.hooks.onFlush.isNil and hookDispatchAllowed(raw):
      raw.hooks.onFlush(raw.hooks.ctx, v, preFlushEv)
    if flushInfo.didAutoSave and not raw.hooks.onSave.isNil and hookDispatchAllowed(raw):
      raw.hooks.onSave(raw.hooks.ctx, v, flushInfo.saveEv)
    if hr.isErr:
      return err(hr.error)
  elif needAutoCompact and hookDispatchAllowed(raw):
    let sr = saveNonBlocking(v, autoCompacted = true)
    if sr.isErr:
      withLock raw.lock:
        raw.autoCompactFailedAtWalBytes = raw.walSize
  ok()

proc canUnlockForQuotaLocked(st: ptr VolumeState, worstAlloc: uint64): bool {.inline, gcsafe.} =
  ## Returns `true` when `st.lock` can safely be released across disk `osSync`
  ## under `st.writeLock`: either `maxBytes == 0`, or even if concurrent
  ## snapshots/readers prevent every in-place patch and intermediate block free,
  ## `activeBytes() + worstAlloc <= maxBytes` guarantees Phase 3 cannot `ENOSPC`.
  st.dir.len > 0 and (
    st.arena.maxBytes == 0'u64 or
    (worstAlloc <= st.arena.maxBytes and st.arena.activeBytes() <= st.arena.maxBytes - worstAlloc)
  )

proc finishWriteHooksLocked(
    st: ptr VolumeState,
    kind: VolumeWriteKind,
    opCount: int,
    needAutoCompact: bool,
    didFlush: bool,
    wantWrite: var bool,
    writeEv: var VolumeWriteEvent,
    reservedHooks: var bool,
) {.inline, gcsafe.} =
  wantWrite = not st.hooks.onWrite.isNil
  if wantWrite:
    writeEv = makeWriteEventLocked(st, kind, opCount)
  reservedHooks = reservePostMutationHooksLocked(st, needAutoCompact, wantWrite, didFlush)

when compileOption("threads"):
  const
    GroupCommitMaxPayloadBytes = 16'u64 * 1024'u64 * 1024'u64
    GroupCommitMaxOps = 65536'u64

  type
    GroupSimBlock = ref object
      size: uint64
      owners: int
      base: ptr BlockHeader

    GroupDelRange = tuple[startKey: string, hasStop: bool, stopKey: string]

    GroupSimState = object
      used: uint64
      liveKeyCount: uint64
      walBytes64: uint64
      totalOpCount: uint64
      worstAlloc: uint64
      simulated: Table[string, GroupSimBlock]
      originals: Table[uint32, GroupSimBlock]
      deletedRanges: seq[GroupDelRange]
      mutatedKeys: Table[string, bool]
      mutatedDelRanges: seq[GroupDelRange]

  proc setReqErr(r: ptr GroupCommitReq, e: CowError) {.inline, gcsafe.} =
    r.hasErr = true
    r.errKind = e.kind
    freeCBytes(r.errMsg)
    r.errMsg = initCBytes(e.msg)

  proc takeReqErr(r: var GroupCommitReq): CowError {.inline, gcsafe.} =
    result = cowErr(r.errKind, r.errMsg.toString())
    freeCBytes(r.errMsg)

  proc reqKeyStr(r: ptr GroupCommitReq): string {.inline, gcsafe.} =
    if r.keyLen == 0:
      return ""
    result = newString(r.keyLen)
    copyMem(addr result[0], r.keyPtr, r.keyLen)

  proc addSatU64(acc: var uint64, n: uint64) {.inline, gcsafe.} =
    if n >= high(uint64) - acc:
      acc = high(uint64)
    else:
      acc += n

  proc putEncodedSize(keyLen, dataLen: int): Result[uint64, CowError] {.inline, gcsafe.} =
    if uint64(keyLen) > uint64(high(uint32)) or uint64(dataLen) > uint64(high(uint32)):
      return err(cowErr(cowFull, "WAL op exceeds 4GB limit"))
    let total = 9'u64 + uint64(keyLen) + uint64(dataLen)
    if total > WalMaxPayloadBytes:
      return err(cowErr(cowFull, "WAL op exceeds 4GB limit"))
    ok(total)

  proc delEncodedSize(keyLen: int): Result[uint64, CowError] {.inline, gcsafe.} =
    if uint64(keyLen) > uint64(high(uint32)):
      return err(cowErr(cowFull, "WAL op exceeds 4GB limit"))
    ok(5'u64 + uint64(keyLen))

  proc initGroupSim(st: ptr VolumeState): GroupSimState {.gcsafe.} =
    GroupSimState(
      used: st.arena.activeBytes(),
      liveKeyCount: uint64(st.entries.len),
      walBytes64: 4'u64 + uint64(st.pendingOpBuf.len),
      totalOpCount: uint64(st.pendingOpCount),
      worstAlloc: 0'u64,
      simulated: initTable[string, GroupSimBlock](),
      originals: initTable[uint32, GroupSimBlock](),
      deletedRanges: @[],
      mutatedKeys: initTable[string, bool](),
      mutatedDelRanges: @[],
    )

  proc cloneGroupSim(src: GroupSimState): GroupSimState {.gcsafe.} =
    result.used = src.used
    result.liveKeyCount = src.liveKeyCount
    result.walBytes64 = src.walBytes64
    result.totalOpCount = src.totalOpCount
    result.worstAlloc = src.worstAlloc
    result.deletedRanges = src.deletedRanges
    result.mutatedKeys = src.mutatedKeys
    result.mutatedDelRanges = src.mutatedDelRanges
    result.simulated = initTable[string, GroupSimBlock](max(4, src.simulated.len))
    result.originals = initTable[uint32, GroupSimBlock](max(4, src.originals.len))
    var ptrMap = initTable[uint, GroupSimBlock]()
    proc copyBlock(b: GroupSimBlock, pm: var Table[uint, GroupSimBlock]): GroupSimBlock =
      if b.isNil:
        return nil
      let key = cast[uint](b)
      if key in pm:
        return pm.getOrDefault(key)
      result = GroupSimBlock(size: b.size, owners: b.owners, base: b.base)
      pm[key] = result
    for slot, blk in src.originals.pairs:
      result.originals[slot] = copyBlock(blk, ptrMap)
    for k, blk in src.simulated.pairs:
      result.simulated[k] = copyBlock(blk, ptrMap)

  proc simCurrentEntry(
      sim: var GroupSimState, st: ptr VolumeState, k: string
  ): GroupSimBlock {.gcsafe.} =
    if k in sim.simulated:
      return sim.simulated.getOrDefault(k)
    for dr in sim.deletedRanges:
      if k >= dr.startKey and (not dr.hasStop or k < dr.stopKey):
        return nil
    var ent: LiveEntry
    var shared = false
    let quota = st.arena.maxBytes
    let found =
      if quota > 0'u64 and (st.liveSnapshotCount > 0 or st.activeRootPins > 0):
        st.entries.tryGetCow(k, ent, shared)
      else:
        st.entries.tryGet(k, ent)
    if not found:
      return nil
    result = sim.originals.getOrDefault(ent.slot)
    if result.isNil:
      let hdr = st.arena.slots[int(ent.slot)].hdr
      result = GroupSimBlock(size: uint64(ent.size), owners: int(hdr.logicalRefs), base: hdr)
      sim.originals[ent.slot] = result
    if shared:
      inc result.owners
    sim.simulated[k] = result

  proc simDropOwner(sim: var GroupSimState, old: GroupSimBlock) {.inline, gcsafe.} =
    if not old.isNil:
      dec old.owners
      if old.owners == 0:
        sim.used -= old.size

  proc simReplace(
      sim: var GroupSimState, st: ptr VolumeState, k: string, value: GroupSimBlock
  ): bool {.gcsafe.} =
    let quota = st.arena.maxBytes
    let keyQuota = st.maxKeys
    if quota > 0'u64 or keyQuota > 0'u64:
      let old = simCurrentEntry(sim, st, k)
      if keyQuota > 0'u64:
        if old.isNil and not value.isNil:
          if sim.liveKeyCount >= keyQuota:
            return false
          inc sim.liveKeyCount
        elif not old.isNil and value.isNil:
          dec sim.liveKeyCount
      if quota > 0'u64:
        simDropOwner(sim, old)
    sim.simulated[k] = value
    true

  proc simAllocate(
      sim: var GroupSimState, st: ptr VolumeState, k: string, size: uint64
  ): bool {.gcsafe.} =
    let quota = st.arena.maxBytes
    let keyQuota = st.maxKeys
    if keyQuota > 0'u64:
      if simCurrentEntry(sim, st, k).isNil and sim.liveKeyCount >= keyQuota:
        return false
    if quota > 0'u64:
      if size > quota or sim.used > quota - size:
        return false
      sim.used += size
    discard simReplace(sim, st, k, GroupSimBlock(size: size, owners: 1))
    true

  proc simValidateAndApplyOps(
      sim: var GroupSimState,
      st: ptr VolumeState,
      opsPtr: ptr UncheckedArray[WalOp],
      opsLen: int,
      allowSplit: bool,
      outNeedSplit: var bool,
      outAllocSizes: var seq[int64],
  ): Result[void, CowError] {.gcsafe.} =
    outNeedSplit = false
    outAllocSizes.setLen(opsLen)
    for i in 0 ..< opsLen:
      outAllocSizes[i] = -1'i64
    let quota = st.arena.maxBytes
    let keyQuota = st.maxKeys
    for i in 0 ..< opsLen:
      let op = addr opsPtr[i]
      let szRes = opEncodedSize(op[])
      if szRes.isErr:
        return err(szRes.error)
      if allowSplit and (
        sim.totalOpCount + 1'u64 > GroupCommitMaxOps or
        szRes.value > GroupCommitMaxPayloadBytes or
        sim.walBytes64 > GroupCommitMaxPayloadBytes - szRes.value
      ):
        outNeedSplit = true
        return ok()
      if sim.totalOpCount >= uint64(high(uint32)):
        if allowSplit:
          outNeedSplit = true
          return ok()
        return err(cowErr(cowFull, "batch op count exceeds uint32 limit"))
      if szRes.value > WalMaxPayloadBytes or sim.walBytes64 > WalMaxPayloadBytes - szRes.value:
        if allowSplit:
          outNeedSplit = true
          return ok()
        return err(cowErr(cowFull, "WAL frame payload exceeds maximum 4GB limit"))
      inc sim.totalOpCount
      sim.walBytes64 += szRes.value

      case op.kind
      of CowOpKind.Put:
        let need = uint64(op.data.len)
        if need > uint64(high(uint32)) or need + uint64(sizeof(BlockHeader)) > uint64(high(int)):
          return err(cowErr(cowFull, "block exceeds maximum 4GB size"))
        addSatU64(sim.worstAlloc, need)
        outAllocSizes[i] = int64(need)
        if not simAllocate(sim, st, op.key, need):
          return err(cowErr(cowFull, "volume full (ENOSPC)"))
        sim.mutatedKeys[op.key] = true
      of CowOpKind.Patch:
        if op.offset < 0'i64:
          return err(cowErr(cowInvalidArg, "negative patch offset"))
        if op.offset > int64(high(uint32)):
          return err(cowErr(cowFull, "patched block exceeds maximum 4GB size"))
        let cur = simCurrentEntry(sim, st, op.key)
        let baseLen = if cur.isNil: 0'u64 else: cur.size
        let endPos = uint64(op.offset) + uint64(op.data.len)
        let newLen = max(baseLen, endPos)
        if newLen > uint64(high(uint32)) or newLen + uint64(sizeof(BlockHeader)) > uint64(high(int)):
          return err(cowErr(cowFull, "patched block exceeds maximum 4GB size"))
        addSatU64(sim.worstAlloc, newLen)
        outAllocSizes[i] = int64(newLen)
        if not cur.isNil and not cur.base.isNil:
          let verified = verifyBlockLocked(st, cur.base)
          if verified.isErr:
            return err(verified.error)
        if not cur.isNil and cur.owners == 1 and newLen == cur.size and
            (cur.base.isNil or cur.base.readerRefs == 0):
          cur.base = nil
        elif not simAllocate(sim, st, op.key, newLen):
          return err(cowErr(cowFull, "volume full (ENOSPC)"))
        sim.mutatedKeys[op.key] = true
      of CowOpKind.Clone:
        let src = simCurrentEntry(sim, st, op.key)
        if src.isNil:
          return err(cowErr(cowNotFound, "source key not found"))
        let dstK = cowString(op.data)
        if keyQuota > 0'u64 and simCurrentEntry(sim, st, dstK).isNil and sim.liveKeyCount >= keyQuota:
          return err(cowErr(cowFull, "volume maxKeys quota exceeded (ENOSPC)"))
        inc src.owners
        discard simReplace(sim, st, dstK, src)
        sim.mutatedKeys[dstK] = true
      of CowOpKind.Del:
        discard simReplace(sim, st, op.key, nil)
        sim.mutatedKeys[op.key] = true
      of CowOpKind.DelRange:
        let hasStop = op.offset != 0'i64
        let stopKey = if hasStop: cowString(op.data) else: ""
        if quota > 0'u64 or keyQuota > 0'u64:
          var cur = initBorrowedCursor(st.entries.rootNode)
          discard cur.seek(op.key)
          while cur.valid:
            let k = cur.key()
            if hasStop and k >= stopKey:
              break
            discard simCurrentEntry(sim, st, k)
            discard cur.next()
        else:
          sim.deletedRanges.add((op.key, hasStop, stopKey))
        for k, entry in sim.simulated.mpairs:
          if k >= op.key and (not hasStop or k < stopKey):
            if not entry.isNil and keyQuota > 0'u64:
              dec sim.liveKeyCount
            if quota > 0'u64:
              simDropOwner(sim, entry)
            entry = nil
        sim.mutatedDelRanges.add((op.key, hasStop, stopKey))
    ok()

  proc checkTxReadSetInGroupLocked(
      st: ptr VolumeState,
      sim: GroupSimState,
      txSnap: SnapId,
      readSet: ptr Table[string, TxReadEntry],
  ): Result[void, CowError] {.gcsafe.} =
    let sd = findSnapLocked(st, txSnap.slot, txSnap.snap)
    if sd.isNil or sd.releasedByUser:
      return err(cowErr(cowVersionMismatch, "transaction snapshot invalidated before commit"))
    for k, expected in readSet[].pairs:
      if k in sim.mutatedKeys:
        return err(cowErr(cowVersionMismatch, "transaction conflict on key `" & k & "`"))
      if expected.existed:
        for dr in sim.mutatedDelRanges:
          if k >= dr.startKey and (not dr.hasStop or k < dr.stopKey):
            return err(cowErr(cowVersionMismatch, "transaction conflict on key `" & k & "`"))
      var liveEnt: LiveEntry
      let liveExisted = st.entries.tryGet(k, liveEnt)
      if not readEntryStillLive(expected, liveExisted, liveEnt):
        return err(cowErr(cowVersionMismatch, "transaction conflict on key `" & k & "`"))
    ok()

  proc appendReqOpsToBuf(b: var CBuf, r: ptr GroupCommitReq) {.gcsafe.} =
    case r.kind
    of gckPut:
      let k = reqKeyStr(r)
      if r.dataLen > 0:
        appendRawPutOp(b, k, toOpenArray(r.dataPtr, 0, r.dataLen - 1))
      else:
        appendRawPutOp(b, k, [])
    of gckDel:
      appendRawDelOp(b, reqKeyStr(r))
    of gckBatch, gckTx:
      for i in 0 ..< r.opsLen:
        appendEncodedOp(b, r.opsPtr[i])
    of gckFlush:
      discard

  proc applyAcceptedGroupRamLocked(
      raw: ptr VolumeState,
      head: ptr GroupCommitReq,
      splitReq: ptr GroupCommitReq,
      staged: var seq[ReservedBlock],
      syncNextSeq: uint64,
      needAutoCompact: bool,
      didFlush: bool,
      outLeaderWantWrite: var bool,
      outLeaderWriteEv: var VolumeWriteEvent,
      outLeaderReservedHooks: var bool,
  ) {.gcsafe.} =
    let hasOnWrite = not raw.hooks.onWrite.isNil
    var cur = head
    while cur != splitReq:
      if cur.accepted:
        var wKind = VolumeWriteKind.Commit
        var wOps = 1
        case cur.kind
        of gckPut:
          wKind = VolumeWriteKind.Put
          wOps = 1
          let k = reqKeyStr(cur)
          let hRes =
            if cur.dataLen > 0:
              raw.arena.allocBlock(
                toOpenArray(cur.dataPtr, 0, cur.dataLen - 1), stagedAt(staged, cur.stagedOff)
              )
            else:
              raw.arena.allocBlock([], stagedAt(staged, cur.stagedOff))
          if hRes.isErr:
            setReqErr(cur, hRes.error)
          else:
            let h = hRes.value
            var curOld: LiveEntry
            let curExisted = raw.entries.tryGet(k, curOld)
            let ver = if curExisted: curOld.version + 1'u64 else: 1'u64
            var replacedEnt: LiveEntry
            let didReplace = raw.entries.putCow(
              k,
              LiveEntry(
                slot: h.slot, gen: h.gen, version: ver, size: h.len,
                bindSeq: takeBindSeq(addr raw.nextBindSeq),
              ),
              replacedEnt,
              addr raw.arena,
              arenaRetainEntry,
              arenaReleaseEntry,
            )
            if didReplace:
              raw.arena.releaseSlot(replacedEnt.slot)
            cur.outHandle = h
            cur.outExisted = curExisted
        of gckDel:
          wKind = VolumeWriteKind.Del
          wOps = 1
          let k = reqKeyStr(cur)
          var oldEnt: LiveEntry
          let existed = raw.entries.delCow(
            k, oldEnt, addr raw.arena, arenaRetainEntry, arenaReleaseEntry
          )
          if existed:
            raw.arena.releaseSlot(oldEnt.slot)
          cur.outExisted = existed
        of gckBatch:
          wKind = VolumeWriteKind.Commit
          wOps = cur.opsLen
          for i in 0 ..< cur.opsLen:
            let r = applyOpLocked(raw, cur.opsPtr[i], stagedAt(staged, cur.stagedOff + i))
            if r.isErr:
              setReqErr(cur, r.error)
              break
        of gckTx:
          wKind = VolumeWriteKind.Commit
          wOps = cur.opsLen
          for i in 0 ..< cur.opsLen:
            let r = applyOpLocked(raw, cur.opsPtr[i], stagedAt(staged, cur.stagedOff + i))
            if r.isErr:
              setReqErr(cur, r.error)
              break
          let curSd = findSnapLocked(raw, cur.txSnap.slot, cur.txSnap.snap)
          if not curSd.isNil:
            curSd.releasedByUser = true
            reclaimSnapshotIfUnusedLocked(raw, cur.txSnap.slot, cur.txSnap.snap)
          cur.txSnapReclaimed = true
        of gckFlush:
          discard

        if not cur.hasErr and hasOnWrite:
          let ev = makeWriteEventLocked(raw, wKind, wOps)
          if cur == head:
            outLeaderWantWrite = true
            outLeaderWriteEv = ev
          else:
            cur.writeEv = ev
            cur.reservedWriteHook = reserveVolHookLocked(raw, allowDuringClosing = false)
      elif not cur.hasErr and not cur.noOp and
          (cur.kind == gckFlush or (cur.kind == gckBatch and cur.opsLen == 0)):
        cur.outSeq = syncNextSeq
      cur = cur.next

    outLeaderReservedHooks = reservePostMutationHooksLocked(
      raw, needAutoCompact, outLeaderWantWrite, didFlush, allowDuringClosing = false
    )

  proc failAcceptedGroupReqs(head, splitReq: ptr GroupCommitReq, e: CowError) {.gcsafe.} =
    ## Fails every accepted mutating request and every request whose result
    ## depended on them. Flush requests keep their state.
    var cur = head
    while cur != splitReq:
      if cur.accepted:
        cur.accepted = false
        setReqErr(cur, e)
      elif cur.dependedOnBatch:
        cur.noOp = false
        setReqErr(cur, e)
      cur = cur.next

  proc failPendingGroupReqs(
      head, splitReq: ptr GroupCommitReq, e: CowError, includeMutating: bool
  ) {.gcsafe.} =
    var cur = head
    while cur != splitReq:
      if includeMutating and cur.dependedOnBatch:
        setReqErr(cur, e)
      elif not cur.hasErr and not cur.noOp:
        if cur.accepted and includeMutating:
          setReqErr(cur, e)
        elif cur.kind == gckFlush or (cur.kind == gckBatch and cur.opsLen == 0):
          setReqErr(cur, e)
      cur = cur.next

  proc executeGroupCommitBatch(
      v: Volume,
      head: ptr GroupCommitReq,
      outSplit: var ptr GroupCommitReq,
      outLeaderNeedAutoCompact: var bool,
      outLeaderReservedHooks: var bool,
      outLeaderWantWrite: var bool,
      outLeaderWriteEv: var VolumeWriteEvent,
      outLeaderFlushInfo: var FlushHookInfo,
  ) {.gcsafe.} =
    let raw = v.raw
    outSplit = nil
    outLeaderNeedAutoCompact = false
    outLeaderReservedHooks = false
    outLeaderWantWrite = false
    withLock raw.writeLock:
      var doEmptyFlush = false
      var emptyFlushFromClosingHook = false
      var needUnlockedSync = false
      var syncFrame: seq[byte]
      var syncOpsFlushed = 0
      var syncNextSeq = 0'u64
      # Leader-local block reservations for the accepted requests, in order.
      var allocSizes: seq[int64]
      var staged: seq[ReservedBlock]
      defer: freeStaged(staged)

      withLock raw.lock:
        if raw.closed:
          let ce = cowErr(cowClosed, "volume is closed")
          var cur = head
          while not cur.isNil:
            setReqErr(cur, ce)
            cur = cur.next
          return
        if not raw.trackWal:
          let ie = cowErr(cowInvalidArg, "WAL tracking is disabled on this RAM volume")
          var cur = head
          while not cur.isNil:
            setReqErr(cur, ie)
            cur = cur.next
          return
        if hasVolatileFramesLocked(raw):
          let ve = volatileFrameGap()
          var cur = head
          while not cur.isNil:
            setReqErr(cur, ve)
            cur = cur.next
          return

        let closing = raw.closeState != csOpen
        if raw.walPoisoned:
          let pe = walRecoveryError()
          let ce = cowErr(cowClosed, "volume is closed")
          var cur = head
          while not cur.isNil:
            if closing and not (cur.kind == gckFlush and cur.allowDuringClosing):
              setReqErr(cur, ce)
            elif cur.kind == gckDel:
              let k = reqKeyStr(cur)
              if k notin raw.entries:
                cur.noOp = true
                cur.outExisted = false
              else:
                setReqErr(cur, pe)
            else:
              setReqErr(cur, pe)
            cur = cur.next
          return
        var needsSim = raw.arena.maxBytes > 0'u64 or raw.maxKeys > 0'u64
        if not needsSim:
          var scan = head
          while not scan.isNil:
            if not closing or scan.kind == gckFlush:
              case scan.kind
              of gckDel, gckTx:
                needsSim = true
                break
              of gckBatch:
                for i in 0 ..< scan.opsLen:
                  if scan.opsPtr[i].kind in {CowOpKind.Patch, CowOpKind.Clone}:
                    needsSim = true
                    break
                if needsSim:
                  break
              of gckPut, gckFlush:
                discard
            scan = scan.next

        var groupOpBuf: CBuf
        defer: groupOpBuf.freeBuf()
        var acceptedOpCount = 0
        var acceptedMutating = 0
        var hasFlushReq = false
        var hasClosingHookFlush = false
        var totalWorstAlloc = 0'u64

        if not needsSim:
          # Zero-alloc fast path: maxBytes == 0, maxKeys == 0, no Del/Tx/Patch/Clone.
          var walBytes64 = 4'u64 + uint64(raw.pendingOpBuf.len)
          var totalOpCount = uint64(raw.pendingOpCount)
          var cur = head
          while not cur.isNil:
            if closing and not (cur.kind == gckFlush and cur.allowDuringClosing):
              setReqErr(cur, cowErr(cowClosed, "volume is closed"))
              cur = cur.next
              continue
            case cur.kind
            of gckFlush:
              hasFlushReq = true
              if cur.allowDuringClosing:
                hasClosingHookFlush = true
            of gckPut:
              let need = uint64(cur.dataLen)
              if need > uint64(high(uint32)) or need + uint64(sizeof(BlockHeader)) > uint64(high(int)):
                setReqErr(cur, cowErr(cowFull, "block exceeds maximum 4GB size"))
                cur = cur.next
                continue
              let szRes = putEncodedSize(cur.keyLen, cur.dataLen)
              if szRes.isErr:
                setReqErr(cur, szRes.error)
                cur = cur.next
                continue
              let allowSplit = acceptedMutating > 0
              if allowSplit and (
                totalOpCount + 1'u64 > GroupCommitMaxOps or
                szRes.value > GroupCommitMaxPayloadBytes or
                walBytes64 > GroupCommitMaxPayloadBytes - szRes.value
              ):
                outSplit = cur
                break
              if totalOpCount >= uint64(high(uint32)):
                if allowSplit:
                  outSplit = cur
                  break
                setReqErr(cur, cowErr(cowFull, "batch op count exceeds uint32 limit"))
                cur = cur.next
                continue
              if szRes.value > WalMaxPayloadBytes or walBytes64 > WalMaxPayloadBytes - szRes.value:
                if allowSplit:
                  outSplit = cur
                  break
                setReqErr(cur, cowErr(cowFull, "WAL frame payload exceeds maximum 4GB limit"))
                cur = cur.next
                continue
              inc totalOpCount
              walBytes64 += szRes.value
              addSatU64(totalWorstAlloc, need)
              appendReqOpsToBuf(groupOpBuf, cur)
              cur.stagedOff = allocSizes.len
              allocSizes.add(int64(need))
              inc acceptedOpCount
              inc acceptedMutating
              cur.accepted = true
            of gckBatch:
              if cur.opsLen == 0:
                hasFlushReq = true
              elif cur.checkEpoch and raw.stateEpoch != cur.expectEpoch:
                setReqErr(cur, replacedStateError())
              else:
                var bOps = totalOpCount
                var bWal = walBytes64
                var bWorst = 0'u64
                var bErr: CowError
                var hasBErr = false
                var needSplit = false
                let allowSplit = acceptedMutating > 0
                for i in 0 ..< cur.opsLen:
                  let op = addr cur.opsPtr[i]
                  let szRes = opEncodedSize(op[])
                  if szRes.isErr:
                    bErr = szRes.error
                    hasBErr = true
                    break
                  if allowSplit and (
                    bOps + 1'u64 > GroupCommitMaxOps or
                    szRes.value > GroupCommitMaxPayloadBytes or
                    bWal > GroupCommitMaxPayloadBytes - szRes.value
                  ):
                    needSplit = true
                    break
                  if bOps >= uint64(high(uint32)):
                    if allowSplit:
                      needSplit = true
                      break
                    bErr = cowErr(cowFull, "batch op count exceeds uint32 limit")
                    hasBErr = true
                    break
                  if szRes.value > WalMaxPayloadBytes or bWal > WalMaxPayloadBytes - szRes.value:
                    if allowSplit:
                      needSplit = true
                      break
                    bErr = cowErr(cowFull, "WAL frame payload exceeds maximum 4GB limit")
                    hasBErr = true
                    break
                  inc bOps
                  bWal += szRes.value
                  if op.kind == CowOpKind.Put:
                    let need = uint64(op.data.len)
                    if need > uint64(high(uint32)) or need + uint64(sizeof(BlockHeader)) > uint64(high(int)):
                      bErr = cowErr(cowFull, "block exceeds maximum 4GB size")
                      hasBErr = true
                      break
                    addSatU64(bWorst, need)
                if needSplit:
                  outSplit = cur
                  break
                if hasBErr:
                  setReqErr(cur, bErr)
                else:
                  totalOpCount = bOps
                  walBytes64 = bWal
                  addSatU64(totalWorstAlloc, bWorst)
                  appendReqOpsToBuf(groupOpBuf, cur)
                  cur.stagedOff = allocSizes.len
                  for i in 0 ..< cur.opsLen:
                    allocSizes.add(
                      if cur.opsPtr[i].kind == CowOpKind.Put: int64(cur.opsPtr[i].data.len)
                      else: -1'i64
                    )
                  acceptedOpCount += cur.opsLen
                  inc acceptedMutating
                  cur.accepted = true
            of gckDel, gckTx:
              discard
            cur = cur.next
        else:
          var sim = initGroupSim(raw)
          var cur = head
          while not cur.isNil:
            if closing and not (cur.kind == gckFlush and cur.allowDuringClosing):
              setReqErr(cur, cowErr(cowClosed, "volume is closed"))
              cur = cur.next
              continue
            let allowSplit = acceptedMutating > 0
            case cur.kind
            of gckFlush:
              hasFlushReq = true
              if cur.allowDuringClosing:
                hasClosingHookFlush = true
            of gckPut:
              let need = uint64(cur.dataLen)
              if need > uint64(high(uint32)) or need + uint64(sizeof(BlockHeader)) > uint64(high(int)):
                setReqErr(cur, cowErr(cowFull, "block exceeds maximum 4GB size"))
                cur = cur.next
                continue
              let szRes = putEncodedSize(cur.keyLen, cur.dataLen)
              if szRes.isErr:
                setReqErr(cur, szRes.error)
                cur = cur.next
                continue
              if allowSplit and (
                sim.totalOpCount + 1'u64 > GroupCommitMaxOps or
                szRes.value > GroupCommitMaxPayloadBytes or
                sim.walBytes64 > GroupCommitMaxPayloadBytes - szRes.value
              ):
                outSplit = cur
                break
              if sim.totalOpCount >= uint64(high(uint32)):
                if allowSplit:
                  outSplit = cur
                  break
                setReqErr(cur, cowErr(cowFull, "batch op count exceeds uint32 limit"))
                cur = cur.next
                continue
              if szRes.value > WalMaxPayloadBytes or sim.walBytes64 > WalMaxPayloadBytes - szRes.value:
                if allowSplit:
                  outSplit = cur
                  break
                setReqErr(cur, cowErr(cowFull, "WAL frame payload exceeds maximum 4GB limit"))
                cur = cur.next
                continue
              let k = reqKeyStr(cur)
              if raw.maxKeys > 0'u64 and simCurrentEntry(sim, raw, k).isNil and sim.liveKeyCount >= raw.maxKeys:
                setReqErr(cur, cowErr(cowFull, "volume maxKeys quota exceeded (ENOSPC)"))
                if acceptedMutating > 0:
                  cur.dependedOnBatch = true
                cur = cur.next
                continue
              if raw.arena.maxBytes > 0'u64 and (need > raw.arena.maxBytes or sim.used > raw.arena.maxBytes - need):
                setReqErr(cur, cowErr(cowFull, "volume full (ENOSPC)"))
                if acceptedMutating > 0:
                  cur.dependedOnBatch = true
                cur = cur.next
                continue
              discard simAllocate(sim, raw, k, need)
              sim.mutatedKeys[k] = true
              inc sim.totalOpCount
              sim.walBytes64 += szRes.value
              addSatU64(sim.worstAlloc, need)
              appendReqOpsToBuf(groupOpBuf, cur)
              cur.stagedOff = allocSizes.len
              allocSizes.add(int64(need))
              inc acceptedOpCount
              inc acceptedMutating
              cur.accepted = true
            of gckDel:
              let k = reqKeyStr(cur)
              if simCurrentEntry(sim, raw, k).isNil:
                cur.noOp = true
                cur.outExisted = false
                if k in raw.entries:
                  cur.dependedOnBatch = true
                cur = cur.next
                continue
              let szRes = delEncodedSize(cur.keyLen)
              if szRes.isErr:
                setReqErr(cur, szRes.error)
                cur = cur.next
                continue
              if allowSplit and (
                sim.totalOpCount + 1'u64 > GroupCommitMaxOps or
                szRes.value > GroupCommitMaxPayloadBytes or
                sim.walBytes64 > GroupCommitMaxPayloadBytes - szRes.value
              ):
                outSplit = cur
                break
              if sim.totalOpCount >= uint64(high(uint32)):
                if allowSplit:
                  outSplit = cur
                  break
                setReqErr(cur, cowErr(cowFull, "batch op count exceeds uint32 limit"))
                cur = cur.next
                continue
              if szRes.value > WalMaxPayloadBytes or sim.walBytes64 > WalMaxPayloadBytes - szRes.value:
                if allowSplit:
                  outSplit = cur
                  break
                setReqErr(cur, cowErr(cowFull, "WAL frame payload exceeds maximum 4GB limit"))
                cur = cur.next
                continue
              discard simReplace(sim, raw, k, nil)
              sim.mutatedKeys[k] = true
              inc sim.totalOpCount
              sim.walBytes64 += szRes.value
              appendReqOpsToBuf(groupOpBuf, cur)
              inc acceptedOpCount
              inc acceptedMutating
              cur.accepted = true
            of gckBatch, gckTx:
              if cur.kind == gckBatch and cur.opsLen == 0:
                hasFlushReq = true
                cur = cur.next
                continue
              if cur.kind == gckTx:
                let txCheck = checkTxReadSetInGroupLocked(raw, sim, cur.txSnap, cur.txReadSet)
                if txCheck.isErr:
                  setReqErr(cur, txCheck.error)
                  if acceptedMutating > 0:
                    cur.dependedOnBatch = true
                  cur = cur.next
                  continue
              if cur.checkEpoch and raw.stateEpoch != cur.expectEpoch:
                setReqErr(cur, replacedStateError())
                cur = cur.next
                continue
              var trial = cloneGroupSim(sim)
              var needSplit = false
              var reqSizes: seq[int64]
              let vr = simValidateAndApplyOps(
                trial, raw, cur.opsPtr, cur.opsLen, allowSplit = allowSplit,
                outNeedSplit = needSplit, outAllocSizes = reqSizes,
              )
              if needSplit:
                outSplit = cur
                break
              if vr.isErr:
                setReqErr(cur, vr.error)
                if acceptedMutating > 0 and vr.error.kind in {cowFull, cowNotFound, cowVersionMismatch}:
                  cur.dependedOnBatch = true
              else:
                sim = move(trial)
                cur.stagedOff = allocSizes.len
                allocSizes.add(reqSizes)
                appendReqOpsToBuf(groupOpBuf, cur)
                acceptedOpCount += cur.opsLen
                inc acceptedMutating
                cur.accepted = true
            cur = cur.next
          totalWorstAlloc = sim.worstAlloc

        var stageFailed = false
        if acceptedMutating > 0:
          # Reserve every new value block BEFORE the WAL write, so the RAM
          # apply after a durable frame cannot fail on block allocation.
          let sr = stageOpAllocs(allocSizes, staged)
          if sr.isErr:
            failAcceptedGroupReqs(head, outSplit, sr.error)
            stageFailed = true
        if acceptedMutating == 0 or stageFailed:
          if not hasFlushReq:
            return
          doEmptyFlush = true
          emptyFlushFromClosingHook = hasClosingHookFlush
        else:
          if canUnlockForQuotaLocked(raw, totalWorstAlloc):
            let prep = prepareSyncOnWriteFrameLocked(
              raw, groupOpBuf, acceptedOpCount, syncFrame, syncOpsFlushed, syncNextSeq
            )
            if prep.isErr:
              failPendingGroupReqs(head, outSplit, prep.error, includeMutating = true)
              return
            needUnlockedSync = true
          else:
            let pr = persistSyncOnWriteLocked(
              raw, groupOpBuf, acceptedOpCount, sync = true, outLeaderFlushInfo, outLeaderNeedAutoCompact
            )
            if pr.isErr:
              failPendingGroupReqs(head, outSplit, pr.error, includeMutating = true)
              return
            applyAcceptedGroupRamLocked(
              raw, head, outSplit, staged, raw.writtenFrameSeq,
              outLeaderNeedAutoCompact, outLeaderFlushInfo.didFlush,
              outLeaderWantWrite, outLeaderWriteEv, outLeaderReservedHooks,
            )
            return

      if doEmptyFlush:
        let fr = flushUnderWriteLock(
          raw, sync = true, allowAutoCompact = true,
          outInfo = addr outLeaderFlushInfo,
          outNeedAutoCompact = addr outLeaderNeedAutoCompact,
          allowClosingFromHook = emptyFlushFromClosingHook,
        )
        if fr.isErr:
          failPendingGroupReqs(head, outSplit, fr.error, includeMutating = false)
        else:
          var cur = head
          while cur != outSplit:
            if not cur.hasErr and not cur.noOp and
                (cur.kind == gckFlush or (cur.kind == gckBatch and cur.opsLen == 0)):
              cur.outSeq = fr.value
            cur = cur.next
        withLock raw.lock:
          outLeaderReservedHooks = reservePostMutationHooksLocked(
            raw, outLeaderNeedAutoCompact, false, outLeaderFlushInfo.didFlush,
            allowDuringClosing = emptyFlushFromClosingHook,
          )
      elif needUnlockedSync:
        let a = appendWalFrameDiskUnderWriteLock(raw, syncFrame, sync = true)
        if a.isErr:
          failPendingGroupReqs(head, outSplit, a.error, includeMutating = true)
          return
        withLock raw.lock:
          finishSyncOnWriteMetaLocked(
            raw, syncFrame, syncOpsFlushed, syncNextSeq, sync = true,
            outLeaderFlushInfo, outLeaderNeedAutoCompact,
          )
          applyAcceptedGroupRamLocked(
            raw, head, outSplit, staged, syncNextSeq,
            outLeaderNeedAutoCompact, outLeaderFlushInfo.didFlush,
            outLeaderWantWrite, outLeaderWriteEv, outLeaderReservedHooks,
          )

  proc submitGroupCommit(v: Volume, req: var GroupCommitReq): Result[void, CowError] {.gcsafe.} =
    let raw = v.raw
    retainVolumeRef(raw)
    defer:
      dropVolumeRef(raw)
    var isLeader = false
    var batchHead: ptr GroupCommitReq = nil
    withLock raw.gcLock:
      req.next = nil
      if raw.gcTail.isNil:
        raw.gcHead = addr req
        raw.gcTail = addr req
      else:
        raw.gcTail.next = addr req
        raw.gcTail = addr req
      while not req.done and (raw.gcLeaderActive or raw.gcHead != addr req):
        wait(raw.gcCond, raw.gcLock)
      if not req.done:
        raw.gcLeaderActive = true
        isLeader = true
        let wantCoalesce =
          raw.gcHead == raw.gcTail and
          raw.gcPrevBatchSize > 1 and
          not raw.closingOrClosed.load(moAcquire)
        if not wantCoalesce:
          batchHead = raw.gcHead
          raw.gcHead = nil
          raw.gcTail = nil

    if isLeader and batchHead.isNil:
      # Previous batch had >1 concurrent writers; briefly yield outside gcLock
      # so just-woken peers can enqueue before we pop the batch (prevents 1/(N-1)
      # ping-pong convoys while adding 0 ns to single-thread or already-batched calls).
      osCoalesceYield()
      withLock raw.gcLock:
        batchHead = raw.gcHead
        raw.gcHead = nil
        raw.gcTail = nil

    if isLeader:
      var splitReq: ptr GroupCommitReq = nil
      var needAutoCompact = false
      var reservedHooks = false
      var wantWrite = false
      var writeEv: VolumeWriteEvent
      var flushInfo: FlushHookInfo
      executeGroupCommitBatch(
        v, batchHead, splitReq, needAutoCompact, reservedHooks, wantWrite, writeEv, flushInfo
      )
      withLock raw.gcLock:
        if not splitReq.isNil:
          var splitTail = splitReq
          while not splitTail.next.isNil:
            splitTail = splitTail.next
          splitTail.next = raw.gcHead
          raw.gcHead = splitReq
          if raw.gcTail.isNil:
            raw.gcTail = splitTail
        var batchCount = 0
        var cur = batchHead
        while cur != splitReq:
          let nxt = cur.next
          cur.next = nil
          cur.done = true
          inc batchCount
          cur = nxt
        raw.gcPrevBatchSize = batchCount
        raw.gcLeaderActive = false
        broadcast(raw.gcCond)
      let hr = runPostMutationAutoCompactAndHooks(
        v, needAutoCompact, reservedHooks, wantWrite, writeEv, flushInfo
      )
      if req.hasErr:
        return err(takeReqErr(req))
      if hr.isErr:
        return err(hr.error)
      return ok()

    if req.reservedWriteHook:
      let hr = fireWriteHookReserved(v, req.writeEv)
      if req.hasErr:
        return err(takeReqErr(req))
      if hr.isErr:
        return err(hr.error)
    if req.hasErr:
      return err(takeReqErr(req))
    ok()

  when defined(cowFaultHooks):
    proc groupCommitQueueLen*(v: Volume): int {.gcsafe.} =
      ## Test-only (`-d:cowFaultHooks`) helper returning the exact number of
      ## callers currently queued in `gcHead` awaiting the next group commit.
      if v.raw.isNil:
        return 0
      withLock v.raw.gcLock:
        var cur = v.raw.gcHead
        while not cur.isNil:
          inc result
          cur = cur.next

proc putEx*(
    v: Volume, key: string, data: openArray[byte]
): Result[tuple[handle: BlockRef, replaced: bool], CowError] =
  ## Stores `data` under binary `key`, returning both the new `BlockRef` and
  ## whether an existing key was overwritten (`replaced`).
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  if v.raw.readOnly:
    return err(volReadOnlyErr())
  if uint64(key.len) > uint64(high(uint32)):
    return err(cowErr(cowFull, "key exceeds 4GB limit"))
  when compileOption("threads"):
    if v.raw.dir.len > 0 and v.raw.syncOnWrite:
      var req = GroupCommitReq(
        kind: gckPut,
        keyPtr: if key.len > 0: cast[ptr UncheckedArray[char]](unsafeAddr key[0]) else: nil,
        keyLen: key.len,
        dataPtr: if data.len > 0: cast[ptr UncheckedArray[byte]](unsafeAddr data[0]) else: nil,
        dataLen: data.len,
      )
      let r = submitGroupCommit(v, req)
      if r.isErr:
        return err(r.error)
      return ok((req.outHandle, req.outExisted))
  var outHandle: BlockRef
  var outExisted = false
  var writeEv: VolumeWriteEvent
  var flushInfo: FlushHookInfo
  var needAutoCompact = false
  var wantWrite = false
  var reservedHooks = false
  var reserved: ReservedBlock
  defer: freeReserved(reserved)
  withLock v.raw.writeLock:
    var needUnlockedSync = false
    var syncFrame: seq[byte]
    var syncOpsFlushed = 0
    var syncNextSeq = 0'u64
    template applyRamLocked(appendPending: bool) =
      let hRes = v.raw.arena.allocBlock(data, addr reserved)
      if hRes.isErr:
        return err(hRes.error)
      let h = hRes.value
      var curOld: LiveEntry
      let curExisted = v.raw.entries.tryGet(key, curOld)
      let ver = if curExisted: curOld.version + 1'u64 else: 1'u64
      var replacedEnt: LiveEntry
      let didReplace = v.raw.entries.putCow(
        key,
        LiveEntry(
          slot: h.slot, gen: h.gen, version: ver, size: h.len,
          bindSeq: takeBindSeq(addr v.raw.nextBindSeq),
        ),
        replacedEnt,
        addr v.raw.arena,
        arenaRetainEntry,
        arenaReleaseEntry,
      )
      if didReplace:
        v.raw.arena.releaseSlot(replacedEnt.slot)
      if appendPending and v.raw.trackWal:
        appendRawPutOp(v.raw.pendingOpBuf, key, data)
        inc v.raw.pendingOpCount
      outHandle = h
      outExisted = curExisted
      finishWriteHooksLocked(
        v.raw, VolumeWriteKind.Put, 1, needAutoCompact, flushInfo.didFlush,
        wantWrite, writeEv, reservedHooks,
      )

    withLock v.raw.lock:
      if v.raw.closeState != csOpen:
        return err(cowErr(cowClosed, "volume is closed"))
      var oldEnt: LiveEntry
      let existed = v.raw.entries.tryGet(key, oldEnt)
      if not existed and v.raw.maxKeys > 0'u64 and uint64(v.raw.entries.len) >= v.raw.maxKeys:
        return err(cowErr(cowFull, "volume maxKeys quota exceeded (ENOSPC)"))
      if v.raw.syncOnWrite:
        let need = uint64(data.len)
        if need > uint64(high(uint32)) or need + uint64(sizeof(BlockHeader)) > uint64(high(int)):
          return err(cowErr(cowFull, "block exceeds maximum 4GB size"))
        if v.raw.arena.maxBytes > 0'u64 and
            (need > v.raw.arena.maxBytes or v.raw.arena.activeBytes() > v.raw.arena.maxBytes - need):
          return err(cowErr(cowFull, "volume full (ENOSPC)"))
        # Reserve the value block BEFORE the WAL write.
        let rr = reserveBlock(need)
        if rr.isErr:
          return err(rr.error)
        reserved = rr.value
        var opBuf: CBuf
        defer: opBuf.freeBuf()
        appendRawPutOp(opBuf, key, data)
        if canUnlockForQuotaLocked(v.raw, need):
          let prep = prepareSyncOnWriteFrameLocked(
            v.raw, opBuf, 1, syncFrame, syncOpsFlushed, syncNextSeq
          )
          if prep.isErr:
            return err(prep.error)
          needUnlockedSync = true
        else:
          let pr = persistSyncOnWriteLocked(v.raw, opBuf, 1, sync = true, flushInfo, needAutoCompact)
          if pr.isErr:
            return err(pr.error)
      if not needUnlockedSync:
        applyRamLocked(appendPending = not v.raw.syncOnWrite)
    if needUnlockedSync:
      let a = appendWalFrameDiskUnderWriteLock(v.raw, syncFrame, sync = true)
      if a.isErr:
        return err(a.error)
      withLock v.raw.lock:
        finishSyncOnWriteMetaLocked(
          v.raw, syncFrame, syncOpsFlushed, syncNextSeq, sync = true, flushInfo, needAutoCompact
        )
        applyRamLocked(appendPending = false)
  let hr = runPostMutationAutoCompactAndHooks(
    v, needAutoCompact, reservedHooks, wantWrite, writeEv, flushInfo
  )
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

proc put*(v: Volume, key: int64, data: openArray[byte]): Result[BlockRef, CowError] =
  ## Stores `data` under signed order-preserving 8-byte key `cowKey(key)`.
  v.put(cowKey(key), data)

proc put*(v: Volume, key: string, text: string): Result[BlockRef, CowError] =
  ## Stores raw bytes of `text` under binary `key`.
  v.put(key, text.toOpenArrayByte(0, text.len - 1))

proc put*(v: Volume, key: uint64, text: string): Result[BlockRef, CowError] =
  ## Stores raw bytes of `text` under sortable 8-byte big-endian key `cowKey(key)`.
  v.put(cowKey(key), text.toOpenArrayByte(0, text.len - 1))

proc put*(v: Volume, key: int64, text: string): Result[BlockRef, CowError] =
  ## Stores raw bytes of `text` under signed order-preserving 8-byte key `cowKey(key)`.
  v.put(cowKey(key), text.toOpenArrayByte(0, text.len - 1))

proc putVal*[T](v: Volume, key: string, val: T): Result[BlockRef, CowError] =
  ## Stores a POD value directly as raw binary bytes. `T` must pass
  ## `validatePodType` (no pointers, `cstring`, procs, `ref`, `string`, `seq`,
  ## locks or atomics at any depth), or compilation fails.
  requirePodType(T)
  when sizeof(T) == 0:
    var empty: array[0, byte]
    v.put(key, empty)
  else:
    var buf: array[sizeof(T), byte]
    copyMem(addr buf[0], unsafeAddr val, sizeof(T))
    v.put(key, buf)

proc putVal*[T](v: Volume, key: uint64, val: T): Result[BlockRef, CowError] =
  v.putVal(cowKey(key), val)

proc putVal*[T](v: Volume, key: int64, val: T): Result[BlockRef, CowError] =
  v.putVal(cowKey(key), val)

type PutCondKind = enum
  pckVersion ## `putIfVersion`: the version of the key must match.
  pckHandle  ## `putIfHandle`: the live block (`slot`, `gen`) must match.
  pckEntry   ## `putIfEntry`: `version`, `bindSeq`, `slot` and `gen` must match.

proc putIfCondImpl(
    v: Volume,
    key: string,
    kind: PutCondKind,
    expectedVersion: uint64,
    expected: EntryMeta,
    data: openArray[byte],
): Result[EntryMeta, CowError] =
  ## Conditional write core of `putIfVersion`, `putIfHandle` and `putIfEntry`.
  ## The condition is checked under the volume lock in the same critical
  ## section that commits the write.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  if v.raw.readOnly:
    return err(volReadOnlyErr())
  let expectedHandle = expected.handle
  if kind in {pckHandle, pckEntry} and
      (expectedHandle.isNil or expectedHandle.volId != v.raw.id):
    return err(cowErr(cowInvalidArg, "expected handle is nil or belongs to another volume"))
  if uint64(key.len) > uint64(high(uint32)):
    return err(cowErr(cowFull, "key exceeds 4GB limit"))
  var outMeta: EntryMeta
  var writeEv: VolumeWriteEvent
  var flushInfo: FlushHookInfo
  var needAutoCompact = false
  var wantWrite = false
  var reservedHooks = false
  var reserved: ReservedBlock
  defer: freeReserved(reserved)
  withLock v.raw.writeLock:
    var needUnlockedSync = false
    var syncFrame: seq[byte]
    var syncOpsFlushed = 0
    var syncNextSeq = 0'u64
    var targetVer = 0'u64
    template applyRamLocked(appendPending: bool) =
      let hRes = v.raw.arena.allocBlock(data, addr reserved)
      if hRes.isErr:
        return err(hRes.error)
      let h = hRes.value
      var replacedEnt: LiveEntry
      let bseq = takeBindSeq(addr v.raw.nextBindSeq)
      let didReplace = v.raw.entries.putCow(
        key,
        LiveEntry(slot: h.slot, gen: h.gen, version: targetVer, size: h.len, bindSeq: bseq),
        replacedEnt,
        addr v.raw.arena,
        arenaRetainEntry,
        arenaReleaseEntry,
      )
      if didReplace:
        v.raw.arena.releaseSlot(replacedEnt.slot)
      if appendPending and v.raw.trackWal:
        appendRawPutOp(v.raw.pendingOpBuf, key, data)
        inc v.raw.pendingOpCount
      let hdr = v.raw.arena.slots[int(h.slot)].hdr
      outMeta = EntryMeta(
        handle: h, version: targetVer, size: hdr.len, crc: hdr.crc, bindSeq: bseq
      )
      finishWriteHooksLocked(
        v.raw, VolumeWriteKind.Put, 1, needAutoCompact, flushInfo.didFlush,
        wantWrite, writeEv, reservedHooks,
      )

    withLock v.raw.lock:
      if v.raw.closeState != csOpen:
        return err(cowErr(cowClosed, "volume is closed"))
      var oldEnt: LiveEntry
      let existed = v.raw.entries.tryGet(key, oldEnt)
      let curVer = if existed: oldEnt.version else: 0'u64
      case kind
      of pckHandle:
        if not existed:
          return err(cowErr(cowNotFound, "key not found"))
        if oldEnt.slot != expectedHandle.slot or oldEnt.gen != expectedHandle.gen:
          return err(
            cowErr(cowVersionMismatch, "handle conflict: the live block of the key is not the expected handle")
          )
      of pckEntry:
        if not existed:
          return err(cowErr(cowNotFound, "key not found"))
        if oldEnt.slot != expectedHandle.slot or oldEnt.gen != expectedHandle.gen or
            oldEnt.version != expected.version or oldEnt.bindSeq != expected.bindSeq:
          return err(
            cowErr(cowVersionMismatch, "entry conflict: the key was written after the expected entry")
          )
      of pckVersion:
        if curVer != expectedVersion:
          return err(
            cowErr(
              cowVersionMismatch,
              "version conflict: expected " & $expectedVersion & ", actual " & $curVer,
            )
          )
      if not existed and v.raw.maxKeys > 0'u64 and uint64(v.raw.entries.len) >= v.raw.maxKeys:
        return err(cowErr(cowFull, "volume maxKeys quota exceeded (ENOSPC)"))
      targetVer = curVer + 1'u64
      if v.raw.syncOnWrite:
        let need = uint64(data.len)
        if need > uint64(high(uint32)) or need + uint64(sizeof(BlockHeader)) > uint64(high(int)):
          return err(cowErr(cowFull, "block exceeds maximum 4GB size"))
        if v.raw.arena.maxBytes > 0'u64 and
            (need > v.raw.arena.maxBytes or v.raw.arena.activeBytes() > v.raw.arena.maxBytes - need):
          return err(cowErr(cowFull, "volume full (ENOSPC)"))
        # Reserve the value block BEFORE the WAL write.
        let rr = reserveBlock(need)
        if rr.isErr:
          return err(rr.error)
        reserved = rr.value
        var opBuf: CBuf
        defer: opBuf.freeBuf()
        appendRawPutOp(opBuf, key, data)
        if canUnlockForQuotaLocked(v.raw, need):
          let prep = prepareSyncOnWriteFrameLocked(
            v.raw, opBuf, 1, syncFrame, syncOpsFlushed, syncNextSeq
          )
          if prep.isErr:
            return err(prep.error)
          needUnlockedSync = true
        else:
          let pr = persistSyncOnWriteLocked(v.raw, opBuf, 1, sync = true, flushInfo, needAutoCompact)
          if pr.isErr:
            return err(pr.error)
      if not needUnlockedSync:
        applyRamLocked(appendPending = not v.raw.syncOnWrite)
    if needUnlockedSync:
      let a = appendWalFrameDiskUnderWriteLock(v.raw, syncFrame, sync = true)
      if a.isErr:
        return err(a.error)
      withLock v.raw.lock:
        finishSyncOnWriteMetaLocked(
          v.raw, syncFrame, syncOpsFlushed, syncNextSeq, sync = true, flushInfo, needAutoCompact
        )
        applyRamLocked(appendPending = false)
  let hr = runPostMutationAutoCompactAndHooks(
    v, needAutoCompact, reservedHooks, wantWrite, writeEv, flushInfo
  )
  if hr.isErr:
    return err(hr.error)
  ok(outMeta)

proc putIfVersion*(
    v: Volume, key: string, expectedVersion: uint64, data: openArray[byte]
): Result[EntryMeta, CowError] =
  ## Optimistic Compare-And-Swap write: succeeds only if `key`'s current version
  ## equals `expectedVersion` (use `0` for create-if-absent).
  putIfCondImpl(v, key, pckVersion, expectedVersion, EntryMeta(), data)

proc putIfVersion*(
    v: Volume, key: uint64, expectedVersion: uint64, data: openArray[byte]
): Result[EntryMeta, CowError] =
  v.putIfVersion(cowKey(key), expectedVersion, data)

proc putIfVersion*(
    v: Volume, key: int64, expectedVersion: uint64, data: openArray[byte]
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

proc putIfVersion*(
    v: Volume, key: int64, expectedVersion: uint64, val: string
): Result[EntryMeta, CowError] =
  ## String convenience overload for `int64`-keyed `putIfVersion`.
  v.putIfVersion(cowKey(key), expectedVersion, val.toOpenArrayByte(0, val.len - 1))

proc putIfHandle*(
    v: Volume, key: string, expected: BlockRef, val: openArray[byte]
): Result[BlockRef, CowError] =
  ## Block-level single-key Compare-And-Swap. It writes `val` only if the
  ## live block of `key` is still exactly `expected` (same `slot` and `gen`,
  ## as returned by `put`, `lookup` or `stat`). A delete and a new `put` gives
  ## a new block, so it fails even when the version restarted at 1. It
  ## compares the block only, so a delete followed by a `clone` (or `link`)
  ## of the same block back to `key` passes. Use `putIfEntry` to refuse that
  ## case too.
  ## Returns `cowVersionMismatch` on a mismatch and `cowNotFound` if `key` is
  ## missing.
  let r = putIfCondImpl(v, key, pckHandle, 0'u64, EntryMeta(handle: expected), val)
  if r.isErr:
    return err(r.error)
  ok(r.value.handle)

proc putIfHandle*(
    v: Volume, key: uint64, expected: BlockRef, val: openArray[byte]
): Result[BlockRef, CowError] =
  ## Big-endian `uint64` key overload of `putIfHandle`.
  v.putIfHandle(cowKey(key), expected, val)

proc putIfHandle*(
    v: Volume, key: int64, expected: BlockRef, val: openArray[byte]
): Result[BlockRef, CowError] =
  ## Signed `int64` key overload of `putIfHandle`.
  v.putIfHandle(cowKey(key), expected, val)

proc putIfHandle*(
    v: Volume, key: string, expected: BlockRef, val: string
): Result[BlockRef, CowError] =
  ## String value overload of `putIfHandle`.
  v.putIfHandle(key, expected, val.toOpenArrayByte(0, val.len - 1))

proc putIfHandle*(
    v: Volume, key: uint64, expected: BlockRef, val: string
): Result[BlockRef, CowError] =
  ## String value overload of `putIfHandle` with a big-endian `uint64` key.
  v.putIfHandle(cowKey(key), expected, val.toOpenArrayByte(0, val.len - 1))

proc putIfHandle*(
    v: Volume, key: int64, expected: BlockRef, val: string
): Result[BlockRef, CowError] =
  ## String value overload of `putIfHandle` with a signed `int64` key.
  v.putIfHandle(cowKey(key), expected, val.toOpenArrayByte(0, val.len - 1))

proc putIfEntry*(
    v: Volume, key: string, expected: EntryMeta, val: openArray[byte]
): Result[BlockRef, CowError] =
  ## Entry-level single-key Compare-And-Swap. It writes `val` only if `key`
  ## still has the exact entry `expected` (from `stat`, `statAt`, `putIfVersion`
  ## or `link`). It compares `version`, `bindSeq`, `slot` and `gen` in one
  ## critical section. `bindSeq` is new for each write of the key, so every
  ## write after `expected` gives `cowVersionMismatch`, also a delete followed
  ## by a `clone` of the same block back to `key`. Returns `cowNotFound` if
  ## `key` is missing.
  let r = putIfCondImpl(v, key, pckEntry, 0'u64, expected, val)
  if r.isErr:
    return err(r.error)
  ok(r.value.handle)

proc putIfEntry*(
    v: Volume, key: uint64, expected: EntryMeta, val: openArray[byte]
): Result[BlockRef, CowError] =
  ## Big-endian `uint64` key overload of `putIfEntry`.
  v.putIfEntry(cowKey(key), expected, val)

proc putIfEntry*(
    v: Volume, key: int64, expected: EntryMeta, val: openArray[byte]
): Result[BlockRef, CowError] =
  ## Signed `int64` key overload of `putIfEntry`.
  v.putIfEntry(cowKey(key), expected, val)

proc putIfEntry*(
    v: Volume, key: string, expected: EntryMeta, val: string
): Result[BlockRef, CowError] =
  ## String value overload of `putIfEntry`.
  v.putIfEntry(key, expected, val.toOpenArrayByte(0, val.len - 1))

proc putIfEntry*(
    v: Volume, key: uint64, expected: EntryMeta, val: string
): Result[BlockRef, CowError] =
  ## String value overload of `putIfEntry` with a big-endian `uint64` key.
  v.putIfEntry(cowKey(key), expected, val.toOpenArrayByte(0, val.len - 1))

proc putIfEntry*(
    v: Volume, key: int64, expected: EntryMeta, val: string
): Result[BlockRef, CowError] =
  ## String value overload of `putIfEntry` with a signed `int64` key.
  v.putIfEntry(cowKey(key), expected, val.toOpenArrayByte(0, val.len - 1))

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
  if v.raw.readOnly:
    return err(volReadOnlyErr())
  if offset < 0:
    return err(cowErr(cowInvalidArg, "negative patch offset"))
  if int64(offset) > int64(high(uint32)):
    return err(cowErr(cowFull, "patch offset exceeds 4GB limit"))
  if uint64(key.len) > uint64(high(uint32)):
    return err(cowErr(cowFull, "key exceeds 4GB limit"))
  var outHandle: BlockRef
  var writeEv: VolumeWriteEvent
  var flushInfo: FlushHookInfo
  var needAutoCompact = false
  var wantWrite = false
  var reservedHooks = false
  var reserved: ReservedBlock
  defer: freeReserved(reserved)
  withLock v.raw.writeLock:
    var needUnlockedSync = false
    var syncFrame: seq[byte]
    var syncOpsFlushed = 0
    var syncNextSeq = 0'u64
    template applyRamLocked(appendPending: bool) =
      let r = applyPatchDirectLocked(v.raw, key, int64(offset), delta, addr reserved)
      if r.isErr:
        return err(r.error)
      if appendPending and v.raw.trackWal:
        appendRawPatchOp(v.raw.pendingOpBuf, key, uint32(offset), delta)
        inc v.raw.pendingOpCount
      outHandle = r.value
      finishWriteHooksLocked(
        v.raw, VolumeWriteKind.Patch, 1, needAutoCompact, flushInfo.didFlush,
        wantWrite, writeEv, reservedHooks,
      )

    withLock v.raw.lock:
      if v.raw.closeState != csOpen:
        return err(cowErr(cowClosed, "volume is closed"))
      var oldEnt: LiveEntry
      let existed = v.raw.entries.tryGet(key, oldEnt)
      if not existed and v.raw.maxKeys > 0'u64 and uint64(v.raw.entries.len) >= v.raw.maxKeys:
        return err(cowErr(cowFull, "volume maxKeys quota exceeded (ENOSPC)"))
      if v.raw.syncOnWrite:
        let op = WalOp(kind: CowOpKind.Patch, key: key, offset: int64(offset), data: @delta)
        var worstAlloc = 0'u64
        var allocSizes: seq[int64]
        let vr = validateOpsBatchLocked(
          v.raw, [op], includePendingWal = true, outWorstAlloc = addr worstAlloc,
          outAllocSizes = addr allocSizes,
        )
        if vr.isErr:
          return err(vr.error)
        # Reserve the patched block BEFORE the WAL write.
        let rr = reserveBlock(uint64(max(0'i64, allocSizes[0])))
        if rr.isErr:
          return err(rr.error)
        reserved = rr.value
        var opBuf: CBuf
        defer: opBuf.freeBuf()
        appendRawPatchOp(opBuf, key, uint32(offset), delta)
        if canUnlockForQuotaLocked(v.raw, worstAlloc):
          let prep = prepareSyncOnWriteFrameLocked(
            v.raw, opBuf, 1, syncFrame, syncOpsFlushed, syncNextSeq
          )
          if prep.isErr:
            return err(prep.error)
          needUnlockedSync = true
        else:
          let pr = persistSyncOnWriteLocked(v.raw, opBuf, 1, sync = true, flushInfo, needAutoCompact)
          if pr.isErr:
            return err(pr.error)
      else:
        if existed:
          let verified = verifyBlockLocked(v.raw, v.raw.arena.slots[int(oldEnt.slot)].hdr)
          if verified.isErr:
            return err(verified.error)
      if not needUnlockedSync:
        applyRamLocked(appendPending = not v.raw.syncOnWrite)
    if needUnlockedSync:
      let a = appendWalFrameDiskUnderWriteLock(v.raw, syncFrame, sync = true)
      if a.isErr:
        return err(a.error)
      withLock v.raw.lock:
        finishSyncOnWriteMetaLocked(
          v.raw, syncFrame, syncOpsFlushed, syncNextSeq, sync = true, flushInfo, needAutoCompact
        )
        applyRamLocked(appendPending = false)
  let hr = runPostMutationAutoCompactAndHooks(
    v, needAutoCompact, reservedHooks, wantWrite, writeEv, flushInfo
  )
  if hr.isErr:
    return err(hr.error)
  ok(outHandle)

proc patch*(
    v: Volume, key: uint64, offset: int, delta: openArray[byte]
): Result[BlockRef, CowError] =
  v.patch(cowKey(key), offset, delta)

proc patch*(
    v: Volume, key: int64, offset: int, delta: openArray[byte]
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

proc patch*(
    v: Volume, key: int64, offset: int, delta: string
): Result[BlockRef, CowError] =
  ## String convenience overload for `int64`-keyed Copy-on-Write `patch`.
  v.patch(cowKey(key), offset, delta.toOpenArrayByte(0, delta.len - 1))

proc clone*(v: Volume, srcKey, dstKey: string): Result[BlockRef, CowError] =
  ## O(1) Copy-on-Write `reflink` clone (`cp --reflink=always`): `dstKey` shares
  ## the exact same physical block as `srcKey` until either key is mutated, and
  ## logs a compact O(1) `Clone` op in the WAL (no payload byte duplication!).
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  if v.raw.readOnly:
    return err(volReadOnlyErr())
  if uint64(srcKey.len) > uint64(high(uint32)) or uint64(dstKey.len) > uint64(high(uint32)):
    return err(cowErr(cowFull, "key exceeds 4GB limit"))
  var outHandle: BlockRef
  var writeEv: VolumeWriteEvent
  var flushInfo: FlushHookInfo
  var needAutoCompact = false
  var wantWrite = false
  var reservedHooks = false
  withLock v.raw.writeLock:
    var needUnlockedSync = false
    var syncFrame: seq[byte]
    var syncOpsFlushed = 0
    var syncNextSeq = 0'u64
    template applyRamLocked(appendPending: bool) =
      var curSrc: LiveEntry
      if not v.raw.entries.tryGet(srcKey, curSrc):
        return err(cowErr(cowNotFound, "source key not found"))
      v.raw.arena.retainSlot(curSrc.slot)
      var curDst: LiveEntry
      let curExisted = v.raw.entries.tryGet(dstKey, curDst)
      let ver = if curExisted: curDst.version + 1'u64 else: 1'u64
      var replacedEnt: LiveEntry
      let didReplace = v.raw.entries.putCow(
        dstKey,
        LiveEntry(
          slot: curSrc.slot, gen: curSrc.gen, version: ver, size: curSrc.size,
          bindSeq: takeBindSeq(addr v.raw.nextBindSeq),
        ),
        replacedEnt,
        addr v.raw.arena,
        arenaRetainEntry,
        arenaReleaseEntry,
      )
      if didReplace:
        v.raw.arena.releaseSlot(replacedEnt.slot)
      if appendPending and v.raw.trackWal:
        appendRawCloneOp(v.raw.pendingOpBuf, srcKey, dstKey)
        inc v.raw.pendingOpCount
      outHandle = entryHandle(v.raw.id, curSrc)
      finishWriteHooksLocked(
        v.raw, VolumeWriteKind.Clone, 1, needAutoCompact, flushInfo.didFlush,
        wantWrite, writeEv, reservedHooks,
      )

    withLock v.raw.lock:
      if v.raw.closeState != csOpen:
        return err(cowErr(cowClosed, "volume is closed"))
      var srcEnt: LiveEntry
      if not v.raw.entries.tryGet(srcKey, srcEnt):
        return err(cowErr(cowNotFound, "source key not found"))
      var oldDst: LiveEntry
      let existed = v.raw.entries.tryGet(dstKey, oldDst)
      if not existed and v.raw.maxKeys > 0'u64 and uint64(v.raw.entries.len) >= v.raw.maxKeys:
        return err(cowErr(cowFull, "volume maxKeys quota exceeded (ENOSPC)"))
      if v.raw.syncOnWrite:
        var opBuf: CBuf
        defer: opBuf.freeBuf()
        appendRawCloneOp(opBuf, srcKey, dstKey)
        if v.raw.dir.len > 0:
          let prep = prepareSyncOnWriteFrameLocked(
            v.raw, opBuf, 1, syncFrame, syncOpsFlushed, syncNextSeq
          )
          if prep.isErr:
            return err(prep.error)
          needUnlockedSync = true
        else:
          let pr = persistSyncOnWriteLocked(v.raw, opBuf, 1, sync = true, flushInfo, needAutoCompact)
          if pr.isErr:
            return err(pr.error)
      if not needUnlockedSync:
        applyRamLocked(appendPending = not v.raw.syncOnWrite)
    if needUnlockedSync:
      let a = appendWalFrameDiskUnderWriteLock(v.raw, syncFrame, sync = true)
      if a.isErr:
        return err(a.error)
      withLock v.raw.lock:
        finishSyncOnWriteMetaLocked(
          v.raw, syncFrame, syncOpsFlushed, syncNextSeq, sync = true, flushInfo, needAutoCompact
        )
        applyRamLocked(appendPending = false)
  let hr = runPostMutationAutoCompactAndHooks(
    v, needAutoCompact, reservedHooks, wantWrite, writeEv, flushInfo
  )
  if hr.isErr:
    return err(hr.error)
  ok(outHandle)

proc clone*(v: Volume, srcKey, dstKey: uint64): Result[BlockRef, CowError] =
  v.clone(cowKey(srcKey), cowKey(dstKey))

proc clone*(v: Volume, srcKey, dstKey: int64): Result[BlockRef, CowError] =
  v.clone(cowKey(srcKey), cowKey(dstKey))

proc del*(v: Volume, key: string): Result[bool, CowError] =
  ## Deletes `key` from the live map. Any snapshot referencing its block keeps
  ## the block pinned until that snapshot is released.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  if v.raw.readOnly:
    return err(volReadOnlyErr())
  when compileOption("threads"):
    if v.raw.dir.len > 0 and v.raw.syncOnWrite:
      var req = GroupCommitReq(
        kind: gckDel,
        keyPtr: if key.len > 0: cast[ptr UncheckedArray[char]](unsafeAddr key[0]) else: nil,
        keyLen: key.len,
      )
      let r = submitGroupCommit(v, req)
      if r.isErr:
        return err(r.error)
      return ok(req.outExisted)
  var outExisted = false
  var writeEv: VolumeWriteEvent
  var flushInfo: FlushHookInfo
  var needAutoCompact = false
  var wantWrite = false
  var reservedHooks = false
  withLock v.raw.writeLock:
    var needUnlockedSync = false
    var syncFrame: seq[byte]
    var syncOpsFlushed = 0
    var syncNextSeq = 0'u64
    template applyRamLocked(appendPending: bool) =
      var oldEnt: LiveEntry
      let existed = v.raw.entries.delCow(
        key, oldEnt, addr v.raw.arena, arenaRetainEntry, arenaReleaseEntry
      )
      if existed:
        v.raw.arena.releaseSlot(oldEnt.slot)
        if appendPending and v.raw.trackWal:
          appendRawDelOp(v.raw.pendingOpBuf, key)
          inc v.raw.pendingOpCount
        finishWriteHooksLocked(
          v.raw, VolumeWriteKind.Del, 1, needAutoCompact, flushInfo.didFlush,
          wantWrite, writeEv, reservedHooks,
        )
      outExisted = existed

    withLock v.raw.lock:
      if v.raw.closeState != csOpen:
        return err(cowErr(cowClosed, "volume is closed"))
      if v.raw.syncOnWrite:
        if key in v.raw.entries:
          var opBuf: CBuf
          defer: opBuf.freeBuf()
          appendRawDelOp(opBuf, key)
          if v.raw.dir.len > 0:
            let prep = prepareSyncOnWriteFrameLocked(
              v.raw, opBuf, 1, syncFrame, syncOpsFlushed, syncNextSeq
            )
            if prep.isErr:
              return err(prep.error)
            needUnlockedSync = true
          else:
            let pr = persistSyncOnWriteLocked(v.raw, opBuf, 1, sync = true, flushInfo, needAutoCompact)
            if pr.isErr:
              return err(pr.error)
      if not needUnlockedSync:
        applyRamLocked(appendPending = not v.raw.syncOnWrite)
    if needUnlockedSync:
      let a = appendWalFrameDiskUnderWriteLock(v.raw, syncFrame, sync = true)
      if a.isErr:
        return err(a.error)
      withLock v.raw.lock:
        finishSyncOnWriteMetaLocked(
          v.raw, syncFrame, syncOpsFlushed, syncNextSeq, sync = true, flushInfo, needAutoCompact
        )
        applyRamLocked(appendPending = false)
  let hr = runPostMutationAutoCompactAndHooks(
    v, needAutoCompact, reservedHooks, wantWrite, writeEv, flushInfo
  )
  if hr.isErr:
    return err(hr.error)
  ok(outExisted)

proc del*(v: Volume, key: uint64): Result[bool, CowError] =
  v.del(cowKey(key))

proc del*(v: Volume, key: int64): Result[bool, CowError] =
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
  if v.raw.readOnly:
    return err(volReadOnlyErr())
  let sk = startKey.get("")
  let hasStop = stopKey.isSome
  let ek = if hasStop: stopKey.get() else: ""
  if uint64(sk.len) > uint64(high(uint32)) or uint64(ek.len) > uint64(high(uint32)):
    return err(cowErr(cowFull, "key exceeds 4GB limit"))
  var outCount = 0
  var writeEv: VolumeWriteEvent
  var flushInfo: FlushHookInfo
  var needAutoCompact = false
  var wantWrite = false
  var reservedHooks = false
  withLock v.raw.writeLock:
    var needUnlockedSync = false
    var syncFrame: seq[byte]
    var syncOpsFlushed = 0
    var syncNextSeq = 0'u64
    var matchedCount = 0
    template applyRamLocked(appendPending: bool) =
      let op = WalOp(
        kind: CowOpKind.DelRange,
        key: sk,
        offset: if hasStop: 1'i64 else: 0'i64,
        data: if hasStop: cowBytes(ek) else: @[],
      )
      discard applyOpLocked(v.raw, op)
      if appendPending and v.raw.trackWal:
        appendRawDelRangeOp(v.raw.pendingOpBuf, sk, hasStop, ek)
        inc v.raw.pendingOpCount
      finishWriteHooksLocked(
        v.raw, VolumeWriteKind.DelRange, 1, needAutoCompact, flushInfo.didFlush,
        wantWrite, writeEv, reservedHooks,
      )
      outCount = matchedCount

    withLock v.raw.lock:
      if v.raw.closeState != csOpen:
        return err(cowErr(cowClosed, "volume is closed"))
      matchedCount = v.raw.entries.countRange(
        hasStart = startKey.isSome, startKey = sk, hasStop = hasStop, stopKey = ek
      )
      if matchedCount > 0:
        if v.raw.syncOnWrite:
          var opBuf: CBuf
          defer: opBuf.freeBuf()
          appendRawDelRangeOp(opBuf, sk, hasStop, ek)
          if v.raw.dir.len > 0:
            let prep = prepareSyncOnWriteFrameLocked(
              v.raw, opBuf, 1, syncFrame, syncOpsFlushed, syncNextSeq
            )
            if prep.isErr:
              return err(prep.error)
            needUnlockedSync = true
          else:
            let pr = persistSyncOnWriteLocked(v.raw, opBuf, 1, sync = true, flushInfo, needAutoCompact)
            if pr.isErr:
              return err(pr.error)
        if not needUnlockedSync:
          applyRamLocked(appendPending = not v.raw.syncOnWrite)
      else:
        outCount = 0
    if needUnlockedSync:
      let a = appendWalFrameDiskUnderWriteLock(v.raw, syncFrame, sync = true)
      if a.isErr:
        return err(a.error)
      withLock v.raw.lock:
        finishSyncOnWriteMetaLocked(
          v.raw, syncFrame, syncOpsFlushed, syncNextSeq, sync = true, flushInfo, needAutoCompact
        )
        applyRamLocked(appendPending = false)
  let hr = runPostMutationAutoCompactAndHooks(
    v, needAutoCompact, reservedHooks, wantWrite, writeEv, flushInfo
  )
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

proc commitImpl(
    v: Volume,
    batch: WriteBatch,
    flushNow: bool,
    sync: bool,
    checkEpoch: bool,
    expectEpoch: uint64,
): Result[void, CowError] =
  ## Core of `commit` and `commitAtEpoch`. With `checkEpoch`, the batch fails
  ## with `cowVersionMismatch` if `stateEpoch != expectEpoch`. The check runs
  ## in the same critical section as the validation of the batch.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  if v.raw.readOnly:
    return err(volReadOnlyErr())
  when compileOption("threads"):
    if v.raw.dir.len > 0 and (batch.ops.len > 0 or flushNow) and
        (flushNow or v.raw.syncOnWrite) and (sync or v.raw.syncOnWrite):
      var req = GroupCommitReq(
        kind: gckBatch,
        opsPtr: if batch.ops.len > 0: cast[ptr UncheckedArray[WalOp]](unsafeAddr batch.ops[0]) else: nil,
        opsLen: batch.ops.len,
        checkEpoch: checkEpoch and batch.ops.len > 0,
        expectEpoch: expectEpoch,
      )
      return submitGroupCommit(v, req)
  var writeEv: VolumeWriteEvent
  var flushInfo: FlushHookInfo
  var needAutoCompact = false
  var reservedHooks = false
  var wantWrite = false
  var staged: seq[ReservedBlock]
  defer: freeStaged(staged)
  withLock v.raw.writeLock:
    var emptyFlushOnly = false
    var emptyEffSync = sync
    var needUnlockedSync = false
    var syncFrame: seq[byte]
    var syncOpsFlushed = 0
    var syncNextSeq = 0'u64
    var effSyncSaved = sync
    template applyBatchRamLocked(appendPending: bool) =
      for i, op in batch.ops:
        let r = applyOpLocked(v.raw, op, stagedAt(staged, i))
        if r.isErr:
          return err(r.error)
        if appendPending and v.raw.trackWal:
          appendEncodedOp(v.raw.pendingOpBuf, op)
          inc v.raw.pendingOpCount
      finishWriteHooksLocked(
        v.raw, VolumeWriteKind.Commit, batch.ops.len, needAutoCompact, flushInfo.didFlush,
        wantWrite, writeEv, reservedHooks,
      )

    withLock v.raw.lock:
      if v.raw.closeState != csOpen:
        return err(cowErr(cowClosed, "volume is closed"))
      if checkEpoch and batch.ops.len > 0 and v.raw.stateEpoch != expectEpoch:
        return err(replacedStateError())
      let effFlush = flushNow or v.raw.syncOnWrite
      let effSync = sync or v.raw.syncOnWrite
      effSyncSaved = effSync
      if effFlush and not v.raw.trackWal:
        return err(cowErr(cowInvalidArg, "WAL tracking is disabled on this RAM volume"))
      if effFlush and hasVolatileFramesLocked(v.raw):
        return err(volatileFrameGap())

      if batch.ops.len == 0:
        if not flushNow:
          return ok()
        emptyFlushOnly = true
        emptyEffSync = effSync
      else:
        var worstAlloc = 0'u64
        var allocSizes: seq[int64]
        let valRes = validateOpsBatchLocked(
          v.raw, batch.ops, includePendingWal = v.raw.trackWal,
          outWorstAlloc = addr worstAlloc, outAllocSizes = addr allocSizes,
        )
        if valRes.isErr:
          return err(valRes.error)
        # Reserve every new value block BEFORE the WAL write or any RAM change.
        let stagedRes = stageOpAllocs(allocSizes, staged)
        if stagedRes.isErr:
          return err(stagedRes.error)

        if effFlush:
          var batchBuf: CBuf
          defer: batchBuf.freeBuf()
          for op in batch.ops:
            appendEncodedOp(batchBuf, op)
          if canUnlockForQuotaLocked(v.raw, worstAlloc):
            let prep = prepareSyncOnWriteFrameLocked(
              v.raw, batchBuf, batch.ops.len, syncFrame, syncOpsFlushed, syncNextSeq
            )
            if prep.isErr:
              return err(prep.error)
            needUnlockedSync = true
          else:
            let pr = persistSyncOnWriteLocked(
              v.raw, batchBuf, batch.ops.len, sync = effSync, flushInfo, needAutoCompact
            )
            if pr.isErr:
              return err(pr.error)
            applyBatchRamLocked(appendPending = false)
        else:
          applyBatchRamLocked(appendPending = true)
    if emptyFlushOnly:
      let fr = flushUnderWriteLock(
        v.raw, sync = emptyEffSync, allowAutoCompact = true, outInfo = addr flushInfo,
        outNeedAutoCompact = addr needAutoCompact,
      )
      if fr.isErr:
        return err(fr.error)
      withLock v.raw.lock:
        reservedHooks = reservePostMutationHooksLocked(
          v.raw, needAutoCompact, false, flushInfo.didFlush
        )
    elif needUnlockedSync:
      let a = appendWalFrameDiskUnderWriteLock(v.raw, syncFrame, sync = effSyncSaved)
      if a.isErr:
        return err(a.error)
      withLock v.raw.lock:
        finishSyncOnWriteMetaLocked(
          v.raw, syncFrame, syncOpsFlushed, syncNextSeq, sync = effSyncSaved, flushInfo, needAutoCompact
        )
        applyBatchRamLocked(appendPending = false)

  runPostMutationAutoCompactAndHooks(
    v, needAutoCompact, reservedHooks, wantWrite, writeEv, flushInfo
  )

proc commit*(
    v: Volume, batch: WriteBatch, flushNow = false, sync = true
): Result[void, CowError] =
  ## Applies every op in `batch` atomically under the volume lock. Pre-validates
  ## every op's bounds, source keys, quota, and WAL frame size BEFORE mutating
  ## live RAM or writing to disk.
  commitImpl(v, batch, flushNow, sync, checkEpoch = false, expectEpoch = 0'u64)

proc replaceEpoch*(v: Volume): uint64 =
  ## Internal for `Collection`. Returns a number that changes each time a
  ## wholesale state replacement (`crash`, `applySnapshot`,
  ## `applySnapshotFromFile`, or a recovery) swaps the live state of `v`.
  if v.raw.isNil:
    return 0'u64
  withLock v.raw.lock:
    return v.raw.stateEpoch

proc commitAtEpoch*(
    v: Volume, batch: WriteBatch, epoch: uint64, flushNow = false, sync = true
): Result[void, CowError] =
  ## Internal for `Collection`. Like `commit`, but it fails with
  ## `cowVersionMismatch` and changes nothing if the live state was replaced
  ## after `replaceEpoch` gave `epoch`. A caller that computed the batch from
  ## values that it read after `epoch` thus never applies it to another state.
  commitImpl(v, batch, flushNow, sync, checkEpoch = true, expectEpoch = epoch)

# --- Volatile-to-Durable Promotion (zero-copy ingress -> storage) ------------

proc alloc*(v: Volume, data: openArray[byte]): Result[BlockRef, CowError] =
  ## Allocates an anonymous volatile CoW block (never touches the WAL until
  ## promoted via `link()`). Free it with `release()` if not promoted.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  if v.raw.readOnly:
    return err(volReadOnlyErr())
  withLock v.raw.writeLock:
    withLock v.raw.lock:
      if v.raw.closeState != csOpen:
        return err(cowErr(cowClosed, "volume is closed"))
      let hRes = v.raw.arena.allocBlock(data)
      if hRes.isErr:
        return err(hRes.error)
      scratchInclLocked(v.raw, hRes.value.slot)
      return ok(hRes.value)

proc alloc*(v: Volume, text: string): Result[BlockRef, CowError] =
  v.alloc(text.toOpenArrayByte(0, text.len - 1))

proc liveKeyForSlotLocked(st: ptr VolumeState, slot: uint32): Opt[string] =
  # Only needed when re-linking an existing handle without its source key.
  # Avoid copying keys while scanning for a matching slot.
  var cur = initBorrowedCursor(st.entries.rootNode)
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
  if v.raw.readOnly:
    return err(volReadOnlyErr())
  if uint64(key.len) > uint64(high(uint32)):
    return err(cowErr(cowFull, "key exceeds 4GB limit"))
  var outMeta: EntryMeta
  var writeEv: VolumeWriteEvent
  var flushInfo: FlushHookInfo
  var needAutoCompact = false
  var wantWrite = false
  var reservedHooks = false
  withLock v.raw.writeLock:
    var needUnlockedSync = false
    var syncFrame: seq[byte]
    var syncOpsFlushed = 0
    var syncNextSeq = 0'u64
    var source = Opt.none(string)
    template applyLinkRamLocked(hadTempPin, appendPending: bool) =
      let curHdrRes = v.raw.arena.resolveSlot(h)
      if curHdrRes.isErr:
        if hadTempPin:
          v.raw.arena.releaseSlot(h.slot)
        return err(curHdrRes.error)
      let curHdr = curHdrRes.value
      if hadTempPin:
        # Phase 1 holds one temporary retainSlot(h.slot): if scratchExclLocked
        # transfers the scratch pin to entries, release our temporary ref;
        # otherwise (live or snapshot-only block), transfer the temp ref directly!
        if scratchExclLocked(v.raw, h.slot):
          v.raw.arena.releaseSlot(h.slot)
      else:
        if not scratchExclLocked(v.raw, h.slot):
          v.raw.arena.retainSlot(h.slot)
      var curOld: LiveEntry
      let curExisted = v.raw.entries.tryGet(key, curOld)
      let ver = if curExisted: curOld.version + 1'u64 else: 1'u64
      var replacedEnt: LiveEntry
      let bseq = takeBindSeq(addr v.raw.nextBindSeq)
      let didReplace = v.raw.entries.putCow(
        key,
        LiveEntry(slot: h.slot, gen: h.gen, version: ver, size: curHdr.len, bindSeq: bseq),
        replacedEnt,
        addr v.raw.arena,
        arenaRetainEntry,
        arenaReleaseEntry,
      )
      if didReplace:
        v.raw.arena.releaseSlot(replacedEnt.slot)
      if appendPending and v.raw.trackWal:
        if source.isSome:
          appendRawCloneOp(v.raw.pendingOpBuf, source.get(), key)
        elif curHdr.len > 0'u32:
          let dp = dataPtr(curHdr)
          appendRawPutOp(v.raw.pendingOpBuf, key, dp.toOpenArray(0, int(curHdr.len) - 1))
        else:
          var empty: array[0, byte]
          appendRawPutOp(v.raw.pendingOpBuf, key, empty)
        inc v.raw.pendingOpCount
      outMeta = EntryMeta(
        handle: h, version: ver, size: curHdr.len, crc: curHdr.crc, bindSeq: bseq
      )
      finishWriteHooksLocked(
        v.raw, VolumeWriteKind.Link, 1, needAutoCompact, flushInfo.didFlush,
        wantWrite, writeEv, reservedHooks,
      )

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
      var oldEnt: LiveEntry
      let existed = v.raw.entries.tryGet(key, oldEnt)
      if not existed and v.raw.maxKeys > 0'u64 and uint64(v.raw.entries.len) >= v.raw.maxKeys:
        return err(cowErr(cowFull, "volume maxKeys quota exceeded (ENOSPC)"))
      # Scratch and snapshot-only blocks need a Put. A live alias needs a Clone
      # so recovery never has to allocate a second block under the same quota.
      let isScratch = scratchContainsLocked(v.raw, h.slot) >= 0
      if not isScratch and v.raw.trackWal:
        source = liveKeyForSlotLocked(v.raw, h.slot)
      if v.raw.syncOnWrite:
        var opBuf: CBuf
        defer: opBuf.freeBuf()
        if source.isSome:
          appendRawCloneOp(opBuf, source.get(), key)
        elif hdr.len > 0'u32:
          let dp = dataPtr(hdr)
          appendRawPutOp(opBuf, key, dp.toOpenArray(0, int(hdr.len) - 1))
        else:
          var empty: array[0, byte]
          appendRawPutOp(opBuf, key, empty)
        if v.raw.dir.len > 0:
          let prep = prepareSyncOnWriteFrameLocked(
            v.raw, opBuf, 1, syncFrame, syncOpsFlushed, syncNextSeq
          )
          if prep.isErr:
            return err(prep.error)
          # Pin h.slot across the unlocked disk sync so a concurrent releaseSnapshot()
          # or cursor.close() cannot retire a snapshot-only BlockRef mid-fsync!
          v.raw.arena.retainSlot(h.slot)
          needUnlockedSync = true
        else:
          let pr = persistSyncOnWriteLocked(v.raw, opBuf, 1, sync = true, flushInfo, needAutoCompact)
          if pr.isErr:
            return err(pr.error)
      if not needUnlockedSync:
        applyLinkRamLocked(hadTempPin = false, appendPending = not v.raw.syncOnWrite)
    if needUnlockedSync:
      let a = appendWalFrameDiskUnderWriteLock(v.raw, syncFrame, sync = true)
      if a.isErr:
        withLock v.raw.lock:
          v.raw.arena.releaseSlot(h.slot)
        return err(a.error)
      withLock v.raw.lock:
        finishSyncOnWriteMetaLocked(
          v.raw, syncFrame, syncOpsFlushed, syncNextSeq, sync = true, flushInfo, needAutoCompact
        )
        applyLinkRamLocked(hadTempPin = true, appendPending = false)
  let hr = runPostMutationAutoCompactAndHooks(
    v, needAutoCompact, reservedHooks, wantWrite, writeEv, flushInfo
  )
  if hr.isErr:
    return err(hr.error)
  ok(outMeta)

proc link*(v: Volume, h: BlockRef, key: uint64): Result[EntryMeta, CowError] =
  v.link(h, cowKey(key))

proc link*(v: Volume, h: BlockRef, key: int64): Result[EntryMeta, CowError] =
  v.link(h, cowKey(key))

proc release*(v: Volume, h: BlockRef): Result[void, CowError] =
  ## Releases an unlinked volatile scratch block allocated by `alloc()`.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  withLock v.raw.writeLock:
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

proc exists*(v: Volume, key: int64): bool =
  v.exists(cowKey(key))

proc keys*(v: Volume): seq[string] =
  ## Returns all live keys in lexicographic binary byte order (lock-free during
  ## B-tree traversal over an O(1) pinned CoW root).
  if v.raw.isNil:
    return
  let raw = v.raw
  retainVolumeRef(raw)
  defer:
    dropVolumeRef(raw)
  var root: BTreeNode[string, LiveEntry] = nil
  var cnt = 0
  var epoch = 0'u64
  withLock raw.lock:
    if raw.closed:
      return
    root = raw.entries.rootNode
    cnt = raw.entries.len
    epoch = raw.stateEpoch
    if not root.isNil:
      retainNode(root)
      inc raw.activeRootPins
  if root.isNil:
    return
  defer:
    withLock raw.lock:
      if raw.closed or raw.stateEpoch != epoch:
        releaseNodeCow(root, nil, nil)
      else:
        dec raw.activeRootPins
        releaseNodeCow(root, addr raw.arena, arenaReleaseEntry)
  keysNode(root, capHint = cnt)

proc scanRange*(
    v: Volume,
    startKey = Opt.none(string),
    stopKey = Opt.none(string),
    reverse = false,
    limit = 0,
): Result[seq[tuple[key: string, handle: BlockRef]], CowError] =
  ## Returns `(key, BlockRef)` pairs in half-open byte range `[startKey, stopKey)`
  ## in ascending (`reverse = false`) or descending (`reverse = true`) order
  ## (lock-free during B-tree traversal over an O(1) pinned CoW root).
  ## Omitted bounds are open-ended; pass `scanRange("a", "z")` for bounded ranges.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  if limit < 0:
    return err(cowErr(cowInvalidArg, "negative scan limit"))
  let raw = v.raw
  retainVolumeRef(raw)
  defer:
    dropVolumeRef(raw)
  var root: BTreeNode[string, LiveEntry] = nil
  var epoch = 0'u64
  var vid = 0'u32
  withLock raw.lock:
    if raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    root = raw.entries.rootNode
    epoch = raw.stateEpoch
    vid = raw.id
    if not root.isNil:
      retainNode(root)
      inc raw.activeRootPins
  if root.isNil:
    return ok(newSeq[tuple[key: string, handle: BlockRef]]())
  defer:
    withLock raw.lock:
      if raw.closed or raw.stateEpoch != epoch:
        releaseNodeCow(root, nil, nil)
      else:
        dec raw.activeRootPins
        releaseNodeCow(root, addr raw.arena, arenaReleaseEntry)
  let rawItems = scanRangeNode(
    root,
    hasStart = startKey.isSome,
    startKey = startKey.get(""),
    hasStop = stopKey.isSome,
    stopKey = stopKey.get(""),
    reverse = reverse,
    limit = limit,
  )
  var outItems = newSeqOfCap[tuple[key: string, handle: BlockRef]](rawItems.len)
  for item in rawItems:
    outItems.add((item[0], entryHandle(vid, item[1])))
  ok(outItems)

proc scanRange*(
    v: Volume,
    startKey, stopKey: string,
    reverse = false,
    limit = 0,
): Result[seq[tuple[key: string, handle: BlockRef]], CowError] =
  ## Returns `(key, BlockRef)` pairs in bounded half-open byte range `[startKey, stopKey)`.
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
  ## Counts live keys in half-open byte range `[startKey, stopKey)` (O(1) when
  ## unbounded, lock-free B-tree traversal over a pinned CoW root otherwise).
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  if startKey.isNone and stopKey.isNone:
    withLock v.raw.lock:
      if v.raw.closed:
        return err(cowErr(cowClosed, "volume is closed"))
      return ok(v.raw.entries.len)
  let raw = v.raw
  retainVolumeRef(raw)
  defer:
    dropVolumeRef(raw)
  var root: BTreeNode[string, LiveEntry] = nil
  var epoch = 0'u64
  withLock raw.lock:
    if raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    root = raw.entries.rootNode
    epoch = raw.stateEpoch
    if not root.isNil:
      retainNode(root)
      inc raw.activeRootPins
  if root.isNil:
    return ok(0)
  defer:
    withLock raw.lock:
      if raw.closed or raw.stateEpoch != epoch:
        releaseNodeCow(root, nil, nil)
      else:
        dec raw.activeRootPins
        releaseNodeCow(root, addr raw.arena, arenaReleaseEntry)
  ok(
    countRangeNode(
      root,
      hasStart = startKey.isSome,
      startKey = startKey.get(""),
      hasStop = stopKey.isSome,
      stopKey = stopKey.get(""),
    )
  )

proc countRange*(v: Volume, startKey, stopKey: string): Result[int, CowError] =
  ## Counts live keys in bounded half-open byte range `[startKey, stopKey)`.
  v.countRange(Opt.some(startKey), Opt.some(stopKey))

proc countPrefix*(v: Volume, prefix: string): Result[int, CowError] =
  ## Counts live keys starting with binary `prefix`.
  let (hasStop, stopKey) = prefixStop(prefix)
  v.countRange(
    startKey = if prefix.len > 0: Opt.some(prefix) else: Opt.none(string),
    stopKey = if hasStop: Opt.some(stopKey) else: Opt.none(string),
  )

proc stat*(v: Volume, key: string): Result[EntryMeta, CowError] =
  ## Returns metadata (`BlockRef`, version, byte size, CRC32, `bindSeq`) for
  ## `key`. Give it to `putIfEntry` for an ABA-free conditional write.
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
        bindSeq: ent.bindSeq,
      )
    )

proc stat*(v: Volume, key: uint64): Result[EntryMeta, CowError] =
  v.stat(cowKey(key))

proc stat*(v: Volume, key: int64): Result[EntryMeta, CowError] =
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

proc lookup*(v: Volume, key: int64): Result[BlockRef, CowError] =
  ## Returns the current immutable `BlockRef` handle for signed `int64` `key`.
  v.lookup(cowKey(key))

proc takeSnapshotLocked(
    st: ptr VolumeState
): tuple[id: uint64, slot: uint32, data: SnapData] {.gcsafe.} =
  ## True **O(1)** snapshot: atomically increments the CoW B-tree root refCount
  ## and stores the entry in an O(1)-indexed slot table!
  inc st.nextSnapId
  let sid = st.nextSnapId
  let data = cast[SnapData](cCalloc(1, sizeof(SnapDataObj)))
  retainNode(st.entries.rootNode)
  data.root = st.entries.rootNode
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

proc lookupEntryAt(
    v: Volume, snap: SnapId, key: string, outCrc: ptr uint32 = nil
): Result[tuple[existed: bool, ent: LiveEntry], CowError] {.gcsafe.} =
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  let raw = v.raw
  retainVolumeRef(raw)
  defer:
    dropVolumeRef(raw)
  if snap.isNil or snap.volId != raw.id:
    return err(cowErr(cowInvalidArg, "invalid snapshot handle"))
  var sd: SnapData
  withLock raw.lock:
    if raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    sd = findSnapLocked(raw, snap.slot, snap.snap)
    if sd.isNil or sd.releasedByUser:
      return err(cowErr(cowStaleHandle, "stale snapshot handle"))
    inc sd.activeCursors
    retainSnapMem(sd)
  defer:
    withLock raw.lock:
      if not raw.closed:
        let curSd = findSnapLocked(raw, snap.slot, snap.snap)
        if not curSd.isNil:
          if curSd.activeCursors > 0:
            dec curSd.activeCursors
          reclaimSnapshotIfUnusedLocked(raw, snap.slot, snap.snap)
    releaseSnapMem(sd)
  var cur = initBorrowedCursor[string, LiveEntry](sd.root)
  if cur.seek(key) and cur.key() == key:
    let ent = cur.val()
    if not outCrc.isNil:
      # The pinned snapshot keeps the block alive, so its header is valid.
      withLock raw.lock:
        if raw.closed:
          return err(cowErr(cowClosed, "volume is closed"))
        let hr = raw.arena.resolveSlot(entryHandle(raw.id, ent))
        if hr.isErr:
          return err(hr.error)
        outCrc[] = hr.value.crc
    return ok((true, ent))
  ok((false, LiveEntry()))

proc lookupAt*(v: Volume, snap: SnapId, key: string): Result[BlockRef, CowError] =
  ## Looks up `key` as it existed inside frozen MVCC snapshot `snap` in O(log K).
  let r = lookupEntryAt(v, snap, key)
  if r.isErr:
    return err(r.error)
  if not r.value.existed:
    return err(cowErr(cowNotFound, "key not found in snapshot"))
  ok(entryHandle(v.raw.id, r.value.ent))

proc lookupAt*(v: Volume, snap: SnapId, key: uint64): Result[BlockRef, CowError] =
  ## Looks up big-endian `uint64` `key` inside frozen MVCC snapshot `snap`.
  v.lookupAt(snap, cowKey(key))

proc lookupAt*(v: Volume, snap: SnapId, key: int64): Result[BlockRef, CowError] =
  ## Looks up signed `int64` `key` inside frozen MVCC snapshot `snap`.
  v.lookupAt(snap, cowKey(key))

proc existsAt*(v: Volume, snap: SnapId, key: string): Result[bool, CowError] =
  ## Returns whether `key` exists inside frozen MVCC snapshot `snap`. A stale
  ## or released `snap` returns `cowStaleHandle`, never `ok(false)`.
  let r = lookupEntryAt(v, snap, key)
  if r.isErr:
    return err(r.error)
  ok(r.value.existed)

proc existsAt*(v: Volume, snap: SnapId, key: uint64): Result[bool, CowError] =
  ## Big-endian `uint64` key overload of `existsAt`.
  v.existsAt(snap, cowKey(key))

proc existsAt*(v: Volume, snap: SnapId, key: int64): Result[bool, CowError] =
  ## Signed `int64` key overload of `existsAt`.
  v.existsAt(snap, cowKey(key))

proc statAt*(v: Volume, snap: SnapId, key: string): Result[EntryMeta, CowError] =
  ## Returns the metadata (`BlockRef`, version, size, CRC32) that `key` had
  ## inside frozen MVCC snapshot `snap`.
  var crc = 0'u32
  let r = lookupEntryAt(v, snap, key, addr crc)
  if r.isErr:
    return err(r.error)
  if not r.value.existed:
    return err(cowErr(cowNotFound, "key not found in snapshot"))
  let ent = r.value.ent
  ok(EntryMeta(
    handle: entryHandle(v.raw.id, ent), version: ent.version, size: ent.size, crc: crc,
    bindSeq: ent.bindSeq,
  ))

proc statAt*(v: Volume, snap: SnapId, key: uint64): Result[EntryMeta, CowError] =
  ## Big-endian `uint64` key overload of `statAt`.
  v.statAt(snap, cowKey(key))

proc statAt*(v: Volume, snap: SnapId, key: int64): Result[EntryMeta, CowError] =
  ## Signed `int64` key overload of `statAt`.
  v.statAt(snap, cowKey(key))

proc keysAt*(v: Volume, snap: SnapId): Result[seq[string], CowError] =
  ## Returns all keys inside frozen MVCC snapshot `snap` in sorted byte order.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  let raw = v.raw
  retainVolumeRef(raw)
  defer:
    dropVolumeRef(raw)
  if snap.isNil or snap.volId != raw.id:
    return err(cowErr(cowInvalidArg, "invalid snapshot handle"))
  var sd: SnapData
  withLock raw.lock:
    if raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    sd = findSnapLocked(raw, snap.slot, snap.snap)
    if sd.isNil or sd.releasedByUser:
      return err(cowErr(cowStaleHandle, "stale snapshot handle"))
    inc sd.activeCursors
    retainSnapMem(sd)
  defer:
    withLock raw.lock:
      if not raw.closed:
        let curSd = findSnapLocked(raw, snap.slot, snap.snap)
        if not curSd.isNil:
          if curSd.activeCursors > 0:
            dec curSd.activeCursors
          reclaimSnapshotIfUnusedLocked(raw, snap.slot, snap.snap)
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

proc prev*(c: VolumeCursor): bool =
  ## Steps `c` one entry against its configured direction (the previous key
  ## for a forward cursor, the next key for a reverse cursor) within its
  ## `[startKey, stopKey)` bounds (`O(1)` amortized, zero lock). Returns
  ## `false` and leaves `c` invalid when it steps past a bound. Then `seek`
  ## positions it again.
  if not c.valid():
    return false
  if not c.reverse:
    discard c.cur.prev()
  else:
    discard c.cur.next()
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

proc visitPinnedBlock(
    raw: ptr VolumeState,
    pinnedHdr: ptr BlockHeader,
    pinnedSlot: uint32,
    expectedCrc: uint32,
    doVerify: bool,
    offset, len: uint32,
    visitor: proc(bytes: openArray[byte]) {.gcsafe, raises: [].},
): Result[void, CowError] {.gcsafe.} =
  ## Runs the unlocked part of a pinned read: verifies the block CRC32 (when
  ## `doVerify`), calls `visitor` with `[offset, offset + len)`, and unpins.
  var corrupt = false
  try:
    let dp = dataPtr(pinnedHdr)
    if doVerify:
      let actualCrc = crc32(dp, int(pinnedHdr.len))
      if actualCrc != expectedCrc:
        corrupt = true
    if not corrupt:
      if len == 0'u32:
        var empty: array[0, byte]
        visitor(empty)
      else:
        visitor(toOpenArray(dp, int(offset), int(offset) + int(len) - 1))
  finally:
    withLock raw.lock:
      if corrupt:
        inc raw.bitRotDetected
      raw.arena.unpinReader(pinnedSlot, pinnedHdr)
  if corrupt:
    return err(cowErr(cowBitRot, "checksum mismatch (bit-rot detected)"))
  ok()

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
  let raw = v.raw
  retainVolumeRef(raw)
  defer:
    dropVolumeRef(raw)
  var pinnedHdr: ptr BlockHeader = nil
  var pinnedSlot: uint32 = 0
  var expectedCrc: uint32 = 0
  var doVerify = false
  withLock raw.lock:
    if raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    let pinRes = raw.arena.pinReader(h)
    if pinRes.isErr:
      return err(pinRes.error)
    pinnedHdr = pinRes.value.hdr
    pinnedSlot = pinRes.value.slot
    expectedCrc = pinRes.value.expectedCrc
    doVerify = raw.verifyOnRead
  # Unlocked zero-copy read phase (multiple OS threads run concurrently here!).
  visitPinnedBlock(raw, pinnedHdr, pinnedSlot, expectedCrc, doVerify, h.offset, h.len, visitor)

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
  let raw = v.raw
  retainVolumeRef(raw)
  defer:
    dropVolumeRef(raw)
  var pinnedHdr: ptr BlockHeader = nil
  var pinnedSlot: uint32 = 0
  var expectedCrc: uint32 = 0
  var doVerify = false
  withLock raw.lock:
    if raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    var ent: LiveEntry
    if not raw.entries.tryGet(key, ent):
      return err(cowErr(cowNotFound, "key not found"))
    let h = entryHandle(raw.id, ent)
    let pinRes = raw.arena.pinReader(h)
    if pinRes.isErr:
      return err(pinRes.error)
    pinnedHdr = pinRes.value.hdr
    pinnedSlot = pinRes.value.slot
    expectedCrc = pinRes.value.expectedCrc
    doVerify = raw.verifyOnRead
  visitPinnedBlock(raw, pinnedHdr, pinnedSlot, expectedCrc, doVerify, 0'u32, pinnedHdr.len, visitor)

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

proc readBytes*(v: Volume, key: int64): Result[seq[byte], CowError] =
  ## Atomically looks up and reads signed `int64` `key`'s bytes.
  v.readKeyBytes(cowKey(key))

proc readString*(v: Volume, h: BlockRef): Result[string, CowError] =
  ## Reads `h` as raw string bytes after verifying its CRC32 (single copy).
  var outStr: string
  let r = v.readView(
    h,
    proc(bytes: openArray[byte]) {.gcsafe, raises: [].} =
      if bytes.len > 0:
        outStr = newString(bytes.len)
        copyMem(addr outStr[0], unsafeAddr bytes[0], bytes.len),
  )
  if r.isErr:
    return err(r.error)
  ok(outStr)

proc readString*(v: Volume, key: string): Result[string, CowError] =
  ## Atomically looks up and reads `key` as a string after verifying its CRC32 (single copy).
  var outStr: string
  let r = v.readKeyView(
    key,
    proc(bytes: openArray[byte]) {.gcsafe, raises: [].} =
      if bytes.len > 0:
        outStr = newString(bytes.len)
        copyMem(addr outStr[0], unsafeAddr bytes[0], bytes.len),
  )
  if r.isErr:
    return err(r.error)
  ok(outStr)

proc readString*(v: Volume, key: uint64): Result[string, CowError] =
  ## Atomically looks up and reads big-endian `uint64` `key` as a string.
  v.readString(cowKey(key))

proc readString*(v: Volume, key: int64): Result[string, CowError] =
  ## Atomically looks up and reads signed `int64` `key` as a string.
  v.readString(cowKey(key))

proc volErrResult[T](e: CowError): Result[T, CowError] {.inline, gcsafe, raises: [].} =
  cowErrResult[T](e)

proc podFromSlot[T](src: ptr byte): T {.inline, gcsafe, raises: [].} =
  ## Copies POD bytes into `result` safely for both fixed-size arrays / `distinct`
  ## arrays (avoiding Nim 2.4.x C array-assignment codegen errors on closure-captured
  ## byte buffers) and `{.requiresInit.}` / `Opt`+`range` structs.
  when T is array or (T is distinct and distinctBase(T) is array):
    copyMem(addr result, src, sizeof(T))
  else:
    result = cast[ptr T](src)[]

proc readVal*[T](v: Volume, h: BlockRef): Result[T, CowError] =
  ## Reads a POD value (see `validatePodType`) directly from `h` with zero
  ## intermediate heap allocation.
  requirePodType(T)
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
  ## Atomically looks up `key` and reads a POD value (see `validatePodType`)
  ## without TOCTOU `cowStaleHandle` races under concurrent overwrites.
  requirePodType(T)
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

proc readVal*[T](v: Volume, key: int64): Result[T, CowError] =
  ## Atomically looks up signed `int64` `key` and reads a POD value.
  readVal[T](v, cowKey(key))

# Snapshot-pinned reads (`*At`): the snapshot stays pinned until the block is pinned.

proc readKeyViewAt*(
    v: Volume,
    snap: SnapId,
    key: string,
    visitor: proc(bytes: openArray[byte]) {.gcsafe, raises: [].},
): Result[void, CowError] =
  ## Looks up `key` inside frozen MVCC snapshot `snap` and pins its block
  ## while the snapshot is pinned (so a concurrent `releaseSnapshot` cannot
  ## make the read fail), then verifies CRC32 and calls `visitor` zero-copy
  ## outside the volume lock.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  let raw = v.raw
  retainVolumeRef(raw)
  defer:
    dropVolumeRef(raw)
  if snap.isNil or snap.volId != raw.id:
    return err(cowErr(cowInvalidArg, "invalid snapshot handle"))
  var sd: SnapData
  withLock raw.lock:
    if raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    sd = findSnapLocked(raw, snap.slot, snap.snap)
    if sd.isNil or sd.releasedByUser:
      return err(cowErr(cowStaleHandle, "stale snapshot handle"))
    inc sd.activeCursors
    retainSnapMem(sd)
  defer:
    withLock raw.lock:
      if not raw.closed:
        let curSd = findSnapLocked(raw, snap.slot, snap.snap)
        if not curSd.isNil:
          if curSd.activeCursors > 0:
            dec curSd.activeCursors
          reclaimSnapshotIfUnusedLocked(raw, snap.slot, snap.snap)
    releaseSnapMem(sd)
  var cur = initBorrowedCursor[string, LiveEntry](sd.root)
  if not (cur.seek(key) and cur.key() == key):
    return err(cowErr(cowNotFound, "key not found in snapshot"))
  let ent = cur.val()
  var pinnedHdr: ptr BlockHeader = nil
  var pinnedSlot: uint32 = 0
  var expectedCrc: uint32 = 0
  var doVerify = false
  withLock raw.lock:
    if raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    let pinRes = raw.arena.pinReader(entryHandle(raw.id, ent))
    if pinRes.isErr:
      return err(pinRes.error)
    pinnedHdr = pinRes.value.hdr
    pinnedSlot = pinRes.value.slot
    expectedCrc = pinRes.value.expectedCrc
    doVerify = raw.verifyOnRead
  visitPinnedBlock(raw, pinnedHdr, pinnedSlot, expectedCrc, doVerify, 0'u32, pinnedHdr.len, visitor)

proc readBytesAt*(v: Volume, snap: SnapId, key: string): Result[seq[byte], CowError] =
  ## Reads `key`'s bytes as they were inside frozen MVCC snapshot `snap`.
  var outBuf: seq[byte]
  let r = v.readKeyViewAt(
    snap,
    key,
    proc(bytes: openArray[byte]) {.gcsafe, raises: [].} =
      outBuf = @bytes,
  )
  if r.isErr:
    return err(r.error)
  ok(outBuf)

proc readBytesAt*(v: Volume, snap: SnapId, key: uint64): Result[seq[byte], CowError] =
  ## Big-endian `uint64` key overload of `readBytesAt`.
  v.readBytesAt(snap, cowKey(key))

proc readBytesAt*(v: Volume, snap: SnapId, key: int64): Result[seq[byte], CowError] =
  ## Signed `int64` key overload of `readBytesAt`.
  v.readBytesAt(snap, cowKey(key))

proc readStringAt*(v: Volume, snap: SnapId, key: string): Result[string, CowError] =
  ## Reads `key` as a string as it was inside frozen MVCC snapshot `snap`.
  var outStr: string
  let r = v.readKeyViewAt(
    snap,
    key,
    proc(bytes: openArray[byte]) {.gcsafe, raises: [].} =
      outStr = cowString(bytes),
  )
  if r.isErr:
    return err(r.error)
  ok(outStr)

proc readStringAt*(v: Volume, snap: SnapId, key: uint64): Result[string, CowError] =
  ## Big-endian `uint64` key overload of `readStringAt`.
  v.readStringAt(snap, cowKey(key))

proc readStringAt*(v: Volume, snap: SnapId, key: int64): Result[string, CowError] =
  ## Signed `int64` key overload of `readStringAt`.
  v.readStringAt(snap, cowKey(key))

proc readValAt*[T](v: Volume, snap: SnapId, key: string): Result[T, CowError] =
  ## Reads a POD value (see `validatePodType`) that `key` had inside frozen
  ## MVCC snapshot `snap`.
  requirePodType(T)
  var sizeMismatch = false
  var gotLen = 0
  var slot {.align: alignof(T).}: array[max(1, sizeof(T)), byte]
  let r = v.readKeyViewAt(
    snap,
    key,
    proc(bytes: openArray[byte]) {.gcsafe, raises: [].} =
      if bytes.len != sizeof(T):
        sizeMismatch = true
        gotLen = bytes.len
      elif sizeof(T) > 0:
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
  when sizeof(T) == 0:
    var val: T
    ok(val)
  else:
    ok(podFromSlot[T](addr slot[0]))

proc readValAt*[T](v: Volume, snap: SnapId, key: uint64): Result[T, CowError] =
  ## Big-endian `uint64` key overload of `readValAt`.
  readValAt[T](v, snap, cowKey(key))

proc readValAt*[T](v: Volume, snap: SnapId, key: int64): Result[T, CowError] =
  ## Signed `int64` key overload of `readValAt`.
  readValAt[T](v, snap, cowKey(key))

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
  if v.raw.readOnly:
    return err(volReadOnlyErr())
  when compileOption("threads"):
    if v.raw.dir.len > 0 and sync and not v.raw.closingOrClosed.load(moAcquire):
      var req = GroupCommitReq(
        kind: gckFlush,
        allowDuringClosing: tlsInHookRaw(v.raw),
      )
      let r = submitGroupCommit(v, req)
      if r.isErr:
        return err(r.error)
      return ok(req.outSeq)
  var info: FlushHookInfo
  var res: Result[uint64, CowError]
  var needAutoCompact = false
  var reservedHooks = false
  withLock v.raw.writeLock:
    res = flushUnderWriteLock(
      v.raw, sync = sync, outInfo = addr info, outNeedAutoCompact = addr needAutoCompact
    )
    withLock v.raw.lock:
      reservedHooks = reservePostMutationHooksLocked(
        v.raw, needAutoCompact, false, info.didFlush, allowDuringClosing = true
      )
  discard runPostMutationAutoCompactAndHooks(
    v,
    needAutoCompact = needAutoCompact,
    reservedHooks = reservedHooks,
    wantWrite = false,
    writeEv = default(VolumeWriteEvent),
    flushInfoInit = info,
  )
  res

proc save*(v: Volume): Result[uint64, CowError] =
  ## Compacts the live volume into an atomic, deduplicated CRC32 snapshot
  ## (`snapshot.cow.tmp` -> `fsync` -> rename -> `fsyncDir`) and truncates or
  ## trims `wal.cow` only AFTER the snapshot rename is durable.
  ##
  ## On healthy directory volumes, snapshot serialization and `fsync` run
  ## **non-blocking and streaming** over an internal O(1) CoW snapshot (64 KiB
  ## buffer) so concurrent readers, writers, and `flush()` calls do not stall.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  if v.raw.readOnly:
    return err(volReadOnlyErr())
  let raw = v.raw
  var reservedHooks = false
  withLock raw.lock:
    if isVolClosedForCallerLocked(raw):
      return err(cowErr(cowClosed, "volume is closed"))
    if not raw.hooks.onSave.isNil or not raw.hooks.onFlush.isNil:
      reservedHooks = reserveVolHookLocked(raw, allowDuringClosing = true)
  var info: SaveHookInfo
  var res: Result[uint64, CowError]
  if reservedHooks:
    tlsPushHookRaw(raw)
    defer:
      finishVolHook(raw)
    res = saveNonBlocking(v, autoCompacted = false, outInfo = addr info)
    if info.didPreFlush and not raw.hooks.onFlush.isNil and hookDispatchAllowed(raw):
      raw.hooks.onFlush(raw.hooks.ctx, v, info.preFlushEv)
    if info.didSave and not raw.hooks.onSave.isNil and hookDispatchAllowed(raw):
      raw.hooks.onSave(raw.hooks.ctx, v, info.saveEv)
  else:
    res = saveNonBlocking(v, autoCompacted = false, outInfo = addr info)
  res

proc unpinInternalSnapshot(raw: ptr VolumeState, slot: uint32, sid: uint64, sd: SnapData) {.gcsafe.} =
  withLock raw.lock:
    if not raw.closed:
      let curSd = findSnapLocked(raw, slot, sid)
      if not curSd.isNil:
        if curSd.activeCursors > 0:
          dec curSd.activeCursors
        reclaimSnapshotIfUnusedLocked(raw, slot, sid)
  releaseSnapMem(sd)

const VolumeOwnedFileNames = [
  "snapshot.cow", "snapshot.cow.tmp", "wal.cow", "wal.cow.tmp",
  "rollback.cow", "rollback.cow.tmp", ".lock",
]

proc checkBackupTargetIo(volDir, dest: string): Result[void, CowError] {.gcsafe.} =
  ## Refuses a `backupTo` target that names a file of the volume in `volDir`
  ## under any path, for example through a symbolic link to the directory,
  ## another letter case or a hard link. It also refuses the directory itself. The names are compared without letter
  ## case, because a filesystem that ignores letter case maps both names to
  ## one file.
  let refuse = err(cowErr(cowInvalidArg, "backup path `" & dest & "` names a file of the volume"))
  let volId = pathIdentity(volDir)
  if volId.isErr:
    return err(volId.error)
  let parent = parentDir(dest)
  let parentId = pathIdentity(if parent.len > 0: parent else: ".")
  if parentId.isErr:
    return err(parentId.error)
  if volId.value.isSome and parentId.value.isSome and volId.value.get() == parentId.value.get():
    let name = toLowerAscii(extractFilename(dest))
    for owned in VolumeOwnedFileNames:
      if name == owned:
        return refuse
  let destId = pathIdentity(dest)
  if destId.isErr:
    return err(destId.error)
  if destId.value.isSome:
    let did = destId.value.get()
    if volId.value.isSome and volId.value.get() == did:
      return refuse
    for owned in VolumeOwnedFileNames:
      let oid = pathIdentity(volDir / owned)
      if oid.isErr:
        return err(oid.error)
      if oid.value.isSome and oid.value.get() == did:
        return refuse
  ok()

proc backupTo*(v: Volume, destPath: string, sync = true): Result[uint64, CowError] =
  ## Hot online backup: writes the live state as a CRC32-verified `CSNP`
  ## snapshot file at `destPath` and returns its sequence number. It pins an
  ## O(1) internal snapshot and streams it through the 64 KiB `save()` writer
  ## to `destPath & ".tmp"`, `fsync`s it (`sync = true`), renames it to
  ## `destPath`, and syncs the parent directory (`sync = true`). The stream
  ## holds no volume lock, so concurrent readers and writers do not stall,
  ## and it never truncates, compacts or renames `wal.cow` or `snapshot.cow`.
  ##
  ## The image must match a WAL frame sequence. Thus, if the volume holds
  ## unflushed writes (or, with `sync = true`, frames that `fsync` has not
  ## made durable), `backupTo` first seals them with one `flush(sync = sync)`
  ## and fires `onFlush`, like `save()`. A read-only volume never writes.
  ## Works on disk, read-only and RAM volumes. Restore the image with
  ## `applySnapshotFromFile`, or open it as the `snapshot.cow` of a new
  ## directory.
  ##
  ## `destPath` must not name a file that this volume owns, also through a
  ## symbolic link, a hard link or another letter case (`cowInvalidArg`).
  ## The temporary file is `destPath & ".tmp." & <16 random hex digits>`. It
  ## is a new file (`O_EXCL` on POSIX, `CREATE_NEW` on Windows), so it never
  ## writes through an existing name. On error, `backupTo` removes only the
  ## temporary file that it made.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  if destPath.len == 0:
    return err(cowErr(cowInvalidArg, "backup path is empty"))
  let absRes = resolveStoreDir(destPath)
  if absRes.isErr:
    return err(absRes.error)
  let dest = absRes.value
  let raw = v.raw
  if raw.dir.len > 0:
    let ck = checkBackupTargetIo(raw.dir.toString(), dest)
    if ck.isErr:
      return err(ck.error)
  retainVolumeRef(raw)
  defer:
    dropVolumeRef(raw)

  var flushInfo: FlushHookInfo
  var reservedHooks = false
  var snapSeq = 0'u64
  var snapLineage = 0'u64
  var startEpoch = 0'u64
  var snapSid = 0'u64
  var snapSlot = 0'u32
  var sd: SnapData = nil
  acquire(raw.writeLock)
  block pinPhase:
    defer:
      release(raw.writeLock)
    var needFlush = false
    withLock raw.lock:
      if raw.closed or raw.hooksClosingDone or isVolClosedForCallerLocked(raw):
        return err(cowErr(cowClosed, "volume is closed"))
      needFlush = not raw.readOnly and raw.trackWal and
        (raw.pendingOpCount > 0 or (sync and raw.dir.len > 0 and not raw.walSynced))
    if needFlush:
      let fr = flushUnderWriteLock(raw, sync = sync, allowAutoCompact = false, outInfo = addr flushInfo)
      if fr.isErr:
        return err(fr.error)
    withLock raw.lock:
      if raw.closed:
        return err(cowErr(cowClosed, "volume is closed"))
      if raw.pendingOpCount > 0:
        return err(cowErr(cowIo, "unflushed writes remain after the backup flush"))
      snapSeq = raw.writtenFrameSeq
      snapLineage = raw.lineageId
      startEpoch = raw.stateEpoch
      (snapSid, snapSlot, sd) = takeSnapshotLocked(raw)
      sd.releasedByUser = true
      sd.activeCursors = 1
      retainSnapMem(sd)
      if flushInfo.didFlush:
        reservedHooks = reservePostMutationHooksLocked(raw, false, false, didFlush = true)
  defer:
    unpinInternalSnapshot(raw, snapSlot, snapSid, sd)
  if reservedHooks:
    discard runPostMutationAutoCompactAndHooks(
      v, needAutoCompact = false, reservedHooks = true, wantWrite = false,
      writeEv = default(VolumeWriteEvent), flushInfoInit = flushInfo,
    )

  # A new random name for each try. The exclusive create fails on a name that
  # exists, so a retry never removes a file of another writer.
  var tmpPath = ""
  var streamed: Result[SnapStreamResult, CowError]
  for attempt in 0 ..< 8:
    tmpPath = dest & ".tmp." & toHex(newRandomId64(), 16)
    streamed = streamPinnedSnapshotIo(
      raw, sd, snapSeq, snapLineage, startEpoch, tmpPath, sync = sync,
      createMode = omCreateExclusive,
    )
    if streamed.isOk:
      break
    let exists = fileExistsStrict(tmpPath)
    if exists.isErr or not exists.value:
      break
  if streamed.isErr:
    return err(streamed.error)
  let rn = renameFileAtomic(tmpPath, dest)
  if rn.isErr:
    return err(rn.error)
  if sync:
    let parent = parentDir(dest)
    let dr = fsyncDir(if parent.len > 0: parent else: ".")
    if dr.isErr:
      return err(dr.error)
  ok(snapSeq)

proc exportFramesEx*(
    v: Volume, sinceSeq: uint64 = 0'u64, includeUnsynced = false, maxBytes = 0'i64
): Result[tuple[bytes: seq[byte], lastSeq: uint64], CowError] =
  ## Exports raw CRC32-framed WAL bytes for the frames after `sinceSeq`,
  ## together with the exact `lastSeq` captured atomically under the volume lock
  ## (avoiding the race of reading `v.stats()` after export).
  ##
  ## * By default it exports only frames that `fsync` made durable
  ##   (`<= stats().durableFrameSeq`), so a follower never receives a frame
  ##   that a power loss on the leader can still erase. Set
  ##   `includeUnsynced = true` to also export frames written with
  ##   `flush(sync = false)` (up to `stats().writtenFrameSeq`).
  ## * `maxBytes > 0` stops before the frame that would make the result larger
  ##   than `maxBytes`. The result always holds at least one complete frame
  ##   when a frame is available, even if that frame is larger than `maxBytes`.
  ## * If `sinceSeq` is not before the export limit, the result is empty and
  ##   `lastSeq == sinceSeq`.
  ##
  ## Uses an in-memory per-frame WAL offset index so incremental shipping reads
  ## only the requested tail (`O(newBytes)` via `pread`) outside `v.raw.lock`
  ## (serialized under `writeLock`, so concurrent readers never stall). Returns
  ## `cowSeqGap` if the leader has already compacted past `sinceSeq`, or if
  ## `sinceSeq` is after the last written frame.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  acquire(v.raw.writeLock)
  defer:
    release(v.raw.writeLock)

  var isDisk = false
  var wp = ""
  var targetEndSeq = 0'u64
  var walSize = 0'i64
  var startOff = 0'i64
  var endOff = 0'i64
  var haveFastRange = false
  var frameIdx: seq[WalFrameIndexEntry]
  var ramBuf: seq[byte]
  var ramFallbackBuf: seq[byte]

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
    if sinceSeq > v.raw.writtenFrameSeq:
      return err(
        cowErr(
          cowSeqGap,
          "sinceSeq #" & $sinceSeq & " exceeds writtenFrameSeq #" & $v.raw.writtenFrameSeq,
        )
      )
    let limitSeq =
      if includeUnsynced: v.raw.writtenFrameSeq
      else: v.raw.syncedFrameSeq
    if sinceSeq >= limitSeq:
      return ok((newSeq[byte](), sinceSeq))

    targetEndSeq = limitSeq
    walSize = v.raw.walSize
    isDisk = v.raw.dir.len > 0
    if isDisk:
      wp = walPath(v.raw.dir.toString())

    let idxLen = v.raw.walFrameIndex.len
    if idxLen > 0:
      var lo = 0
      var hi = idxLen
      while lo < hi:
        let mid = lo + ((hi - lo) shr 1)
        if v.raw.walFrameIndex[mid].seqNo <= sinceSeq:
          lo = mid + 1
        else:
          hi = mid
      if lo < idxLen:
        let copyLen = idxLen - lo
        frameIdx = newSeq[WalFrameIndexEntry](copyLen)
        copyMem(addr frameIdx[0], addr v.raw.walFrameIndex.data[lo], copyLen * sizeof(WalFrameIndexEntry))
      else:
        frameIdx = @[v.raw.walFrameIndex[idxLen - 1]]
      if lo < idxLen and v.raw.walFrameIndex[lo].seqNo == sinceSeq + 1'u64 and
          v.raw.walFrameIndex[idxLen - 1].seqNo >= targetEndSeq:
        # Walk the index to the export limit and the byte budget.
        startOff = v.raw.walFrameIndex[lo].offset
        var i = lo
        var budgetEnd = targetEndSeq
        var total = 0'i64
        while i < idxLen and v.raw.walFrameIndex[i].seqNo <= targetEndSeq:
          let e = v.raw.walFrameIndex[i]
          let fl = int64(e.length)
          if maxBytes > 0'i64 and total > 0'i64 and total + fl > maxBytes:
            break
          total += fl
          budgetEnd = e.seqNo
          endOff = e.offset + fl
          inc i
        targetEndSeq = budgetEnd
        haveFastRange = true

    if not isDisk:
      if haveFastRange and startOff >= 0'i64 and endOff > startOff and endOff <= int64(v.raw.ramWal.len):
        let n = int(endOff - startOff)
        ramBuf = newSeq[byte](n)
        copyMem(addr ramBuf[0], addr v.raw.ramWal.data[int(startOff)], n)
      else:
        ramFallbackBuf = v.raw.ramWal.toSeq()

  template sliceOk(sl: untyped): bool =
    sl.bytes.len > 0 and sl.slicedFirstSeq == sinceSeq + 1'u64 and
      (sl.lastSeq == targetEndSeq or (sl.budgetCut and sl.lastSeq < targetEndSeq))

  # Unlocked disk I/O & CRC32 verification (under `writeLock`, `v.raw.lock` free!).
  if isDisk:
    if haveFastRange and startOff >= 0'i64 and endOff > startOff and endOff <= walSize and
        (endOff - startOff) <= int64(high(int)):
      let fRes = openOsFile(wp, omRead)
      if fRes.isErr:
        return err(fRes.error)
      var rf = fRes.value
      var tailBuf = newSeq[byte](int(endOff - startOff))
      let pr = osPreadExact(rf, addr tailBuf[0], tailBuf.len, startOff)
      closeOsFile(rf)
      if pr.isOk:
        let sliced = sliceWalFramesAfter(tailBuf, sinceSeq, frameIdx, stopAtSeq = targetEndSeq)
        if sliced.bytes.len > 0 and sliced.slicedFirstSeq == sinceSeq + 1'u64 and
            sliced.lastSeq == targetEndSeq:
          return ok((sliced.bytes, sliced.lastSeq))
    let wRes = readAllBytes(wp)
    if wRes.isErr:
      return err(wRes.error)
    let sliced = sliceWalFramesAfter(
      wRes.value, sinceSeq, frameIdx, stopAtSeq = targetEndSeq, maxBytes = maxBytes
    )
    if not sliceOk(sliced):
      return err(
        cowErr(
          cowSeqGap,
          "WAL does not contain continuous frames starting at #" & $(sinceSeq + 1'u64) &
          "; snapshot catch-up required",
        )
      )
    return ok((sliced.bytes, sliced.lastSeq))

  if ramBuf.len > 0:
    let sliced = sliceWalFramesAfter(ramBuf, sinceSeq, frameIdx, stopAtSeq = targetEndSeq)
    if sliced.bytes.len > 0 and sliced.slicedFirstSeq == sinceSeq + 1'u64 and
        sliced.lastSeq == targetEndSeq:
      return ok((sliced.bytes, sliced.lastSeq))
    # Fallback full RAM scan only if fast slice failed.
    withLock v.raw.lock:
      ramFallbackBuf = v.raw.ramWal.toSeq()
  let sliced = sliceWalFramesAfter(
    ramFallbackBuf, sinceSeq, frameIdx, stopAtSeq = targetEndSeq, maxBytes = maxBytes
  )
  if not sliceOk(sliced):
    return err(
      cowErr(
        cowSeqGap,
        "RAM WAL does not contain continuous frames starting at #" & $(sinceSeq + 1'u64) &
        "; snapshot catch-up required",
      )
    )
  ok((sliced.bytes, sliced.lastSeq))

proc exportFrames*(v: Volume, sinceSeq: uint64 = 0'u64): Result[seq[byte], CowError] =
  ## Exports raw CRC32-framed WAL bytes for all synced frames after `sinceSeq`
  ## (for leader-follower replication or offline replay). Prefer `exportFramesEx`
  ## in continuous shippers so `lastSeq` is captured atomically under lock.
  let r = exportFramesEx(v, sinceSeq = sinceSeq)
  if r.isErr:
    return err(r.error)
  ok(r.value.bytes)

proc exportSnapshotLocked(v: Volume): Result[seq[byte], CowError] =
  ## Caller holds `v.raw.writeLock`. Returns `@[]` if no snapshot exists yet.
  var dirStr = ""
  var expectedSize = 0'i64
  var expectedCrc = 0'u32
  var ramOut: seq[byte]
  var sp = ""
  withLock v.raw.lock:
    if v.raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    dirStr = v.raw.dir.toString()
    if dirStr.len > 0:
      expectedSize = v.raw.snapSize
      expectedCrc = v.raw.snapCrc
      sp = baseSnapPath(v.raw, dirStr)
    else:
      ramOut = v.raw.ramSnap.toSeq()
  if dirStr.len == 0:
    return ok(ramOut)
  let sRes = readAllBytesEx(sp, expectedSize = expectedSize)
  if sRes.isErr:
    return err(sRes.error)
  if not sRes.value.exists:
    if expectedSize != 0:
      return err(cowErr(cowCorrupt, "missing snapshot at " & sp))
    return ok(newSeq[byte]())
  let checked = verifySnapshotCrc(sRes.value.data)
  if checked.isErr:
    return err(checked.error)
  if checked.value != expectedCrc:
    return err(cowErr(cowCorrupt, "snapshot changed at " & sp))
  ok(sRes.value.data)

proc exportSnapshot*(v: Volume): Result[seq[byte], CowError] =
  ## Exports the latest durable CRC32 snapshot bytes (call `save()` first to
  ## include recent WAL frames). Returns `@[]` if the volume has no snapshot
  ## yet. A missing or changed on-disk image is an error once a snapshot has
  ## been installed. Prefer `exportSnapshotEx` in shippers.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  withLock v.raw.writeLock:
    return exportSnapshotLocked(v)

proc exportSnapshotEx*(
    v: Volume
): Result[tuple[bytes: seq[byte], snapSeq: uint64], CowError] =
  ## Exports the latest durable snapshot together with its sequence number,
  ## both read atomically under `writeLock`. Ship `bytes` with
  ## `applySnapshot`, then resume frame shipping with
  ## `exportFramesEx(sinceSeq = snapSeq)`. Returns `cowNotFound` if no
  ## snapshot exists yet (call `save()` first).
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  withLock v.raw.writeLock:
    let r = exportSnapshotLocked(v)
    if r.isErr:
      return err(r.error)
    if r.value.len == 0:
      return err(cowErr(cowNotFound, "no snapshot on disk; call save() first"))
    var hdr: SnapshotHeader
    let hc = checkSnapshotHeader(r.value, hdr)
    if hc.isErr:
      return err(hc.error)
    return ok((r.value, hdr.lastFrameSeq))

type SnapImageSource = object
  ## The bytes of a verified snapshot image that an install writes to disk.
  case isFile: bool
  of true:
    file: OsFile ## Open source file; the install reads it again.
  of false:
    data: ptr UncheckedArray[byte]
  size: int64       ## Image size in bytes.
  crc: uint32       ## Footer CRC32 that the verification pass computed.
  lineageId: uint64 ## Lineage ID in the verified header.
  lastSeq: uint64   ## `lastFrameSeq` in the verified header.

proc copyFileImageIo(
    src: SnapImageSource, dstFile: ptr OsFile, dstBuf: ptr CBuf
): Result[void, CowError] {.gcsafe.} =
  ## Copies the file image `src` to `dstFile` or to `dstBuf` through a 64 KiB
  ## buffer. It writes the header that the verification pass checked, the
  ## body, and then the verified CRC as the footer. It reads the source again,
  ## so it returns `cowCorrupt` if the header, the body or the footer of the
  ## source changed after the verification pass.
  if src.size < int64(SnapMinSize):
    return err(cowErr(cowCorrupt, "snapshot truncated"))
  var hdrBytes: array[SnapHeaderSize, byte]
  let hr = osPreadExact(src.file, addr hdrBytes[0], SnapHeaderSize, 0'i64)
  if hr.isErr:
    return err(hr.error)
  var hdr: SnapshotHeader
  if checkSnapshotHeader(hdrBytes, hdr).isErr or hdr.lineageId != src.lineageId or
      hdr.lastFrameSeq != src.lastSeq:
    return err(cowErr(cowCorrupt, "snapshot file changed while it was installed"))

  template emit(data: openArray[byte]): untyped =
    if not dstFile.isNil:
      let wr = osWriteAll(dstFile[], data)
      if wr.isErr:
        return err(wr.error)
    else:
      dstBuf[].addBytes(data)

  emit(hdrBytes)
  var buf = newSeq[byte](StreamBufCap)
  let bodyEnd = src.size - 4'i64
  var crc = snapCrcSeed(hdrBytes)
  var pos = int64(SnapHeaderSize)
  while pos < bodyEnd:
    let n = int(min(bodyEnd - pos, int64(buf.len)))
    let pr = osPreadExact(src.file, addr buf[0], n, pos)
    if pr.isErr:
      return err(pr.error)
    crc = crc32Update(crc, buf.toOpenArray(0, n - 1))
    emit(buf.toOpenArray(0, n - 1))
    pos += int64(n)
  var footer: array[4, byte]
  let fr = osPreadExact(src.file, addr footer[0], 4, bodyEnd)
  if fr.isErr:
    return err(fr.error)
  if (not crc) != src.crc or storedSnapshotCrc(footer) != src.crc:
    return err(cowErr(cowCorrupt, "snapshot file changed while it was installed"))
  for i in 0 ..< 4:
    footer[i] = byte((src.crc shr (8 * i)) and 0xFF'u32)
  emit(footer)
  ok()

proc copyImageToFileIo(src: SnapImageSource, dst: string): Result[void, CowError] {.gcsafe.} =
  ## Writes the image to `dst` and syncs it. A file source must still match
  ## the verified header and CRC32 (see `copyFileImageIo`).
  if not src.isFile:
    return writeAllBytes(dst, toOpenArray(src.data, 0, int(src.size) - 1), sync = true)
  let oRes = openOsFile(dst, omWriteTruncCreate)
  if oRes.isErr:
    return err(oRes.error)
  var df = oRes.value
  defer: closeOsFile(df)
  let cr = copyFileImageIo(src, addr df, nil)
  if cr.isErr:
    return cr
  osSync(df)

proc copyImageToCBuf(src: SnapImageSource, dst: var CBuf): Result[void, CowError] {.gcsafe.} =
  ## Copies the image into libc memory for a RAM volume. A file source must
  ## still match the verified header and CRC32 (see `copyFileImageIo`).
  if not src.isFile:
    dst.addRaw(src.data, int(src.size))
    return ok()
  copyFileImageIo(src, nil, addr dst)

func nextSafeGenBase(maxGen: uint64): uint64 {.inline.} =
  ## Generation base for an arena that a caller builds under `writeLock` but
  ## without `lock`. While `writeLock` is held, no block is allocated or
  ## patched, so only reclaims of old slots move `maxGen`, and each slot by at
  ## most 1. Thus `maxGen + 2` stays above every old handle generation.
  if maxGen >= high(uint64) - 2'u64: 1'u64 else: maxGen + 2'u64

proc installSnapshotUnderWriteLock(
    v: Volume,
    src: SnapImageSource,
    nextArena: var BlockArena,
    nextEntries: var BTree[string, LiveEntry],
    builtSeq: uint64,
    newLineage: uint64,
    sync: bool,
): Result[uint64, CowError] {.gcsafe.} =
  ## Installs a verified, fully built replacement state. The caller holds
  ## `writeLock` (from `acquireWriteLockWaitSave`) and NOT `lock`, and checked
  ## the install under `lock`. Every writer needs `writeLock`, so the checks
  ## stay true. Disk I/O runs without `lock`, so readers never stall. Readers
  ## see the old state until the swap. Destroys `nextArena`/`nextEntries` on
  ## failure.
  let raw = v.raw
  var installed = false
  defer:
    if not installed:
      nextEntries.clear()
      nextArena.destroyArena()
  var dirStr = ""
  var curSeq = 0'u64
  var curLineage = 0'u64
  var pendingRollback = false
  withLock raw.lock:
    if raw.closeState != csOpen:
      return err(cowErr(cowClosed, "volume is closed"))
    dirStr = raw.dir.toString()
    curSeq = raw.writtenFrameSeq
    curLineage = raw.lineageId
    pendingRollback = raw.rollbackPending

  if dirStr.len == 0:
    var buf: CBuf
    let cr = copyImageToCBuf(src, buf)
    if cr.isErr:
      buf.freeBuf()
      return err(cr.error)
    withLock raw.lock:
      raw.ramSnap.freeBuf()
      raw.ramSnap = buf
      raw.ramWal.clear()
      swapInStateLocked(raw, nextArena, nextEntries, builtSeq, builtSeq, src.size, src.crc, src.lineageId, 0'i64)
      installed = true
      raw.lineageId = newLineage
    return ok(builtSeq)

  if pendingRollback:
    # Finish an earlier committed install first, so that its `rollback.cow`
    # cannot replace this newer image on the next open.
    let fin = finishPendingRollbackIo(dirStr)
    if fin.isErr:
      return err(fin.error)
    withLock raw.lock:
      raw.rollbackPending = false

  let wp = walPath(dirStr)
  if builtSeq < curSeq or newLineage != curLineage:
    let tmpP = rollbackTmpPath(dirStr)
    let rp = rollbackPath(dirStr)
    # Phase 1: write the image to `rollback.cow` and make the name durable.
    let wt = copyImageToFileIo(src, tmpP)
    if wt.isErr:
      discard unlinkFileSafe(tmpP, syncDir = false)
      return err(wt.error)
    let rn = renameFileAtomic(tmpP, rp)
    if rn.isErr:
      return err(rn.error)
    let dr = fsyncDir(dirStr)
    if dr.isErr:
      # The commit point is not durable. Try to cancel the install.
      if unlinkFileSafe(rp, syncDir = false).isOk:
        # The unlink is not durable yet, so a power loss can bring back
        # `rollback.cow`. The next durable WAL write syncs the directory
        # first, so no new frame can become durable before the cancel.
        withLock raw.lock:
          raw.walDirSynced = false
        return err(dr.error)
      # `rollback.cow` stays, so a reopen installs it. Its name is possibly
      # not durable, so the old WAL must stay until a directory sync
      # succeeds. Show the image in RAM and block WAL writes. Then `save()`
      # or a reopen syncs the directory first and finishes the install.
      closeOsFile(raw.walFile)
      withLock raw.lock:
        swapInStateLocked(raw, nextArena, nextEntries, builtSeq, builtSeq, src.size, src.crc, src.lineageId, 0'i64)
        installed = true
        raw.lineageId = newLineage
        raw.rollbackPending = true
        raw.walPoisoned = true
        raw.walSynced = false
        raw.walDirSynced = false
        # `swapInStateLocked` marked the image durable. But a power loss can
        # remove the name `rollback.cow` and bring back the old history. No
        # frame of the history in RAM is durable yet.
        raw.syncedFrameSeq = 0'u64
      return err(
        cowErr(
          dr.error.kind,
          $dr.error & " (the snapshot install is pending, and save() or a reopen finishes it)",
        )
      )
    # Phase 2: the install is committed. Empty the old WAL, then rename.
    closeOsFile(raw.walFile)
    let fin = finishPendingRollbackIo(dirStr, nameDurable = true)
    withLock raw.lock:
      swapInStateLocked(raw, nextArena, nextEntries, builtSeq, builtSeq, src.size, src.crc, src.lineageId, 0'i64)
      installed = true
      raw.lineageId = newLineage
      if fin.isErr:
        # Live RAM already shows the committed image. Block WAL writes until
        # `save()` or a reopen finishes the install on disk.
        raw.rollbackPending = true
        raw.walPoisoned = true
        raw.walSynced = false
        raw.walDirSynced = false
      else:
        raw.rollbackPending = false
        raw.walDirSynced = true
    if fin.isErr:
      let e = fin.error
      return err(
        cowErr(e.kind, $e & " (snapshot install passed its commit point; save() or reopen finishes it)")
      )
    return ok(builtSeq)

  # Forward install in the same history: rename the snapshot FIRST and empty
  # the WAL AFTER, so a rename failure or a kill never drops acknowledged WAL
  # frames (reopen ignores stale frames <= builtSeq).
  let tmpP = snapTmpPath(dirStr)
  let wt = copyImageToFileIo(src, tmpP)
  if wt.isErr:
    discard unlinkFileSafe(tmpP, syncDir = false)
    return err(wt.error)
  let rn = renameFileAtomic(tmpP, snapPath(dirStr))
  if rn.isErr:
    return err(rn.error)
  var priorSynced = 0'u64
  withLock raw.lock:
    let oldWalSize = raw.walSize
    let oldWalPoisoned = raw.walPoisoned
    priorSynced = raw.syncedFrameSeq
    swapInStateLocked(raw, nextArena, nextEntries, builtSeq, builtSeq, src.size, src.crc, src.lineageId, oldWalSize)
    installed = true
    raw.lineageId = newLineage
    raw.walPoisoned = oldWalPoisoned
    raw.walDirSynced = false
    # Until the directory sync below succeeds, a power loss can bring back the
    # old snapshot with the old WAL. That state holds the frames up to
    # `priorSynced` only. Other threads read `syncedFrameSeq` while the sync
    # runs, so set it before `lock` is released.
    raw.walSynced = false
    raw.syncedFrameSeq = min(priorSynced, raw.writtenFrameSeq)
  # Sync the new name before the WAL shrinks, also with `sync = false`. If a
  # power loss keeps the empty WAL and the old snapshot, durable frames go.
  let dr = fsyncDir(dirStr)
  if dr.isErr:
    return err(dr.error)
  withLock raw.lock:
    raw.walDirSynced = true
    # The new snapshot name is durable now, and it holds every frame up to
    # `builtSeq`.
    markWalSyncedLocked(raw)
  let tw = truncateWalZeroUnderWriteLock(raw, wp, sync = sync)
  if tw.isErr:
    return err(tw.error)
  ok(builtSeq)

proc checkSnapshotInstallLocked(
    st: ptr VolumeState, imageSeq: uint64, allowRollback: bool
): Result[void, CowError] {.gcsafe.} =
  if st.closeState != csOpen:
    return err(cowErr(cowClosed, "volume is closed"))
  if st.pendingOpCount > 0:
    return err(
      cowErr(cowInvalidArg, "cannot apply snapshot while local unflushed writes are pending")
    )
  if imageSeq < st.writtenFrameSeq and not allowRollback:
    return err(
      cowErr(
        cowSeqGap,
        "snapshot seq #" & $imageSeq & " is older than local writtenFrameSeq #" &
        $st.writtenFrameSeq & " (pass allowRollback = true to force)",
      )
    )
  ok()

proc applySnapshot*(
    v: Volume, raw: openArray[byte], sync = true, allowRollback = false
): Result[uint64, CowError] =
  ## Installs a CRC32-verified snapshot image exported from a leader, replacing
  ## the follower's live state and resetting its WAL cleanly for catch-up. The
  ## volume takes the snapshot's `lineageId` (it keeps its own if the image
  ## has none).
  ## * Rejects pending local unflushed writes (`cowInvalidArg`) and sequence
  ##   rollbacks (`cowSeqGap`) unless `allowRollback = true`.
  ## * Validates `maxBytes` and builds the replacement arena/B-tree off-line
  ##   BEFORE touching disk or mutating live state. Writers wait on
  ##   `writeLock`. Readers never wait for the build or the disk I/O.
  ## * Forward install in the same history: writes and syncs
  ##   `snapshot.cow.tmp`, renames it to `snapshot.cow` and syncs the directory
  ##   (when `sync = true`) BEFORE it empties `wal.cow`. Reopen skips WAL frames
  ##   that the snapshot already holds.
  ## * Rollback (`allowRollback = true`) or a change of history: uses a
  ##   crash-atomic two-phase install that always syncs, even with
  ##   `sync = false`:
  ##   1. Write and sync `rollback.cow.tmp`.
  ##   2. Rename it to `rollback.cow` and sync the directory. This is the
  ##      commit point.
  ##   3. Empty `wal.cow` and sync it.
  ##   4. Rename `rollback.cow` to `snapshot.cow` and sync the directory.
  ##
  ##   A crash before step 2 keeps the old state. After step 2, `openVolume`
  ##   (or `save()`) finishes steps 3 and 4. Thus a crash never mixes the old
  ##   WAL with the new snapshot and never loses both states.
  ## * An earlier install that passed its commit point but did not finish is
  ##   finished first.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  if v.raw.readOnly:
    return err(volReadOnlyErr())
  if raw.len == 0:
    return err(cowErr(cowCorrupt, "snapshot payload is empty"))
  let checkRes = decodeSnapshot(raw)
  if checkRes.isErr:
    return err(checkRes.error)
  let decSnap = checkRes.value
  acquireWriteLockWaitSave(v.raw)
  defer:
    release(v.raw.writeLock)
  var genBase = 0'u64
  var maxBytes = 0'u64
  var maxKeys = 0'u64
  var curLineage = 0'u64
  withLock v.raw.lock:
    let ck = checkSnapshotInstallLocked(v.raw, decSnap.lastFrameSeq, allowRollback)
    if ck.isErr:
      return err(ck.error)
    genBase = nextSafeGenBase(v.raw.arena.maxGen)
    maxBytes = v.raw.arena.maxBytes
    maxKeys = v.raw.maxKeys
    curLineage = v.raw.lineageId

  # Build the complete replacement arena & B-tree off-line BEFORE touching disk.
  var nextArena: BlockArena
  var nextEntries: BTree[string, LiveEntry]
  var builtSeq = 0'u64
  var emptyFrames: array[0, WalFrame]
  let buildRes = buildStateFromDecoded(
    v.raw.id,
    maxBytes,
    genBase,
    hasSnap = true,
    decSnap = decSnap,
    walFrames = emptyFrames,
    outArena = nextArena,
    outEntries = nextEntries,
    outSeq = builtSeq,
    bindSeq = addr v.raw.nextBindSeq,
    maxKeys = maxKeys,
  )
  if buildRes.isErr:
    return err(buildRes.error)
  let newLineage = if decSnap.lineageId != 0'u64: decSnap.lineageId else: curLineage
  let src = SnapImageSource(
    isFile: false,
    data: cast[ptr UncheckedArray[byte]](unsafeAddr raw[0]),
    size: int64(raw.len),
    crc: storedSnapshotCrc(raw),
    lineageId: decSnap.lineageId,
    lastSeq: decSnap.lastFrameSeq,
  )
  installSnapshotUnderWriteLock(v, src, nextArena, nextEntries, builtSeq, newLineage, sync)

proc applySnapshotFromFile*(
    v: Volume, srcPath: string, sync = true, allowRollback = false
): Result[uint64, CowError] =
  ## Installs the `CSNP` snapshot file at `srcPath` (for example a `backupTo`
  ## image) like `applySnapshot`, without ever holding the whole file in a
  ## `seq[byte]`: it verifies the header and the whole-file CRC32 through a
  ## 64 KiB buffer, streams the image into a new arena (peak RAM is about the
  ## old state plus the new state), then copies the file into place with the
  ## same forward or crash-atomic two-phase `rollback.cow` protocol. A file
  ## that changes after its verification gives `cowCorrupt`.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  if v.raw.readOnly:
    return err(volReadOnlyErr())
  if srcPath.len == 0:
    return err(cowErr(cowInvalidArg, "snapshot path is empty"))
  let absRes = resolveStoreDir(srcPath)
  if absRes.isErr:
    return err(absRes.error)
  let oRes = openOsFile(absRes.value, omRead)
  if oRes.isErr:
    return err(oRes.error)
  var sf = oRes.value
  defer: closeOsFile(sf)
  let szRes = osFileSize(sf)
  if szRes.isErr:
    return err(szRes.error)
  let size = szRes.value
  if size == 0'i64:
    return err(cowErr(cowCorrupt, "snapshot file is empty (0 bytes)"))
  var verifiedCrc = 0'u32
  var hdr: SnapshotHeader
  let vr = streamVerifySnapshotFile(sf, size, verifiedCrc, hdr)
  if vr.isErr:
    return err(vr.error)

  acquireWriteLockWaitSave(v.raw)
  defer:
    release(v.raw.writeLock)
  var genBase = 0'u64
  var maxBytes = 0'u64
  var maxKeys = 0'u64
  var curLineage = 0'u64
  withLock v.raw.lock:
    let ck = checkSnapshotInstallLocked(v.raw, hdr.lastFrameSeq, allowRollback)
    if ck.isErr:
      return err(ck.error)
    genBase = nextSafeGenBase(v.raw.arena.maxGen)
    maxBytes = v.raw.arena.maxBytes
    maxKeys = v.raw.maxKeys
    curLineage = v.raw.lineageId

  var nextArena = initArena(v.raw.id, maxBytes = maxBytes, genBase = genBase)
  var nextEntries = initBTree[string, LiveEntry]()
  var builtSeq = 0'u64
  var loadedCrc = 0'u32
  let lr = streamLoadSnapshotInto(
    sf, size, nextArena, nextEntries, builtSeq, addr v.raw.nextBindSeq, maxKeys,
    outBodyCrc = addr loadedCrc,
  )
  if lr.isErr or loadedCrc != verifiedCrc:
    nextEntries.clear()
    nextArena.destroyArena()
    if lr.isErr:
      return err(lr.error)
    return err(cowErr(cowCorrupt, "snapshot file changed while it was loaded"))
  let newLineage = if hdr.lineageId != 0'u64: hdr.lineageId else: curLineage
  let src = SnapImageSource(
    isFile: true, file: sf, size: size, crc: verifiedCrc,
    lineageId: hdr.lineageId, lastSeq: hdr.lastFrameSeq,
  )
  installSnapshotUnderWriteLock(v, src, nextArena, nextEntries, builtSeq, newLineage, sync)

proc applyFrames*(
    v: Volume,
    raw: openArray[byte],
    stopAtSeq = 0'u64,
    sync = true,
    persist = true,
): Result[int, CowError] =
  ## Applies a replication stream from `exportFramesEx`, returning the number
  ## of frames applied.
  ## * Verifies every frame first: CRC32, format, strict sequence continuity
  ##   (`seqNo == writtenFrameSeq + 1`), lineage, and op/quota validity.
  ## * Every frame must carry the follower's `lineageId`, or `cowSeqGap`
  ##   returns (ship a snapshot with `applySnapshot` instead). An empty
  ##   follower (no frames, no keys and no snapshot) takes the stream's
  ##   lineage. A follower with a snapshot, also an empty one at seq 0, keeps
  ##   the lineage of that snapshot.
  ## * `stopAtSeq > 0` stops after frame `stopAtSeq` (point-in-time recovery).
  ##   `0` applies every frame. The order, the continuity and the lineage of
  ##   the whole stream are checked first, also after `stopAtSeq`.
  ## * Reserves all new value blocks, then appends all new frames to
  ##   `wal.cow` in ONE write and (with `sync = true`) ONE `fsync`, before it
  ##   changes live RAM. An I/O error leaves the follower unchanged.
  ## * Fires `onFlush` and runs `autoCompactWalBytes` compaction outside the
  ##   locks, like `flush()`.
  ## * On RAM volumes, `persist = false` replays without recording the frames.
  ##   It advances `writtenFrameSeq` but not `durableFrameSeq`. Before resuming
  ##   durable writes, use `save()` to keep the replayed state or `crash()` to
  ##   return to the last durable state.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  if v.raw.readOnly:
    return err(volReadOnlyErr())
  let stopSeq = if stopAtSeq == 0'u64: high(uint64) else: stopAtSeq
  var applied = 0
  var flushInfo: FlushHookInfo
  var needAutoCompact = false
  var reservedHooks = false
  var staged: seq[ReservedBlock]
  defer: freeStaged(staged)
  withLock v.raw.writeLock:
    var isDisk = false
    var canUnlockIo = false
    var toApply: seq[WalFrame]
    var adoptLineage = 0'u64
    var sliceStart = 0
    var sliceEnd = 0
    var opCount = 0

    template applyAllLocked() =
      let baseOff =
        if isDisk: v.raw.walSize
        else: int64(v.raw.ramWal.len)
      if not isDisk and persist:
        v.raw.ramWal.addBytes(raw.toOpenArray(sliceStart, sliceEnd - 1))
      var opIdx = 0
      for frame in toApply:
        for op in frame.ops:
          let r = applyOpLocked(v.raw, op, stagedAt(staged, opIdx))
          inc opIdx
          if r.isErr:
            return err(
              cowErr(r.error.kind, "applyFrames failed at seq #" & $frame.seqNo & ": " & $r.error)
            )
        if isDisk or persist:
          let fStart = int(frame.fileOffset)
          recordWalFrameOffsetLocked(
            v.raw, frame.seqNo, baseOff + int64(fStart - sliceStart),
            raw.toOpenArray(fStart, fStart + frame.frameLen - 1),
          )
      if isDisk:
        v.raw.walSize += int64(sliceEnd - sliceStart)
      elif persist:
        v.raw.walSize = int64(v.raw.ramWal.len)
      if adoptLineage != 0'u64:
        v.raw.lineageId = adoptLineage
      if isDisk or persist:
        markWalWrittenLocked(v.raw, toApply[^1].seqNo, sync or not isDisk)
      else:
        # Volatile replay records no frame, so a `crash()` returns to the last
        # recoverable frame. `durableFrameSeq` stays there until `save()`.
        v.raw.writtenFrameSeq = toApply[^1].seqNo
        v.raw.walSynced = false
      applied = toApply.len
      if isDisk or persist:
        # Volatile RAM replay (`persist = false`) records no frame, so it
        # fires no `onFlush` and never compacts.
        flushInfo.didFlush = true
        flushInfo.flushEv = VolumeFlushEvent(
          seqNo: toApply[^1].seqNo,
          opsFlushed: opCount,
          frameBytes: int64(sliceEnd - sliceStart),
          walBytes: v.raw.walSize,
          snapshotBytes: v.raw.snapSize,
          synced: sync or not isDisk,
        )
        needAutoCompact = shouldAutoCompactLocked(v.raw)
        reservedHooks = reservePostMutationHooksLocked(
          v.raw, needAutoCompact, wantWrite = false, didFlush = true
        )

    withLock v.raw.lock:
      if v.raw.closeState != csOpen:
        return err(cowErr(cowClosed, "volume is closed"))
      isDisk = v.raw.dir.len > 0
      if isDisk and not persist:
        return err(cowErr(cowInvalidArg, "persist=false is only valid for RAM-only volumes"))
      if not isDisk and not v.raw.trackWal and persist:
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
      if decoded.unsupported:
        return err(cowErr(cowUnsupportedFormat, "replication stream holds a frame with an unsupported format"))
      if decoded.truncatedTail or decoded.corruptMiddle:
        return err(cowErr(cowCorrupt, "corrupted or truncated WAL frame in stream"))
      if decoded.mixedLineage:
        return err(cowErr(cowSeqGap, "replication stream mixes two database histories"))

      # Every frame must belong to the follower's history. An empty follower
      # takes the history of the stream. A follower with a snapshot keeps the
      # lineage of that snapshot, also if the snapshot is empty at seq 0.
      let followerEmpty =
        v.raw.writtenFrameSeq == 0'u64 and v.raw.syncedFrameSeq == 0'u64 and
        v.raw.entries.len == 0 and v.raw.snapSize == 0'i64
      var expectLineage = v.raw.lineageId
      if followerEmpty and decoded.lineageId != 0'u64:
        expectLineage = decoded.lineageId
      for frame in decoded.frames:
        if frame.lineageId == 0'u64:
          return err(cowErr(cowCorrupt, "replication frame #" & $frame.seqNo & " has no lineage ID"))
        if frame.lineageId != expectLineage:
          return err(
            cowErr(
              cowSeqGap,
              "replication frame #" & $frame.seqNo & " belongs to another database history (lineage " &
              $frame.lineageId & ", follower " & $v.raw.lineageId & "); snapshot catch-up required",
            )
          )

      # Check the order and the continuity of the whole stream before the stop
      # point applies, so a gap that skips `stopAtSeq` is an error.
      var prevStreamSeq = 0'u64
      var expectedNext = v.raw.writtenFrameSeq + 1'u64
      for frame in decoded.frames:
        if prevStreamSeq > 0'u64 and frame.seqNo <= prevStreamSeq:
          return err(
            cowErr(
              cowSeqGap,
              "non-monotonic or duplicate WAL frame sequence #" & $frame.seqNo &
              " after #" & $prevStreamSeq,
            )
          )
        prevStreamSeq = frame.seqNo
        if frame.seqNo <= v.raw.writtenFrameSeq:
          continue
        if frame.seqNo != expectedNext:
          return err(
            cowErr(
              cowSeqGap,
              "WAL replication sequence gap: expected #" & $expectedNext &
              ", got #" & $frame.seqNo,
            )
          )
        inc expectedNext
        if frame.seqNo <= stopSeq:
          toApply.add(frame)
      if toApply.len == 0:
        return ok(0)
      if followerEmpty and expectLineage != v.raw.lineageId:
        adoptLineage = expectLineage
      sliceStart = int(toApply[0].fileOffset)
      sliceEnd = int(toApply[^1].fileOffset) + toApply[^1].frameLen

      # Pre-validate ALL frames' ops and reserve their blocks BEFORE any write.
      var allOps: seq[WalOp]
      for frame in toApply:
        for op in frame.ops:
          allOps.add(op)
      opCount = allOps.len
      var worstAlloc = 0'u64
      if allOps.len > 0:
        var allocSizes: seq[int64]
        let preVal = validateOpsBatchLocked(
          v.raw, allOps, includePendingWal = false, outWorstAlloc = addr worstAlloc,
          outAllocSizes = addr allocSizes,
        )
        if preVal.isErr:
          return err(preVal.error)
        let stagedRes = stageOpAllocs(allocSizes, staged)
        if stagedRes.isErr:
          return err(stagedRes.error)
      canUnlockIo = isDisk and canUnlockForQuotaLocked(v.raw, worstAlloc)

      if not canUnlockIo:
        # Write-before-apply: persist BEFORE mutating live RAM!
        if isDisk:
          let a = appendWalFrameDiskLocked(v.raw, raw.toOpenArray(sliceStart, sliceEnd - 1), sync = sync)
          if a.isErr:
            return err(a.error)
        applyAllLocked()

    if canUnlockIo:
      # Disk mode with quota headroom: persist the verified slice with
      # `v.raw.lock` UNLOCKED across `osSync`, then apply under lock.
      let a = appendWalFrameDiskUnderWriteLock(v.raw, raw.toOpenArray(sliceStart, sliceEnd - 1), sync = sync)
      if a.isErr:
        return err(a.error)
      withLock v.raw.lock:
        applyAllLocked()

  let hr = runPostMutationAutoCompactAndHooks(
    v, needAutoCompact, reservedHooks, false, default(VolumeWriteEvent), flushInfo
  )
  if hr.isErr:
    return err(hr.error)
  ok(applied)

# --- Deterministic Fault Injection (Simulation / Chaos) ----------------------

proc injectBitRot*(v: Volume, h: BlockRef): Result[void, CowError] =
  ## Test hook: flips 1 bit in `h`'s stored block without updating its CRC32 so
  ## the next read detects bit-rot cleanly (`cowBitRot`). Must not be called
  ## concurrently with active unlocked readers on the same block.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  if v.raw.readOnly:
    return err(volReadOnlyErr())
  withLock v.raw.writeLock:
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
  if v.raw.readOnly:
    return err(volReadOnlyErr())
  var res: Result[tuple[recoveredSeq: uint64, truncatedTail: bool], CowError]
  var reservedCrashHook = false
  block crashBlock:
    acquireWriteLockWaitSave(v.raw)
    defer:
      release(v.raw.writeLock)
    withLock v.raw.lock:
      if v.raw.closeState != csOpen:
        return err(cowErr(cowClosed, "volume is closed"))
      inc v.raw.crashesSimulated
      var tornBytes: seq[byte]
      if corruptTail:
        var tornRes =
          if v.raw.pendingOpCount > 0:
            buildWalFrameFromRawOps(
              v.raw.writtenFrameSeq + 1'u64,
              v.raw.lineageId,
              v.raw.pendingOpCount,
              v.raw.pendingOpBuf.data,
              v.raw.pendingOpBuf.len,
            )
          else:
            encodeWalFrame(
              v.raw.writtenFrameSeq + 1'u64,
              [WalOp(kind: CowOpKind.Put, key: "torn", data: cowBytes("partial-write"))],
              lineageId = v.raw.lineageId,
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
        res = recoverFromDiskLocked(v.raw, dirStr)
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

# --- Non-mutating bit-rot scrubber (`verify`) --------------------------------

type VolumeVerifyReport* = object
  ## Result of a `Volume.verify` scrub. It counts what the scrub checked.
  ramBlocksChecked*: int    ## Live RAM blocks whose CRC32 was checked.
  ramBytesChecked*: uint64  ## Payload bytes of those blocks.
  snapshotVerified*: bool   ## `snapshot.cow` (or a committed `rollback.cow`) passed its checks.
  walFramesVerified*: int   ## `wal.cow` frames whose header CRC and frame CRC32 were checked.
  walBytesVerified*: int64  ## Bytes of those frames.

proc verifyWalPrefixIo(
    f: OsFile, walSize: int64, lineage, baseSeq, writtenSeq: uint64, outFrames: var int
): Result[void, CowError] {.gcsafe.} =
  ## Streams every frame in `[0, walSize)` and checks its header CRC, its
  ## frame CRC32, its lineage, and that the frames after `baseSeq` (the
  ## snapshot sequence) follow each other, with a 64 KiB buffer.
  ##
  ## Frames at or below `baseSeq` can only come before the first frame after
  ## `baseSeq`. The last frame must be `writtenSeq`, the last frame that the
  ## volume wrote. Thus an older log of the same size and history, which a
  ## recovery replays to a different state, fails with `cowCorrupt`.
  var prevSeq = baseSeq
  var hdr: array[WalHeaderSize, byte]
  var chunk = newSeq[byte](StreamBufCap)
  var pos = 0'i64
  while pos < walSize:
    if pos + int64(WalHeaderSize) > walSize:
      return err(cowErr(cowCorrupt, "truncated WAL frame header at byte " & $pos))
    let hr = osPreadExact(f, addr hdr[0], WalHeaderSize, pos)
    if hr.isErr:
      return err(hr.error)
    var h: WalHeader
    case checkWalHeader(hdr, h)
    of whcBad:
      return err(cowErr(cowCorrupt, "corrupted WAL frame header at byte " & $pos))
    of whcUnsupported:
      return err(cowErr(cowUnsupportedFormat, "WAL frame at byte " & $pos & " has an unsupported format"))
    of whcValid:
      discard
    let payloadStart = pos + int64(WalHeaderSize)
    let frameEnd = payloadStart + int64(h.payloadLen)
    if frameEnd > walSize:
      return err(cowErr(cowCorrupt, "WAL frame #" & $h.seqNo & " passes the end of the WAL"))
    if h.lineageId != 0'u64 and lineage != 0'u64 and h.lineageId != lineage:
      return err(cowErr(cowCorrupt, "WAL frame #" & $h.seqNo & " belongs to another database history"))
    if h.seqNo > baseSeq:
      if h.seqNo != prevSeq + 1'u64:
        return err(
          cowErr(cowCorrupt, "WAL frame #" & $h.seqNo & " does not follow frame #" & $prevSeq)
        )
      prevSeq = h.seqNo
    elif prevSeq > baseSeq:
      return err(
        cowErr(cowCorrupt, "stale WAL frame #" & $h.seqNo & " follows frame #" & $prevSeq)
      )
    var c = walFrameCrcSeed(hdr)
    var off = payloadStart
    while off < frameEnd:
      let n = int(min(int64(chunk.len), frameEnd - off))
      let pr = osPreadExact(f, addr chunk[0], n, off)
      if pr.isErr:
        return err(pr.error)
      c = crc32Update(c, chunk.toOpenArray(0, n - 1))
      off += int64(n)
    if (not c) != h.frameCrc:
      return err(cowErr(cowBitRot, "WAL frame #" & $h.seqNo & " checksum mismatch"))
    inc outFrames
    pos = frameEnd
  if prevSeq != writtenSeq:
    return err(
      cowErr(
        cowCorrupt,
        "WAL ends at frame #" & $prevSeq & ", but the volume wrote frame #" & $writtenSeq,
      )
    )
  ok()

proc verify*(v: Volume, checkDisk = true): Result[VolumeVerifyReport, CowError] =
  ## Scrubs the volume without any change in RAM or on disk.
  ## * RAM: pins an O(1) internal snapshot and checks the CRC32 of every live
  ##   block outside the volume lock (also with `verifyOnRead = false`),
  ##   through brief 64-block reader pins. A mismatch returns `cowBitRot` and
  ##   counts in `stats().bitRotDetected`.
  ## * Disk (`checkDisk = true` on a directory volume): streams `snapshot.cow`
  ##   (header and whole-file CRC32, which must match the image the volume
  ##   loaded or saved) and the valid prefix of `wal.cow` (header CRC, frame
  ##   CRC32, lineage) through a 64 KiB buffer, and truncates nothing. It
  ##   holds `writeLock` for this part, so writers wait and readers do not.
  ##   Returns `cowCorrupt`, `cowBitRot` or `cowUnsupportedFormat`.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  let raw = v.raw
  retainVolumeRef(raw)
  defer:
    dropVolumeRef(raw)
  var report: VolumeVerifyReport
  var sid = 0'u64
  var slot = 0'u32
  var sd: SnapData = nil
  var epoch = 0'u64
  withLock raw.lock:
    if raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    (sid, slot, sd) = takeSnapshotLocked(raw)
    sd.releasedByUser = true
    sd.activeCursors = 1
    retainSnapMem(sd)
    epoch = raw.stateEpoch
  block ramScrub:
    defer:
      unpinInternalSnapshot(raw, slot, sid, sd)
    var slotOrder: seq[tuple[slot: uint32, gen: uint64]]
    var seen = initTable[uint32, bool]()
    var cur = initBorrowedCursor[string, LiveEntry](sd.root)
    if cur.seekFirst():
      while cur.valid:
        let ent = cur.val()
        if ent.slot notin seen:
          seen[ent.slot] = true
          slotOrder.add((ent.slot, ent.gen))
        discard cur.next()
    const PinBatch = 64
    var idx = 0
    while idx < slotOrder.len:
      let batchLen = min(PinBatch, slotOrder.len - idx)
      var pinned: array[PinBatch, tuple[slot: uint32, hdr: ptr BlockHeader]]
      var pinErr: CowError
      var hasPinErr = false
      withLock raw.lock:
        if raw.closed:
          pinErr = cowErr(cowClosed, "volume is closed")
          hasPinErr = true
        elif raw.stateEpoch != epoch:
          pinErr = cowErr(cowIo, "volume state changed during verify")
          hasPinErr = true
        else:
          var pinnedCount = 0
          for b in 0 ..< batchLen:
            let item = slotOrder[idx + b]
            let si = int(item.slot)
            if si < 0 or si >= raw.arena.slots.len:
              pinErr = cowErr(cowIo, "verify block slot unavailable")
              hasPinErr = true
              break
            let sl = raw.arena.slots[si]
            if sl.hdr.isNil or sl.gen != item.gen:
              pinErr = cowErr(cowIo, "verify block invalidated")
              hasPinErr = true
              break
            inc sl.hdr.readerRefs
            pinned[pinnedCount] = (item.slot, sl.hdr)
            inc pinnedCount
          if hasPinErr:
            for u in 0 ..< pinnedCount:
              raw.arena.unpinReader(pinned[u].slot, pinned[u].hdr)
      if hasPinErr:
        return err(pinErr)
      var bitRot = false
      var bytes = 0'u64
      for b in 0 ..< batchLen:
        let hdr = pinned[b].hdr
        if crc32(dataPtr(hdr), int(hdr.len)) != hdr.crc:
          bitRot = true
          break
        bytes += uint64(hdr.len)
      withLock raw.lock:
        if bitRot:
          inc raw.bitRotDetected
        for b in 0 ..< batchLen:
          raw.arena.unpinReader(pinned[b].slot, pinned[b].hdr)
      if bitRot:
        return err(cowErr(cowBitRot, "checksum mismatch in a live block (bit-rot detected)"))
      report.ramBlocksChecked += batchLen
      report.ramBytesChecked += bytes
      idx += batchLen

  if not checkDisk or raw.dir.len == 0:
    return ok(report)
  acquire(raw.writeLock)
  defer:
    release(raw.writeLock)
  var dirStr = ""
  var snapSize = 0'i64
  var snapCrc = 0'u32
  var fromRollback = false
  var walSize = 0'i64
  var lineage = 0'u64
  var snapLineage = 0'u64
  var baseSeq = 0'u64
  var writtenSeq = 0'u64
  withLock raw.lock:
    if raw.closed:
      return err(cowErr(cowClosed, "volume is closed"))
    dirStr = raw.dir.toString()
    snapSize = raw.snapSize
    snapCrc = raw.snapCrc
    fromRollback = raw.snapFromRollback
    walSize = raw.walSize
    lineage = raw.lineageId
    snapLineage = raw.snapLineage
    baseSeq = raw.walBaseSeq
    writtenSeq = raw.writtenFrameSeq
  let sp = if fromRollback: rollbackPath(dirStr) else: snapPath(dirStr)
  let sfRes = openOsFile(sp, omRead)
  if sfRes.isErr:
    if sfRes.error.kind != cowNotFound:
      return err(sfRes.error)
    if snapSize != 0'i64:
      return err(cowErr(cowCorrupt, "missing snapshot at " & sp))
  else:
    var sf = sfRes.value
    defer: closeOsFile(sf)
    if snapSize == 0'i64:
      return err(cowErr(cowCorrupt, "unexpected snapshot at " & sp))
    let szRes = osFileSize(sf)
    if szRes.isErr:
      return err(szRes.error)
    var crc = 0'u32
    var hdr: SnapshotHeader
    let vr = streamVerifySnapshotFile(sf, szRes.value, crc, hdr)
    if vr.isErr:
      return err(vr.error)
    if szRes.value != snapSize or crc != snapCrc or hdr.lineageId != snapLineage or
        hdr.lastFrameSeq != baseSeq:
      return err(cowErr(cowCorrupt, "snapshot changed at " & sp))
    report.snapshotVerified = true
  if fromRollback:
    # The WAL belongs to the history that the committed install replaced.
    return ok(report)
  let wp = walPath(dirStr)
  let wfRes = openOsFile(wp, omRead)
  if wfRes.isErr:
    if wfRes.error.kind != cowNotFound:
      return err(wfRes.error)
    if walSize != 0'i64:
      return err(cowErr(cowCorrupt, "missing WAL at " & wp))
    return ok(report)
  var wf = wfRes.value
  defer: closeOsFile(wf)
  let wszRes = osFileSize(wf)
  if wszRes.isErr:
    return err(wszRes.error)
  if wszRes.value < walSize:
    return err(cowErr(cowCorrupt, "WAL is shorter than its tracked size at " & wp))
  var frames = 0
  let wv = verifyWalPrefixIo(wf, walSize, lineage, baseSeq, writtenSeq, frames)
  if wv.isErr:
    return err(wv.error)
  report.walFramesVerified = frames
  report.walBytesVerified = walSize
  ok(report)

# --- Serializable Optimistic MVCC Transactions (`VolumeTx` / `transact`) -----

type
  TxDelRange = object
    startKey: string
    hasStop: bool
    stopKey: string

  OwnedTxSnap = object
    vol: Volume
    snap: SnapId
    active: bool

  VolumeTxObj = object
    vol: Volume
    snap: SnapId
    snapOwner: OwnedTxSnap
    maxBytes: uint64
    readSet: Table[string, TxReadEntry]
    writeOverlay: Table[string, Opt[seq[byte]]]
    deletedRanges: seq[TxDelRange]
    batch: WriteBatch
    closed: bool
    didCommit: bool

  VolumeTx* = ref VolumeTxObj
    ## Optimistic serializable MVCC transaction over a `Volume`.
    ##
    ## * Reads execute against a frozen O(1) MVCC snapshot (`snap`) with
    ##   read-your-own-writes overlay and record every read key's exact
    ##   `(existed, version, slot, gen, bindSeq)` in `readSet`. `bindSeq` is
    ##   new for each write of a key, so a delete followed by a clone of the
    ##   same block back to the key is a conflict too.
    ## * Writes stage into an atomic `WriteBatch`.
    ## * `commit()` atomically validates the entire `readSet` under `vol.lock`,
    ##   returning `cowVersionMismatch` if any read key was created, modified,
    ##   or deleted since `beginTx()`, and atomically commits `batch` (with
    ##   WAL-before-RAM when `flushNow = true` or `syncOnWrite = true`).
    ## * Releases its internal snapshot automatically on `commit()`, `abort()`,
    ##   or ARC/ORC destruction.
    ## * `committed(tx)` tells whether `commit()` applied the writes. A
    ##   post-commit hook error (for example from `onWrite`) does not undo them.

proc `=copy`(dest: var OwnedTxSnap, src: OwnedTxSnap) {.error.}
proc `=dup`(src: OwnedTxSnap): OwnedTxSnap {.error.}

proc `=destroy`(o: OwnedTxSnap) =
  if o.active and not o.snap.isNil and not o.vol.raw.isNil:
    discard o.vol.releaseSnapshot(o.snap)
  `=destroy`(o.vol)

proc `=copy`(dest: var VolumeTxObj, src: VolumeTxObj) {.error.}
proc `=dup`(src: VolumeTxObj): VolumeTxObj {.error.}

proc beginTx*(v: Volume): Result[VolumeTx, CowError] =
  ## Begins an optimistic serializable MVCC transaction on `v` backed by an
  ## O(1) Copy-on-Write snapshot. Commit with `tx.commit(...)` or discard with
  ## `tx.abort()`.
  if v.raw.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  if v.raw.readOnly:
    return err(volReadOnlyErr())
  let sRes = v.snapshot()
  if sRes.isErr:
    return err(sRes.error)
  var maxB = 0'u64
  withLock v.raw.lock:
    maxB = v.raw.arena.maxBytes
  ok(
    VolumeTx(
      vol: v,
      snap: sRes.value,
      snapOwner: OwnedTxSnap(vol: v, snap: sRes.value, active: true),
      maxBytes: maxB,
      readSet: initTable[string, TxReadEntry](),
      writeOverlay: initTable[string, Opt[seq[byte]]](),
      closed: false,
    )
  )

func committed*(tx: VolumeTx): bool {.inline.} =
  ## Returns `true` once `commit()` has applied `tx`'s writes to the volume,
  ## even if `commit()` then returned an error from a post-commit hook.
  ## Retry a transaction only when this is `false`.
  not tx.isNil and tx.didCommit

proc abort*(tx: VolumeTx) =
  ## Discards staged writes and releases `tx`'s MVCC snapshot. Idempotent.
  if tx.isNil or tx.closed:
    return
  tx.closed = true
  tx.snapOwner.active = false
  let s = tx.snap
  tx.snap = SnapId()
  if not s.isNil and not tx.vol.raw.isNil:
    discard tx.vol.releaseSnapshot(s)

proc txReadOpt(tx: VolumeTx, key: string): Result[Opt[seq[byte]], CowError] {.gcsafe.} =
  if tx.isNil or tx.closed:
    return err(cowErr(cowClosed, "transaction is closed"))
  if key in tx.writeOverlay:
    return ok(tx.writeOverlay.getOrDefault(key))
  for dr in tx.deletedRanges:
    if key >= dr.startKey and (not dr.hasStop or key < dr.stopKey):
      return ok(Opt.none(seq[byte]))
  let lr = lookupEntryAt(tx.vol, tx.snap, key)
  if lr.isErr:
    return err(lr.error)
  let (existed, ent) = lr.value
  if key notin tx.readSet:
    tx.readSet[key] = TxReadEntry(
      existed: existed,
      version: ent.version,
      slot: ent.slot,
      gen: ent.gen,
      bindSeq: ent.bindSeq,
    )
  if not existed:
    return ok(Opt.none(seq[byte]))
  let br = tx.vol.readBytes(entryHandle(tx.vol.raw.id, ent))
  if br.isErr:
    return err(br.error)
  ok(Opt.some(br.value))

proc exists*(tx: VolumeTx, key: string): Result[bool, CowError] =
  ## Checks whether `key` exists inside `tx` (recording `key` in `tx`'s
  ## conflict read-set unless already staged by `tx`).
  if tx.isNil or tx.closed:
    return err(cowErr(cowClosed, "transaction is closed"))
  if key in tx.writeOverlay:
    return ok(tx.writeOverlay.getOrDefault(key).isSome)
  for dr in tx.deletedRanges:
    if key >= dr.startKey and (not dr.hasStop or key < dr.stopKey):
      return ok(false)
  let lr = lookupEntryAt(tx.vol, tx.snap, key)
  if lr.isErr:
    return err(lr.error)
  let (existed, ent) = lr.value
  if key notin tx.readSet:
    tx.readSet[key] = TxReadEntry(
      existed: existed,
      version: ent.version,
      slot: ent.slot,
      gen: ent.gen,
      bindSeq: ent.bindSeq,
    )
  ok(existed)

proc exists*(tx: VolumeTx, key: uint64): Result[bool, CowError] =
  tx.exists(cowKey(key))

proc exists*(tx: VolumeTx, key: int64): Result[bool, CowError] =
  tx.exists(cowKey(key))

proc readBytes*(tx: VolumeTx, key: string): Result[seq[byte], CowError] =
  ## Reads `key`'s bytes inside `tx` (seeing staged writes or frozen MVCC
  ## snapshot) and records `key` in `tx`'s serializable read-set.
  let r = txReadOpt(tx, key)
  if r.isErr:
    return err(r.error)
  if r.value.isNone:
    return err(cowErr(cowNotFound, "key not found"))
  ok(r.value.get())

proc readBytes*(tx: VolumeTx, key: uint64): Result[seq[byte], CowError] =
  tx.readBytes(cowKey(key))

proc readBytes*(tx: VolumeTx, key: int64): Result[seq[byte], CowError] =
  tx.readBytes(cowKey(key))

proc readString*(tx: VolumeTx, key: string): Result[string, CowError] =
  ## Reads `key` as a string inside `tx` and records `key` in `tx`'s read-set.
  let r = tx.readBytes(key)
  if r.isErr:
    return err(r.error)
  ok(cowString(r.value))

proc readString*(tx: VolumeTx, key: uint64): Result[string, CowError] =
  tx.readString(cowKey(key))

proc readString*(tx: VolumeTx, key: int64): Result[string, CowError] =
  tx.readString(cowKey(key))

proc readVal*[T](tx: VolumeTx, key: string): Result[T, CowError] =
  ## Reads a POD value inside `tx` (see `validatePodType`) and records `key` in
  ## `tx`'s read-set.
  requirePodType(T)
  let r = tx.readBytes(key)
  if r.isErr:
    return volErrResult[T](r.error)
  if r.value.len != sizeof(T):
    return volErrResult[T](
      cowErr(
        cowCodec,
        "POD size mismatch: key has " & $r.value.len & " bytes, expected " & $sizeof(T),
      )
    )
  when sizeof(T) == 0:
    var val: T
    ok(val)
  else:
    var slot {.align: alignof(T).}: array[sizeof(T), byte]
    copyMem(addr slot[0], unsafeAddr r.value[0], sizeof(T))
    ok(podFromSlot[T](addr slot[0]))

proc readVal*[T](tx: VolumeTx, key: uint64): Result[T, CowError] =
  readVal[T](tx, cowKey(key))

proc readVal*[T](tx: VolumeTx, key: int64): Result[T, CowError] =
  readVal[T](tx, cowKey(key))

proc put*(tx: VolumeTx, key: string, data: openArray[byte]) =
  ## Stages a `Put` write inside `tx` (visible immediately to subsequent reads
  ## in `tx`; committed atomically by `tx.commit()`).
  if tx.isNil or tx.closed:
    return
  tx.batch.put(key, data)
  tx.writeOverlay[key] = Opt.some(@data)

proc put*(tx: VolumeTx, key: uint64, data: openArray[byte]) =
  tx.put(cowKey(key), data)

proc put*(tx: VolumeTx, key: int64, data: openArray[byte]) =
  tx.put(cowKey(key), data)

proc put*(tx: VolumeTx, key: string, text: string) =
  tx.put(key, text.toOpenArrayByte(0, text.len - 1))

proc put*(tx: VolumeTx, key: uint64, text: string) =
  tx.put(cowKey(key), text.toOpenArrayByte(0, text.len - 1))

proc put*(tx: VolumeTx, key: int64, text: string) =
  tx.put(cowKey(key), text.toOpenArrayByte(0, text.len - 1))

proc putVal*[T](tx: VolumeTx, key: string, val: T) =
  ## Stages a POD value write inside `tx` (see `validatePodType`).
  requirePodType(T)
  when sizeof(T) == 0:
    var empty: array[0, byte]
    tx.put(key, empty)
  else:
    var buf: array[sizeof(T), byte]
    copyMem(addr buf[0], unsafeAddr val, sizeof(T))
    tx.put(key, buf)

proc putVal*[T](tx: VolumeTx, key: uint64, val: T) =
  tx.putVal(cowKey(key), val)

proc putVal*[T](tx: VolumeTx, key: int64, val: T) =
  tx.putVal(cowKey(key), val)

proc patch*(
    tx: VolumeTx, key: string, offset: int, delta: openArray[byte]
): Result[void, CowError] =
  ## Stages a CoW partial `patch` inside `tx`, recording `key` in `tx`'s
  ## conflict read-set and updating `tx`'s read-your-own-writes view.
  if tx.isNil or tx.closed:
    return err(cowErr(cowClosed, "transaction is closed"))
  if offset < 0:
    return err(cowErr(cowInvalidArg, "negative patch offset"))
  if int64(offset) > int64(high(uint32)):
    return err(cowErr(cowFull, "patch offset exceeds 4GB limit"))
  let endPos64 = uint64(offset) + uint64(delta.len)
  if endPos64 > uint64(high(uint32)) or endPos64 + uint64(sizeof(BlockHeader)) > uint64(high(int)):
    return err(cowErr(cowFull, "patched block exceeds maximum 4GB size"))
  let curRes = txReadOpt(tx, key)
  if curRes.isErr:
    return err(curRes.error)
  var curBytes = if curRes.value.isSome: curRes.value.get() else: newSeq[byte]()
  let newLen64 = max(uint64(curBytes.len), endPos64)
  if tx.maxBytes > 0'u64 and newLen64 > tx.maxBytes:
    return err(cowErr(cowFull, "volume full (ENOSPC)"))
  if int(newLen64) > curBytes.len:
    curBytes.setLen(int(newLen64))
  if delta.len > 0:
    copyMem(addr curBytes[offset], unsafeAddr delta[0], delta.len)
  tx.batch.patch(key, offset, delta)
  tx.writeOverlay[key] = Opt.some(curBytes)
  ok()

proc patch*(tx: VolumeTx, key: uint64, offset: int, delta: openArray[byte]): Result[void, CowError] =
  tx.patch(cowKey(key), offset, delta)

proc patch*(tx: VolumeTx, key: int64, offset: int, delta: openArray[byte]): Result[void, CowError] =
  tx.patch(cowKey(key), offset, delta)

proc patch*(tx: VolumeTx, key: string, offset: int, delta: string): Result[void, CowError] =
  tx.patch(key, offset, delta.toOpenArrayByte(0, delta.len - 1))

proc patch*(tx: VolumeTx, key: uint64, offset: int, delta: string): Result[void, CowError] =
  tx.patch(cowKey(key), offset, delta.toOpenArrayByte(0, delta.len - 1))

proc patch*(tx: VolumeTx, key: int64, offset: int, delta: string): Result[void, CowError] =
  tx.patch(cowKey(key), offset, delta.toOpenArrayByte(0, delta.len - 1))

proc clone*(tx: VolumeTx, srcKey, dstKey: string): Result[void, CowError] =
  ## Stages a `clone` inside `tx`, recording `srcKey` in `tx`'s conflict
  ## read-set (and copying `srcKey`'s bytes into `tx`'s read-your-own-writes
  ## overlay; the committed WAL op and block ref on `Volume` are O(1) reflink).
  let srcRes = tx.readBytes(srcKey)
  if srcRes.isErr:
    return err(srcRes.error)
  tx.batch.clone(srcKey, dstKey)
  tx.writeOverlay[dstKey] = Opt.some(srcRes.value)
  ok()

proc clone*(tx: VolumeTx, srcKey, dstKey: uint64): Result[void, CowError] =
  tx.clone(cowKey(srcKey), cowKey(dstKey))

proc clone*(tx: VolumeTx, srcKey, dstKey: int64): Result[void, CowError] =
  tx.clone(cowKey(srcKey), cowKey(dstKey))

proc del*(tx: VolumeTx, key: string) =
  ## Stages a `Del` operation inside `tx`.
  if tx.isNil or tx.closed:
    return
  tx.batch.del(key)
  tx.writeOverlay[key] = Opt.none(seq[byte])

proc del*(tx: VolumeTx, key: uint64) =
  tx.del(cowKey(key))

proc del*(tx: VolumeTx, key: int64) =
  tx.del(cowKey(key))

proc delRange*(
    tx: VolumeTx,
    startKey = Opt.none(string),
    stopKey = Opt.none(string),
) =
  ## Stages a `DelRange` operation `[startKey, stopKey)` inside `tx`.
  if tx.isNil or tx.closed:
    return
  let sk = startKey.get("")
  let hasStop = stopKey.isSome
  let ek = if hasStop: stopKey.get() else: ""
  tx.batch.delRange(sk, ek, hasStop = hasStop)
  tx.deletedRanges.add(TxDelRange(startKey: sk, hasStop: hasStop, stopKey: ek))
  var toClear: seq[string]
  for k in tx.writeOverlay.keys:
    if k >= sk and (not hasStop or k < ek):
      toClear.add(k)
  for k in toClear:
    tx.writeOverlay[k] = Opt.none(seq[byte])

proc delRange*(tx: VolumeTx, startKey, stopKey: string) =
  tx.delRange(Opt.some(startKey), Opt.some(stopKey))

proc delPrefix*(tx: VolumeTx, prefix: string) =
  let (hasStop, stopKey) = prefixStop(prefix)
  tx.delRange(
    startKey = if prefix.len > 0: Opt.some(prefix) else: Opt.none(string),
    stopKey = if hasStop: Opt.some(stopKey) else: Opt.none(string),
  )

proc commit*(
    tx: VolumeTx, flushNow = false, sync = true
): Result[void, CowError] =
  ## Atomically validates `tx`'s read-set against live state and commits all
  ## staged writes in one atomic `WriteBatch` (returning `cowVersionMismatch`
  ## on any concurrent modification to a read key). Always releases `tx`'s
  ## internal snapshot on both success and failure.
  if tx.isNil or tx.closed:
    return err(cowErr(cowClosed, "transaction is closed"))
  let v = tx.vol
  if v.raw.isNil:
    tx.abort()
    return err(cowErr(cowInvalidArg, "volume is nil"))
  defer:
    tx.abort()

  if tx.batch.ops.len == 0:
    var emptyEffSync = sync
    withLock v.raw.lock:
      if v.raw.closeState != csOpen:
        return err(cowErr(cowClosed, "volume is closed"))
      let sd = findSnapLocked(v.raw, tx.snap.slot, tx.snap.snap)
      if sd.isNil or sd.releasedByUser:
        return err(cowErr(cowVersionMismatch, "transaction snapshot invalidated before commit"))
      for k, expected in tx.readSet.pairs:
        var liveEnt: LiveEntry
        let liveExisted = v.raw.entries.tryGet(k, liveEnt)
        if not readEntryStillLive(expected, liveExisted, liveEnt):
          return err(cowErr(cowVersionMismatch, "transaction conflict on key `" & k & "`"))
      emptyEffSync = sync or v.raw.syncOnWrite
    tx.abort()
    tx.didCommit = true
    if flushNow:
      let fr = v.flush(sync = emptyEffSync)
      if fr.isErr:
        return err(fr.error)
    return ok()

  when compileOption("threads"):
    if v.raw.dir.len > 0 and (flushNow or v.raw.syncOnWrite) and (sync or v.raw.syncOnWrite):
      var req = GroupCommitReq(
        kind: gckTx,
        opsPtr: cast[ptr UncheckedArray[WalOp]](unsafeAddr tx.batch.ops[0]),
        opsLen: tx.batch.ops.len,
        txSnap: tx.snap,
        txReadSet: addr tx.readSet,
      )
      let r = submitGroupCommit(v, req)
      if req.txSnapReclaimed:
        tx.snapOwner.active = false
        tx.snap = SnapId()
        tx.closed = true
      # A request error means the leader rejected or failed the batch. Any
      # other error comes from a hook after the writes were applied.
      tx.didCommit = not req.hasErr and req.accepted
      if r.isErr:
        return err(r.error)
      return ok()

  var writeEv: VolumeWriteEvent
  var flushInfo: FlushHookInfo
  var needAutoCompact = false
  var reservedHooks = false
  var wantWrite = false
  var staged: seq[ReservedBlock]
  defer: freeStaged(staged)

  withLock v.raw.writeLock:
    var needUnlockedSync = false
    var syncFrame: seq[byte]
    var syncOpsFlushed = 0
    var syncNextSeq = 0'u64
    var effSyncSaved = sync
    template applyTxRamLocked(appendPending: bool) =
      for i, op in tx.batch.ops:
        let r = applyOpLocked(v.raw, op, stagedAt(staged, i))
        if r.isErr:
          return err(r.error)
        if appendPending and v.raw.trackWal:
          appendEncodedOp(v.raw.pendingOpBuf, op)
          inc v.raw.pendingOpCount
      # Release snapshot immediately inside the same lock so reclaimed CoW blocks
      # and `liveSnapshots` are accurate before post-commit hooks fire.
      let curSd = findSnapLocked(v.raw, tx.snap.slot, tx.snap.snap)
      if not curSd.isNil:
        curSd.releasedByUser = true
        reclaimSnapshotIfUnusedLocked(v.raw, tx.snap.slot, tx.snap.snap)
      tx.snapOwner.active = false
      tx.snap = SnapId()
      tx.closed = true
      tx.didCommit = true
      finishWriteHooksLocked(
        v.raw, VolumeWriteKind.Commit, tx.batch.ops.len, needAutoCompact, flushInfo.didFlush,
        wantWrite, writeEv, reservedHooks,
      )

    withLock v.raw.lock:
      if v.raw.closeState != csOpen:
        return err(cowErr(cowClosed, "volume is closed"))
      let effFlush = flushNow or v.raw.syncOnWrite
      let effSync = sync or v.raw.syncOnWrite
      effSyncSaved = effSync
      if effFlush and not v.raw.trackWal:
        return err(cowErr(cowInvalidArg, "WAL tracking is disabled on this RAM volume"))
      if effFlush and hasVolatileFramesLocked(v.raw):
        return err(volatileFrameGap())
      let sd = findSnapLocked(v.raw, tx.snap.slot, tx.snap.snap)
      if sd.isNil or sd.releasedByUser:
        return err(cowErr(cowVersionMismatch, "transaction snapshot invalidated before commit"))
      for k, expected in tx.readSet.pairs:
        var liveEnt: LiveEntry
        let liveExisted = v.raw.entries.tryGet(k, liveEnt)
        if not readEntryStillLive(expected, liveExisted, liveEnt):
          return err(cowErr(cowVersionMismatch, "transaction conflict on key `" & k & "`"))

      var worstAlloc = 0'u64
      var allocSizes: seq[int64]
      let valRes = validateOpsBatchLocked(
        v.raw, tx.batch.ops, includePendingWal = v.raw.trackWal,
        outWorstAlloc = addr worstAlloc, outAllocSizes = addr allocSizes,
      )
      if valRes.isErr:
        return err(valRes.error)
      # Reserve every new value block BEFORE the WAL write or any RAM change.
      let stagedRes = stageOpAllocs(allocSizes, staged)
      if stagedRes.isErr:
        return err(stagedRes.error)

      if effFlush:
        var batchBuf: CBuf
        defer: batchBuf.freeBuf()
        for op in tx.batch.ops:
          appendEncodedOp(batchBuf, op)
        if canUnlockForQuotaLocked(v.raw, worstAlloc):
          let prep = prepareSyncOnWriteFrameLocked(
            v.raw, batchBuf, tx.batch.ops.len, syncFrame, syncOpsFlushed, syncNextSeq
          )
          if prep.isErr:
            return err(prep.error)
          needUnlockedSync = true
        else:
          let pr = persistSyncOnWriteLocked(
            v.raw, batchBuf, tx.batch.ops.len, sync = effSync, flushInfo, needAutoCompact
          )
          if pr.isErr:
            return err(pr.error)
          applyTxRamLocked(appendPending = false)
      else:
        applyTxRamLocked(appendPending = true)
    if needUnlockedSync:
      let a = appendWalFrameDiskUnderWriteLock(v.raw, syncFrame, sync = effSyncSaved)
      if a.isErr:
        return err(a.error)
      withLock v.raw.lock:
        finishSyncOnWriteMetaLocked(
          v.raw, syncFrame, syncOpsFlushed, syncNextSeq, sync = effSyncSaved, flushInfo, needAutoCompact
        )
        applyTxRamLocked(appendPending = false)

  runPostMutationAutoCompactAndHooks(
    v, needAutoCompact, reservedHooks, wantWrite, writeEv, flushInfo
  )

proc transact*(
    v: Volume,
    body: proc(tx: VolumeTx): Result[void, CowError] {.gcsafe, raises: [].},
    maxRetries = 16,
    flushNow = false,
    sync = true,
): Result[void, CowError] =
  ## Runs `body` inside an optimistic serializable MVCC `VolumeTx`, retrying
  ## automatically up to `maxRetries` times on `cowVersionMismatch` conflicts.
  ## It retries only conflicts found before the commit applied the writes. A
  ## post-commit hook error returns at once and never runs `body` again.
  if maxRetries < 0:
    return err(cowErr(cowInvalidArg, "negative maxRetries"))
  for attempt in 0 .. maxRetries:
    let txRes = v.beginTx()
    if txRes.isErr:
      return err(txRes.error)
    let tx = txRes.value
    let br = body(tx)
    if br.isErr:
      tx.abort()
      if br.error.kind == cowVersionMismatch and attempt < maxRetries:
        continue
      return err(br.error)
    let cr = tx.commit(flushNow = flushNow, sync = sync)
    if cr.isOk:
      return ok()
    if cr.error.kind == cowVersionMismatch and not tx.didCommit and attempt < maxRetries:
      continue
    return err(cr.error)
  err(cowErr(cowVersionMismatch, "transaction exceeded maxRetries"))

# --- `cow/codec` helpers on `Volume`, `VolumeTx` and `WriteBatch` -------------

proc putEncoded*[T](
    v: Volume, key: string, val: T, maxBytes = DefaultMaxCodecBytes
): Result[BlockRef, CowError] =
  ## Encodes `val` with `cow/codec` (under the `maxBytes` budget that
  ## `readEncoded` also applies) and stores it under `key`.
  let enc = cowEncodeResult(val, maxBytes = maxBytes)
  if enc.isErr:
    return err(enc.error)
  v.put(key, enc.value)

proc putEncoded*[T](
    v: Volume, key: uint64, val: T, maxBytes = DefaultMaxCodecBytes
): Result[BlockRef, CowError] =
  ## Big-endian `uint64` key overload of `putEncoded`.
  v.putEncoded(cowKey(key), val, maxBytes)

proc putEncoded*[T](
    v: Volume, key: int64, val: T, maxBytes = DefaultMaxCodecBytes
): Result[BlockRef, CowError] =
  ## Signed `int64` key overload of `putEncoded`.
  v.putEncoded(cowKey(key), val, maxBytes)

proc readEncoded*[T](
    v: Volume, key: string, maxBytes = DefaultMaxCodecBytes
): Result[T, CowError] =
  ## Looks up `key` and decodes its `cow/codec` value directly from the pinned
  ## block (zero intermediate `seq[byte]` copy), after the CRC32 check.
  var res = volErrResult[T](cowErr(cowCodec, "codec: value was not decoded"))
  let r = v.readKeyView(
    key,
    proc(bytes: openArray[byte]) {.gcsafe, raises: [].} =
      res = cowDecode[T](bytes, maxBytes),
  )
  if r.isErr:
    return volErrResult[T](r.error)
  res

proc readEncoded*[T](
    v: Volume, key: uint64, maxBytes = DefaultMaxCodecBytes
): Result[T, CowError] =
  ## Big-endian `uint64` key overload of `readEncoded`.
  readEncoded[T](v, cowKey(key), maxBytes)

proc readEncoded*[T](
    v: Volume, key: int64, maxBytes = DefaultMaxCodecBytes
): Result[T, CowError] =
  ## Signed `int64` key overload of `readEncoded`.
  readEncoded[T](v, cowKey(key), maxBytes)

proc readEncodedAt*[T](
    v: Volume, snap: SnapId, key: string, maxBytes = DefaultMaxCodecBytes
): Result[T, CowError] =
  ## Decodes the `cow/codec` value that `key` had inside frozen MVCC snapshot
  ## `snap`, directly from the pinned block.
  var res = volErrResult[T](cowErr(cowCodec, "codec: value was not decoded"))
  let r = v.readKeyViewAt(
    snap,
    key,
    proc(bytes: openArray[byte]) {.gcsafe, raises: [].} =
      res = cowDecode[T](bytes, maxBytes),
  )
  if r.isErr:
    return volErrResult[T](r.error)
  res

proc readEncodedAt*[T](
    v: Volume, snap: SnapId, key: uint64, maxBytes = DefaultMaxCodecBytes
): Result[T, CowError] =
  ## Big-endian `uint64` key overload of `readEncodedAt`.
  readEncodedAt[T](v, snap, cowKey(key), maxBytes)

proc readEncodedAt*[T](
    v: Volume, snap: SnapId, key: int64, maxBytes = DefaultMaxCodecBytes
): Result[T, CowError] =
  ## Signed `int64` key overload of `readEncodedAt`.
  readEncodedAt[T](v, snap, cowKey(key), maxBytes)

proc putEncoded*[T](
    tx: VolumeTx, key: string, val: T, maxBytes = DefaultMaxCodecBytes
): Result[void, CowError] =
  ## Encodes `val` with `cow/codec` and stages it under `key` inside `tx`.
  if tx.isNil or tx.closed:
    return err(cowErr(cowClosed, "transaction is closed"))
  let enc = cowEncodeResult(val, maxBytes = maxBytes)
  if enc.isErr:
    return err(enc.error)
  tx.put(key, enc.value)
  ok()

proc putEncoded*[T](
    tx: VolumeTx, key: uint64, val: T, maxBytes = DefaultMaxCodecBytes
): Result[void, CowError] =
  ## Big-endian `uint64` key overload of `putEncoded`.
  tx.putEncoded(cowKey(key), val, maxBytes)

proc putEncoded*[T](
    tx: VolumeTx, key: int64, val: T, maxBytes = DefaultMaxCodecBytes
): Result[void, CowError] =
  ## Signed `int64` key overload of `putEncoded`.
  tx.putEncoded(cowKey(key), val, maxBytes)

proc readEncoded*[T](
    tx: VolumeTx, key: string, maxBytes = DefaultMaxCodecBytes
): Result[T, CowError] =
  ## Reads and decodes the `cow/codec` value of `key` inside `tx` (seeing
  ## staged writes) and records `key` in `tx`'s read-set.
  let r = tx.readBytes(key)
  if r.isErr:
    return volErrResult[T](r.error)
  cowDecode[T](r.value, maxBytes)

proc readEncoded*[T](
    tx: VolumeTx, key: uint64, maxBytes = DefaultMaxCodecBytes
): Result[T, CowError] =
  ## Big-endian `uint64` key overload of `readEncoded`.
  readEncoded[T](tx, cowKey(key), maxBytes)

proc readEncoded*[T](
    tx: VolumeTx, key: int64, maxBytes = DefaultMaxCodecBytes
): Result[T, CowError] =
  ## Signed `int64` key overload of `readEncoded`.
  readEncoded[T](tx, cowKey(key), maxBytes)

proc putEncoded*[T](
    b: var WriteBatch, key: string, val: T, maxBytes = DefaultMaxCodecBytes
): Result[void, CowError] =
  ## Encodes `val` with `cow/codec` and stages a `Put` of it under `key`.
  ## On an encode error, `b` is unchanged.
  let enc = cowEncodeResult(val, maxBytes = maxBytes)
  if enc.isErr:
    return err(enc.error)
  b.ops.add(WalOp(kind: CowOpKind.Put, key: key, data: enc.value))
  ok()

proc putEncoded*[T](
    b: var WriteBatch, key: uint64, val: T, maxBytes = DefaultMaxCodecBytes
): Result[void, CowError] =
  ## Big-endian `uint64` key overload of `putEncoded`.
  b.putEncoded(cowKey(key), val, maxBytes)

proc putEncoded*[T](
    b: var WriteBatch, key: int64, val: T, maxBytes = DefaultMaxCodecBytes
): Result[void, CowError] =
  ## Signed `int64` key overload of `putEncoded`.
  b.putEncoded(cowKey(key), val, maxBytes)
