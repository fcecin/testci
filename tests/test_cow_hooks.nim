## Comprehensive test suite for Layer 0 (`VolumeHooks`, `SegmentHooks`) and
## Layer 1 (`VolumeMux`, `SegmentMux`, `chainVolumeHooks`, `chainSegmentHooks`).
##
## Covers:
## * Bare-metal stateless & stateful `VolumeHooks` / `SegmentHooks` (disk & RAM)
## * Real 4-bot `VolumeMux` pipeline (WAL shipper + auto-flusher + compactor + faulty observer)
## * Real 3-bot `SegmentMux` pipeline (auto-syncer + disk-budget retention reaper + observer)
## * Priority ordering, LIFO step-by-step teardown (flusher -> shipper on close)
## * Attach failure rollback, early-open error `onDestroy`, double-attach refusal
## * Fault isolation (`critical = true/false`), central `onError`, introspection `list()`
## * Live hot-plug `add()`, `setEnabled()`, `detach()` (including self-detach)
## * Infinite nesting (`VolumeMux` inside `VolumeMux`) and `chain*Hooks` fast paths
## * Cycle-free drop-without-close cleanup (LSan clean)
## * Multi-threaded concurrent writers + real background flusher thread + live
##   hot-plug/detach + concurrent `close()` (TSan & ASan clean)

import std/[atomics, locks, os, sequtils, strformat, unittest]
import cow
import cow/private/cmem

proc makeTempDir(tag: string): string =
  let d = getTempDir() / fmt"nim_cow_hooks_{tag}_{getCurrentProcessId()}"
  if dirExists(d):
    removeDir(d)
  d

# --- Shared libc-backed test log (100% TSan/ORC/ARC safe across threads) -----

type
  EventLogObj = object
    lock: Lock
    items: CVec[CBytes]

  EventLog = ptr EventLogObj

proc newEventLog(): EventLog =
  result = cast[EventLog](cCalloc(1, sizeof(EventLogObj)))
  initLock(result.lock)

proc push(log: EventLog, msg: string) {.gcsafe.} =
  withLock log.lock:
    log.items.add(initCBytes(msg))

proc snapshot(log: EventLog): seq[string] {.gcsafe.} =
  withLock log.lock:
    result = newSeqOfCap[string](log.items.len)
    for i in 0 ..< log.items.len:
      result.add(log.items[i].toString())

proc freeLog(log: EventLog) =
  if log.isNil:
    return
  withLock log.lock:
    for i in 0 ..< log.items.len:
      freeCBytes(log.items[i])
    log.items.freeVec()
  deinitLock(log.lock)
  cFree(log)

# --- Reusable Layer 0 test bots (zero Nim GC heap in ctx) --------------------

proc statelessWriteThrough(
    _: pointer, v: Volume, _: VolumeWriteEvent
): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
  let r = v.flush(sync = true)
  if r.isErr:
    return err(r.error)
  ok()

type
  RecBotCtx = object
    tag: CBytes
    log: EventLog
    attachCount: Atomic[int]
    writeCount: Atomic[int]
    flushCount: Atomic[int]
    saveCount: Atomic[int]
    crashCount: Atomic[int]
    closeCount: Atomic[int]
    destroyCounter: ptr Atomic[int]
    failAttach: bool
    failWrite: bool
    failClose: bool
    callCloseReentrant: bool
    flushOnClose: bool
    lastWriteKind: Atomic[int32]
    lastWriteOps: Atomic[int]
    lastPendingBytes: Atomic[int64]
    lastMaxBytes: Atomic[uint64]
    lastFlushSeq: Atomic[uint64]
    lastSaveAuto: Atomic[bool]
    lastCrashSeq: Atomic[uint64]
    selfDetachMux: ptr VolumeMux
    selfDetachId: HookId
    selfDetached: Atomic[bool]

proc recOnAttach(ctx: pointer, v: Volume): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
  let b = cast[ptr RecBotCtx](ctx)
  discard b.attachCount.fetchAdd(1, moRelaxed)
  if not b.log.isNil:
    b.log.push("attach:" & b.tag.toString())
  if b.failAttach:
    return err(cowErr(cowIo, "simulated attach failure in " & b.tag.toString()))
  # Verify volumeById works during onAttach!
  if volumeById(v.id()).isErr:
    return err(cowErr(cowNotFound, "volumeById failed inside onAttach"))
  ok()

proc recOnWrite(
    ctx: pointer, v: Volume, ev: VolumeWriteEvent
): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
  let b = cast[ptr RecBotCtx](ctx)
  discard b.writeCount.fetchAdd(1, moRelaxed)
  b.lastWriteKind.store(int32(ev.kind), moRelaxed)
  b.lastWriteOps.store(ev.opCount, moRelaxed)
  b.lastPendingBytes.store(ev.pendingBytes, moRelaxed)
  b.lastMaxBytes.store(ev.maxBytes, moRelaxed)
  if not b.log.isNil:
    b.log.push("write:" & b.tag.toString())
  if not b.selfDetachMux.isNil and not b.selfDetached.exchange(true, moAcquireRelease):
    discard b.selfDetachMux[].detach(b.selfDetachId)
  if b.failWrite:
    return err(cowErr(cowFull, "simulated write hook error in " & b.tag.toString()))
  ok()

proc recOnFlush(ctx: pointer, v: Volume, ev: VolumeFlushEvent) {.nimcall, gcsafe, raises: [].} =
  let b = cast[ptr RecBotCtx](ctx)
  discard b.flushCount.fetchAdd(1, moRelaxed)
  b.lastFlushSeq.store(ev.seqNo, moRelaxed)
  if not b.log.isNil:
    b.log.push("flush:" & b.tag.toString() & "#" & $ev.seqNo)

proc recOnSave(ctx: pointer, v: Volume, ev: VolumeSaveEvent) {.nimcall, gcsafe, raises: [].} =
  let b = cast[ptr RecBotCtx](ctx)
  discard b.saveCount.fetchAdd(1, moRelaxed)
  b.lastSaveAuto.store(ev.autoCompacted, moRelaxed)
  if not b.log.isNil:
    b.log.push("save:" & b.tag.toString() & "#" & $ev.seqNo & (if ev.autoCompacted: ":auto" else: ":manual"))

proc recOnCrash(ctx: pointer, v: Volume, seqNo: uint64) {.nimcall, gcsafe, raises: [].} =
  let b = cast[ptr RecBotCtx](ctx)
  discard b.crashCount.fetchAdd(1, moRelaxed)
  b.lastCrashSeq.store(seqNo, moRelaxed)
  if not b.log.isNil:
    b.log.push("crash:" & b.tag.toString() & "#" & $seqNo)

proc recOnClose(ctx: pointer, v: Volume): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
  let b = cast[ptr RecBotCtx](ctx)
  discard b.closeCount.fetchAdd(1, moRelaxed)
  if not b.log.isNil:
    b.log.push("close:" & b.tag.toString())
  if b.callCloseReentrant:
    # Must NOT deadlock!
    v.close()
  if b.flushOnClose:
    let fr = v.flush(sync = true)
    if fr.isErr:
      return err(fr.error)
  if b.failClose:
    return err(cowErr(cowIo, "simulated close failure in " & b.tag.toString()))
  # Verify volumeById is STILL alive during onClose!
  if volumeById(v.id()).isErr:
    return err(cowErr(cowNotFound, "volumeById unavailable during onClose"))
  ok()

proc recOnDestroy(ctx: pointer) {.nimcall, gcsafe, raises: [].} =
  let b = cast[ptr RecBotCtx](ctx)
  if not b.log.isNil:
    b.log.push("destroy:" & b.tag.toString())
  if not b.destroyCounter.isNil:
    discard b.destroyCounter[].fetchAdd(1, moRelaxed)
  freeCBytes(b.tag)
  cFree(b)

proc makeRecHook(
    tag: string,
    log: EventLog = nil,
    destroyCounter: ptr Atomic[int] = nil,
    failAttach = false,
    failWrite = false,
    failClose = false,
    callCloseReentrant = false,
    flushOnClose = false,
    outCtx: ptr ptr RecBotCtx = nil,
): VolumeHooks =
  let b = cast[ptr RecBotCtx](cCalloc(1, sizeof(RecBotCtx)))
  b.tag = initCBytes(tag)
  b.log = log
  b.destroyCounter = destroyCounter
  b.failAttach = failAttach
  b.failWrite = failWrite
  b.failClose = failClose
  b.callCloseReentrant = callCloseReentrant
  b.flushOnClose = flushOnClose
  if not outCtx.isNil:
    outCtx[] = b
  VolumeHooks(
    ctx: b,
    onAttach: recOnAttach,
    onWrite: recOnWrite,
    onFlush: recOnFlush,
    onSave: recOnSave,
    onCrash: recOnCrash,
    onClose: recOnClose,
    onDestroy: recOnDestroy,
  )

# --- Real 4-bot pipeline strategies for VolumeMux ----------------------------

type
  ThresholdFlusherCtx = object
    everyOps: int
    log: EventLog

proc threshOnWrite(
    ctx: pointer, v: Volume, ev: VolumeWriteEvent
): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
  let c = cast[ptr ThresholdFlusherCtx](ctx)
  if ev.pendingOps >= c.everyOps:
    let r = v.flush(sync = true)
    if r.isErr:
      return err(r.error)
  ok()

proc threshOnClose(ctx: pointer, v: Volume): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
  let c = cast[ptr ThresholdFlusherCtx](ctx)
  if not c.log.isNil:
    c.log.push("flusher:close-drain")
  let r = v.flush(sync = true)
  if r.isErr:
    return err(r.error)
  ok()

proc threshOnDestroy(ctx: pointer) {.nimcall, gcsafe, raises: [].} =
  cFree(ctx)

proc makeThresholdFlusher(everyOps: int, log: EventLog = nil): VolumeHooks =
  let c = cast[ptr ThresholdFlusherCtx](cCalloc(1, sizeof(ThresholdFlusherCtx)))
  c.everyOps = everyOps
  c.log = log
  VolumeHooks(
    ctx: c,
    onWrite: threshOnWrite,
    onClose: threshOnClose,
    onDestroy: threshOnDestroy,
  )

type
  WalShipperCtx = object
    followerVolId: uint32
    lastShippedSeq: Atomic[uint64]
    shippedFrames: Atomic[int]
    seqGapsOut: ptr Atomic[int]
    log: EventLog

proc shipperOnFlush(ctx: pointer, v: Volume, ev: VolumeFlushEvent) {.nimcall, gcsafe, raises: [].} =
  let c = cast[ptr WalShipperCtx](ctx)
  let since = c.lastShippedSeq.load(moAcquire)
  if ev.seqNo <= since:
    return
  let fRes = v.exportFrames(sinceSeq = since)
  if fRes.isErr:
    if fRes.error.kind == cowSeqGap and not c.seqGapsOut.isNil:
      discard c.seqGapsOut[].fetchAdd(1, moRelaxed)
    return
  let folRes = volumeById(c.followerVolId)
  if folRes.isOk and fRes.value.len > 0:
    let app = folRes.value.applyFrames(fRes.value)
    if app.isOk:
      c.lastShippedSeq.store(ev.seqNo, moRelease)
      discard c.shippedFrames.fetchAdd(app.value, moRelaxed)
      if not c.log.isNil:
        c.log.push("shipper:shipped#" & $ev.seqNo)

proc shipperOnClose(ctx: pointer, v: Volume): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
  let c = cast[ptr WalShipperCtx](ctx)
  if not c.log.isNil:
    c.log.push("shipper:close")
  ok()

proc shipperOnDestroy(ctx: pointer) {.nimcall, gcsafe, raises: [].} =
  cFree(ctx)

proc makeWalShipper(
    followerVolId: uint32, log: EventLog = nil, seqGapsOut: ptr Atomic[int] = nil
): VolumeHooks =
  let c = cast[ptr WalShipperCtx](cCalloc(1, sizeof(WalShipperCtx)))
  c.followerVolId = followerVolId
  c.log = log
  c.seqGapsOut = seqGapsOut
  VolumeHooks(
    ctx: c,
    onFlush: shipperOnFlush,
    onClose: shipperOnClose,
    onDestroy: shipperOnDestroy,
  )

type
  CompactorCtx = object
    maxWalBytes: int64
    compactions: Atomic[int]
    log: EventLog

proc compactorOnFlush(ctx: pointer, v: Volume, ev: VolumeFlushEvent) {.nimcall, gcsafe, raises: [].} =
  let c = cast[ptr CompactorCtx](ctx)
  if ev.walBytes >= c.maxWalBytes:
    if v.save().isOk:
      discard c.compactions.fetchAdd(1, moRelaxed)
      if not c.log.isNil:
        c.log.push("compactor:saved#" & $ev.seqNo)

proc compactorOnDestroy(ctx: pointer) {.nimcall, gcsafe, raises: [].} =
  cFree(ctx)

proc makeCompactor(maxWalBytes: int64, log: EventLog = nil): VolumeHooks =
  let c = cast[ptr CompactorCtx](cCalloc(1, sizeof(CompactorCtx)))
  c.maxWalBytes = maxWalBytes
  c.log = log
  VolumeHooks(ctx: c, onFlush: compactorOnFlush, onDestroy: compactorOnDestroy)

type
  MuxErrLogCtx = object
    lock: Lock
    entries: CVec[CBytes]
    destroyed: ptr Atomic[int]

proc muxErrHandler(
    ctx: pointer,
    v: Volume,
    slotId: HookId,
    slotName: string,
    phase: CowHookPhase,
    err: CowError,
) {.nimcall, gcsafe, raises: [].} =
  let c = cast[ptr MuxErrLogCtx](ctx)
  withLock c.lock:
    c.entries.add(initCBytes(slotName & ":" & $phase & ":" & $err.kind))

proc muxErrDestroy(ctx: pointer) {.nimcall, gcsafe, raises: [].} =
  let c = cast[ptr MuxErrLogCtx](ctx)
  withLock c.lock:
    for i in 0 ..< c.entries.len:
      freeCBytes(c.entries[i])
    c.entries.freeVec()
  if not c.destroyed.isNil:
    discard c.destroyed[].fetchAdd(1, moRelaxed)
  deinitLock(c.lock)
  cFree(c)

proc readMuxErrors(c: ptr MuxErrLogCtx): seq[string] =
  withLock c.lock:
    for i in 0 ..< c.entries.len:
      result.add(c.entries[i].toString())

# --- SegmentStore test bots --------------------------------------------------

type
  SegRecBotCtx = object
    tag: CBytes
    log: EventLog
    destroyCounter: ptr Atomic[int]
    failAttach: bool
    failAppend: bool
    failClose: bool
    callCloseReentrant: bool
    lastSegId: Atomic[uint64]
    lastTotalBytes: Atomic[uint64]
    appendCount: Atomic[int]
    syncCount: Atomic[int]
    sealCount: Atomic[int]
    dropCount: Atomic[int]
    crashCount: Atomic[int]
    closeCount: Atomic[int]

proc segRecOnAttach(ctx: pointer, s: SegmentStore): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
  let b = cast[ptr SegRecBotCtx](ctx)
  if not b.log.isNil:
    b.log.push("attach:" & b.tag.toString())
  if b.failAttach:
    return err(cowErr(cowIo, "seg attach fail: " & b.tag.toString()))
  if segmentStoreById(s.id()).isErr:
    return err(cowErr(cowNotFound, "segmentStoreById failed inside onAttach"))
  ok()

proc segRecOnAppend(
    ctx: pointer, s: SegmentStore, ev: SegmentAppendEvent
): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
  let b = cast[ptr SegRecBotCtx](ctx)
  discard b.appendCount.fetchAdd(1, moRelaxed)
  b.lastSegId.store(ev.segId, moRelaxed)
  b.lastTotalBytes.store(ev.totalBytes, moRelaxed)
  if not b.log.isNil:
    b.log.push("append:" & b.tag.toString() & "#" & $ev.segId)
  if b.failAppend:
    return err(cowErr(cowFull, "seg append fail: " & b.tag.toString()))
  ok()

proc segRecOnSync(ctx: pointer, s: SegmentStore, segId: uint64) {.nimcall, gcsafe, raises: [].} =
  let b = cast[ptr SegRecBotCtx](ctx)
  discard b.syncCount.fetchAdd(1, moRelaxed)
  if not b.log.isNil:
    b.log.push("sync:" & b.tag.toString() & "#" & $segId)

proc segRecOnSeal(
    ctx: pointer, s: SegmentStore, segId: uint64, indexBytes: uint64
) {.nimcall, gcsafe, raises: [].} =
  let b = cast[ptr SegRecBotCtx](ctx)
  discard b.sealCount.fetchAdd(1, moRelaxed)
  if not b.log.isNil:
    b.log.push("seal:" & b.tag.toString() & "#" & $segId)

proc segRecOnDrop(
    ctx: pointer, s: SegmentStore, segId: uint64, totalBytes: uint64
) {.nimcall, gcsafe, raises: [].} =
  let b = cast[ptr SegRecBotCtx](ctx)
  discard b.dropCount.fetchAdd(1, moRelaxed)
  b.lastTotalBytes.store(totalBytes, moRelaxed)
  if not b.log.isNil:
    b.log.push("drop:" & b.tag.toString() & "#" & $segId)

proc segRecOnCrash(ctx: pointer, s: SegmentStore) {.nimcall, gcsafe, raises: [].} =
  let b = cast[ptr SegRecBotCtx](ctx)
  discard b.crashCount.fetchAdd(1, moRelaxed)
  if not b.log.isNil:
    b.log.push("crash:" & b.tag.toString())

proc segRecOnClose(ctx: pointer, s: SegmentStore): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
  let b = cast[ptr SegRecBotCtx](ctx)
  discard b.closeCount.fetchAdd(1, moRelaxed)
  if not b.log.isNil:
    b.log.push("close:" & b.tag.toString())
  if b.callCloseReentrant:
    s.close()
  if b.failClose:
    return err(cowErr(cowIo, "seg close fail: " & b.tag.toString()))
  if segmentStoreById(s.id()).isErr:
    return err(cowErr(cowNotFound, "segmentStoreById unavailable during onClose"))
  ok()

proc segRecOnDestroy(ctx: pointer) {.nimcall, gcsafe, raises: [].} =
  let b = cast[ptr SegRecBotCtx](ctx)
  if not b.log.isNil:
    b.log.push("destroy:" & b.tag.toString())
  if not b.destroyCounter.isNil:
    discard b.destroyCounter[].fetchAdd(1, moRelaxed)
  freeCBytes(b.tag)
  cFree(b)

proc makeSegRecHook(
    tag: string,
    log: EventLog = nil,
    destroyCounter: ptr Atomic[int] = nil,
    failAttach = false,
    failAppend = false,
    failClose = false,
    callCloseReentrant = false,
    outCtx: ptr ptr SegRecBotCtx = nil,
): SegmentHooks =
  let b = cast[ptr SegRecBotCtx](cCalloc(1, sizeof(SegRecBotCtx)))
  b.tag = initCBytes(tag)
  b.log = log
  b.destroyCounter = destroyCounter
  b.failAttach = failAttach
  b.failAppend = failAppend
  b.failClose = failClose
  b.callCloseReentrant = callCloseReentrant
  if not outCtx.isNil:
    outCtx[] = b
  SegmentHooks(
    ctx: b,
    onAttach: segRecOnAttach,
    onAppend: segRecOnAppend,
    onSync: segRecOnSync,
    onSealIndex: segRecOnSeal,
    onDrop: segRecOnDrop,
    onCrash: segRecOnCrash,
    onClose: segRecOnClose,
    onDestroy: segRecOnDestroy,
  )

type
  RetentionReaperCtx = object
    maxBytes: uint64

proc reaperOnAppend(
    ctx: pointer, s: SegmentStore, ev: SegmentAppendEvent
): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
  let c = cast[ptr RetentionReaperCtx](ctx)
  if ev.totalBytes <= c.maxBytes:
    return ok()
  let segs = s.listSegments()
  for id in segs:
    if id == ev.segId:
      continue
    if s.totalBytes() <= c.maxBytes:
      break
    let dr = s.dropSegment(id)
    if dr.isErr:
      return dr
  ok()

proc reaperOnDestroy(ctx: pointer) {.nimcall, gcsafe, raises: [].} =
  cFree(ctx)

proc makeRetentionReaper(maxBytes: uint64): SegmentHooks =
  let c = cast[ptr RetentionReaperCtx](cCalloc(1, sizeof(RetentionReaperCtx)))
  c.maxBytes = maxBytes
  SegmentHooks(ctx: c, onAppend: reaperOnAppend, onDestroy: reaperOnDestroy)

type
  SegAutoSyncCtx = object
    lock: Lock
    dirtySegId: uint64
    syncCallsOut: ptr Atomic[int]

proc segSyncOnAppend(
    ctx: pointer, s: SegmentStore, ev: SegmentAppendEvent
): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
  let c = cast[ptr SegAutoSyncCtx](ctx)
  var prevDirty = 0'u64
  withLock c.lock:
    if c.dirtySegId != 0'u64 and c.dirtySegId != ev.segId:
      prevDirty = c.dirtySegId
    c.dirtySegId = if ev.synced: 0'u64 else: ev.segId
  if prevDirty != 0'u64:
    let sr = s.syncSegment(prevDirty)
    if sr.isErr:
      return sr
    if not c.syncCallsOut.isNil:
      discard c.syncCallsOut[].fetchAdd(1, moRelaxed)
  ok()

proc segSyncOnClose(ctx: pointer, s: SegmentStore): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
  let c = cast[ptr SegAutoSyncCtx](ctx)
  var dirty = 0'u64
  withLock c.lock:
    dirty = c.dirtySegId
    c.dirtySegId = 0'u64
  if dirty != 0'u64:
    let sr = s.syncSegment(dirty)
    if sr.isErr:
      return sr
    if not c.syncCallsOut.isNil:
      discard c.syncCallsOut[].fetchAdd(1, moRelaxed)
  ok()

proc segSyncOnDestroy(ctx: pointer) {.nimcall, gcsafe, raises: [].} =
  let c = cast[ptr SegAutoSyncCtx](ctx)
  deinitLock(c.lock)
  cFree(c)

proc makeSegAutoSync(syncCallsOut: ptr Atomic[int] = nil): SegmentHooks =
  let c = cast[ptr SegAutoSyncCtx](cCalloc(1, sizeof(SegAutoSyncCtx)))
  initLock(c.lock)
  c.syncCallsOut = syncCallsOut
  SegmentHooks(
    ctx: c,
    onAppend: segSyncOnAppend,
    onClose: segSyncOnClose,
    onDestroy: segSyncOnDestroy,
  )

type
  SegMuxErrLogCtx = object
    lock: Lock
    entries: CVec[CBytes]
    destroyed: ptr Atomic[int]

proc segMuxErrHandler(
    ctx: pointer,
    s: SegmentStore,
    slotId: HookId,
    slotName: string,
    phase: CowHookPhase,
    err: CowError,
) {.nimcall, gcsafe, raises: [].} =
  let c = cast[ptr SegMuxErrLogCtx](ctx)
  withLock c.lock:
    c.entries.add(initCBytes(slotName & ":" & $phase & ":" & $err.kind))

proc segMuxErrDestroy(ctx: pointer) {.nimcall, gcsafe, raises: [].} =
  let c = cast[ptr SegMuxErrLogCtx](ctx)
  withLock c.lock:
    for i in 0 ..< c.entries.len:
      freeCBytes(c.entries[i])
    c.entries.freeVec()
  if not c.destroyed.isNil:
    discard c.destroyed[].fetchAdd(1, moRelaxed)
  deinitLock(c.lock)
  cFree(c)

# --- Real background OS-thread flusher bot (compiled under --threads:on) -----

when compileOption("threads"):
  type
    BgFlusherCtx = object
      lock: Lock
      cond: Cond
      stopFlag: bool
      dirty: bool
      volId: uint32
      flushes: Atomic[int]
      worker: Thread[ptr BgFlusherCtx]
      started: bool

  proc bgFlusherLoop(c: ptr BgFlusherCtx) {.thread.} =
    while true:
      var shouldStop = false
      var doFlush = false
      withLock c.lock:
        while not c.dirty and not c.stopFlag:
          wait(c.cond, c.lock)
        doFlush = c.dirty
        c.dirty = false
        shouldStop = c.stopFlag
      if doFlush or shouldStop:
        let vr = volumeById(c.volId)
        if vr.isOk:
          if vr.value.flush(sync = true).isOk:
            discard c.flushes.fetchAdd(1, moRelaxed)
      if shouldStop:
        break

  proc bgOnAttach(ctx: pointer, v: Volume): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
    let c = cast[ptr BgFlusherCtx](ctx)
    c.volId = v.id()
    try:
      createThread(c.worker, bgFlusherLoop, c)
    except CatchableError as e:
      return err(cowErr(cowIo, "failed to start flusher thread: " & e.msg))
    c.started = true
    ok()

  proc bgOnWrite(
      ctx: pointer, v: Volume, ev: VolumeWriteEvent
  ): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
    let c = cast[ptr BgFlusherCtx](ctx)
    withLock c.lock:
      c.dirty = true
      signal(c.cond)
    ok()

  proc bgOnClose(ctx: pointer, v: Volume): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
    let c = cast[ptr BgFlusherCtx](ctx)
    if c.started:
      withLock c.lock:
        c.stopFlag = true
        c.dirty = true
        signal(c.cond)
      joinThread(c.worker)
      c.started = false
    discard v.flush(sync = true)
    ok()

  proc bgOnDestroy(ctx: pointer) {.nimcall, gcsafe, raises: [].} =
    let c = cast[ptr BgFlusherCtx](ctx)
    deinitCond(c.cond)
    deinitLock(c.lock)
    cFree(c)

  proc makeBgFlusher(outCtx: ptr ptr BgFlusherCtx = nil): VolumeHooks =
    let c = cast[ptr BgFlusherCtx](cCalloc(1, sizeof(BgFlusherCtx)))
    initLock(c.lock)
    initCond(c.cond)
    if not outCtx.isNil:
      outCtx[] = c
    VolumeHooks(
      ctx: c,
      onAttach: bgOnAttach,
      onWrite: bgOnWrite,
      onClose: bgOnClose,
      onDestroy: bgOnDestroy,
    )

# =============================================================================
# Test Suites
# =============================================================================

suite "Layer 0 VolumeHooks":
  test "stateless write-through hook persists all mutations & Collections with zero caller flush":
    let dir = makeTempDir("l0_writethrough")
    defer:
      if dirExists(dir): removeDir(dir)

    type PeerRec = object
      ip: string
      port: uint16

    block:
      let vol = openVolume(
        dir = dir,
        createDir = true,
        hooks = VolumeHooks(onWrite: statelessWriteThrough),
      ).get()
      defer: vol.close()

      discard vol.put("k1", "v1").get()
      discard vol.putVal("k2", 1234'u64).get()
      discard vol.putIfVersion("k3", 0'u64, cowBytes("v3")).get()
      discard vol.patch("k1", 1, cowBytes("9")).get()
      discard vol.clone("k1", "k1_clone").get()
      let scratch = vol.alloc("linked-val").get()
      discard vol.link(scratch, "k4").get()
      discard vol.del("k2").get()

      let peers = openCollection[PeerRec](
        vol,
        namespace = "peers",
        indexes = @[
          indexDef[PeerRec](
            "by_ip",
            proc(p: PeerRec): seq[string] {.gcsafe, raises: [].} = @[p.ip],
          )
        ],
      ).get()
      peers.put("p1", PeerRec(ip: "10.0.0.1", port: 9000'u16)).get()
      peers.put("p1", PeerRec(ip: "10.0.0.2", port: 9000'u16)).get()

      # Every single write already flushed transparently!
      check vol.stats().pendingOps == 0
      check vol.stats().pendingBytes == 0
      check vol.stats().durableFrameSeq > 0'u64

      # Crash recovery keeps 100% of writes without a single manual flush()!
      discard vol.crash(corruptTail = true).get()
      check vol.readString(vol.open("k1").get()).get() == "v9"
      check vol.readString(vol.open("k1_clone").get()).get() == "v9"
      check vol.readString(vol.open("k3").get()).get() == "v3"
      check vol.readString(vol.open("k4").get()).get() == "linked-val"
      check not vol.exists("k2")
      check peers.get("p1").get() == PeerRec(ip: "10.0.0.2", port: 9000'u16)
      check peers.queryExact("by_ip", "10.0.0.2").get().len == 1
      check peers.queryExact("by_ip", "10.0.0.1").get().len == 0

  test "all VolumeHook events, CowStats pendingBytes/maxBytes, and no-op suppression":
    let dir = makeTempDir("l0_events")
    defer:
      if dirExists(dir): removeDir(dir)

    let log = newEventLog()
    defer: freeLog(log)
    var destroyed: Atomic[int]
    var ctx: ptr RecBotCtx = nil

    block:
      let vol = openVolume(
        dir = dir,
        maxBytes = 1024'u64 * 1024'u64,
        autoCompactWalBytes = 256,
        autoCompactWalRatio = 0,
        hooks = makeRecHook(
          "bot", log = log, destroyCounter = addr destroyed,
          callCloseReentrant = true, flushOnClose = true, outCtx = addr ctx,
        ),
      ).get()

      check ctx.attachCount.load() == 1
      check vol.stats().maxBytes == 1024'u64 * 1024'u64

      # No-op ops must NOT fire onWrite / onFlush!
      check vol.del("missing").get() == false
      check vol.delRange("a", "z").get() == 0
      check vol.putIfVersion("missing", 99'u64, cowBytes("x")).isErr
      var emptyBatch: WriteBatch
      vol.commit(emptyBatch).get()
      discard vol.flush(sync = true).get()
      check ctx.writeCount.load() == 0
      check ctx.flushCount.load() == 0

      # Put populates pendingBytes & maxBytes accurately
      discard vol.put("a", "hello-world").get()
      check ctx.writeCount.load() == 1
      check VolumeWriteKind(ctx.lastWriteKind.load()) == VolumeWriteKind.Put
      check ctx.lastWriteOps.load() == 1
      check ctx.lastPendingBytes.load() > 0
      check ctx.lastMaxBytes.load() == 1024'u64 * 1024'u64
      check vol.stats().pendingBytes == ctx.lastPendingBytes.load()

      # Explicit save() with pending ops fires pre-flush onFlush THEN manual onSave
      discard vol.save().get()
      check ctx.flushCount.load() == 1
      check ctx.saveCount.load() == 1
      check ctx.lastSaveAuto.load() == false

      # Batch commit with flushNow = true triggers write -> flush -> auto-compact save!
      var batch: WriteBatch
      batch.put("big", newSeqWith(400, byte(65)))
      batch.put("big2", "tail")
      vol.commit(batch, flushNow = true, sync = true).get()
      check ctx.writeCount.load() == 2
      check VolumeWriteKind(ctx.lastWriteKind.load()) == VolumeWriteKind.Commit
      check ctx.lastWriteOps.load() == 2
      check ctx.flushCount.load() == 2
      check ctx.saveCount.load() == 2
      check ctx.lastSaveAuto.load() == true

      # Crash fires onCrash
      discard vol.put("unflushed", "gone").get()
      let cr = vol.crash().get()
      check ctx.crashCount.load() == 1
      check ctx.lastCrashSeq.load() == cr.recoveredSeq
      check not vol.exists("unflushed")

      # Unflushed write drained by onClose + re-entrant close() does not deadlock
      discard vol.put("final", "saved-on-close").get()
      vol.close()
      check ctx.closeCount.load() == 1

    check destroyed.load() == 1

    # Verify final write survived via onClose flush!
    let reopened = openVolume(dir = dir).get()
    defer: reopened.close()
    check reopened.readString(reopened.open("final").get()).get() == "saved-on-close"

  test "openVolume early errors & onAttach failure guarantee onDestroy and lock release":
    let dir = makeTempDir("l0_fail")
    defer:
      if dirExists(dir): removeDir(dir)

    var destroyed: Atomic[int]

    # 1. Invalid arg: trackWal=false on disk -> onDestroy runs
    let r1 = openVolume(
      dir = dir, trackWal = false,
      hooks = makeRecHook("r1", destroyCounter = addr destroyed),
    )
    check r1.isErr and r1.error.kind == cowInvalidArg
    check destroyed.load() == 1

    # 2. Missing dir with createDir=false -> onDestroy runs
    let r2 = openVolume(
      dir = dir / "nope", createDir = false,
      hooks = makeRecHook("r2", destroyCounter = addr destroyed),
    )
    check r2.isErr and r2.error.kind == cowNotFound
    check destroyed.load() == 2

    # 3. onAttach failure -> onClose NOT called, onDestroy IS called, dir lock released!
    let log = newEventLog()
    defer: freeLog(log)
    let r3 = openVolume(
      dir = dir, createDir = true,
      hooks = makeRecHook("r3", log = log, destroyCounter = addr destroyed, failAttach = true),
    )
    check r3.isErr and r3.error.kind == cowIo
    check destroyed.load() == 3
    check log.snapshot() == @["attach:r3", "destroy:r3"]

    # Directory lock must be released so reopening succeeds!
    let okVol = openVolume(dir = dir, createDir = false).get()
    # 4. Contended lock -> onDestroy runs!
    let r4 = openVolume(
      dir = dir, createDir = false,
      hooks = makeRecHook("r4", destroyCounter = addr destroyed),
    )
    check r4.isErr and r4.error.kind == cowAlreadyLocked
    check destroyed.load() == 4
    okVol.close()

  test "onWrite & onClose error propagation and drop-without-close cleanup":
    let dir = makeTempDir("l0_errs")
    defer:
      if dirExists(dir): removeDir(dir)

    var destroyed: Atomic[int]
    block:
      let vol = openVolume(
        dir = dir,
        hooks = makeRecHook(
          "errbot", destroyCounter = addr destroyed, failWrite = true, failClose = true
        ),
      ).get()
      let pr = vol.put("k", "v")
      check pr.isErr and pr.error.kind == cowFull
      let cr = vol.close(flushFirst = true)
      check cr.isErr and cr.error.kind == cowIo
    check destroyed.load() == 1

    # Reopen works (dirLock released despite close error), then drop WITHOUT calling close()!
    block:
      let vol = openVolume(
        dir = dir,
        hooks = makeRecHook("dropbot", destroyCounter = addr destroyed),
      ).get()
      discard vol.put("x", "y").get()
    check destroyed.load() == 2

suite "Layer 1 VolumeMux":
  test "4-bot production pipeline: priority order, shipper-before-compactor, LIFO shutdown drain, fault isolation":
    let leaderDir = makeTempDir("mux_leader")
    let followerDir = makeTempDir("mux_follower")
    defer:
      if dirExists(leaderDir): removeDir(leaderDir)
      if dirExists(followerDir): removeDir(followerDir)

    let log = newEventLog()
    defer: freeLog(log)

    let follower = openVolume(dir = followerDir, createDir = true).get()
    defer: follower.close()

    var errDestroyed: Atomic[int]
    let errLog = cast[ptr MuxErrLogCtx](cCalloc(1, sizeof(MuxErrLogCtx)))
    initLock(errLog.lock)
    errLog.destroyed = addr errDestroyed

    var shipSeqGaps: Atomic[int]
    var faultyDestroyed: Atomic[int]

    block:
      let mux = newVolumeMux(
        onError = muxErrHandler,
        errorCtx = errLog,
        onErrorDestroy = muxErrDestroy,
      )
      # Mount deliberately out of priority order to verify priority sorting!
      let metId = mux.add(
        makeRecHook("metrics", log = log, destroyCounter = addr faultyDestroyed, failWrite = true),
        name = "metrics",
        priority = 100,
        critical = false, # Fault-isolated observer!
      ).get()
      let compId = mux.add(
        makeCompactor(maxWalBytes = 256, log = log),
        name = "compactor",
        priority = 10,
      ).get()
      let flushId = mux.add(
        makeThresholdFlusher(everyOps = 4, log = log),
        name = "auto-flusher",
        priority = 0,
      ).get()
      let shipId = mux.add(
        makeWalShipper(follower.id(), log = log, seqGapsOut = addr shipSeqGaps),
        name = "wal-shipper",
        priority = -10,
      ).get()

      let listed = mux.list()
      check listed.mapIt(it.name) == @["wal-shipper", "auto-flusher", "compactor", "metrics"]
      check listed.mapIt(it.id) == @[shipId, flushId, compId, metId]

      let leader = openVolume(dir = leaderDir, createDir = true, hooks = mux.toHooks()).get()
      check mux.isAttached()
      check not mux.isClosed()

      # Write 10 keys: 4 + 4 flushed during writes, 2 left pending until close()!
      for i in 0 ..< 10:
        # Must succeed even though non-critical `metrics` returns cowFull on every write!
        discard leader.put(fmt"peer-{i:02d}", fmt"10.0.0.{i}:9000").get()

      check leader.stats().pendingOps == 2
      check shipSeqGaps.load() == 0 # Shipper ran BEFORE compactor!
      let statsBeforeClose = mux.list()
      check statsBeforeClose[3].name == "metrics"
      check statsBeforeClose[3].errors == 10'u64
      check statsBeforeClose[3].hasError
      check statsBeforeClose[3].lastErrorKind == cowFull
      check readMuxErrors(errLog).len == 10

      # Closing leader: LIFO pops metrics -> compactor -> auto-flusher (flushes final 2!)
      # while wal-shipper (-10) is STILL ACTIVE and ships the final frame -> then closes shipper!
      leader.close()
      check mux.isClosed()
      check not mux.isAttached()
      check shipSeqGaps.load() == 0

      # Follower must have ALL 10 keys identically!
      for i in 0 ..< 10:
        let k = fmt"peer-{i:02d}"
        check follower.readString(follower.open(k).get()).get() == fmt"10.0.0.{i}:9000"

      let events = log.snapshot()
      let closeDrainIdx = events.find("flusher:close-drain")
      let finalShipIdx = events.find("shipper:shipped#3")
      let shipperCloseIdx = events.find("shipper:close")
      check closeDrainIdx >= 0
      check finalShipIdx > closeDrainIdx
      check shipperCloseIdx > finalShipIdx

    check faultyDestroyed.load() == 1
    check errDestroyed.load() == 1

  test "attach rollback in LIFO order, double-attach refusal, nesting, and chainVolumeHooks":
    let dir = makeTempDir("mux_rb")
    defer:
      if dirExists(dir): removeDir(dir)

    let log = newEventLog()
    defer: freeLog(log)
    var destroyed: Atomic[int]

    # Attach rollback: s0 (ok), s1 (ok), s2 (fails), s3 (never attached)
    block:
      let mux = newVolumeMux()
      discard mux.add(makeRecHook("s0", log = log, destroyCounter = addr destroyed), name = "s0", priority = 0).get()
      discard mux.add(makeRecHook("s1", log = log, destroyCounter = addr destroyed), name = "s1", priority = 0).get()
      discard mux.add(makeRecHook("s2", log = log, destroyCounter = addr destroyed, failAttach = true), name = "s2", priority = 5).get()
      discard mux.add(makeRecHook("s3", log = log, destroyCounter = addr destroyed), name = "s3", priority = 10).get()
      let r = openVolume(dir = dir, createDir = true, hooks = mux.toHooks())
      check r.isErr and r.error.kind == cowIo
      check mux.isClosed()
    check destroyed.load() == 4
    check log.snapshot() == @[
      "attach:s0", "attach:s1", "attach:s2",
      "close:s1", "close:s0",
      "destroy:s3", "destroy:s2", "destroy:s1", "destroy:s0",
    ]

    # Double-attach refusal: same mux cannot attach to two volumes!
    block:
      let mux = newVolumeMux()
      discard mux.add(makeRecHook("once", destroyCounter = addr destroyed)).get()
      let v1 = openVolume(dir = dir, createDir = false, hooks = mux.toHooks()).get()
      let v2 = openVolume(dir = "", hooks = mux.toHooks())
      check v2.isErr and v2.error.kind == cowInvalidArg
      check mux.isAttached()
      v1.close()
    check destroyed.load() == 5

    # Nested mux + chainVolumeHooks fast paths (0, 1, 2+)
    check chainVolumeHooks().isEmpty
    let log2 = newEventLog()
    defer: freeLog(log2)
    block:
      let inner = newVolumeMux()
      discard inner.add(makeRecHook("inA", log = log2, destroyCounter = addr destroyed), priority = 0).get()
      discard inner.add(makeRecHook("inB", log = log2, destroyCounter = addr destroyed), priority = 1).get()
      let chained = chainVolumeHooks(
        default(VolumeHooks),
        inner.toHooks(),
        makeRecHook("outer", log = log2, destroyCounter = addr destroyed),
      )
      let v = openVolume(dir = "", hooks = chained).get()
      discard v.put("k", "v").get()
      v.close()
    check destroyed.load() == 8
    check log2.snapshot() == @[
      "attach:inA", "attach:inB", "attach:outer",
      "write:inA", "write:inB", "write:outer",
      "close:outer", "destroy:outer",
      "close:inB", "destroy:inB",
      "close:inA", "destroy:inA",
    ]

  test "live hot-plug add, pause/resume setEnabled, detach, self-detach, and drop-without-close":
    var destroyed: Atomic[int]
    let log = newEventLog()
    defer: freeLog(log)

    block:
      let mux = newVolumeMux()
      let v = openVolume(dir = "", hooks = mux.toHooks()).get()

      # Live add while volume is already open!
      var ctxA: ptr RecBotCtx = nil
      let idA = mux.add(
        makeRecHook("liveA", log = log, destroyCounter = addr destroyed, outCtx = addr ctxA),
        name = "liveA",
      ).get()
      check ctxA.attachCount.load() == 1

      discard v.put("k1", "1").get()
      check ctxA.writeCount.load() == 1

      # Pause liveA -> writes skip it!
      check mux.setEnabled(idA, false)
      check not mux.isEnabled(idA)
      discard v.put("k2", "2").get()
      check ctxA.writeCount.load() == 1

      # Resume liveA -> writes resume!
      check mux.setEnabled(idA, true)
      check mux.isEnabled(idA)
      discard v.put("k3", "3").get()
      check ctxA.writeCount.load() == 2

      # Failed live attach cleans up immediately without mounting!
      let badAdd = mux.add(
        makeRecHook("badLive", log = log, destroyCounter = addr destroyed, failAttach = true),
        name = "badLive",
      )
      check badAdd.isErr and badAdd.error.kind == cowIo
      check destroyed.load() == 1
      check mux.len() == 1

      # Self-detaching hook inside onWrite must NOT deadlock or UAF!
      var selfCtx: ptr RecBotCtx = nil
      let selfId = mux.add(
        makeRecHook("self", log = log, destroyCounter = addr destroyed, outCtx = addr selfCtx),
        name = "self",
      ).get()
      selfCtx.selfDetachMux = addr mux
      selfCtx.selfDetachId = selfId
      discard v.put("k4", "4").get()
      check destroyed.load() == 2
      check mux.len() == 1

      # Live detach idA -> calls onClose & onDestroy; second detach is idempotent ok(false)
      check mux.detach(idA).get() == true
      check destroyed.load() == 3
      check mux.detach(idA).get() == false

      v.close()
      # Adding after close fails cleanly and destroys hook
      let afterClose = mux.add(makeRecHook("late", destroyCounter = addr destroyed))
      check afterClose.isErr and afterClose.error.kind == cowClosed
      check destroyed.load() == 4

    # Cycle-free drop-without-close: drop mux AND vol without calling vol.close()!
    block:
      var mux = newVolumeMux()
      discard mux.add(makeRecHook("cycleCheck", destroyCounter = addr destroyed)).get()
      let v = openVolume(dir = "", hooks = mux.toHooks()).get()
      mux = default(VolumeMux) # drop mux first!
      discard v.put("a", "b").get()
    check destroyed.load() == 5

suite "Layer 0 SegmentHooks & Layer 1 SegmentMux":
  test "Layer 0 SegmentHooks full lifecycle (disk & RAM) and error cleanup":
    let dir = makeTempDir("seg_l0")
    defer:
      if dirExists(dir): removeDir(dir)

    let log = newEventLog()
    defer: freeLog(log)
    var destroyed: Atomic[int]
    var ctx: ptr SegRecBotCtx = nil

    # Early error & attach failure destroy hooks cleanly
    let rMissing = openSegmentStore(
      dir = dir / "missing", createDir = false,
      hooks = makeSegRecHook("miss", destroyCounter = addr destroyed),
    )
    check rMissing.isErr and rMissing.error.kind == cowNotFound
    check destroyed.load() == 1

    let rAttach = openSegmentStore(
      dir = dir, createDir = true,
      hooks = makeSegRecHook("attFail", log = log, destroyCounter = addr destroyed, failAttach = true),
    )
    check rAttach.isErr and rAttach.error.kind == cowIo
    check destroyed.load() == 2
    check log.snapshot() == @["attach:attFail", "destroy:attFail"]

    # Full disk lifecycle
    let log2 = newEventLog()
    defer: freeLog(log2)
    block:
      let s = openSegmentStore(
        dir = dir, createDir = false,
        hooks = makeSegRecHook(
          "segbot", log = log2, destroyCounter = addr destroyed,
          callCloseReentrant = true, outCtx = addr ctx,
        ),
      ).get()
      discard s.append(1'u64, cowBytes("rec1")).get()
      s.syncSegment(1'u64).get()
      s.sealIndex(1'u64, cowBytes("idx1")).get()
      discard s.append(2'u64, cowBytes("rec2")).get()
      s.crash(corruptSegId = 2'u64, corruptTail = true).get()
      # Dropping absent segment does NOT fire onDrop!
      s.dropSegment(999'u64).get()
      check ctx.dropCount.load() == 0
      s.dropSegment(1'u64).get()
      check ctx.dropCount.load() == 1
      check ctx.appendCount.load() == 2
      check ctx.syncCount.load() == 1
      check ctx.sealCount.load() == 1
      check ctx.crashCount.load() == 1
      s.closeChecked().get()
      check ctx.closeCount.load() == 1
    check destroyed.load() == 3

    # closeChecked error propagation
    block:
      let s = openSegmentStore(
        dir = "",
        hooks = makeSegRecHook("cErr", destroyCounter = addr destroyed, failClose = true),
      ).get()
      let cr = s.closeChecked()
      check cr.isErr and cr.error.kind == cowIo
    check destroyed.load() == 4

  test "SegmentMux 3-bot pipeline: auto-sync + disk-budget retention reaper + faulty observer + live hot-plug":
    let dir = makeTempDir("seg_mux")
    defer:
      if dirExists(dir): removeDir(dir)

    var errDestroyed: Atomic[int]
    let errLog = cast[ptr SegMuxErrLogCtx](cCalloc(1, sizeof(SegMuxErrLogCtx)))
    initLock(errLog.lock)
    errLog.destroyed = addr errDestroyed

    var segSyncCalls: Atomic[int]
    var obsDestroyed: Atomic[int]

    block:
      let mux = newSegmentMux(
        onError = segMuxErrHandler,
        errorCtx = errLog,
        onErrorDestroy = segMuxErrDestroy,
      )
      discard mux.add(makeSegAutoSync(addr segSyncCalls), name = "auto-sync", priority = 0).get()
      discard mux.add(makeRetentionReaper(maxBytes = 400'u64), name = "reaper", priority = 10).get()
      let obsId = mux.add(
        makeSegRecHook("obs", destroyCounter = addr obsDestroyed, failAppend = true),
        name = "obs",
        priority = 50,
        critical = false,
      ).get()

      let s = openSegmentStore(dir = dir, createDir = true, hooks = mux.toHooks()).get()
      check mux.isAttached()

      # Append 10 segments of ~140 bytes each; reaper keeps totalBytes bounded <= 400!
      let payload = newSeqWith(100, byte(0x42))
      for segId in 1'u64 .. 10'u64:
        discard s.append(segId, payload, sync = false).get()

      check s.totalBytes() <= 400'u64
      let remaining = s.listSegments()
      check remaining.len >= 1
      check 10'u64 in remaining
      check 1'u64 notin remaining
      check segSyncCalls.load() == 9 # synced segments 1..9 on rotation!

      # Pause + detach observer live, then close (syncs final active segment 10!)
      check mux.setEnabled(obsId, false)
      check mux.detach(obsId).get() == true
      check obsDestroyed.load() == 1

      s.closeChecked().get()
      check segSyncCalls.load() == 10
      check mux.isClosed()
    check errDestroyed.load() == 1

  test "SegmentMux rollback, chainSegmentHooks, and drop-without-close":
    let log = newEventLog()
    defer: freeLog(log)
    var destroyed: Atomic[int]

    block:
      let mux = newSegmentMux()
      discard mux.add(makeSegRecHook("a", log = log, destroyCounter = addr destroyed), priority = 0).get()
      discard mux.add(makeSegRecHook("b", log = log, destroyCounter = addr destroyed, failAttach = true), priority = 1).get()
      let r = openSegmentStore(dir = "", hooks = mux.toHooks())
      check r.isErr
    check destroyed.load() == 2
    check log.snapshot() == @["attach:a", "attach:b", "close:a", "destroy:b", "destroy:a"]

    check chainSegmentHooks().isEmpty
    block:
      let h = chainSegmentHooks(
        makeSegRecHook("c1", destroyCounter = addr destroyed),
        makeSegRecHook("c2", destroyCounter = addr destroyed),
      )
      let s = openSegmentStore(dir = "", hooks = h).get()
      discard s.append(1'u64, cowBytes("hi")).get()
      # Drop without calling s.close() -> cycle-free cleanup!
    check destroyed.load() == 4

when compileOption("threads"):
  type
    MtWriterArg = object
      vol: Volume
      tid: int
      count: int

    MtHotPlugArg = object
      mux: VolumeMux
      stop: ptr Atomic[bool]
      added: ptr Atomic[int]
      detached: ptr Atomic[int]
      destroyed: ptr Atomic[int]

    MtCloseArg = object
      vol: Volume

  proc mtWriterThread(arg: MtWriterArg) {.thread.} =
    for i in 0 ..< arg.count:
      let k = "t" & $arg.tid & "_" & $i
      let v = "val_" & $arg.tid & "_" & $i
      discard arg.vol.put(k, v)

  proc mtHotPlugThread(arg: MtHotPlugArg) {.thread.} =
    while not arg.stop[].load(moAcquire):
      let r = arg.mux.add(makeRecHook("dyn", destroyCounter = arg.destroyed), name = "dyn", priority = 50)
      if r.isOk:
        discard arg.added[].fetchAdd(1, moRelaxed)
        discard arg.mux.setEnabled(r.value, false)
        discard arg.mux.setEnabled(r.value, true)
        discard arg.mux.list()
        let dr = arg.mux.detach(r.value)
        if dr.isOk and dr.value:
          discard arg.detached[].fetchAdd(1, moRelaxed)
      else:
        break

  proc mtCloserThread(arg: MtCloseArg) {.thread.} =
    discard arg.vol.close(flushFirst = true)

  suite "Multi-threaded VolumeMux + real background flusher thread + live hot-plug":
    test "concurrent writers, background OS flusher thread, live add/detach, and racing close()":
      let dir = makeTempDir("mt_hooks")
      defer:
        if dirExists(dir): removeDir(dir)

      var bgCtx: ptr BgFlusherCtx = nil
      var stopHotPlug: Atomic[bool]
      var dynAdded: Atomic[int]
      var dynDetached: Atomic[int]
      var dynDestroyed: Atomic[int]

      block:
        let mux = newVolumeMux()
        discard mux.add(makeBgFlusher(addr bgCtx), name = "bg-flusher", priority = 0).get()
        let vol = openVolume(dir = dir, createDir = true, hooks = mux.toHooks()).get()

        var writers: array[4, Thread[MtWriterArg]]
        var hotPlugger: Thread[MtHotPlugArg]
        createThread(
          hotPlugger,
          mtHotPlugThread,
          MtHotPlugArg(
            mux: mux,
            stop: addr stopHotPlug,
            added: addr dynAdded,
            detached: addr dynDetached,
            destroyed: addr dynDestroyed,
          ),
        )
        for t in 0 ..< 4:
          createThread(writers[t], mtWriterThread, MtWriterArg(vol: vol, tid: t, count: 150))
        for t in 0 ..< 4:
          joinThread(writers[t])
        stopHotPlug.store(true, moRelease)
        joinThread(hotPlugger)

        check bgCtx.flushes.load() > 0

        # Race two concurrent vol.close() calls!
        var c1, c2: Thread[MtCloseArg]
        createThread(c1, mtCloserThread, MtCloseArg(vol: vol))
        createThread(c2, mtCloserThread, MtCloseArg(vol: vol))
        joinThread(c1)
        joinThread(c2)

      check dynAdded.load() > 0
      check dynDestroyed.load() >= dynAdded.load()

      # Every single one of the 4 * 150 = 600 keys must be durable on disk!
      let verify = openVolume(dir = dir, createDir = false).get()
      defer: verify.close()
      check verify.stats().liveKeys == 600
      for t in 0 ..< 4:
        for i in 0 ..< 150:
          let k = "t" & $t & "_" & $i
          let want = "val_" & $t & "_" & $i
          check verify.readString(verify.open(k).get()).get() == want
