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
  let fRes = v.exportFramesEx(sinceSeq = since)
  if fRes.isErr:
    if fRes.error.kind == cowSeqGap and not c.seqGapsOut.isNil:
      discard c.seqGapsOut[].fetchAdd(1, moRelaxed)
    return
  let folRes = volumeById(c.followerVolId)
  if folRes.isOk and fRes.value.bytes.len > 0:
    let app = folRes.value.applyFrames(fRes.value.bytes)
    if app.isOk:
      c.lastShippedSeq.store(fRes.value.lastSeq, moRelease)
      discard c.shippedFrames.fetchAdd(app.value, moRelaxed)
      if not c.log.isNil:
        c.log.push("shipper:shipped#" & $fRes.value.lastSeq)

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
      check vol.readString(vol.lookup("k1").get()).get() == "v9"
      check vol.readString(vol.lookup("k1_clone").get()).get() == "v9"
      check vol.readString(vol.lookup("k3").get()).get() == "v3"
      check vol.readString(vol.lookup("k4").get()).get() == "linked-val"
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
    check reopened.readString(reopened.lookup("final").get()).get() == "saved-on-close"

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
        check follower.readString(follower.lookup(k).get()).get() == fmt"10.0.0.{i}:9000"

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
  test "syncOnRotate keeps unsynced seals and writes made from an earlier sync hook":
    type Observer = object
      count: int
      appendOnce: bool
      appended: bool
    proc observe(ctx: pointer, s: SegmentStore, id: uint64) {.nimcall, gcsafe, raises: [].} =
      let obs = cast[ptr Observer](ctx)
      inc obs.count
      if obs.appendOnce:
        obs.appendOnce = false
        obs.appended = s.append(id, "later", sync = false).isOk

    let dir = makeTempDir("rotate_dirty")
    defer:
      if dirExists(dir): removeDir(dir)
    for location in ["", dir]:
      var obs: Observer
      let s = openSegmentStore(location, hooks = chainSegmentHooks(
        SegmentHooks(ctx: addr obs, onSync: observe), syncOnRotate()
      )).get()
      defer: s.close()
      discard s.append(0, "first", sync = false).get()
      s.sealIndex(0, [], sync = false).get()
      discard s.append(1, "second", sync = false).get()
      check obs.count == 1
      obs.appendOnce = true
      s.syncSegment(1).get()
      check obs.appended
      check obs.count == 2
      s.closeChecked().get()
      check obs.count == 3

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

        var waitedMs = 0
        while bgCtx.flushes.load(moAcquire) == 0 and waitedMs < 5000:
          sleep(1)
          inc waitedMs
        check bgCtx.flushes.load(moAcquire) > 0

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
          check verify.readString(verify.lookup(k).get()).get() == want

suite "Built-in Policy Profiles & Hardening Regressions":
  test "manualFlush, writeThrough, coalescedFlush, and walCompactor":
    let dir1 = makeTempDir("pol_wt")
    let dir2 = makeTempDir("pol_coal")
    let dirFol = makeTempDir("pol_fol")
    defer:
      for d in [dir1, dir2, dirFol]:
        if dirExists(d): removeDir(d)

    # 1. manualFlush() == empty hooks (zero overhead, manual flush)
    check manualFlush().isEmpty

    # 2. writeThrough() persists every write immediately (and works on trackWal=false RAM)
    block:
      let ramNoWal = openVolume(dir = "", trackWal = false, hooks = writeThrough()).get()
      discard ramNoWal.put("k", "v").get()
      ramNoWal.closeChecked().get()

      let v = openVolume(dir = dir1, createDir = true, hooks = writeThrough()).get()
      discard v.put("identity", "ed25519-key").get()
      check v.stats().pendingOps == 0
      check v.stats().durableFrameSeq == 1'u64
      discard v.crash(corruptTail = true).get()
      check v.readString(v.lookup("identity").get()).get() == "ed25519-key"
      v.closeChecked().get()

    # 3. coalescedFlush + walCompactor + WalShipper composed in VolumeMux
    let follower = openVolume(dir = dirFol, createDir = true).get()
    defer: follower.close()
    var seqGaps: Atomic[int]

    block:
      let mux = newVolumeMux()
      discard mux.add(
        makeWalShipper(follower.id(), seqGapsOut = addr seqGaps),
        name = "shipper",
        priority = -10,
      ).get()
      discard mux.add(
        coalescedFlush(maxOps = 4, maxBytes = 0, sync = true, flushOnClose = true),
        name = "coalesced",
        priority = 0,
      ).get()
      discard mux.add(
        walCompactor(maxWalBytes = 256, ratio = 0),
        name = "compactor",
        priority = 10,
      ).get()

      let leader = openVolume(dir = dir2, createDir = true, hooks = mux.toHooks()).get()
      for i in 0 ..< 10:
        discard leader.put(fmt"k{i:02d}", fmt"val-{i:02d}-payload-padding").get()
      # 4 + 4 flushed during loop, 2 buffered until close!
      check leader.stats().pendingOps == 2
      check leader.stats().snapshotBytes > 0 # walCompactor ran!
      leader.close()

    check seqGaps.load() == 0
    for i in 0 ..< 10:
      let k = fmt"k{i:02d}"
      check follower.readString(follower.lookup(k).get()).get() == fmt"val-{i:02d}-payload-padding"

    # 4. coalescedFlush byte-threshold trigger & destroy() on unconsumed hooks
    block:
      var unusedH = coalescedFlush(maxOps = 100, maxBytes = 64)
      destroy(unusedH)
      destroy(unusedH) # idempotent!
      check unusedH.isEmpty

      let v = openVolume(
        dir = "",
        hooks = coalescedFlush(maxOps = 0, maxBytes = 64, sync = false),
      ).get()
      discard v.put("big", newSeqWith(80, byte(0x55))).get()
      check v.stats().pendingOps == 0
      check v.stats().durableFrameSeq == 1'u64
      v.close()

  test "retentionBudget and syncOnRotate composed in SegmentMux":
    let dir = makeTempDir("pol_seg")
    defer:
      if dirExists(dir): removeDir(dir)

    var syncEvents: Atomic[int]
    type SyncObs = object
      count: ptr Atomic[int]
    proc obsSync(ctx: pointer, s: SegmentStore, segId: uint64) {.nimcall, gcsafe, raises: [].} =
      discard cast[ptr SyncObs](ctx).count[].fetchAdd(1, moRelaxed)
    proc obsDestroy(ctx: pointer) {.nimcall, gcsafe, raises: [].} =
      cFree(ctx)

    let obsCtx = cast[ptr SyncObs](cCalloc(1, sizeof(SyncObs)))
    obsCtx.count = addr syncEvents

    block:
      let mux = newSegmentMux()
      discard mux.add(syncOnRotate(syncOnClose = true), name = "sync-on-rotate", priority = 0).get()
      discard mux.add(retentionBudget(maxBytes = 400'u64), name = "retention", priority = 10).get()
      discard mux.add(
        SegmentHooks(ctx: obsCtx, onSync: obsSync, onDestroy: obsDestroy),
        name = "sync-obs",
        priority = -10, # Lower priority stays active during LIFO close to observe final sync!
        critical = false,
      ).get()

      let s = openSegmentStore(dir = dir, createDir = true, hooks = mux.toHooks()).get()
      let payload = newSeqWith(100, byte(0x33))
      # Verify segId == 0 is properly tracked and synced by syncOnRotate!
      var zmaps: seq[SegmentZoneMap]
      for segId in 0'u64 .. 7'u64:
        var zm = initZoneMap(segId)
        let loc = s.append(segId, payload, sync = false).get()
        zm.observeRecord()
        zm.observeLoc(loc)
        zm.observeInt(int64(segId))
        zmaps.add(zm)
      check s.totalBytes() <= 400'u64
      check syncEvents.load() == 7 # rotated segs 0..6 synced automatically!
      # Store-aware pruneSegments must skip dropped segments cleanly (no phantom segIds!)
      let liveCandidates = pruneSegments(s, zmaps, ZoneQuery())
      for id in liveCandidates:
        check s.segmentDataBytes(id) > 0'u64
      check 0'u64 notin liveCandidates
      check 7'u64 in liveCandidates
      # Manual sync on missing segment must NOT fire onSync!
      s.syncSegment(9999'u64).get()
      check syncEvents.load() == 7
      s.closeChecked().get()
      check syncEvents.load() == 8 # active seg 7 synced on close!

    # Unconsumed SegmentHooks destroy() is leak-free & idempotent
    var unusedSeg = retentionBudget(1024'u64)
    destroy(unusedSeg)
    destroy(unusedSeg)
    check unusedSeg.isEmpty

  test "VolumeWriteEvent.durableFrameSeq and hook lifecycle edge cases (self-nest, closed-add, flushFirst onFlush, drop-without-close)":
    # 1. VolumeWriteEvent.durableFrameSeq tracks latest durable seq accurately
    var seenSeq: Atomic[uint64]
    proc seqOnWrite(ctx: pointer, v: Volume, ev: VolumeWriteEvent): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
      cast[ptr Atomic[uint64]](ctx)[].store(ev.durableFrameSeq, moRelease)
      ok()
    block:
      let v = openVolume(dir = "", hooks = VolumeHooks(ctx: addr seenSeq, onWrite: seqOnWrite)).get()
      discard v.put("a", "1").get()
      check seenSeq.load() == 0'u64
      discard v.flush(sync = true).get()
      discard v.put("b", "2").get()
      check seenSeq.load() == 1'u64
      v.close()

    # 2. Self-nesting rejected cleanly without leak
    block:
      let vm = newVolumeMux()
      let vr = vm.add(vm.toHooks())
      check vr.isErr and vr.error.kind == cowInvalidArg
      let sm = newSegmentMux()
      let sr = sm.add(sm.toHooks())
      check sr.isErr and sr.error.kind == cowInvalidArg

    # 3. Closed mux add() runs onDestroy outside lock (no deadlock if onDestroy queries mux!)
    block:
      type QueryMuxCtx = object
        mux: ptr VolumeMux
        sawClosed: ptr bool
      proc qDestroy(ctx: pointer) {.nimcall, gcsafe, raises: [].} =
        let c = cast[ptr QueryMuxCtx](ctx)
        c.sawClosed[] = c.mux[].isClosed()
        cFree(c)
      var sawClosed = false
      let mux = newVolumeMux()
      let v = openVolume(dir = "", hooks = mux.toHooks()).get()
      v.close()
      let qc = cast[ptr QueryMuxCtx](cCalloc(1, sizeof(QueryMuxCtx)))
      qc.mux = addr mux
      qc.sawClosed = addr sawClosed
      let ar = mux.add(VolumeHooks(ctx: qc, onDestroy: qDestroy))
      check ar.isErr and ar.error.kind == cowClosed
      check sawClosed

    # 4. close(flushFirst = true) fires onFlush BEFORE onClose, and non-critical onClose error does not fail close
    block:
      var flushCount: Atomic[int]
      proc countFlush(ctx: pointer, v: Volume, ev: VolumeFlushEvent) {.nimcall, gcsafe, raises: [].} =
        discard cast[ptr Atomic[int]](ctx)[].fetchAdd(1, moRelaxed)
      let mux = newVolumeMux()
      discard mux.add(VolumeHooks(ctx: addr flushCount, onFlush: countFlush), priority = 0).get()
      discard mux.add(makeRecHook("noncrit", failClose = true), priority = 10, critical = false).get()
      let v = openVolume(dir = "", hooks = mux.toHooks()).get()
      discard v.put("k", "v").get()
      check v.close(flushFirst = true).isOk
      check flushCount.load() == 1

    # 5. Drop-without-close closes attached VolumeMux cleanly (never stuck attached!)
    block:
      let mux = newVolumeMux()
      discard mux.add(makeRecHook("autoCloseOnDrop")).get()
      block:
        let v = openVolume(dir = "", hooks = mux.toHooks()).get()
        discard v.put("x", "y").get()
      check mux.isClosed()
      check not mux.isAttached()
      check mux.len() == 0

  test "Shutdown write guard, exportFramesEx offset index, non-critical attach, and walCompactor backoff":
    let baseDir = makeTempDir("policy_hardening")
    defer:
      if dirExists(baseDir): removeDir(baseDir)

    # 1. P0 regression: mutations during csClosing / scsClosing return cowClosed
    #    (never silently accepted & wiped!), while flush/export/sync still work.
    block:
      let dir = baseDir / "closing_vol"
      type CloseGuardCtx = object
        putClosed: Atomic[bool]
        patchClosed: Atomic[bool]
        delClosed: Atomic[bool]
        commitClosed: Atomic[bool]
        flushOk: Atomic[bool]
        exportOk: Atomic[bool]
        exportLastSeq: Atomic[uint64]
      proc guardOnClose(ctx: pointer, v: Volume): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
        let c = cast[ptr CloseGuardCtx](ctx)
        let pr = v.put("late", "must-not-succeed")
        c.putClosed.store(pr.isErr and pr.error.kind == cowClosed, moRelease)
        let par = v.patch("k1", 0, cowBytes("X"))
        c.patchClosed.store(par.isErr and par.error.kind == cowClosed, moRelease)
        let dr = v.del("k1")
        c.delClosed.store(dr.isErr and dr.error.kind == cowClosed, moRelease)
        var wb: WriteBatch
        wb.put("late2", "nope")
        let cr = v.commit(wb)
        c.commitClosed.store(cr.isErr and cr.error.kind == cowClosed, moRelease)
        let fr = v.flush(sync = true)
        c.flushOk.store(fr.isOk, moRelease)
        let er = v.exportFramesEx(sinceSeq = 0'u64)
        c.exportOk.store(er.isOk and er.value.bytes.len > 0, moRelease)
        if er.isOk:
          c.exportLastSeq.store(er.value.lastSeq, moRelease)
        ok()
      var gctx: CloseGuardCtx
      let v = openVolume(
        dir = dir,
        createDir = true,
        hooks = VolumeHooks(ctx: addr gctx, onClose: guardOnClose),
      ).get()
      discard v.put("k1", "accepted").get()
      v.closeChecked().get()
      check gctx.putClosed.load()
      check gctx.patchClosed.load()
      check gctx.delClosed.load()
      check gctx.commitClosed.load()
      check gctx.flushOk.load()
      check gctx.exportOk.load()
      check gctx.exportLastSeq.load() == 1'u64

      let reopened = openVolume(dir = dir, createDir = false).get()
      defer: reopened.close()
      check reopened.readString(reopened.lookup("k1").get()).get() == "accepted"
      check not reopened.exists("late")
      check not reopened.exists("late2")

    # Same csClosing guard on SegmentStore: append rejected, syncSegment allowed!
    block:
      let sdir = baseDir / "closing_seg"
      type SegCloseGuardCtx = object
        appendClosed: Atomic[bool]
        syncOk: Atomic[bool]
      proc segGuardOnClose(ctx: pointer, s: SegmentStore): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
        let c = cast[ptr SegCloseGuardCtx](ctx)
        let ar = s.append(1'u64, cowBytes("late"))
        c.appendClosed.store(ar.isErr and ar.error.kind == cowClosed, moRelease)
        let sr = s.syncSegment(1'u64)
        c.syncOk.store(sr.isOk, moRelease)
        ok()
      var sctx: SegCloseGuardCtx
      let s = openSegmentStore(
        dir = sdir,
        createDir = true,
        hooks = SegmentHooks(ctx: addr sctx, onClose: segGuardOnClose),
      ).get()
      discard s.append(1'u64, cowBytes("ok-rec")).get()
      s.closeChecked().get()
      check sctx.appendClosed.load()
      check sctx.syncOk.load()

    # 2. exportFramesEx: atomic (bytes, lastSeq) across live flushes, reopen, and save()
    block:
      let ldir = baseDir / "exp_leader"
      let fdir = baseDir / "exp_follower"
      let follower = openVolume(dir = fdir, createDir = true).get()
      defer: follower.close()
      block:
        let leader = openVolume(dir = ldir, createDir = true).get()
        defer: leader.close()
        for i in 1 .. 4:
          discard leader.put("k" & $i, "val-" & $i).get()
          discard leader.flush(sync = true).get()
        let e1 = leader.exportFramesEx(sinceSeq = 0'u64).get()
        check e1.lastSeq == 4'u64
        check e1.bytes.len > 0
        let empty = leader.exportFramesEx(sinceSeq = 4'u64).get()
        check empty.lastSeq == 4'u64
        check empty.bytes.len == 0
        # Incremental single-frame tail export (O(newBytes) pread fast path)
        let eTail = leader.exportFramesEx(sinceSeq = 2'u64).get()
        check eTail.lastSeq == 4'u64
        # Apply 1..2 then 3..4 onto follower
        let e12 = leader.exportFramesEx(sinceSeq = 0'u64).get()
        discard follower.applyFrames(e12.bytes, stopAtSeq = 2'u64).get()
        check follower.stats().durableFrameSeq == 2'u64
        check follower.applyFrames(eTail.bytes).get() == 2
        check follower.stats().durableFrameSeq == 4'u64

      # Reopen leader -> exercises recoverFromBuffersLocked WAL offset index rebuild!
      block:
        let leader2 = openVolume(dir = ldir, createDir = false).get()
        defer: leader2.close()
        let eAfterReopen = leader2.exportFramesEx(sinceSeq = 2'u64).get()
        check eAfterReopen.lastSeq == 4'u64
        check eAfterReopen.bytes.len > 0
        discard leader2.put("k5", "val-5").get()
        discard leader2.flush(sync = true).get()
        let e5 = leader2.exportFramesEx(sinceSeq = 4'u64).get()
        check e5.lastSeq == 5'u64
        check follower.applyFrames(e5.bytes).get() == 1
        check follower.readString(follower.lookup("k5").get()).get() == "val-5"
        # After save(), old seqs return cowSeqGap while current seq returns empty
        discard leader2.save().get()
        let gapRes = leader2.exportFramesEx(sinceSeq = 3'u64)
        check gapRes.isErr and gapRes.error.kind == cowSeqGap
        let caughtUp = leader2.exportFramesEx(sinceSeq = 5'u64).get()
        check caughtUp.lastSeq == 5'u64 and caughtUp.bytes.len == 0

    # 3. Non-critical (critical = false) onAttach failure does NOT abort openVolume / openSegmentStore
    block:
      let errCtx = cast[ptr MuxErrLogCtx](cCalloc(1, sizeof(MuxErrLogCtx)))
      initLock(errCtx.lock)
      let evLog = newEventLog()
      defer: freeLog(evLog)
      let mux = newVolumeMux(
        onError = muxErrHandler,
        errorCtx = errCtx,
        onErrorDestroy = muxErrDestroy,
      )
      discard mux.add(makeRecHook("goodA", evLog), name = "goodA", priority = 0, critical = true).get()
      discard mux.add(makeRecHook("badObs", evLog, failAttach = true), name = "badObs", priority = 5, critical = false).get()
      discard mux.add(makeRecHook("goodB", evLog), name = "goodB", priority = 10, critical = true).get()
      let v = openVolume(dir = "", hooks = mux.toHooks()).get()
      check mux.len() == 2
      let errs = readMuxErrors(errCtx)
      check errs.len == 1
      check errs[0] == "badObs:Attach:cowIo"
      discard v.put("x", "1").get()
      v.closeChecked().get()
      let items = evLog.snapshot()
      check "attach:goodA" in items
      check "attach:badObs" in items
      check "destroy:badObs" in items
      check "close:badObs" notin items # never attached -> never closed!
      check "attach:goodB" in items
      check "write:goodA" in items
      check "write:goodB" in items
      check "close:goodB" in items
      check "close:goodA" in items

    block:
      let errCtx = cast[ptr SegMuxErrLogCtx](cCalloc(1, sizeof(SegMuxErrLogCtx)))
      initLock(errCtx.lock)
      let evLog = newEventLog()
      defer: freeLog(evLog)
      let smux = newSegmentMux(
        onError = segMuxErrHandler,
        errorCtx = errCtx,
        onErrorDestroy = segMuxErrDestroy,
      )
      discard smux.add(makeSegRecHook("segA", evLog), name = "segA", priority = 0, critical = true).get()
      discard smux.add(makeSegRecHook("segBadObs", evLog, failAttach = true), name = "segBadObs", priority = 5, critical = false).get()
      discard smux.add(makeSegRecHook("segB", evLog), name = "segB", priority = 10, critical = true).get()
      let s = openSegmentStore(dir = "", hooks = smux.toHooks()).get()
      check smux.len() == 2
      var errs: seq[string]
      withLock errCtx.lock:
        for i in 0 ..< errCtx.entries.len:
          errs.add(errCtx.entries[i].toString())
      check errs.len == 1
      check errs[0] == "segBadObs:Attach:cowIo"
      discard s.append(1'u64, cowBytes("hi")).get()
      s.closeChecked().get()
      let items = evLog.snapshot()
      check "destroy:segBadObs" in items
      check "close:segBadObs" notin items
      check "append:segA#1" in items
      check "append:segB#1" in items

    # 4. walCompactor ENOSPC/EIO cooldown backoff (no retry storm) + onSave reset
    block:
      let cdir = baseDir / "compact_backoff"
      var errCount: Atomic[int]
      proc onCompErr(ctx: pointer, v: Volume, err: CowError) {.nimcall, gcsafe, raises: [].} =
        discard cast[ptr Atomic[int]](ctx)[].fetchAdd(1, moRelaxed)
      let v = openVolume(
        dir = cdir,
        createDir = true,
        hooks = walCompactor(
          maxWalBytes = 200'i64,
          ratio = 0,
          onError = onCompErr,
          errorCtx = addr errCount,
        ),
      ).get()
      defer: v.close()
      # Obstruct snapshot.cow.tmp with a directory so save() fails deterministically!
      let tmpObstacle = cdir / "snapshot.cow.tmp"
      createDir(tmpObstacle)
      defer:
        if dirExists(tmpObstacle): removeDir(tmpObstacle)

      # Flush 1: pushes walBytes > 200 -> save() fails once -> errCount == 1
      discard v.put("k1", newSeqWith(220, byte(0x41))).get()
      discard v.flush(sync = true).get()
      check errCount.load() == 1

      # Flush 2: tiny 40-byte frame (delta < maxWalBytes=200) -> cooldown suppresses retry!
      discard v.put("k2", "tiny").get()
      discard v.flush(sync = true).get()
      check errCount.load() == 1

      # Flush 3: 220-byte frame (walBytes >= failedAt + 200) -> cooldown expires -> retries -> errCount == 2
      discard v.put("k3", newSeqWith(220, byte(0x42))).get()
      discard v.flush(sync = true).get()
      check errCount.load() == 2

      # Heal disk obstacle + explicit save() resets cooldown via onSave
      removeDir(tmpObstacle)
      discard v.save().get()
      check v.stats().walBytes == 0'i64
      discard v.put("k4", newSeqWith(220, byte(0x43))).get()
      discard v.flush(sync = true).get()
      check v.stats().walBytes == 0'i64 # auto-compacted cleanly again!
      check errCount.load() == 2

    # 5. Multi-threaded P0 regression: concurrent OS writer racing closeChecked()
    #    while onClose is active must get cowClosed (never silent data loss!)
    when compileOption("threads"):
      block:
        let dir = baseDir / "mt_closing_race"
        type MtCloseRaceCtx = object
          vol: Volume
          inClose: Atomic[bool]
          writerDone: Atomic[bool]
          writerSawClosed: Atomic[bool]
        proc raceWriter(arg: ptr MtCloseRaceCtx) {.thread.} =
          while not arg.inClose.load(moAcquire):
            sleep(1)
          let r = arg.vol.put("raced-key", "must-be-rejected")
          arg.writerSawClosed.store(r.isErr and r.error.kind == cowClosed, moRelease)
          arg.writerDone.store(true, moRelease)
        proc raceOnClose(ctx: pointer, v: Volume): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
          let c = cast[ptr MtCloseRaceCtx](ctx)
          c.inClose.store(true, moRelease)
          while not c.writerDone.load(moAcquire):
            sleep(1)
          if v.stats().pendingOps > 0:
            let fr = v.flush(sync = true)
            if fr.isErr:
              return err(fr.error)
          ok()
        var rctx: MtCloseRaceCtx
        let v = openVolume(
          dir = dir,
          createDir = true,
          hooks = VolumeHooks(ctx: addr rctx, onClose: raceOnClose),
        ).get()
        rctx.vol = v
        discard v.put("pre-close", "durable").get()
        var th: Thread[ptr MtCloseRaceCtx]
        createThread(th, raceWriter, addr rctx)
        v.closeChecked().get()
        joinThread(th)
        check rctx.writerSawClosed.load()
        let reopened = openVolume(dir = dir, createDir = false).get()
        defer: reopened.close()
        check reopened.readString(reopened.lookup("pre-close").get()).get() == "durable"
        check not reopened.exists("raced-key")

    # 6. flush(sync = false) followed by flush(sync = true) actually fsyncs & fires onFlush(synced=true)
    block:
      let dir = baseDir / "unsynced_then_sync"
      var flushEvents: Atomic[int]
      var syncedEvents: Atomic[int]
      var lastOpsFlushed: Atomic[int]
      type SyncTrackCtx = object
        flushes: ptr Atomic[int]
        syncs: ptr Atomic[int]
        lastOps: ptr Atomic[int]
      proc syncTrackFlush(ctx: pointer, v: Volume, ev: VolumeFlushEvent) {.nimcall, gcsafe, raises: [].} =
        let c = cast[ptr SyncTrackCtx](ctx)
        discard c.flushes[].fetchAdd(1, moRelaxed)
        if ev.synced:
          discard c.syncs[].fetchAdd(1, moRelaxed)
        c.lastOps[].store(ev.opsFlushed, moRelease)
      var stx = SyncTrackCtx(
        flushes: addr flushEvents, syncs: addr syncedEvents, lastOps: addr lastOpsFlushed
      )
      let v = openVolume(
        dir = dir,
        createDir = true,
        hooks = VolumeHooks(ctx: addr stx, onFlush: syncTrackFlush),
      ).get()
      defer: v.close()
      discard v.put("a", "1").get()
      discard v.flush(sync = false).get()
      check flushEvents.load() == 1
      check syncedEvents.load() == 0
      # pendingOps == 0, but walSynced == false -> flush(sync = true) MUST fsync & emit synced onFlush!
      discard v.flush(sync = true).get()
      check flushEvents.load() == 2
      check syncedEvents.load() == 1
      check lastOpsFlushed.load() == 0
      # Now walSynced == true and pendingOps == 0 -> true no-op!
      discard v.flush(sync = true).get()
      check flushEvents.load() == 2
      check syncedEvents.load() == 1

    # 7. walCompactor must NOT trigger a redundant second save() when vol.save() pre-flushes
    block:
      let dir = baseDir / "no_double_save"
      var saveCount: Atomic[int]
      proc countSaves(ctx: pointer, v: Volume, ev: VolumeSaveEvent) {.nimcall, gcsafe, raises: [].} =
        discard cast[ptr Atomic[int]](ctx)[].fetchAdd(1, moRelaxed)
      let mux = newVolumeMux()
      discard mux.add(walCompactor(maxWalBytes = 64'i64, ratio = 0), priority = 10).get()
      discard mux.add(VolumeHooks(ctx: addr saveCount, onSave: countSaves), priority = 20).get()
      let v = openVolume(dir = dir, createDir = true, hooks = mux.toHooks()).get()
      defer: v.close()
      discard v.put("big", newSeqWith(200, byte(0x5A))).get()
      discard v.save().get()
      check saveCount.load() == 1 # exactly 1 save, NOT 2!

    # 8. retentionBudget must NEVER drop a newer segment (id > ev.segId),
    #    SegmentStore.read() validates loc.incarnation, and sealIndex clears syncOnRotate dirtySegs
    block:
      let sdir = baseDir / "seg_hardening"
      var syncCount: Atomic[int]
      proc countSegSync(ctx: pointer, s: SegmentStore, segId: uint64) {.nimcall, gcsafe, raises: [].} =
        discard cast[ptr Atomic[int]](ctx)[].fetchAdd(1, moRelaxed)
      let smux = newSegmentMux()
      discard smux.add(SegmentHooks(ctx: addr syncCount, onSync: countSegSync), priority = -10).get()
      discard smux.add(syncOnRotate(syncOnClose = true), priority = 0).get()
      discard smux.add(retentionBudget(maxBytes = 100'u64), priority = 10).get()
      let s = openSegmentStore(dir = sdir, createDir = true, hooks = smux.toHooks()).get()
      # Create seg 10 and seg 20, then append to older seg 10 while over budget -> seg 20 MUST survive!
      let loc10 = s.append(10'u64, newSeqWith(80, byte(0x11))).get()
      let loc20 = s.append(20'u64, newSeqWith(80, byte(0x22))).get()
      discard s.append(10'u64, newSeqWith(80, byte(0x12))).get()
      check s.segmentDataBytes(20'u64) > 0'u64
      check s.read(loc20).isOk
      # Seal seg 20 -> clears dirtySegs entry so closeChecked() doesn't redundantly re-sync seg 20
      var emptyIdx: array[0, byte]
      s.sealIndex(20'u64, emptyIdx).get()
      # Drop & recreate seg 10 -> old loc10 incarnation MUST fail with cowStaleHandle!
      s.dropSegment(10'u64).get()
      let loc10New = s.append(10'u64, newSeqWith(80, byte(0x33))).get()
      check loc10New.incarnation != loc10.incarnation
      let staleRes = s.read(loc10)
      check staleRes.isErr and staleRes.error.kind == cowStaleHandle
      check s.read(loc10New).isOk
      # Seal seg 10 too -> syncOnRotate dirtySegs is now empty -> 0 extra syncs on close!
      s.sealIndex(10'u64, emptyIdx).get()
      let syncsBeforeClose = syncCount.load()
      s.closeChecked().get()
      check syncCount.load() == syncsBeforeClose

    # 9. Regression (C1): cross-thread hook callback calling close() concurrently
    #    with another thread closing must NOT deadlock (Volume and SegmentStore).
    when compileOption("threads"):
      block:
        type CloseRaceCtx = object
          entered: Atomic[bool]
          proceed: Atomic[bool]
          closeCalls: Atomic[int]

        proc volCloseRaceWrite(
            ctx: pointer, v: Volume, ev: VolumeWriteEvent
        ): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
          let c = cast[ptr CloseRaceCtx](ctx)
          c.entered.store(true, moRelease)
          while not c.proceed.load(moAcquire):
            sleep(1)
          # Previously deadlocked waiting on csClosed while closer waited on activeHookCalls!
          v.close()
          discard c.closeCalls.fetchAdd(1, moRelaxed)
          ok()

        var ctx: CloseRaceCtx
        let v = openVolume(
          dir = "",
          hooks = VolumeHooks(ctx: addr ctx, onWrite: volCloseRaceWrite),
        ).get()
        var writerT: Thread[(uint32, ptr CloseRaceCtx)]
        proc writerProc(arg: (uint32, ptr CloseRaceCtx)) {.thread.} =
          let vr = volumeById(arg[0])
          if vr.isOk:
            discard vr.value.put("k", "v")
        createThread(writerT, writerProc, (v.id(), addr ctx))
        while not ctx.entered.load(moAcquire):
          sleep(1)
        var closerT: Thread[uint32]
        proc closerProc(vid: uint32) {.thread.} =
          let vr = volumeById(vid)
          if vr.isOk:
            discard vr.value.closeChecked()
        createThread(closerT, closerProc, v.id())
        sleep(15)
        ctx.proceed.store(true, moRelease)
        joinThread(writerT)
        joinThread(closerT)
        check ctx.closeCalls.load() == 1

      block:
        type SegCloseRaceCtx = object
          entered: Atomic[bool]
          proceed: Atomic[bool]
          closeCalls: Atomic[int]

        proc segCloseRaceAppend(
            ctx: pointer, s: SegmentStore, ev: SegmentAppendEvent
        ): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
          let c = cast[ptr SegCloseRaceCtx](ctx)
          c.entered.store(true, moRelease)
          while not c.proceed.load(moAcquire):
            sleep(1)
          s.close()
          discard c.closeCalls.fetchAdd(1, moRelaxed)
          ok()

        var ctx: SegCloseRaceCtx
        let s = openSegmentStore(
          dir = "",
          hooks = SegmentHooks(ctx: addr ctx, onAppend: segCloseRaceAppend),
        ).get()
        var writerT: Thread[uint32]
        proc segWriterProc(sid: uint32) {.thread.} =
          let sr = segmentStoreById(sid)
          if sr.isOk:
            discard sr.value.append(1'u64, "v")
        createThread(writerT, segWriterProc, s.id())
        while not ctx.entered.load(moAcquire):
          sleep(1)
        var closerT: Thread[uint32]
        proc segCloserProc(sid: uint32) {.thread.} =
          let sr = segmentStoreById(sid)
          if sr.isOk:
            discard sr.value.closeChecked()
        createThread(closerT, segCloserProc, s.id())
        sleep(15)
        ctx.proceed.store(true, moRelease)
        joinThread(writerT)
        joinThread(closerT)
        check ctx.closeCalls.load() == 1

      # 10. Regression (C2): AB-BA deadlock between VolumeMux.detach/SegmentMux.detach
      #     and a hook callback calling close() concurrently.
      block:
        type DetachCloseCtx = object
          entered: Atomic[bool]
          proceed: Atomic[bool]
          onCloseCount: Atomic[int]

        proc vmWriteClose(
            ctx: pointer, v: Volume, ev: VolumeWriteEvent
        ): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
          let c = cast[ptr DetachCloseCtx](ctx)
          c.entered.store(true, moRelease)
          while not c.proceed.load(moAcquire):
            sleep(1)
          # Enters volMuxOnClose while detach thread is waiting for this slot to drain!
          discard v.closeChecked()
          ok()

        proc vmSlotClose(ctx: pointer, v: Volume): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
          let c = cast[ptr DetachCloseCtx](ctx)
          discard c.onCloseCount.fetchAdd(1, moRelaxed)
          ok()

        var ctx: DetachCloseCtx
        let mux = newVolumeMux()
        let sid = mux.add(
          VolumeHooks(ctx: addr ctx, onWrite: vmWriteClose, onClose: vmSlotClose),
          name = "racer",
        ).get()
        let v = openVolume(dir = "", hooks = mux.toHooks()).get()
        var writerT: Thread[uint32]
        proc wProc(vid: uint32) {.thread.} =
          let vr = volumeById(vid)
          if vr.isOk:
            discard vr.value.put("k", "v")
        createThread(writerT, wProc, v.id())
        while not ctx.entered.load(moAcquire):
          sleep(1)
        var detT: Thread[(VolumeMux, HookId)]
        proc dProc(arg: (VolumeMux, HookId)) {.thread.} =
          discard arg[0].detach(arg[1])
        createThread(detT, dProc, (mux, sid))
        sleep(15)
        ctx.proceed.store(true, moRelease)
        joinThread(writerT)
        joinThread(detT)
        check ctx.onCloseCount.load() == 1

      block:
        type SegDetachCloseCtx = object
          entered: Atomic[bool]
          proceed: Atomic[bool]
          onCloseCount: Atomic[int]

        proc smAppendClose(
            ctx: pointer, s: SegmentStore, ev: SegmentAppendEvent
        ): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
          let c = cast[ptr SegDetachCloseCtx](ctx)
          c.entered.store(true, moRelease)
          while not c.proceed.load(moAcquire):
            sleep(1)
          discard s.closeChecked()
          ok()

        proc smSlotClose(ctx: pointer, s: SegmentStore): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
          let c = cast[ptr SegDetachCloseCtx](ctx)
          discard c.onCloseCount.fetchAdd(1, moRelaxed)
          ok()

        var ctx: SegDetachCloseCtx
        let mux = newSegmentMux()
        let sid = mux.add(
          SegmentHooks(ctx: addr ctx, onAppend: smAppendClose, onClose: smSlotClose),
          name = "seg-racer",
        ).get()
        let s = openSegmentStore(dir = "", hooks = mux.toHooks()).get()
        var writerT: Thread[uint32]
        proc swProc(storeId: uint32) {.thread.} =
          let sr = segmentStoreById(storeId)
          if sr.isOk:
            discard sr.value.append(1'u64, "v")
        createThread(writerT, swProc, s.id())
        while not ctx.entered.load(moAcquire):
          sleep(1)
        var detT: Thread[(SegmentMux, HookId)]
        proc sdProc(arg: (SegmentMux, HookId)) {.thread.} =
          discard arg[0].detach(arg[1])
        createThread(detT, sdProc, (mux, sid))
        sleep(15)
        ctx.proceed.store(true, moRelease)
        joinThread(writerT)
        joinThread(detT)
        check ctx.onCloseCount.load() == 1

      # 11. Regression: enterExternalHookScope (mux.add live onAttach) calling close()
      #     MUST NOT skew `activeHookCalls` drain accounting and tear down the volume
      #     while another thread's active hook callback is still executing!
      block:
        type ExtScopeCtx = object
          writerInHook: Atomic[bool]
          releaseWriter: Atomic[bool]
          writerSawOpenAfterWait: Atomic[bool]
          closerReturned: Atomic[bool]

        proc extWriterOnWrite(
            ctx: pointer, v: Volume, ev: VolumeWriteEvent
        ): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
          let c = cast[ptr ExtScopeCtx](ctx)
          c.writerInHook.store(true, moRelease)
          while not c.releaseWriter.load(moAcquire):
            sleep(1)
          # Volume MUST still be open (NOT torn down while this hook is active!)
          if v.readString("k").isOk:
            c.writerSawOpenAfterWait.store(true, moRelease)
          ok()

        proc extAttachCloser(
            ctx: pointer, v: Volume
        ): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
          let c = cast[ptr ExtScopeCtx](ctx)
          discard v.closeChecked()
          c.closerReturned.store(true, moRelease)
          ok()

        var ctx: ExtScopeCtx
        let mux = newVolumeMux()
        discard mux.add(
          VolumeHooks(ctx: addr ctx, onWrite: extWriterOnWrite),
          name = "slow-writer",
        ).get()
        let v = openVolume(dir = "", hooks = mux.toHooks()).get()
        var writerT: Thread[uint32]
        proc extWProc(vid: uint32) {.thread.} =
          let vr = volumeById(vid)
          if vr.isOk:
            discard vr.value.put("k", "live")
        createThread(writerT, extWProc, v.id())
        while not ctx.writerInHook.load(moAcquire):
          sleep(1)
        var attachT: Thread[(VolumeMux, ptr ExtScopeCtx)]
        proc extAProc(arg: (VolumeMux, ptr ExtScopeCtx)) {.thread.} =
          discard arg[0].add(
            VolumeHooks(ctx: arg[1], onAttach: extAttachCloser),
            name = "closing-attacher",
          )
        createThread(attachT, extAProc, (mux, addr ctx))
        sleep(25)
        # Closer inside enterExternalHookScope MUST still be waiting on activeHookCalls!
        check not ctx.closerReturned.load(moAcquire)
        ctx.releaseWriter.store(true, moRelease)
        joinThread(writerT)
        joinThread(attachT)
        check ctx.writerSawOpenAfterWait.load(moAcquire)
        check ctx.closerReturned.load(moAcquire)

      # 12. Regression: autoCompactWalBytes on syncOnWrite AND explicit save()
      #     hold hook reservations across saveNonBlocking so racing closeChecked()
      #     never runs onClose before onWrite/onFlush/onSave finish!
      block:
        type AutoCompactHookCtx = object
          writes: Atomic[int]
          flushes: Atomic[int]
          saves: Atomic[int]
          closeSeen: Atomic[bool]
          sawClosedBeforeSave: Atomic[bool]

        proc acOnWrite(
            ctx: pointer, v: Volume, ev: VolumeWriteEvent
        ): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
          let c = cast[ptr AutoCompactHookCtx](ctx)
          if c.closeSeen.load(moAcquire):
            c.sawClosedBeforeSave.store(true, moRelease)
          discard c.writes.fetchAdd(1, moRelaxed)
          ok()

        proc acOnFlush(
            ctx: pointer, v: Volume, ev: VolumeFlushEvent
        ) {.nimcall, gcsafe, raises: [].} =
          let c = cast[ptr AutoCompactHookCtx](ctx)
          if c.closeSeen.load(moAcquire):
            c.sawClosedBeforeSave.store(true, moRelease)
          discard c.flushes.fetchAdd(1, moRelaxed)

        proc acOnSave(
            ctx: pointer, v: Volume, ev: VolumeSaveEvent
        ) {.nimcall, gcsafe, raises: [].} =
          let c = cast[ptr AutoCompactHookCtx](ctx)
          if c.closeSeen.load(moAcquire):
            c.sawClosedBeforeSave.store(true, moRelease)
          discard c.saves.fetchAdd(1, moRelaxed)

        proc acOnClose(
            ctx: pointer, v: Volume
        ): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
          cast[ptr AutoCompactHookCtx](ctx).closeSeen.store(true, moRelease)
          ok()

        for mode in 0 .. 1:
          let dir = makeTempDir("ac_hooks_race_" & $mode)
          defer:
            if dirExists(dir): removeDir(dir)
          var ctx: AutoCompactHookCtx
          let v = openVolume(
            dir = dir,
            deleteData = true,
            syncOnWrite = (mode == 0),
            autoCompactWalBytes = if mode == 0: 64 else: 0,
            autoCompactWalRatio = 0,
            hooks = VolumeHooks(
              ctx: addr ctx,
              onWrite: acOnWrite,
              onFlush: acOnFlush,
              onSave: acOnSave,
              onClose: acOnClose,
            ),
          ).get()
          if mode == 1:
            discard v.put("seed", newSeq[byte](128)).get()
          var workerT: Thread[(uint32, int)]
          var closerT: Thread[uint32]
          proc acWorker(arg: (uint32, int)) {.thread.} =
            let vr = volumeById(arg[0])
            if vr.isOk:
              if arg[1] == 0:
                discard vr.value.put("big", newSeq[byte](200))
              else:
                discard vr.value.save()
          proc acCloser(vid: uint32) {.thread.} =
            let vr = volumeById(vid)
            if vr.isOk:
              discard vr.value.closeChecked()
          createThread(workerT, acWorker, (v.id(), mode))
          createThread(closerT, acCloser, v.id())
          joinThread(workerT)
          joinThread(closerT)
          check:
            not ctx.sawClosedBeforeSave.load(moAcquire)
            ctx.closeSeen.load(moAcquire)

  test "syncOnRotate reconciles dirtySegs across crash() and mux handles >8 overflow slots cleanly":
    # 1a) syncOnRotate + SegmentStore.crash(corruptTail = true) + iterRecords recovery:
    #     crash() resets synced=false on surviving seg 1 and poisons seg 2; onCrash
    #     reconciles dirtySegs so after repairing seg 2, rotating to seg 3 syncs BOTH 1 and 2!
    block:
      var syncedIds: seq[uint64]
      proc spyOnSync(ctx: pointer, s: SegmentStore, segId: uint64) {.nimcall, gcsafe, raises: [].} =
        cast[ptr seq[uint64]](ctx)[].add(segId)

      let mux = newSegmentMux()
      discard mux.add(syncOnRotate(syncOnClose = true), name = "rot", priority = 0).get()
      discard mux.add(
        SegmentHooks(ctx: addr syncedIds, onSync: spyOnSync), name = "spy", priority = -10
      ).get()

      let s = openSegmentStore(dir = "", hooks = mux.toHooks()).get()
      let loc1 = s.append(1'u64, "synced-seg1", sync = true).get()
      let loc2 = s.append(2'u64, "unsynced-seg2", sync = false).get()
      syncedIds.setLen(0)

      s.crash(corruptTail = true).get()
      # Repair torn tail on seg 2 via iterRecords (clears poison).
      var seen2 = 0
      discard s.iterRecords(2'u64, proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} =
        inc seen2
        true
      ).get()
      check seen2 == 1

      # Rotating to seg 3 MUST sync both seg 1 (re-added by onCrash) and seg 2!
      let loc3 = s.append(3'u64, "post-crash-seg3", sync = false).get()
      check 1'u64 in syncedIds and 2'u64 in syncedIds
      s.closeChecked().get()
      check 3'u64 in syncedIds
      check loc1.segId == 1'u64 and loc2.segId == 2'u64 and loc3.segId == 3'u64

    # 1b) Disk mode: un-fsynced segment file lost before crash() is purged from dirtySegs by onCrash.
    block:
      let dir = makeTempDir("sync_on_rotate_crash")
      defer:
        if dirExists(dir): removeDir(dir)
      var syncedIds: seq[uint64]
      proc spyOnSync2(ctx: pointer, s: SegmentStore, segId: uint64) {.nimcall, gcsafe, raises: [].} =
        cast[ptr seq[uint64]](ctx)[].add(segId)
      let mux = newSegmentMux()
      discard mux.add(syncOnRotate(syncOnClose = true), name = "rot", priority = 0).get()
      discard mux.add(
        SegmentHooks(ctx: addr syncedIds, onSync: spyOnSync2), name = "spy", priority = -10
      ).get()

      let s = openSegmentStore(dir = dir, hooks = mux.toHooks()).get()
      let loc1 = s.append(1'u64, "synced-seg1", sync = true).get()
      discard s.append(2'u64, "lost-unsynced-seg2", sync = false).get()
      # Simulate OS losing un-fsynced seg 2 file on power cut, then crash() refresh.
      removeFile(dir / "seg_0000000000000002.dat")
      syncedIds.setLen(0)
      s.crash(corruptTail = false).get()
      let loc3 = s.append(3'u64, "post-crash-seg3", sync = false).get()
      check 1'u64 in syncedIds and not (2'u64 in syncedIds)
      s.closeChecked().get()

      let s2 = openSegmentStore(dir = dir).get()
      defer: s2.close()
      check s2.readString(loc1).get() == "synced-seg1"
      check s2.readString(loc3).get() == "post-crash-seg3"
      check s2.listSegments() == @[1'u64, 3'u64]

    # 2) VolumeMux and SegmentMux inline (<=8) AND overflow (>8 = 12 slots) dispatch,
    #    strict priority ordering, LIFO teardown, and detach with zero leaks.
    block:
      type OrderCtx = object
        tag: int
        writeSeq: ptr seq[int]
        closeSeq: ptr seq[int]

      proc ordVolWrite(
          ctx: pointer, v: Volume, ev: VolumeWriteEvent
      ): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
        let c = cast[ptr OrderCtx](ctx)
        c.writeSeq[].add(c.tag)
        ok()

      proc ordVolClose(
          ctx: pointer, v: Volume
      ): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
        let c = cast[ptr OrderCtx](ctx)
        c.closeSeq[].add(c.tag)
        ok()

      proc ordSegAppend(
          ctx: pointer, s: SegmentStore, ev: SegmentAppendEvent
      ): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
        let c = cast[ptr OrderCtx](ctx)
        c.writeSeq[].add(c.tag)
        ok()

      proc ordSegClose(
          ctx: pointer, s: SegmentStore
      ): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
        let c = cast[ptr OrderCtx](ctx)
        c.closeSeq[].add(c.tag)
        ok()

      var vWriteOrder: seq[int]
      var vCloseOrder: seq[int]
      var vCtxs: array[12, OrderCtx]
      let vmux = newVolumeMux()
      var vIds: array[12, HookId]
      # Insert in reverse priority order so sort + overflow (>8) are both exercised!
      for i in countdown(11, 0):
        vCtxs[i] = OrderCtx(tag: i, writeSeq: addr vWriteOrder, closeSeq: addr vCloseOrder)
        vIds[i] = vmux.add(
          VolumeHooks(ctx: addr vCtxs[i], onWrite: ordVolWrite, onClose: ordVolClose),
          name = "slot_" & $i,
          priority = i,
        ).get()
      let v = openVolume(hooks = vmux.toHooks()).get()
      discard v.put("k", "v").get()
      check vWriteOrder == @[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
      # Detach slot 10 (in overflow region) and slot 2 (in inline region) live.
      check vmux.detach(vIds[10]).get() == true
      check vmux.detach(vIds[2]).get() == true
      vWriteOrder.setLen(0)
      discard v.put("k2", "v2").get()
      check vWriteOrder == @[0, 1, 3, 4, 5, 6, 7, 8, 9, 11]
      v.closeChecked().get()
      check vCloseOrder == @[10, 2, 11, 9, 8, 7, 6, 5, 4, 3, 1, 0]

      var sWriteOrder: seq[int]
      var sCloseOrder: seq[int]
      var sCtxs: array[12, OrderCtx]
      let smux = newSegmentMux()
      for i in countdown(11, 0):
        sCtxs[i] = OrderCtx(tag: i, writeSeq: addr sWriteOrder, closeSeq: addr sCloseOrder)
        discard smux.add(
          SegmentHooks(ctx: addr sCtxs[i], onAppend: ordSegAppend, onClose: ordSegClose),
          name = "seg_" & $i,
          priority = i,
        ).get()
      let st = openSegmentStore(hooks = smux.toHooks()).get()
      discard st.append(1'u64, "rec").get()
      check sWriteOrder == @[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
      st.closeChecked().get()
      check sCloseOrder == @[11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
