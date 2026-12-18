## Zero-SSD-wear randomized concurrency & deadlock fuzzer for `nim-cow`.
##
## Runs against `/dev/shm` (Linux kernel `tmpfs` RAMdisk — zero physical SSD wear;
## falls back to `getTempDir()` on macOS/Windows) with `-d:cowFaultHooks`
## injecting randomized microsecond disk delays inside `ffWrite`, `ffSync`,
## `ffFsyncDir`, `ffRename`, `ffTruncate`, and `ffUnlink` (using `osSleepUs`,
## which uses QPC+`SwitchToThread` on Windows so sub-ms jitter actually fires)
## to stretch every lock, condvar, and group-commit race window by 1000x.
##
## A dedicated watchdog thread enforces **per-worker** forward-progress
## heartbeats AND a `closeChecked()` shutdown deadline (ignoring `cowClosed`
## spins so a hung writer or hung close can never be masked by live readers),
## aborting loudly with the exact seed and stuck worker ID on any deadlock.
##
## Environment knobs:
##   COW_FUZZ_SEED=<uint64|random>  (default: deterministic CI seed)
##   COW_FUZZ_MS=<int>              (default: 250 ms per regime; e.g. 30000 for soak)

import std/unittest
when compileOption("threads"):
  import std/[atomics, locks, monotimes, os, strutils, times, typedthreads]
  import cow
  import cow/private/fsops

when compileOption("threads"):
  const MaxFuzzWorkers = 16

  type
    FuzzRng = object
      state: uint64

    FuzzPeer = object
      region: string
      tier: string
      score: uint32

    VolHookCtx = object
      writes: Atomic[uint64]
      flushes: Atomic[uint64]
      saves: Atomic[uint64]
      closed: Atomic[bool]
      sawWriteAfterClose: Atomic[bool]
      sawFlushAfterClose: Atomic[bool]
      sawSaveAfterClose: Atomic[bool]

    SegHookCtx = object
      appends: Atomic[uint64]
      syncs: Atomic[uint64]
      seals: Atomic[uint64]
      drops: Atomic[uint64]
      crashes: Atomic[uint64]
      closed: Atomic[bool]
      sawAfterClose: Atomic[bool]

    FuzzWatchdog = object
      stop: Atomic[bool]
      totalOps: Atomic[uint64]
      activeCount: Atomic[int]
      workerLastMs: array[MaxFuzzWorkers, Atomic[int64]]
      workerDone: array[MaxFuzzWorkers, Atomic[bool]]
      closeStartMs: Atomic[int64]

    WatchdogArg = object
      wd: ptr FuzzWatchdog
      seed: uint64
      stallLimitMs: int64

    VolFuzzArg = object
      volId: uint32
      tid: int
      slot: int
      seed: uint64
      stop: ptr Atomic[bool]
      wd: ptr FuzzWatchdog
      unexpectedErrs: ptr Atomic[int]
      tightQuota: bool

    ColFuzzArg = object
      volId: uint32
      tid: int
      slot: int
      seed: uint64
      stop: ptr Atomic[bool]
      wd: ptr FuzzWatchdog
      unexpectedErrs: ptr Atomic[int]

    SegLocRing = object
      lock: Lock
      locs: array[128, SegmentLoc]
      count: int
      head: int

    SegFuzzArg = object
      storeId: uint32
      tid: int
      slot: int
      seed: uint64
      stop: ptr Atomic[bool]
      wd: ptr FuzzWatchdog
      unexpectedErrs: ptr Atomic[int]
      ring: ptr SegLocRing
      maxSegId: ptr Atomic[uint64]

    EioFuzzArg = object
      volId: uint32
      tid: int
      slot: int
      seed: uint64
      stop: ptr Atomic[bool]
      wd: ptr FuzzWatchdog
      unexpectedErrs: ptr Atomic[int]

  var
    gJitterEnabled: Atomic[bool]
    gJitterSeed: Atomic[uint64]
    gJitterMaxUs: Atomic[int]
    gFaultSyncEvery: Atomic[int]
    gFaultSyncSeq: Atomic[int]

  proc initRng(seed: uint64): FuzzRng {.inline.} =
    FuzzRng(state: if seed == 0'u64: 0x9E3779B97F4A7C15'u64 else: seed)

  proc nextU64(r: var FuzzRng): uint64 {.inline.} =
    var x = r.state
    x = x xor (x shl 13)
    x = x xor (x shr 7)
    x = x xor (x shl 17)
    r.state = x
    x

  proc nextBound(r: var FuzzRng, n: int): int {.inline.} =
    if n <= 1: 0 else: int(r.nextU64() mod uint64(n))

  proc nowMs(): int64 {.inline, gcsafe.} =
    inMilliseconds(getMonoTime() - MonoTime())

  proc resetWatchdogPhase(wd: ptr FuzzWatchdog, numWorkers: int) {.gcsafe.} =
    let t = nowMs()
    wd.closeStartMs.store(0'i64, moRelease)
    for i in 0 ..< MaxFuzzWorkers:
      wd.workerLastMs[i].store(t, moRelease)
      wd.workerDone[i].store(i >= numWorkers, moRelease)
    wd.activeCount.store(numWorkers, moRelease)

  proc clearWatchdogPhase(wd: ptr FuzzWatchdog) {.gcsafe.} =
    wd.activeCount.store(0, moRelease)
    wd.closeStartMs.store(0'i64, moRelease)

  proc beatWorker(wd: ptr FuzzWatchdog, slot: int) {.inline, gcsafe.} =
    wd.workerLastMs[slot].store(nowMs(), moRelease)
    discard wd.totalOps.fetchAdd(1'u64, moRelaxed)

  proc markWorkerDone(wd: ptr FuzzWatchdog, slot: int) {.inline, gcsafe.} =
    wd.workerDone[slot].store(true, moRelease)

  proc fuzzRootDir(tag: string): string =
    when defined(linux):
      let base = if dirExists("/dev/shm"): "/dev/shm" else: getTempDir()
    else:
      let base = getTempDir()
    base / ("nim_cow_fuzz_" & tag & "_" & $getCurrentProcessId())

  proc parseFuzzSeed(): uint64 =
    let s = getEnv("COW_FUZZ_SEED", "")
    if s.len == 0:
      return 0xC0FF_EE12_3456_789A'u64
    if s.toLowerAscii() == "random":
      let v = uint64(getMonoTime().ticks) xor (uint64(getCurrentProcessId()) shl 32)
      return if v == 0'u64: 1'u64 else: v
    try:
      parseBiggestUInt(s)
    except CatchableError:
      0xC0FF_EE12_3456_789A'u64

  proc parseFuzzMs(defaultMs: int): int =
    let s = getEnv("COW_FUZZ_MS", "")
    if s.len == 0:
      return defaultMs
    try:
      max(50, parseInt(s))
    except CatchableError:
      defaultMs

  proc fuzzDiskHook(
      op: FsFaultOp, path: string, extra: string, arg: int64
  ): Result[void, CowError] {.gcsafe, raises: [].} =
    if not gJitterEnabled.load(moAcquire):
      return ok()
    if op in {ffSync, ffFsyncDir, ffWrite, ffRename, ffTruncate, ffUnlink}:
      let r = gJitterSeed.fetchAdd(0x9E3779B97F4A7C15'u64, moRelaxed)
      let mixed = (r xor (r shr 30)) * 0xBF58476D1CE4E5B9'u64
      let maxUs = gJitterMaxUs.load(moAcquire)
      if maxUs > 0:
        # Skew delays: frequent short delays + occasional long stalls to force convoys/races.
        let bucket = int(mixed and 7'u64)
        if op in {ffSync, ffFsyncDir}:
          let delayUs =
            if bucket == 0: maxUs
            elif bucket <= 3: maxUs div 4
            else: maxUs div 16
          osSleepUs(delayUs)
        elif bucket == 0:
          osSleepUs(maxUs div 8)
      let every = gFaultSyncEvery.load(moAcquire)
      if every > 0 and op == ffSync:
        let n = gFaultSyncSeq.fetchAdd(1, moRelaxed) + 1
        if (n mod every) == 0:
          return err(cowErr(cowIo, "fuzz injected fsync EIO"))
    ok()

  proc watchdogWorker(a: WatchdogArg) {.thread, gcsafe.} =
    while not a.wd.stop.load(moAcquire):
      sleep(100)
      if a.wd.stop.load(moAcquire):
        break
      let curMs = nowMs()
      let closeAt = a.wd.closeStartMs.load(moAcquire)
      if closeAt > 0'i64 and curMs - closeAt > a.stallLimitMs:
        stderr.writeLine(
          "DEADLOCK DETECTED in closeChecked()! seed=", a.seed,
          " stalledMs=", curMs - closeAt,
          " totalOps=", a.wd.totalOps.load(moAcquire),
        )
        quit(99)
      let n = a.wd.activeCount.load(moAcquire)
      if closeAt == 0'i64:
        for w in 0 ..< n:
          if not a.wd.workerDone[w].load(moAcquire):
            let last = a.wd.workerLastMs[w].load(moAcquire)
            if curMs - last > a.stallLimitMs:
              stderr.writeLine(
                "DEADLOCK DETECTED in worker #", w, "! seed=", a.seed,
                " stalledMs=", curMs - last,
                " totalOps=", a.wd.totalOps.load(moAcquire),
              )
              quit(99)

  proc fuzzOnWrite(
      ctx: pointer, v: Volume, ev: VolumeWriteEvent
  ): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
    let c = cast[ptr VolHookCtx](ctx)
    if c.closed.load(moAcquire):
      c.sawWriteAfterClose.store(true, moRelease)
    discard c.writes.fetchAdd(1'u64, moRelaxed)
    discard v.stats()
    ok()

  proc fuzzOnFlush(
      ctx: pointer, v: Volume, ev: VolumeFlushEvent
  ) {.nimcall, gcsafe, raises: [].} =
    let c = cast[ptr VolHookCtx](ctx)
    if c.closed.load(moAcquire):
      c.sawFlushAfterClose.store(true, moRelease)
    let n = c.flushes.fetchAdd(1'u64, moRelaxed)
    if (n and 7'u64) == 0'u64 and ev.seqNo > 0'u64:
      discard v.exportFramesEx(sinceSeq = if ev.seqNo > 2'u64: ev.seqNo - 2'u64 else: 0'u64)

  proc fuzzOnSave(
      ctx: pointer, v: Volume, ev: VolumeSaveEvent
  ) {.nimcall, gcsafe, raises: [].} =
    let c = cast[ptr VolHookCtx](ctx)
    if c.closed.load(moAcquire):
      c.sawSaveAfterClose.store(true, moRelease)
    discard c.saves.fetchAdd(1'u64, moRelaxed)

  proc fuzzOnClose(
      ctx: pointer, v: Volume
  ): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
    let c = cast[ptr VolHookCtx](ctx)
    discard v.flush(sync = true)
    c.closed.store(true, moRelease)
    ok()

  proc fuzzSegOnAppend(
      ctx: pointer, s: SegmentStore, ev: SegmentAppendEvent
  ): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
    let c = cast[ptr SegHookCtx](ctx)
    if c.closed.load(moAcquire):
      c.sawAfterClose.store(true, moRelease)
    let n = c.appends.fetchAdd(1'u64, moRelaxed)
    if (n and 15'u64) == 0'u64:
      discard s.totalBytes()
    ok()

  proc fuzzSegOnSync(
      ctx: pointer, s: SegmentStore, segId: uint64
  ) {.nimcall, gcsafe, raises: [].} =
    let c = cast[ptr SegHookCtx](ctx)
    if c.closed.load(moAcquire):
      c.sawAfterClose.store(true, moRelease)
    discard c.syncs.fetchAdd(1'u64, moRelaxed)

  proc fuzzSegOnSeal(
      ctx: pointer, s: SegmentStore, segId: uint64, idxBytes: uint64
  ) {.nimcall, gcsafe, raises: [].} =
    let c = cast[ptr SegHookCtx](ctx)
    if c.closed.load(moAcquire):
      c.sawAfterClose.store(true, moRelease)
    discard c.seals.fetchAdd(1'u64, moRelaxed)

  proc fuzzSegOnDrop(
      ctx: pointer, s: SegmentStore, segId: uint64, totalBytes: uint64
  ) {.nimcall, gcsafe, raises: [].} =
    let c = cast[ptr SegHookCtx](ctx)
    if c.closed.load(moAcquire):
      c.sawAfterClose.store(true, moRelease)
    discard c.drops.fetchAdd(1'u64, moRelaxed)
    discard s.listSegments()

  proc fuzzSegOnCrash(
      ctx: pointer, s: SegmentStore
  ) {.nimcall, gcsafe, raises: [].} =
    let c = cast[ptr SegHookCtx](ctx)
    if c.closed.load(moAcquire):
      c.sawAfterClose.store(true, moRelease)
    discard c.crashes.fetchAdd(1'u64, moRelaxed)

  proc fuzzSegOnClose(
      ctx: pointer, s: SegmentStore
  ): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
    let c = cast[ptr SegHookCtx](ctx)
    discard s.writeMeta("close_mark", @[byte(7)], sync = false)
    c.closed.store(true, moRelease)
    ok()

  proc isExpectedVolErr(kind: CowErrorKind, allowIo: bool): bool {.inline.} =
    kind in {cowFull, cowNotFound, cowStaleHandle, cowVersionMismatch, cowClosed, cowSeqGap} or
      (allowIo and kind == cowIo)

  proc volMutatorWorker(a: VolFuzzArg) {.thread, gcsafe.} =
    defer: markWorkerDone(a.wd, a.slot)
    let vr = volumeById(a.volId)
    if vr.isErr:
      return
    let v = vr.value
    var rng = initRng(a.seed xor (uint64(a.tid + 1) * 0x9E3779B97F4A7C15'u64))
    let keySpace = if a.tightQuota: 16 else: 48
    while not a.stop[].load(moAcquire):
      let op = rng.nextBound(10)
      let k = "k:" & align($rng.nextBound(keySpace), 2, '0')
      var errKind = cowInvalidArg
      var hadErr = false
      case op
      of 0, 1, 2:
        let valLen = 16 + rng.nextBound(if a.tightQuota: 160 else: 256)
        let r = v.put(k, repeat(char(ord('a') + (a.tid mod 26)), valLen))
        if r.isErr:
          hadErr = true
          errKind = r.error.kind
      of 3:
        let r = v.del(k)
        if r.isErr:
          hadErr = true
          errKind = r.error.kind
      of 4:
        let r = v.patch(k, 0, cowBytes("PATCHED!"))
        if r.isErr:
          hadErr = true
          errKind = r.error.kind
      of 5:
        let dst = "k:" & align($rng.nextBound(keySpace), 2, '0')
        let r = v.clone(k, dst)
        if r.isErr:
          hadErr = true
          errKind = r.error.kind
      of 6:
        var b: WriteBatch
        b.put(k, "batch-" & $rng.nextBound(1000))
        let k2 = "k:" & align($rng.nextBound(keySpace), 2, '0')
        if rng.nextBound(2) == 0:
          b.del(k2)
        else:
          b.clone(k, k2)
        let r = v.commit(b, flushNow = rng.nextBound(2) == 1, sync = rng.nextBound(2) == 1)
        if r.isErr:
          hadErr = true
          errKind = r.error.kind
      of 7:
        let ar = v.alloc("vol-" & $a.tid)
        if ar.isOk:
          if rng.nextBound(2) == 0:
            let lr = v.link(ar.value, k)
            if lr.isErr:
              discard v.release(ar.value)
              hadErr = true
              errKind = lr.error.kind
          else:
            let rr = v.release(ar.value)
            if rr.isErr:
              hadErr = true
              errKind = rr.error.kind
        else:
          hadErr = true
          errKind = ar.error.kind
      of 8:
        let r = v.flush(sync = rng.nextBound(2) == 1)
        if r.isErr:
          hadErr = true
          errKind = r.error.kind
      else:
        if rng.nextBound(4) == 0:
          let r = v.save()
          if r.isErr:
            hadErr = true
            errKind = r.error.kind
        else:
          let r = v.exportFramesEx(sinceSeq = 0'u64)
          if r.isErr:
            hadErr = true
            errKind = r.error.kind
      if hadErr:
        if errKind == cowClosed:
          return
        if not isExpectedVolErr(errKind, allowIo = false):
          discard a.unexpectedErrs[].fetchAdd(1, moRelaxed)
          return
      beatWorker(a.wd, a.slot)

  proc volTxWorker(a: VolFuzzArg) {.thread, gcsafe.} =
    defer: markWorkerDone(a.wd, a.slot)
    let vr = volumeById(a.volId)
    if vr.isErr:
      return
    let v = vr.value
    var rng = initRng(a.seed xor (uint64(a.tid + 101) * 0xBF58476D1CE4E5B9'u64))
    const NumAccts = 6
    while not a.stop[].load(moAcquire):
      let src = "acct:" & $rng.nextBound(NumAccts)
      let dstIdx = (rng.nextBound(NumAccts - 1) + 1 + parseInt(src[5 .. ^1])) mod NumAccts
      let dst = "acct:" & $dstIdx
      let amt = int64(1 + rng.nextBound(15))
      let tr = v.transact(
        proc(tx: VolumeTx): Result[void, CowError] {.gcsafe, raises: [].} =
          let sRes = readVal[int64](tx, src)
          if sRes.isErr: return err(sRes.error)
          let dRes = readVal[int64](tx, dst)
          if dRes.isErr: return err(dRes.error)
          tx.putVal(src, sRes.value - amt)
          tx.putVal(dst, dRes.value + amt)
          ok(),
        maxRetries = 64,
        flushNow = true,
        sync = true,
      )
      if tr.isErr:
        if tr.error.kind == cowClosed:
          return
        if not isExpectedVolErr(tr.error.kind, allowIo = false):
          discard a.unexpectedErrs[].fetchAdd(1, moRelaxed)
          return
      beatWorker(a.wd, a.slot)

  proc volReaderWorker(a: VolFuzzArg) {.thread, gcsafe.} =
    defer: markWorkerDone(a.wd, a.slot)
    let vr = volumeById(a.volId)
    if vr.isErr:
      return
    let v = vr.value
    var rng = initRng(a.seed xor (uint64(a.tid + 201) * 0x94D049BB133111EB'u64))
    while not a.stop[].load(moAcquire):
      let op = rng.nextBound(6)
      case op
      of 0:
        let k = "k:" & align($rng.nextBound(48), 2, '0')
        let r = v.readString(k)
        if r.isErr:
          if r.error.kind == cowClosed:
            return
          if not isExpectedVolErr(r.error.kind, allowIo = false):
            discard a.unexpectedErrs[].fetchAdd(1, moRelaxed)
            return
      of 1:
        let sr = v.scanRange("k:00", "k:99", reverse = rng.nextBound(2) == 1, limit = 16)
        if sr.isErr:
          if sr.error.kind == cowClosed:
            return
          if not isExpectedVolErr(sr.error.kind, allowIo = false):
            discard a.unexpectedErrs[].fetchAdd(1, moRelaxed)
            return
      of 2:
        let cr = v.countRange("acct:0", "acct:9")
        if cr.isErr:
          if cr.error.kind == cowClosed:
            return
          if not isExpectedVolErr(cr.error.kind, allowIo = false):
            discard a.unexpectedErrs[].fetchAdd(1, moRelaxed)
            return
      of 3:
        let ks = v.keys()
        if ks.len == 0 and a.wd.closeStartMs.load(moAcquire) > 0'i64:
          return
      of 4:
        let sn = v.snapshot()
        if sn.isOk:
          let cur = v.openCursorAt(sn.value)
          if cur.isOk:
            var steps = 0
            while cur.value.valid() and steps < 8:
              discard cur.value.key()
              discard cur.value.next()
              inc steps
            cur.value.close()
          discard v.releaseSnapshot(sn.value)
        elif sn.error.kind == cowClosed:
          return
        elif not isExpectedVolErr(sn.error.kind, allowIo = false):
          discard a.unexpectedErrs[].fetchAdd(1, moRelaxed)
          return
      else:
        let lk = v.lookup("acct:0")
        if lk.isOk:
          var okLen = false
          let rv = v.readView(lk.value, proc(bytes: openArray[byte]) {.gcsafe, raises: [].} =
            okLen = bytes.len == sizeof(int64)
          )
          if rv.isOk and not okLen:
            discard a.unexpectedErrs[].fetchAdd(1, moRelaxed)
            return
          elif rv.isErr:
            if rv.error.kind == cowClosed:
              return
            if not isExpectedVolErr(rv.error.kind, allowIo = false):
              discard a.unexpectedErrs[].fetchAdd(1, moRelaxed)
              return
        elif lk.error.kind == cowClosed:
          return
      beatWorker(a.wd, a.slot)

  proc colFuzzWorker(a: ColFuzzArg) {.thread, gcsafe.} =
    defer: markWorkerDone(a.wd, a.slot)
    let vr = volumeById(a.volId)
    if vr.isErr:
      return
    let v = vr.value
    let idxs = @[
      indexDef[FuzzPeer]("by_region", func(p: FuzzPeer): seq[string] = @[p.region]),
      indexDef[FuzzPeer]("by_tier", func(p: FuzzPeer): seq[string] = @[p.tier]),
    ]
    let ns = if (a.tid and 1) == 0: "peers_a" else: "peers_b"
    let colRes = openCollection[FuzzPeer](v, ns, indexes = idxs)
    if colRes.isErr:
      if colRes.error.kind != cowClosed:
        discard a.unexpectedErrs[].fetchAdd(1, moRelaxed)
      return
    let col = colRes.value
    let regions = ["us", "eu", "ap", "sa"]
    let tiers = ["free", "pro", "gold"]
    var rng = initRng(a.seed xor (uint64(a.tid + 301) * 0x9E3779B97F4A7C15'u64))
    while not a.stop[].load(moAcquire):
      let op = rng.nextBound(5)
      let pk = "p" & align($rng.nextBound(24), 2, '0')
      var errKind = cowInvalidArg
      var hadErr = false
      case op
      of 0, 1:
        let r = col.put(
          pk,
          FuzzPeer(region: regions[rng.nextBound(4)], tier: tiers[rng.nextBound(3)], score: uint32(rng.nextBound(1000))),
          flushNow = true,
          sync = true,
        )
        if r.isErr:
          hadErr = true
          errKind = r.error.kind
      of 2:
        var items: seq[(string, FuzzPeer)]
        for j in 0 ..< 3:
          items.add((
            "p" & align($rng.nextBound(24), 2, '0'),
            FuzzPeer(region: regions[rng.nextBound(4)], tier: tiers[rng.nextBound(3)], score: uint32(j)),
          ))
        let r = col.putBatch(items, flushNow = true, sync = true)
        if r.isErr:
          hadErr = true
          errKind = r.error.kind
      of 3:
        let r = col.del(pk, flushNow = true, sync = true)
        if r.isErr:
          hadErr = true
          errKind = r.error.kind
      else:
        let r = col.intersect([
          eqTerm("by_region", regions[rng.nextBound(4)]),
          eqTerm("by_tier", tiers[rng.nextBound(3)]),
        ], limit = 10)
        if r.isErr:
          hadErr = true
          errKind = r.error.kind
      if hadErr:
        if errKind == cowClosed:
          return
        if not isExpectedVolErr(errKind, allowIo = false):
          discard a.unexpectedErrs[].fetchAdd(1, moRelaxed)
          return
      beatWorker(a.wd, a.slot)

  proc pushLoc(ring: ptr SegLocRing, loc: SegmentLoc) {.gcsafe.} =
    withLock ring.lock:
      ring.locs[ring.head] = loc
      ring.head = (ring.head + 1) mod ring.locs.len
      if ring.count < ring.locs.len:
        inc ring.count

  proc pickLoc(ring: ptr SegLocRing, rng: var FuzzRng, outLoc: var SegmentLoc): bool {.gcsafe.} =
    withLock ring.lock:
      if ring.count == 0:
        return false
      outLoc = ring.locs[rng.nextBound(ring.count)]
      return true

  proc segWriterWorker(a: SegFuzzArg) {.thread, gcsafe.} =
    defer: markWorkerDone(a.wd, a.slot)
    let sr = segmentStoreById(a.storeId)
    if sr.isErr:
      return
    let s = sr.value
    var rng = initRng(a.seed xor (uint64(a.tid + 401) * 0x9E3779B97F4A7C15'u64))
    var curSeg = uint64(a.tid * 1000 + 1)
    while not a.stop[].load(moAcquire):
      let op = rng.nextBound(10)
      case op
      of 0, 1, 2, 3, 4:
        let payload = "rec:" & $curSeg & ":" & repeat('x', 32 + rng.nextBound(128))
        let r = s.append(curSeg, payload, sync = rng.nextBound(2) == 1)
        if r.isOk:
          pushLoc(a.ring, r.value)
          var oldMax = a.maxSegId[].load(moAcquire)
          while curSeg > oldMax and not a.maxSegId[].compareExchange(oldMax, curSeg, moAcquireRelease, moAcquire):
            discard
        elif r.error.kind == cowClosed:
          return
        elif r.error.kind == cowIo:
          # Segment was poisoned by concurrent `crash(corruptTail = true)` — heal via iterRecords!
          discard s.iterRecords(curSeg, proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} = true)
        elif r.error.kind != cowInvalidArg:
          discard a.unexpectedErrs[].fetchAdd(1, moRelaxed)
          return
      of 5:
        let r = s.syncSegment(curSeg)
        if r.isErr:
          if r.error.kind == cowClosed:
            return
          if r.error.kind == cowIo:
            discard s.iterRecords(curSeg, proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} = true)
          elif r.error.kind != cowNotFound:
            discard a.unexpectedErrs[].fetchAdd(1, moRelaxed)
            return
      of 6:
        let r = s.sealIndex(curSeg, @[byte(1), byte(2), byte(3), byte(4)], sync = rng.nextBound(2) == 1)
        if r.isOk:
          inc curSeg
        elif r.error.kind == cowClosed:
          return
        elif r.error.kind == cowIo:
          discard s.iterRecords(curSeg, proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} = true)
        elif r.error.kind != cowNotFound:
          discard a.unexpectedErrs[].fetchAdd(1, moRelaxed)
          return
      of 7:
        let r = s.writeMeta("m" & $rng.nextBound(4), @[byte(10), byte(20), byte(a.tid and 0xFF)], sync = rng.nextBound(2) == 1)
        if r.isErr:
          if r.error.kind == cowClosed:
            return
          discard a.unexpectedErrs[].fetchAdd(1, moRelaxed)
          return
      else:
        if curSeg > uint64(a.tid * 1000 + 3):
          let victim = curSeg - 3'u64
          let r = s.dropSegment(victim, syncDir = rng.nextBound(2) == 1)
          if r.isErr:
            if r.error.kind == cowClosed:
              return
            discard a.unexpectedErrs[].fetchAdd(1, moRelaxed)
            return
      beatWorker(a.wd, a.slot)

  proc segReaderWorker(a: SegFuzzArg) {.thread, gcsafe.} =
    defer: markWorkerDone(a.wd, a.slot)
    let sr = segmentStoreById(a.storeId)
    if sr.isErr:
      return
    let s = sr.value
    var rng = initRng(a.seed xor (uint64(a.tid + 501) * 0xBF58476D1CE4E5B9'u64))
    while not a.stop[].load(moAcquire):
      let op = rng.nextBound(6)
      case op
      of 0, 1, 2:
        var loc: SegmentLoc
        if pickLoc(a.ring, rng, loc):
          let r = s.readString(loc)
          if r.isOk:
            if not r.value.startsWith("rec:"):
              discard a.unexpectedErrs[].fetchAdd(1, moRelaxed)
              return
          elif r.error.kind == cowClosed:
            return
          elif r.error.kind notin {cowNotFound, cowStaleHandle}:
            discard a.unexpectedErrs[].fetchAdd(1, moRelaxed)
            return
      of 3:
        let segs = s.listSegments()
        if segs.len > 0:
          let sid = segs[rng.nextBound(segs.len)]
          let ir = s.readIndex(sid)
          if ir.isErr:
            if ir.error.kind == cowClosed:
              return
            if ir.error.kind != cowNotFound:
              discard a.unexpectedErrs[].fetchAdd(1, moRelaxed)
              return
          let pr = s.preadIndexBody(sid, 0'i64, 2)
          if pr.isErr:
            if pr.error.kind == cowClosed:
              return
            if pr.error.kind != cowNotFound:
              discard a.unexpectedErrs[].fetchAdd(1, moRelaxed)
              return
      of 4:
        let name = "m" & $rng.nextBound(4)
        discard s.hasMeta(name)
        let mr = s.readMeta(name)
        if mr.isErr:
          if mr.error.kind == cowClosed:
            return
          if mr.error.kind != cowNotFound:
            discard a.unexpectedErrs[].fetchAdd(1, moRelaxed)
            return
      else:
        if a.wd.closeStartMs.load(moAcquire) > 0'i64:
          return
        discard s.totalBytes()
      beatWorker(a.wd, a.slot)

  proc segIterWorker(a: SegFuzzArg) {.thread, gcsafe.} =
    defer: markWorkerDone(a.wd, a.slot)
    let sr = segmentStoreById(a.storeId)
    if sr.isErr:
      return
    let s = sr.value
    var rng = initRng(a.seed xor (uint64(a.tid + 601) * 0x94D049BB133111EB'u64))
    while not a.stop[].load(moAcquire):
      let segs = s.listSegments()
      if segs.len == 0 and a.wd.closeStartMs.load(moAcquire) > 0'i64:
        return
      if segs.len > 0:
        let sid = segs[rng.nextBound(segs.len)]
        var cbSteps = 0
        let mode = rng.nextBound(6)
        let cbSegId = 9000'u64 + uint64(a.tid)
        let dropTarget =
          if segs.len > 1: segs[(rng.nextBound(segs.len - 1) + 1) mod segs.len]
          else: cbSegId
        let ir = s.iterRecords(
          sid,
          proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} =
            inc cbSteps
            if cbSteps == 1:
              if mode == 0:
                # Re-enter append + listSegments from inside iterRecords callback.
                discard s.append(cbSegId, "rec:cb:reenter", sync = false)
                discard s.listSegments()
              elif mode == 1:
                # Cross-segment dropSegment from inside iterRecords callback (exercises
                # Windows NTFS tombstone drop with zero iterator-wait deadlock!).
                discard s.dropSegment(dropTarget, syncDir = false)
            # Scan all records when mode >= 2 so torn tails get repaired cleanly!
            mode >= 2 or cbSteps < 4,
        )
        if ir.isErr:
          if ir.error.kind == cowClosed:
            return
          if ir.error.kind != cowNotFound:
            discard a.unexpectedErrs[].fetchAdd(1, moRelaxed)
            return
      beatWorker(a.wd, a.slot)

  proc segChaosLifecycleWorker(a: SegFuzzArg) {.thread, gcsafe.} =
    defer: markWorkerDone(a.wd, a.slot)
    let sr = segmentStoreById(a.storeId)
    if sr.isErr:
      return
    let s = sr.value
    var rng = initRng(a.seed xor 0xDEAD_BEEF_CAFE_BABE'u64)
    while not a.stop[].load(moAcquire):
      sleep(25 + rng.nextBound(35))
      if a.stop[].load(moAcquire):
        break
      let doCorrupt = rng.nextBound(3) == 0
      let cr = s.crash(corruptTail = doCorrupt)
      if cr.isErr:
        if cr.error.kind == cowClosed:
          return
        if cr.error.kind != cowIo:
          discard a.unexpectedErrs[].fetchAdd(1, moRelaxed)
          return
      beatWorker(a.wd, a.slot)

  proc eioWriterWorker(a: EioFuzzArg) {.thread, gcsafe.} =
    defer: markWorkerDone(a.wd, a.slot)
    let vr = volumeById(a.volId)
    if vr.isErr:
      return
    let v = vr.value
    var rng = initRng(a.seed xor (uint64(a.tid + 701) * 0x9E3779B97F4A7C15'u64))
    while not a.stop[].load(moAcquire):
      let k = "e:" & $rng.nextBound(32)
      let r = v.put(k, "val-" & $rng.nextBound(1000))
      if r.isErr:
        if r.error.kind == cowClosed:
          return
        if not isExpectedVolErr(r.error.kind, allowIo = true):
          discard a.unexpectedErrs[].fetchAdd(1, moRelaxed)
          return
        if r.error.kind == cowIo:
          # Attempt live healing via save() whenever fsyncgate poisons WAL!
          let sr = v.save()
          if sr.isErr:
            if sr.error.kind == cowClosed:
              return
            if not isExpectedVolErr(sr.error.kind, allowIo = true):
              discard a.unexpectedErrs[].fetchAdd(1, moRelaxed)
              return
      beatWorker(a.wd, a.slot)

  suite "nim-cow zero-SSD-wear concurrency & deadlock fuzzer (/dev/shm + mock disk jitter)":
    test "Regime 1: Volume group commit, OCC transact, streaming save, re-entrant hooks & racing close under disk jitter":
      let seed = parseFuzzSeed()
      let phaseMs = parseFuzzMs(250)
      let dir = fuzzRootDir("vol_chaos")
      let dirTight = fuzzRootDir("vol_chaos_tight")
      if dirExists(dir): removeDir(dir)
      if dirExists(dirTight): removeDir(dirTight)
      defer:
        gJitterEnabled.store(false, moRelease)
        gFaultSyncEvery.store(0, moRelease)
        setFsFaultHook(nil)
        if dirExists(dir): removeDir(dir)
        if dirExists(dirTight): removeDir(dirTight)

      gJitterSeed.store(seed, moRelease)
      gJitterMaxUs.store(600, moRelease)
      gFaultSyncEvery.store(0, moRelease)
      gJitterEnabled.store(true, moRelease)
      setFsFaultHook(fuzzDiskHook)

      var wd: FuzzWatchdog
      wd.stop.store(false, moRelease)
      wd.totalOps.store(0'u64, moRelease)
      clearWatchdogPhase(addr wd)
      var wdThr: Thread[WatchdogArg]
      createThread(wdThr, watchdogWorker, WatchdogArg(
        wd: addr wd,
        seed: seed,
        stallLimitMs: 8000'i64,
      ))
      defer:
        wd.stop.store(true, moRelease)
        joinThread(wdThr)

      const
        NumAccts = 6
        InitBal = 1_000'i64

      for cycle in 0 ..< 3:
        let tight = cycle == 2
        let curDir = if tight: dirTight else: dir
        var hctx: VolHookCtx
        let v = openVolume(
          curDir,
          deleteData = (cycle == 0 or tight),
          syncOnWrite = true,
          autoCompactWalBytes = 24 * 1024,
          maxBytes = if tight: 12 * 1024'u64 else: 256 * 1024'u64,
          maxKeys = if tight: 24'u64 else: 128'u64,
          hooks = VolumeHooks(
            ctx: addr hctx,
            onWrite: fuzzOnWrite,
            onFlush: fuzzOnFlush,
            onSave: fuzzOnSave,
            onClose: fuzzOnClose,
          ),
        ).get()
        if cycle == 0 or tight:
          for a in 0 ..< NumAccts:
            discard v.putVal("acct:" & $a, InitBal).get()

        var stop: Atomic[bool]
        var unexpected: Atomic[int]
        stop.store(false, moRelease)
        unexpected.store(0, moRelease)
        resetWatchdogPhase(addr wd, 8)

        var muts: array[4, Thread[VolFuzzArg]]
        var txs: array[2, Thread[VolFuzzArg]]
        var rds: array[2, Thread[VolFuzzArg]]
        let cSeed = seed xor uint64(cycle * 9973)
        for i in 0 ..< 4:
          createThread(muts[i], volMutatorWorker, VolFuzzArg(
            volId: v.id, tid: i, slot: i, seed: cSeed, stop: addr stop,
            wd: addr wd, unexpectedErrs: addr unexpected, tightQuota: tight,
          ))
        for i in 0 ..< 2:
          createThread(txs[i], volTxWorker, VolFuzzArg(
            volId: v.id, tid: i, slot: 4 + i, seed: cSeed, stop: addr stop,
            wd: addr wd, unexpectedErrs: addr unexpected, tightQuota: tight,
          ))
        for i in 0 ..< 2:
          createThread(rds[i], volReaderWorker, VolFuzzArg(
            volId: v.id, tid: i, slot: 6 + i, seed: cSeed, stop: addr stop,
            wd: addr wd, unexpectedErrs: addr unexpected, tightQuota: tight,
          ))

        sleep(phaseMs)
        # Race closeChecked() while workers hammer group commit & readers, under close deadline!
        wd.closeStartMs.store(nowMs(), moRelease)
        let closeRes = v.closeChecked(flushFirst = (cycle and 1) == 0)
        wd.closeStartMs.store(0'i64, moRelease)
        stop.store(true, moRelease)
        for i in 0 ..< 4: joinThread(muts[i])
        for i in 0 ..< 2: joinThread(txs[i])
        for i in 0 ..< 2: joinThread(rds[i])
        clearWatchdogPhase(addr wd)

        check closeRes.isOk
        check unexpected.load(moAcquire) == 0
        check not hctx.sawWriteAfterClose.load(moAcquire)
        check not hctx.sawFlushAfterClose.load(moAcquire)
        check not hctx.sawSaveAfterClose.load(moAcquire)
        check hctx.closed.load(moAcquire)

      # Reopen BOTH volumes from /dev/shm and verify exact OCC conservation!
      gJitterEnabled.store(false, moRelease)
      setFsFaultHook(nil)
      for checkDir in [dir, dirTight]:
        let vCheck = openVolume(checkDir).get()
        defer: vCheck.close()
        var total = 0'i64
        for a in 0 ..< NumAccts:
          total += readVal[int64](vCheck, "acct:" & $a).get()
        check total == int64(NumAccts) * InitBal
      check wd.totalOps.load(moAcquire) > 100'u64

    test "Regime 2: Multi-namespace Collection[T] group commit + secondary index integrity under disk jitter":
      let seed = parseFuzzSeed() xor 0x2222'u64
      let phaseMs = parseFuzzMs(250)
      let dir = fuzzRootDir("col_chaos")
      if dirExists(dir): removeDir(dir)
      defer:
        gJitterEnabled.store(false, moRelease)
        setFsFaultHook(nil)
        if dirExists(dir): removeDir(dir)

      gJitterSeed.store(seed, moRelease)
      gJitterMaxUs.store(500, moRelease)
      gFaultSyncEvery.store(0, moRelease)
      gJitterEnabled.store(true, moRelease)
      setFsFaultHook(fuzzDiskHook)

      var wd: FuzzWatchdog
      wd.stop.store(false, moRelease)
      wd.totalOps.store(0'u64, moRelease)
      clearWatchdogPhase(addr wd)
      var wdThr: Thread[WatchdogArg]
      createThread(wdThr, watchdogWorker, WatchdogArg(
        wd: addr wd,
        seed: seed,
        stallLimitMs: 8000'i64,
      ))
      defer:
        wd.stop.store(true, moRelease)
        joinThread(wdThr)

      block:
        let v = openVolume(dir, deleteData = true, syncOnWrite = true, autoCompactWalBytes = 32 * 1024).get()
        defer: v.close()
        var stop: Atomic[bool]
        var unexpected: Atomic[int]
        stop.store(false, moRelease)
        unexpected.store(0, moRelease)
        resetWatchdogPhase(addr wd, 6)

        var cols: array[4, Thread[ColFuzzArg]]
        var muts: array[2, Thread[VolFuzzArg]]
        for i in 0 ..< 4:
          createThread(cols[i], colFuzzWorker, ColFuzzArg(
            volId: v.id, tid: i, slot: i, seed: seed, stop: addr stop,
            wd: addr wd, unexpectedErrs: addr unexpected,
          ))
        for i in 0 ..< 2:
          createThread(muts[i], volMutatorWorker, VolFuzzArg(
            volId: v.id, tid: i, slot: 4 + i, seed: seed, stop: addr stop,
            wd: addr wd, unexpectedErrs: addr unexpected, tightQuota: false,
          ))

        sleep(phaseMs)
        stop.store(true, moRelease)
        for i in 0 ..< 4: joinThread(cols[i])
        for i in 0 ..< 2: joinThread(muts[i])
        clearWatchdogPhase(addr wd)
        check unexpected.load(moAcquire) == 0

      gJitterEnabled.store(false, moRelease)
      setFsFaultHook(nil)
      let v2 = openVolume(dir).get()
      defer: v2.close()
      let idxs = @[
        indexDef[FuzzPeer]("by_region", func(p: FuzzPeer): seq[string] = @[p.region]),
        indexDef[FuzzPeer]("by_tier", func(p: FuzzPeer): seq[string] = @[p.tier]),
      ]
      for ns in ["peers_a", "peers_b"]:
        let c = openCollection[FuzzPeer](v2, ns, indexes = idxs).get()
        check c.verifyCollection().isOk
      check wd.totalOps.load(moAcquire) > 50'u64

    test "Regime 3: SegmentStore two-tier lock split, hooks, re-entrant drop/iterRecords, torn-tail repair & close under disk jitter":
      let seed = parseFuzzSeed() xor 0x3333'u64
      let phaseMs = parseFuzzMs(250)
      let dir = fuzzRootDir("seg_chaos")
      if dirExists(dir): removeDir(dir)
      defer:
        gJitterEnabled.store(false, moRelease)
        setFsFaultHook(nil)
        if dirExists(dir): removeDir(dir)

      gJitterSeed.store(seed, moRelease)
      gJitterMaxUs.store(500, moRelease)
      gFaultSyncEvery.store(0, moRelease)
      gJitterEnabled.store(true, moRelease)
      setFsFaultHook(fuzzDiskHook)

      var wd: FuzzWatchdog
      wd.stop.store(false, moRelease)
      wd.totalOps.store(0'u64, moRelease)
      clearWatchdogPhase(addr wd)
      var wdThr: Thread[WatchdogArg]
      createThread(wdThr, watchdogWorker, WatchdogArg(
        wd: addr wd,
        seed: seed,
        stallLimitMs: 8000'i64,
      ))
      defer:
        wd.stop.store(true, moRelease)
        joinThread(wdThr)

      for verExt in [false, true]:
        var ring: SegLocRing
        initLock(ring.lock)
        defer: deinitLock(ring.lock)

        var shctx: SegHookCtx
        let s = openSegmentStore(
          dir,
          deleteData = true,
          maxOpenReadFds = 4,
          verifyExternalChanges = verExt,
          hooks = SegmentHooks(
            ctx: addr shctx,
            onAppend: fuzzSegOnAppend,
            onSync: fuzzSegOnSync,
            onSealIndex: fuzzSegOnSeal,
            onDrop: fuzzSegOnDrop,
            onCrash: fuzzSegOnCrash,
            onClose: fuzzSegOnClose,
          ),
        ).get()
        var stop: Atomic[bool]
        var unexpected: Atomic[int]
        var maxSegId: Atomic[uint64]
        stop.store(false, moRelease)
        unexpected.store(0, moRelease)
        maxSegId.store(0'u64, moRelease)
        resetWatchdogPhase(addr wd, 8)

        var writers: array[2, Thread[SegFuzzArg]]
        var readers: array[3, Thread[SegFuzzArg]]
        var iters: array[2, Thread[SegFuzzArg]]
        var crasher: Thread[SegFuzzArg]
        let cSeed = seed xor (if verExt: 0x7777'u64 else: 0'u64)
        for i in 0 ..< 2:
          createThread(writers[i], segWriterWorker, SegFuzzArg(
            storeId: s.id, tid: i, slot: i, seed: cSeed, stop: addr stop,
            wd: addr wd, unexpectedErrs: addr unexpected,
            ring: addr ring, maxSegId: addr maxSegId,
          ))
        for i in 0 ..< 3:
          createThread(readers[i], segReaderWorker, SegFuzzArg(
            storeId: s.id, tid: i, slot: 2 + i, seed: cSeed, stop: addr stop,
            wd: addr wd, unexpectedErrs: addr unexpected,
            ring: addr ring, maxSegId: addr maxSegId,
          ))
        for i in 0 ..< 2:
          createThread(iters[i], segIterWorker, SegFuzzArg(
            storeId: s.id, tid: i, slot: 5 + i, seed: cSeed, stop: addr stop,
            wd: addr wd, unexpectedErrs: addr unexpected,
            ring: addr ring, maxSegId: addr maxSegId,
          ))
        createThread(crasher, segChaosLifecycleWorker, SegFuzzArg(
          storeId: s.id, tid: 0, slot: 7, seed: cSeed, stop: addr stop,
          wd: addr wd, unexpectedErrs: addr unexpected,
          ring: addr ring, maxSegId: addr maxSegId,
        ))

        sleep(phaseMs)
        wd.closeStartMs.store(nowMs(), moRelease)
        let closeRes = s.closeChecked()
        wd.closeStartMs.store(0'i64, moRelease)
        stop.store(true, moRelease)
        for i in 0 ..< 2: joinThread(writers[i])
        for i in 0 ..< 3: joinThread(readers[i])
        for i in 0 ..< 2: joinThread(iters[i])
        joinThread(crasher)
        clearWatchdogPhase(addr wd)

        check closeRes.isOk
        check unexpected.load(moAcquire) == 0
        check not shctx.sawAfterClose.load(moAcquire)
        check shctx.closed.load(moAcquire)

        # Reopen from /dev/shm and verify every surviving segment scans cleanly!
        gJitterEnabled.store(false, moRelease)
        let s2 = openSegmentStore(dir).get()
        for sid in s2.listSegments():
          var badPayload = false
          let ir = s2.iterRecords(
            sid,
            proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} =
              if not cowString(data).startsWith("rec:"):
                badPayload = true
                return false
              true
          )
          check ir.isOk
          check not badPayload
        s2.close()
        gJitterEnabled.store(true, moRelease)

      check wd.totalOps.load(moAcquire) > 100'u64

    test "Regime 4: Injected fsyncgate EIO storm + live save() recovery under concurrent group-commit writers":
      let seed = parseFuzzSeed() xor 0x4444'u64
      let phaseMs = parseFuzzMs(250)
      let dir = fuzzRootDir("vol_eio_heal")
      if dirExists(dir): removeDir(dir)
      defer:
        gJitterEnabled.store(false, moRelease)
        gFaultSyncEvery.store(0, moRelease)
        setFsFaultHook(nil)
        if dirExists(dir): removeDir(dir)

      gJitterSeed.store(seed, moRelease)
      gJitterMaxUs.store(300, moRelease)
      gFaultSyncSeq.store(0, moRelease)
      gFaultSyncEvery.store(7, moRelease) # Inject cowIo on every 7th fsync!
      gJitterEnabled.store(true, moRelease)
      setFsFaultHook(fuzzDiskHook)

      var wd: FuzzWatchdog
      wd.stop.store(false, moRelease)
      wd.totalOps.store(0'u64, moRelease)
      clearWatchdogPhase(addr wd)
      var wdThr: Thread[WatchdogArg]
      createThread(wdThr, watchdogWorker, WatchdogArg(
        wd: addr wd,
        seed: seed,
        stallLimitMs: 8000'i64,
      ))
      defer:
        wd.stop.store(true, moRelease)
        joinThread(wdThr)

      var finalLiveKeys: seq[(string, string)]
      block:
        let v = openVolume(dir, deleteData = true, syncOnWrite = true).get()
        defer: v.close()
        discard v.put("seed", "always-safe").get()

        var stop: Atomic[bool]
        var unexpected: Atomic[int]
        stop.store(false, moRelease)
        unexpected.store(0, moRelease)
        resetWatchdogPhase(addr wd, 6)
        var thrs: array[6, Thread[EioFuzzArg]]
        for i in 0 ..< 6:
          createThread(thrs[i], eioWriterWorker, EioFuzzArg(
            volId: v.id, tid: i, slot: i, seed: seed, stop: addr stop,
            wd: addr wd, unexpectedErrs: addr unexpected,
          ))
        sleep(phaseMs)
        stop.store(true, moRelease)
        for i in 0 ..< 6:
          joinThread(thrs[i])
        clearWatchdogPhase(addr wd)
        check unexpected.load(moAcquire) == 0

        # Disable faults, heal if currently poisoned, and capture exact RAM state!
        gFaultSyncEvery.store(0, moRelease)
        gJitterEnabled.store(false, moRelease)
        setFsFaultHook(nil)
        if v.stats().walPoisoned:
          discard v.save().get()
        else:
          discard v.flush(sync = true).get()
        for k in v.keys():
          finalLiveKeys.add((k, v.readString(k).get()))

      # Reopen from /dev/shm: ZERO ghost writes, exact 1:1 parity with live RAM!
      let v2 = openVolume(dir).get()
      defer: v2.close()
      check v2.readString("seed").get() == "always-safe"
      check v2.keys().len == finalLiveKeys.len
      for (k, expectedVal) in finalLiveKeys:
        check v2.readString(k).get() == expectedVal
      check wd.totalOps.load(moAcquire) > 10'u64
else:
  suite "nim-cow zero-SSD-wear concurrency & deadlock fuzzer (/dev/shm + mock disk jitter)":
    test "skipped when compiled with --threads:off":
      check true
