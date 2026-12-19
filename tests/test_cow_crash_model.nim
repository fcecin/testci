## Syscall-level fault injection & mini-ALICE POSIX crash-reordering model checker.
##
## Compiled with `-d:cowFaultHooks` (zero runtime cost in normal builds) to test:
## 1. fsyncgate immunity (PostgreSQL 2018): a failed `osSync` on buffered WAL or
##    segment bytes poisons the writer so a subsequent retry (which on Linux can
##    falsely return 0 after dirty pages are evicted) NEVER certifies lost writes.
## 2. EROFS / `fsyncDir` failure propagation: directory fsync errors are surfaced,
##    never swallowed, and retried cleanly on subsequent `flush(sync = true)`.
## 3. Systematic k-th syscall fault sweep (`ENOSPC` / `EIO`) across `flush`,
##    `commit(flushNow = true)`, `save`, `applySnapshot`, `append`, `sealIndex`,
##    and `dropSegment`, asserting RAM rollback / disk prefix integrity.
## 4. Mini-ALICE POSIX crash-reordering model checker (OSDI '14 Pillai et al.):
##    traces every `create`/`write`/`truncate`/`rename`/`unlink`/`fsync`/`fsyncDir`,
##    synthesizes legal power-cut crash images (un-fsynced drops, half-written torn
##    tails, and out-of-order un-fsynced subsets), and proves every crash image
##    reopens cleanly to a valid atomic prefix with zero corruption.

import std/[os, strutils, tables, unittest]
when compileOption("threads"):
  import std/[atomics, typedthreads]
import ../cow
import ../cow/private/fsops
from ../cow/private/arena import setArenaAllocFaultHook
from ../cow/segments import SegHeaderSize

type
  TraceEvent = object
    op: FsFaultOp
    relPath: string
    relExtra: string
    data: seq[byte]
    arg: int64

var
  gTargetDir = ""
  gTrace: seq[TraceEvent]
  gFailOp = ffSync
  gFailSuffix = ""
  gFailAfter = 0
  gFailSeen = 0
  gFailKind = cowIo
  gFailActive = false
  gFailTriggered = false

proc relOf(targetDir, p: string): string {.gcsafe.} =
  if targetDir.len > 0 and p.len > targetDir.len and
      p[0 ..< targetDir.len] == targetDir:
    var s = p[targetDir.len .. ^1]
    while s.len > 0 and s[0] in {'/', '\\'}:
      s = s[1 .. ^1]
    return s
  extractFilename(p)

proc testFaultHook(
    op: FsFaultOp, path: string, extra: string, arg: int64
): Result[void, CowError] {.gcsafe, raises: [].} =
  {.cast(gcsafe).}:
    if not gFailActive:
      return ok()
    if gTargetDir.len > 0 and not (path.len >= gTargetDir.len and path[0 ..< gTargetDir.len] == gTargetDir):
      return ok()
    if op != gFailOp:
      return ok()
    if gFailSuffix.len > 0 and relOf(gTargetDir, path) != gFailSuffix:
      return ok()
    inc gFailSeen
    if gFailSeen == gFailAfter:
      gFailTriggered = true
      return err(cowErr(gFailKind, "injected " & $op & " failure on " & relOf(gTargetDir, path)))
  ok()

proc testTraceHook(
    op: FsFaultOp, path: string, data: openArray[byte], extra: string, arg: int64
) {.gcsafe, raises: [].} =
  {.cast(gcsafe).}:
    if gTargetDir.len == 0:
      return
    if not (path.len >= gTargetDir.len and path[0 ..< gTargetDir.len] == gTargetDir):
      return
    gTrace.add(TraceEvent(
      op: op,
      relPath: relOf(gTargetDir, path),
      relExtra: if extra.len > 0: relOf(gTargetDir, extra) else: "",
      data: @data,
      arg: arg,
    ))

proc resetHooks() =
  setFsFaultHook(nil)
  setFsTraceHook(nil)
  setFsReadHook(nil)
  gFailActive = false
  gFailTriggered = false
  gFailSeen = 0
  gTrace.setLen(0)

proc armFault(dir: string, op: FsFaultOp, after = 1, kind = cowIo, suffix = "") =
  gTargetDir = dir
  gFailOp = op
  gFailSuffix = suffix
  gFailAfter = after
  gFailSeen = 0
  gFailKind = kind
  gFailActive = true
  gFailTriggered = false
  setFsFaultHook(testFaultHook)

proc materializeDir(dir: string, files: Table[string, seq[byte]]) =
  if dirExists(dir):
    removeDir(dir)
  createDir(dir)
  for name, bytes in files.pairs:
    if name.len == 0 or name == ".lock":
      continue
    let p = dir / name
    var s = newString(bytes.len)
    if bytes.len > 0:
      copyMem(addr s[0], unsafeAddr bytes[0], bytes.len)
    writeFile(p, s)

proc applyTraceEvent(
    files: var Table[string, seq[byte]],
    ev: TraceEvent,
    partialWrite = false,
) =
  case ev.op
  of ffCreate:
    if ev.arg == ord(omWriteTruncCreate).int64 or ev.relPath notin files:
      files[ev.relPath] = @[]
  of ffWrite:
    if ev.relPath notin files:
      files[ev.relPath] = @[]
    let n = if partialWrite and ev.data.len > 1: ev.data.len div 2 else: ev.data.len
    if n > 0:
      if ev.relExtra == "pwrite":
        # A positional write (for example a `.dat` header slot) lands at its offset.
        let off = int(ev.arg)
        if files[ev.relPath].len < off + n:
          files[ev.relPath].setLen(off + n)
        for i in 0 ..< n:
          files[ev.relPath][off + i] = ev.data[i]
      else:
        files[ev.relPath].add(ev.data[0 ..< n])
  of ffTruncate:
    if ev.relPath in files:
      let sz = int(max(0'i64, ev.arg))
      if sz < files[ev.relPath].len:
        files[ev.relPath].setLen(sz)
  of ffRename:
    if ev.relPath in files:
      files[ev.relExtra] = files[ev.relPath]
      files.del(ev.relPath)
  of ffUnlink:
    files.del(ev.relPath)
  of ffSync, ffFsyncDir:
    discard

proc synthesizeCrashImages(
    trace: seq[TraceEvent],
    initial = initTable[string, seq[byte]](),
): seq[Table[string, seq[byte]]] =
  ## Mini-ALICE POSIX crash-image generator. `initial` holds the durable files
  ## that existed before the trace started:
  ## Tracks durable file data (committed by `ffSync`) and durable directory entries
  ## (committed by `ffFsyncDir`). At every barrier and intermediate step, emits:
  ## - durable baseline (all un-fsynced writes/dir-ops dropped),
  ## - each prefix of un-fsynced ops,
  ## - torn half-writes of each un-fsynced `ffWrite`, and
  ## - out-of-order single-op subsets (e.g. un-fsynced rename/create landing ahead
  ##   of another un-fsynced write, modeling ext4/xfs page-cache reordering).
  var durable = initial
  var live = initial
  var pending: seq[TraceEvent]

  result.add(durable)
  for ev in trace:
    case ev.op
    of ffSync:
      # Data for ev.relPath becomes durable if its dir entry is durable or later synced.
      if ev.relPath in live and ev.relPath in durable:
        durable[ev.relPath] = live[ev.relPath]
      # Emit crash image where this file synced but directory wasn't synced yet.
      result.add(durable)
      # Remove data-only pending writes on ev.relPath if already durable in dir.
      var nextPending: seq[TraceEvent]
      for pe in pending:
        if pe.op in {ffWrite, ffTruncate} and pe.relPath == ev.relPath and ev.relPath in durable:
          continue
        nextPending.add(pe)
      pending = nextPending
    of ffFsyncDir:
      # Directory metadata becomes durable; commit all pending dir ops (and any synced data).
      # First emit crash images from the un-fsynced window right BEFORE this fsyncDir!
      result.add(durable)
      for k in 0 ..< pending.len:
        # Prefix 0..k
        var imgPrefix = durable
        for j in 0 .. k:
          applyTraceEvent(imgPrefix, pending[j])
        result.add(imgPrefix)
        # Torn write at k
        if pending[k].op == ffWrite and pending[k].data.len > 1:
          var imgTorn = durable
          for j in 0 ..< k:
            applyTraceEvent(imgTorn, pending[j])
          applyTraceEvent(imgTorn, pending[k], partialWrite = true)
          result.add(imgTorn)
        # Out-of-order: only pending[k] lands before crash (e.g., rename/unlink/create reordering)
        var imgSingle = durable
        applyTraceEvent(imgSingle, pending[k])
        result.add(imgSingle)
      # Advance durable state through all pending dir ops + already-synced files
      durable = live
      pending.setLen(0)
      result.add(durable)
    else:
      applyTraceEvent(live, ev)
      pending.add(ev)
      # Also sample an immediate crash mid-write (torn write before any sync)
      if ev.op == ffWrite and ev.data.len > 1:
        var imgTorn = durable
        for j in 0 ..< pending.len - 1:
          applyTraceEvent(imgTorn, pending[j])
        applyTraceEvent(imgTorn, ev, partialWrite = true)
        result.add(imgTorn)
  # Final trailing un-fsynced window
  result.add(live)

suite "nim-cow syscall fault injection & POSIX crash-reordering model checker":
  test "fsyncgate immunity: failed osSync poisons Volume WAL and SegmentStore so blind retries never certify lost writes":
    let baseDir = getTempDir() / ("nim_cow_fsyncgate_" & $getCurrentProcessId())
    if dirExists(baseDir): removeDir(baseDir)
    defer:
      resetHooks()
      if dirExists(baseDir): removeDir(baseDir)

    # 1. Volume fsyncgate: buffered flush(sync=false) followed by failed osSync(wal.cow).
    #    On Linux, retrying fsync() after EIO can return 0 even though dirty pages were dropped.
    #    Volume MUST poison WAL so retry flush() and closeChecked(flushFirst=true) still fail,
    #    and only save() (writing fresh snapshot.cow.tmp) heals cleanly.
    block:
      let vdir = baseDir / "vol"
      let v = openVolume(vdir, deleteData = true).get()
      defer: v.close()
      discard v.put("acct", "100").get()
      check v.flush(sync = false).get() == 1'u64

      armFault(vdir, ffSync, after = 1, kind = cowIo, suffix = "wal.cow")
      let f1 = v.flush(sync = true)
      check f1.isErr and f1.error.kind == cowIo and gFailTriggered

      # Disarm fault hook (simulating Linux returning 0 on second fsync!).
      resetHooks()
      let f2 = v.flush(sync = true)
      check f2.isErr and f2.error.kind == cowIo
      let f3 = v.flush(sync = false)
      check f3.isErr and f3.error.kind == cowIo
      # Explicit save() writes fresh snapshot.cow.tmp -> fsync -> rename -> truncate and heals!
      check v.save().get() == 1'u64
      check v.flush(sync = true).get() == 1'u64
      discard v.crash().get()
      check v.readString("acct").get() == "100"

    # 2. SegmentStore fsyncgate: buffered append(sync=false) followed by failed syncSegment().
    #    Segment MUST be poisoned so retrying syncSegment() or sealIndex() fails loudly even
    #    after fault hook is cleared (simulating Linux returning 0 on second fsync!).
    block:
      let sdir = baseDir / "seg"
      let s = openSegmentStore(sdir, deleteData = true).get()
      defer: s.close()
      discard s.append(1'u64, "record-1", sync = false).get()

      armFault(sdir, ffSync, after = 1, kind = cowIo, suffix = "seg_0000000000000001.dat")
      let sr1 = s.syncSegment(1'u64)
      check sr1.isErr and sr1.error.kind == cowIo and gFailTriggered

      # Disarm fault hook: retry MUST NOT return ok()!
      resetHooks()
      let sr2 = s.syncSegment(1'u64)
      check sr2.isErr and sr2.error.kind == cowIo
      var emptyIdx: array[0, byte]
      let sealRes = s.sealIndex(1'u64, emptyIdx)
      check sealRes.isErr and sealRes.error.kind == cowIo

    # 3. Regression (fsyncgate on appendWalFrameDiskLocked): buffered flush(sync=false)
    #    followed by frame 2 flush(sync=true) hitting osSync EIO MUST unconditionally
    #    poison WAL even if rollbackWalDiskLocked's second fsync returns 0.
    block:
      let vdir = baseDir / "vol_append_sync"
      let v = openVolume(vdir, deleteData = true).get()
      defer: v.close()
      discard v.put("f1", "100").get()
      check v.flush(sync = false).get() == 1'u64
      discard v.put("f2", "200").get()
      armFault(vdir, ffSync, after = 1, kind = cowIo, suffix = "wal.cow")
      let f2 = v.flush(sync = true)
      check f2.isErr and f2.error.kind == cowIo and gFailTriggered
      resetHooks()
      # Blind retry must fail (poisoned), and explicit save() heals cleanly!
      check v.flush(sync = true).error.kind == cowIo
      check v.flush(sync = false).error.kind == cowIo
      check v.save().get() == 2'u64
      check v.flush(sync = true).get() == 2'u64

    # 4. Regression (fsyncgate on SegmentStore.append sync=true): failed osSync on
    #    both brand-new segment (un-synced 20B header) and after sync=false MUST poison.
    block:
      let sdir = baseDir / "seg_append_sync"
      let s = openSegmentStore(sdir, deleteData = true).get()
      defer: s.close()
      # 4a. First append(sync=true) on new segment 1
      armFault(sdir, ffSync, after = 1, kind = cowIo, suffix = "seg_0000000000000001.dat")
      let a1 = s.append(1'u64, "first", sync = true)
      check a1.isErr and a1.error.kind == cowIo and gFailTriggered
      resetHooks()
      check s.append(1'u64, "retry", sync = true).error.kind == cowIo
      check s.syncSegment(1'u64).error.kind == cowIo
      # 4b. Append(sync=false) followed by append(sync=true) on segment 2
      discard s.append(2'u64, "r1", sync = false).get()
      armFault(sdir, ffSync, after = 1, kind = cowIo, suffix = "seg_0000000000000002.dat")
      let a2 = s.append(2'u64, "r2", sync = true)
      check a2.isErr and a2.error.kind == cowIo and gFailTriggered
      resetHooks()
      check s.append(2'u64, "r3", sync = true).error.kind == cowIo
      check s.syncSegment(2'u64).error.kind == cowIo

    # 5. Regression (truncateWalLocked osSync error): failed osSync during WAL
    #    truncation must keep WAL poisoned and walSynced=false until next save().
    block:
      let vdir = baseDir / "vol_trunc_sync"
      let v = openVolume(vdir, deleteData = true).get()
      defer: v.close()
      discard v.put("k", "v1").get()
      check v.flush(sync = true).get() == 1'u64
      # In save(), snapshot.cow.tmp syncs first (does not match suffix="wal.cow"),
      # then truncateWalToZeroLocked syncs wal.cow -> inject failure there!
      armFault(vdir, ffSync, after = 1, kind = cowIo, suffix = "wal.cow")
      let sr = v.save()
      check sr.isErr and sr.error.kind == cowIo and gFailTriggered
      resetHooks()
      check v.flush(sync = true).error.kind == cowIo
      check v.save().get() == 1'u64
      check v.flush(sync = true).get() == 1'u64

    # 6. Regression (saveNonBlocking mid-save WAL poison): if a concurrent writer
    #    advances durableFrameSeq and poisons wal.cow while saveNonBlocking streams
    #    snapshot.cow.tmp, save() must NOT compact or unpoison the damaged WAL tail.
    block:
      let vdir = baseDir / "vol_midsave_poison"
      let v = openVolume(vdir, deleteData = true).get()
      defer: v.close()
      discard v.put("base", "1").get()
      check v.flush(sync = true).get() == 1'u64

      var injectedDuringSave = false
      let hookVol = v
      proc midSavePoisonHook(
          op: FsFaultOp, path: string, extra: string, arg: int64
      ): Result[void, CowError] {.gcsafe, raises: [].} =
        {.cast(gcsafe).}:
          if op == ffWrite and relOf(vdir, path) == "snapshot.cow.tmp" and not injectedDuringSave:
            injectedDuringSave = true
            # While saveNonBlocking is unlocked, flush frame 2 (sync=false), then
            # fail osSync on frame 3 so wal.cow becomes poisoned with tail > snapSeq!
            discard hookVol.put("tail", "2")
            discard hookVol.flush(sync = false)
            discard hookVol.put("tail2", "3")
            armFault(vdir, ffSync, after = 1, kind = cowIo, suffix = "wal.cow")
            discard hookVol.flush(sync = true)
            setFsFaultHook(nil)
        ok()

      setFsFaultHook(midSavePoisonHook)
      let sr = v.save()
      resetHooks()
      check injectedDuringSave
      check sr.isErr and sr.error.kind == cowIo
      # WAL must STILL be poisoned (NOT silently unpoisoned by tail compaction!)
      check v.flush(sync = true).error.kind == cowIo
      # A fresh save() snapshots latest state and heals cleanly!
      check v.save().get() >= 2'u64
      check v.flush(sync = true).isOk

    # 7. Regression (rollbackWalDiskLocked / rollbackSegAppendLocked fsyncgate):
    #    if osWriteAll fails and rollback's osSync fails once, must immediately
    #    poison without falling through to a fresh-fd truncateFileInPlace retry.
    block:
      let vdir = baseDir / "vol_rb_fsyncgate"
      let v = openVolume(vdir, deleteData = true).get()
      defer: v.close()
      discard v.put("a", "1").get()
      check v.flush(sync = false).get() == 1'u64
      discard v.put("b", "2").get()
      var writeFired = false
      var syncFired = false
      setFsFaultHook(proc(
          op: FsFaultOp, path: string, extra: string, arg: int64
      ): Result[void, CowError] {.gcsafe, raises: [].} =
        {.cast(gcsafe).}:
          if relOf(vdir, path) == "wal.cow":
            if op == ffWrite and not writeFired:
              writeFired = true
              return err(cowErr(cowFull, "injected write ENOSPC"))
            if op == ffSync and not syncFired:
              syncFired = true
              return err(cowErr(cowIo, "injected rollback fsync EIO"))
        ok()
      )
      let fr = v.flush(sync = true)
      resetHooks()
      check fr.isErr and writeFired and syncFired
      check v.flush(sync = true).error.kind == cowIo

      let sdir = baseDir / "seg_rb_fsyncgate"
      let s = openSegmentStore(sdir, deleteData = true).get()
      defer: s.close()
      discard s.append(1'u64, "r1", sync = false).get()
      var sWriteFired = false
      var sSyncFired = false
      setFsFaultHook(proc(
          op: FsFaultOp, path: string, extra: string, arg: int64
      ): Result[void, CowError] {.gcsafe, raises: [].} =
        {.cast(gcsafe).}:
          if relOf(sdir, path) == "seg_0000000000000001.dat":
            if op == ffWrite and not sWriteFired:
              sWriteFired = true
              return err(cowErr(cowFull, "injected seg write ENOSPC"))
            if op == ffSync and not sSyncFired:
              sSyncFired = true
              return err(cowErr(cowIo, "injected seg rollback fsync EIO"))
        ok()
      )
      let ar = s.append(1'u64, "r2", sync = true)
      resetHooks()
      check ar.isErr and sWriteFired and sSyncFired
      check s.syncSegment(1'u64).error.kind == cowIo

  test "EROFS / fsyncDir failure is surfaced on save() and retried cleanly on subsequent flush(sync=true)":
    let dir = getTempDir() / ("nim_cow_fsyncdir_fail_" & $getCurrentProcessId())
    if dirExists(dir): removeDir(dir)
    defer:
      resetHooks()
      if dirExists(dir): removeDir(dir)

    let v = openVolume(dir, deleteData = true).get()
    defer: v.close()
    discard v.put("k", "v1").get()
    discard v.flush(sync = true).get()
    discard v.put("k", "v2").get()

    # Fail fsyncDir right after snapshot.cow rename (pre-flush already synced wal.cow
    # with walDirSynced=true, so the next fsyncDir is saveLocked's post-rename fsyncDir).
    armFault(dir, ffFsyncDir, after = 1, kind = cowIo)
    let sr = v.save()
    check sr.isErr and sr.error.kind == cowIo and gFailTriggered

    # Clear fault: flush(sync=true) must now see walDirSynced=false and sync dir cleanly!
    resetHooks()
    check v.flush(sync = true).get() == 2'u64
    v.closeChecked(flushFirst = true).get()
    let v2 = openVolume(dir).get()
    defer: v2.close()
    check v2.readString("k").get() == "v2"

  test "systematic k-th syscall ENOSPC/EIO injection preserves atomic rollback and reopen integrity":
    let baseDir = getTempDir() / ("nim_cow_kth_fault_" & $getCurrentProcessId())
    if dirExists(baseDir): removeDir(baseDir)
    defer:
      resetHooks()
      if dirExists(baseDir): removeDir(baseDir)

    # Sweep failing k-th ffWrite and ffSync during commit(flushNow = true):
    # RAM must stay completely rolled back (zero RAM/disk split-brain!) and disk must reopen cleanly.
    for op in [ffWrite, ffSync]:
      for kind in [cowFull, cowIo]:
        let d = baseDir / ("commit_" & $op & "_" & $kind)
        let v = openVolume(d, deleteData = true).get()
        discard v.put("base", "v0").get()
        check v.flush(sync = true).get() == 1'u64

        var batch: WriteBatch
        batch.put("base", "v1")
        batch.put("added", "never")
        armFault(d, op, after = 1, kind = kind, suffix = "wal.cow")
        let cr = v.commit(batch, flushNow = true, sync = true)
        check cr.isErr and gFailTriggered
        resetHooks()

        # RAM must remain untouched ("base" == "v0", "added" absent)!
        check:
          v.readString("base").get() == "v0"
          not v.exists("added")
          v.stats().durableFrameSeq == 1'u64
        v.close()

        let v2 = openVolume(d).get()
        check:
          v2.readString("base").get() == "v0"
          not v2.exists("added")
        v2.close()

    # Sweep failing k-th ffWrite, ffSync, ffRename, ffFsyncDir, ffTruncate during save():
    for op in [ffWrite, ffSync, ffRename, ffFsyncDir, ffTruncate]:
      let d = baseDir / ("save_" & $op)
      let v = openVolume(d, deleteData = true).get()
      discard v.put("a", "1").get()
      check v.flush(sync = true).get() == 1'u64
      discard v.put("b", "2").get()
      check v.flush(sync = true).get() == 2'u64

      armFault(d, op, after = 1, kind = cowIo)
      let sr = v.save()
      check sr.isErr and gFailTriggered
      resetHooks()
      v.close()

      # Reopen must always succeed and preserve all committed writes (a=1, b=2)!
      let v2 = openVolume(d).get()
      check:
        v2.readString("a").get() == "1"
        v2.readString("b").get() == "2"
      v2.close()

  test "mini-ALICE POSIX crash-reordering model checker verifies every crash image of Volume and SegmentStore":
    let baseDir = getTempDir() / ("nim_cow_alice_" & $getCurrentProcessId())
    if dirExists(baseDir): removeDir(baseDir)
    defer:
      resetHooks()
      if dirExists(baseDir): removeDir(baseDir)

    # --- 1. Volume lifecycle trace: flush1 -> flush2 -> save() -> flush3 -> applySnapshot(rollback) ---
    block:
      let srcDir = baseDir / "vol_trace"
      let v = openVolume(srcDir, deleteData = true).get()
      gTargetDir = srcDir
      gTrace.setLen(0)
      setFsTraceHook(testTraceHook)

      # State 0: empty
      # State 1: a=1 (seq 1)
      discard v.put("a", "1").get()
      check v.flush(sync = true).get() == 1'u64
      let snap1 = v.exportSnapshot().get() # empty (no snapshot yet)
      discard snap1
      # State 2: a=1, b=2 (seq 2)
      discard v.put("b", "2").get()
      check v.flush(sync = true).get() == 2'u64
      # Compact to snapshot at seq 2 (still a=1, b=2)
      check v.save().get() == 2'u64
      let snap2 = v.exportSnapshot().get()
      # State 3: a=1, b=2, c=3 (seq 3)
      discard v.put("c", "3").get()
      check v.flush(sync = true).get() == 3'u64
      # Rollback via applySnapshot(snap2) back to seq 2 (a=1, b=2)
      check v.applySnapshot(snap2, allowRollback = true, sync = true).get() == 2'u64

      setFsTraceHook(nil)
      v.close()

      let images = synthesizeCrashImages(gTrace)
      check images.len >= 20
      let crashDir = baseDir / "vol_crash_probe"
      for idx, img in images:
        materializeDir(crashDir, img)
        let rv = openVolume(crashDir)
        check rv.isOk
        if rv.isOk:
          let recovered = rv.value
          let hasA = recovered.exists("a")
          let hasB = recovered.exists("b")
          let hasC = recovered.exists("c")
          # Every crash image must equal one of the 4 exact atomic states:
          # {} | {a=1} | {a=1, b=2} | {a=1, b=2, c=3}
          let validState =
            (not hasA and not hasB and not hasC) or
            (hasA and not hasB and not hasC and recovered.readString("a").get() == "1") or
            (hasA and hasB and not hasC and recovered.readString("a").get() == "1" and
              recovered.readString("b").get() == "2") or
            (hasA and hasB and hasC and recovered.readString("a").get() == "1" and
              recovered.readString("b").get() == "2" and recovered.readString("c").get() == "3")
          check validState
          recovered.close()

    # --- 2. SegmentStore lifecycle trace: append(1) -> sealIndex(1) -> append(2) -> dropSegment(1, syncDir=true) ---
    block:
      let srcDir = baseDir / "seg_trace"
      let s = openSegmentStore(srcDir, deleteData = true).get()
      gTargetDir = srcDir
      gTrace.setLen(0)
      setFsTraceHook(testTraceHook)

      let loc1 = s.append(1'u64, "seg1-rec1", sync = true).get()
      s.sealIndex(1'u64, cowBytes("idx1"), sync = true).get()
      let loc2 = s.append(2'u64, "seg2-rec1", sync = true).get()
      s.dropSegment(1'u64, syncDir = true).get()

      setFsTraceHook(nil)
      s.close()

      let images = synthesizeCrashImages(gTrace)
      check images.len >= 15
      let crashDir = baseDir / "seg_crash_probe"
      for idx, img in images:
        materializeDir(crashDir, img)
        let rs = openSegmentStore(crashDir)
        check rs.isOk
        if rs.isOk:
          let rec = rs.value
          let segs = rec.listSegments()
          # Valid atomic segment sets across lifecycle: @[], @[1], @[1, 2], @[2]
          check segs in [@[], @[1'u64], @[1'u64, 2'u64], @[2'u64]]
          if 1'u64 in segs and rec.segmentDataBytes(1'u64) > uint64(SegHeaderSize):
            let r1 = rec.readString(loc1)
            if r1.isOk:
              check r1.value == "seg1-rec1"
          if 2'u64 in segs and rec.segmentDataBytes(2'u64) > uint64(SegHeaderSize):
            let r2 = rec.readString(loc2)
            if r2.isOk:
              check r2.value == "seg2-rec1"
          rec.close()

  test "syncOnWrite=true enforces true WAL-before-RAM with zero ghost writes on ENOSPC/EIO":
    let dir = getTempDir() / ("nim_cow_sync_on_write_" & $getCurrentProcessId())
    if dirExists(dir): removeDir(dir)
    defer:
      resetHooks()
      if dirExists(dir): removeDir(dir)

    block:
      let v = openVolume(dir, syncOnWrite = true).get()
      defer: v.close()

      # Single-op writes persist immediately without explicit flush()!
      discard v.put("k1", "val1").get()
      check v.stats().pendingOps == 0
      check v.stats().durableFrameSeq == 1'u64
      discard v.patch("k1", 0, "VAL").get()
      check v.readString("k1").get() == "VAL1"
      discard v.clone("k1", "k2").get()
      discard v.putIfVersion("k3", 0'u64, "v3").get()
      let scratch = v.alloc("linked-val").get()
      discard v.link(scratch, "k4").get()
      check v.stats().pendingOps == 0

      # Inject ENOSPC on WAL write -> RAM MUST remain 100% untouched (no ghost writes!)
      gTargetDir = dir
      gFailSuffix = "wal.cow"
      gFailAfter = 1
      gFailSeen = 0
      gFailOp = ffWrite
      gFailKind = cowFull
      gFailActive = true
      gFailTriggered = false
      setFsFaultHook(testFaultHook)

      let badPut = v.put("ghost", "never-persisted")
      check badPut.isErr and badPut.error.kind == cowFull and gFailTriggered
      check not v.exists("ghost")
      check v.stats().pendingOps == 0

      # Inject ENOSPC on del -> existing key MUST stay in RAM!
      gFailSeen = 0
      gFailTriggered = false
      let badDel = v.del("k1")
      check badDel.isErr and badDel.error.kind == cowFull and gFailTriggered
      check v.exists("k1") and v.readString("k1").get() == "VAL1"

      # Inject ENOSPC on patch -> existing bytes MUST stay unchanged!
      gFailSeen = 0
      gFailTriggered = false
      let badPatch = v.patch("k1", 0, "XXX")
      check badPatch.isErr and badPatch.error.kind == cowFull and gFailTriggered
      check v.readString("k1").get() == "VAL1"

      # Regression: commit(flushNow = true, sync = false) and tx.commit(flushNow = true, sync = false)
      # on a syncOnWrite = true volume MUST still call osSync (never silently downgrade sync!).
      resetHooks()
      armFault(dir, ffSync, after = 1, kind = cowIo, suffix = "wal.cow")
      var bNoSync: WriteBatch
      bNoSync.put("nosync_batch", "never")
      let bRes = v.commit(bNoSync, flushNow = true, sync = false)
      check bRes.isErr and bRes.error.kind == cowIo and gFailTriggered
      check not v.exists("nosync_batch")
      resetHooks()
      # Heal WAL poison via save() so tx.commit test runs on healthy WAL.
      discard v.save().get()
      armFault(dir, ffSync, after = 1, kind = cowIo, suffix = "wal.cow")
      let tx = v.beginTx().get()
      tx.put("nosync_tx", "never")
      let txRes = tx.commit(flushNow = true, sync = false)
      check txRes.isErr and txRes.error.kind == cowIo and gFailTriggered
      check not v.exists("nosync_tx")
      resetHooks()
      discard v.save().get()

      # Subsequent healthy delete persists immediately
      check v.del("k3").get() == true
      check v.stats().pendingOps == 0

    # Abrupt reopen (without flushFirst=true) recovers every succeeded op and zero failed ops!
    let v2 = openVolume(dir).get()
    defer: v2.close()
    check:
      v2.readString("k1").get() == "VAL1"
      v2.readString("k2").get() == "VAL1"
      not v2.exists("k3")
      v2.readString("k4").get() == "linked-val"
      not v2.exists("ghost")

  test "iterRecords recovers brand-new segment poisoned on first append when rollback truncate fails":
    proc runTest() =
      let dir = getTempDir() / ("nim_cow_poison_first_seg_" & $getCurrentProcessId())
      if dirExists(dir): removeDir(dir)
      defer:
        resetHooks()
        if dirExists(dir): removeDir(dir)

      proc failSyncAndTrunc(
          op: FsFaultOp, path: string, extra: string, arg: int64
      ): Result[void, CowError] {.gcsafe, raises: [].} =
        if (op == ffSync or op == ffTruncate) and
            path.len >= 4 and path[path.len - 4 .. ^1] == ".dat":
          return err(cowErr(cowIo, "injected " & $op & " failure on new segment"))
        ok()

      block:
        let s = openSegmentStore(dir).get()
        defer: s.close()
        setFsFaultHook(failSyncAndTrunc)
        let bad = s.append(1'u64, "hello", sync = true)
        setFsFaultHook(nil)
        check bad.isErr and bad.error.kind == cowIo
        # Segment 1 is poisoned with 0 committed bytes (not in datSizes) yet >= 20B on disk.
        check s.append(1'u64, "blocked", sync = true).error.kind == cowIo
        check s.syncSegment(1'u64).error.kind == cowIo

        # Live recovery via iterRecords MUST truncate the uncommitted file to 0 and clear poison!
        var seen = 0
        let rec = s.iterRecords(
          1'u64,
          proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} =
            inc seen
            true
        ).get()
        check seen == 0 and rec.count == 0 and rec.validBytes == 0'i64 and rec.truncatedTail

        # Subsequent append to segment 1 succeeds cleanly!
        let loc = s.append(1'u64, "recovered-ok", sync = true).get()
        check s.readString(loc).get() == "recovered-ok"

      let s2 = openSegmentStore(dir).get()
      defer: s2.close()
      var seenReopen: seq[string]
      discard s2.iterRecords(
        1'u64,
        proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} =
          seenReopen.add(cowString(data))
          true
      ).get()
      check seenReopen == @["recovered-ok"]
    runTest()

when compileOption("threads"):
  type
    SyncBarrierArg = object
      volId: uint32
      doFlush: bool
      linkHandle: BlockRef
      doLink: bool
      doneOk: ptr Atomic[bool]

    SegBarrierOp = enum
      sboAppendSync
      sboSyncSegment
      sboSealIndex
      sboWriteMeta
      sboDropSegment
      sboIterRepair

    SegBarrierArg = object
      storeId: uint32
      op: SegBarrierOp
      segId: uint64
      doneOk: ptr Atomic[bool]

    SegIterRaceCtx = object
      storeId: uint32
      inCb: Atomic[bool]
      allowExitCb: Atomic[bool]
      appendDone: Atomic[bool]

    GcWorkerOp = enum
      gwoPut
      gwoPutBig4M
      gwoDel
      gwoBatch
      gwoTxDisjoint
      gwoTxConflict
      gwoFlush

    GcWorkerArg = object
      volId: uint32
      op: GcWorkerOp
      idx: int
      okFlag: ptr Atomic[bool]
      errKind: ptr Atomic[int]
      delExisted: ptr Atomic[bool]
      flushSeq: ptr Atomic[uint64]

    CloseFlushCtx = object
      flushesBeforeCloseDone: Atomic[int]
      flushesSeen: Atomic[int]
      closeFlushOk: Atomic[bool]
      closeDone: Atomic[bool]

    DropReenterCtx = object
      dropsSeen: Atomic[int]
      writeMetaOk: Atomic[bool]
      appendOk: Atomic[bool]
      cascadeOk: Atomic[bool]

    CloseHookOrderCtx = object
      writesSeen: Atomic[int]
      flushesSeen: Atomic[int]
      closeSeen: Atomic[bool]
      sawWriteAfterClose: Atomic[bool]
      sawFlushAfterClose: Atomic[bool]

  var
    gBarrierActive: Atomic[bool]
    gBarrierEntered: Atomic[bool]
    gBarrierRelease: Atomic[bool]
    gGcSyncCount: Atomic[int]
    gGcFailOnSyncNum: Atomic[int]
    gSegBarrierActive: Atomic[bool]
    gSegBarrierEntered: Atomic[bool]
    gSegBarrierRelease: Atomic[bool]
    gSegBarrierFailAfter: Atomic[bool]
    gSegBarrierMatchExt: Atomic[int] # 0=.dat sync, 1=.idx.tmp sync, 2=.meta.tmp sync, 3=.dat/.tomb unlink, 4=.dat truncate

  proc barrierFaultHook(
      op: FsFaultOp, path: string, extra: string, arg: int64
  ): Result[void, CowError] {.gcsafe, raises: [].} =
    if op == ffSync and path.len >= 7 and path[path.len - 7 .. ^1] == "wal.cow":
      let n = gGcSyncCount.fetchAdd(1, moAcquireRelease) + 1
      if gBarrierActive.exchange(false, moAcquireRelease):
        gBarrierEntered.store(true, moRelease)
        while not gBarrierRelease.load(moAcquire):
          sleep(1)
      let failAt = gGcFailOnSyncNum.load(moAcquire)
      if failAt > 0 and n == failAt:
        return err(cowErr(cowIo, "injected group-commit wal fsync error"))
    ok()

  proc gcWorker(a: GcWorkerArg) {.thread, gcsafe.} =
    let vr = volumeById(a.volId)
    if vr.isErr:
      return
    let v = vr.value
    case a.op
    of gwoPut:
      let r = v.put("gc_k_" & $a.idx, "gc_v_" & $a.idx)
      if r.isOk:
        a.okFlag[].store(true, moRelease)
      elif not a.errKind.isNil:
        a.errKind[].store(ord(r.error.kind), moRelease)
    of gwoPutBig4M:
      const BigLen = 4 * 1024 * 1024
      var bigVal = newString(BigLen)
      let fillCh = char(ord('A') + (a.idx mod 26))
      for i in 0 ..< BigLen:
        bigVal[i] = fillCh
      let r = v.put("gc_big_" & $a.idx, bigVal)
      if r.isOk:
        a.okFlag[].store(true, moRelease)
      elif not a.errKind.isNil:
        a.errKind[].store(ord(r.error.kind), moRelease)
    of gwoDel:
      let k = if a.idx == 0: "del_me" else: "never_existed"
      let r = v.del(k)
      if r.isOk:
        a.okFlag[].store(true, moRelease)
        if not a.delExisted.isNil:
          a.delExisted[].store(r.value, moRelease)
      elif not a.errKind.isNil:
        a.errKind[].store(ord(r.error.kind), moRelease)
    of gwoBatch:
      var b: WriteBatch
      b.put("gc_b1", "vb1")
      b.clone("gc_b1", "gc_b2")
      let r = v.commit(b, flushNow = true, sync = true)
      if r.isOk:
        a.okFlag[].store(true, moRelease)
      elif not a.errKind.isNil:
        a.errKind[].store(ord(r.error.kind), moRelease)
    of gwoTxDisjoint:
      # Thread-local VolumeTx created and committed strictly on this worker thread.
      let txRes = v.beginTx()
      if txRes.isErr:
        if not a.errKind.isNil:
          a.errKind[].store(ord(txRes.error.kind), moRelease)
        return
      let tx = txRes.value
      let rd = tx.readString("tx_src")
      if rd.isErr or rd.value != "tx-ok":
        tx.abort()
        return
      tx.put("gc_tx_key", "tx-committed")
      let r = tx.commit(flushNow = true, sync = true)
      if r.isOk:
        a.okFlag[].store(true, moRelease)
      elif not a.errKind.isNil:
        a.errKind[].store(ord(r.error.kind), moRelease)
    of gwoTxConflict:
      # Thread-local VolumeTx reading and mutating "shared" to test intra-group OCC conflicts.
      let txRes = v.beginTx()
      if txRes.isErr:
        if not a.errKind.isNil:
          a.errKind[].store(ord(txRes.error.kind), moRelease)
        return
      let tx = txRes.value
      let rd = tx.readString("shared")
      if rd.isErr or rd.value != "v1":
        tx.abort()
        return
      tx.put("shared", "from-tx" & $a.idx)
      let r = tx.commit(flushNow = true, sync = true)
      if r.isOk:
        a.okFlag[].store(true, moRelease)
      elif not a.errKind.isNil:
        a.errKind[].store(ord(r.error.kind), moRelease)
    of gwoFlush:
      let r = v.flush(sync = true)
      if r.isOk:
        a.okFlag[].store(true, moRelease)
        if not a.flushSeq.isNil:
          a.flushSeq[].store(r.value, moRelease)
      elif not a.errKind.isNil:
        a.errKind[].store(ord(r.error.kind), moRelease)

  proc closeFlushOnFlush(
      ctx: pointer, v: Volume, ev: VolumeFlushEvent
  ) {.nimcall, gcsafe, raises: [].} =
    let c = cast[ptr CloseFlushCtx](ctx)
    discard c.flushesSeen.fetchAdd(1, moAcquireRelease)
    if not c.closeDone.load(moAcquire):
      discard c.flushesBeforeCloseDone.fetchAdd(1, moAcquireRelease)

  proc closeFlushOnClose(
      ctx: pointer, v: Volume
  ): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
    let c = cast[ptr CloseFlushCtx](ctx)
    let fr = v.flush(sync = true)
    c.closeFlushOk.store(fr.isOk, moRelease)
    c.closeDone.store(true, moRelease)
    ok()

  proc reenterOnDrop(
      ctx: pointer, s: SegmentStore, segId: uint64, totalBytes: uint64
  ) {.nimcall, gcsafe, raises: [].} =
    let c = cast[ptr DropReenterCtx](ctx)
    discard c.dropsSeen.fetchAdd(1, moAcquireRelease)
    if segId == 1'u64:
      let mr = s.writeMeta("after_drop", @[byte(42)], sync = true)
      c.writeMetaOk.store(mr.isOk, moRelease)
      let ar = s.append(3'u64, "from-ondrop", sync = false)
      c.appendOk.store(ar.isOk, moRelease)
      let dr = s.dropSegment(2'u64)
      c.cascadeOk.store(dr.isOk, moRelease)

  proc segBarrierFaultHook(
      op: FsFaultOp, path: string, extra: string, arg: int64
  ): Result[void, CowError] {.gcsafe, raises: [].} =
    let extMode = gSegBarrierMatchExt.load(moAcquire)
    let matched =
      if extMode == 0:
        op == ffSync and path.len >= 4 and path[path.len - 4 .. ^1] == ".dat"
      elif extMode == 1:
        op == ffSync and path.len >= 8 and path[path.len - 8 .. ^1] == ".idx.tmp"
      elif extMode == 2:
        op == ffSync and path.len >= 9 and path[path.len - 9 .. ^1] == ".meta.tmp"
      elif extMode == 3:
        op == ffUnlink and (
          (path.len >= 4 and path[path.len - 4 .. ^1] == ".dat") or
          path.contains(".dat.tomb.")
        )
      else:
        op == ffTruncate and path.len >= 4 and path[path.len - 4 .. ^1] == ".dat"
    if matched and gSegBarrierActive.exchange(false, moAcquireRelease):
      gSegBarrierEntered.store(true, moRelease)
      while not gSegBarrierRelease.load(moAcquire):
        sleep(1)
      if gSegBarrierFailAfter.load(moAcquire):
        return err(cowErr(cowIo, "injected segment barrier sync error"))
    ok()

  proc segBarrierWriter(a: SegBarrierArg) {.thread, gcsafe.} =
    let sr = segmentStoreById(a.storeId)
    if sr.isErr:
      return
    let s = sr.value
    case a.op
    of sboAppendSync:
      let r = s.append(a.segId, "stalled-append-payload", sync = true)
      if r.isOk:
        a.doneOk[].store(true, moRelease)
    of sboSyncSegment:
      let r = s.syncSegment(a.segId)
      if r.isOk:
        a.doneOk[].store(true, moRelease)
    of sboSealIndex:
      var idxPayload = @[byte(1), byte(2), byte(3), byte(4)]
      let r = s.sealIndex(a.segId, idxPayload, sync = true)
      if r.isOk:
        a.doneOk[].store(true, moRelease)
    of sboWriteMeta:
      var metaPayload = @[byte(9), byte(8), byte(7), byte(6)]
      let r = s.writeMeta("manifest", metaPayload, sync = true)
      if r.isOk:
        a.doneOk[].store(true, moRelease)
    of sboDropSegment:
      let r = s.dropSegment(a.segId, syncDir = false)
      if r.isOk:
        a.doneOk[].store(true, moRelease)
    of sboIterRepair:
      let r = s.iterRecords(
        a.segId,
        proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} = true
      )
      if r.isOk:
        a.doneOk[].store(true, moRelease)

  proc segIterReenterWorker(ctx: ptr SegIterRaceCtx) {.thread, gcsafe.} =
    let sr = segmentStoreById(ctx.storeId)
    if sr.isErr:
      return
    let s = sr.value
    discard s.iterRecords(
      1'u64,
      proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} =
        ctx.inCb.store(true, moRelease)
        while not ctx.allowExitCb.load(moAcquire):
          sleep(1)
        # Re-enter writer path (`append`) while concurrent `crash()` / `closeChecked()`
        # is draining `activeIters`: MUST NOT AB-BA deadlock on `writeLock`!
        discard s.append(2'u64, "from-iter-cb")
        ctx.appendDone.store(true, moRelease)
        false
    )

  proc segCrashWorker(storeId: uint32) {.thread, gcsafe.} =
    let sr = segmentStoreById(storeId)
    if sr.isOk:
      discard sr.value.crash()

  proc segCloseWorker(storeId: uint32) {.thread, gcsafe.} =
    let sr = segmentStoreById(storeId)
    if sr.isOk:
      discard sr.value.closeChecked()

  proc syncBarrierWriter(a: SyncBarrierArg) {.thread, gcsafe.} =
    let vr = volumeById(a.volId)
    if vr.isErr:
      return
    let v = vr.value
    if a.doLink:
      let r = v.link(a.linkHandle, "k2")
      if r.isOk:
        a.doneOk[].store(true, moRelease)
    elif a.doFlush:
      let r = v.flush(sync = true)
      if r.isOk:
        a.doneOk[].store(true, moRelease)
    else:
      let r = v.put("k3", "v3")
      if r.isOk:
        a.doneOk[].store(true, moRelease)

  proc syncBarrierCloser(volId: uint32) {.thread, gcsafe.} =
    let vr = volumeById(volId)
    if vr.isOk:
      vr.value.close()

  proc orderOnWrite(
      ctx: pointer, v: Volume, ev: VolumeWriteEvent
  ): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
    let c = cast[ptr CloseHookOrderCtx](ctx)
    if c.closeSeen.load(moAcquire):
      c.sawWriteAfterClose.store(true, moRelease)
    discard c.writesSeen.fetchAdd(1, moRelaxed)
    ok()

  proc orderOnFlush(
      ctx: pointer, v: Volume, ev: VolumeFlushEvent
  ) {.nimcall, gcsafe, raises: [].} =
    let c = cast[ptr CloseHookOrderCtx](ctx)
    if c.closeSeen.load(moAcquire):
      c.sawFlushAfterClose.store(true, moRelease)
    discard c.flushesSeen.fetchAdd(1, moRelaxed)

  proc orderOnClose(
      ctx: pointer, v: Volume
  ): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
    cast[ptr CloseHookOrderCtx](ctx).closeSeen.store(true, moRelease)
    ok()

  suite "nim-cow lock-split concurrency under stalled fsync":
    test "readers complete without blocking while writer is stalled inside ffSync":
      let dir1 = getTempDir() / ("nim_cow_locksplit_flush_" & $getCurrentProcessId())
      let dir2 = getTempDir() / ("nim_cow_locksplit_sow_" & $getCurrentProcessId())
      if dirExists(dir1): removeDir(dir1)
      if dirExists(dir2): removeDir(dir2)
      defer:
        gBarrierRelease.store(true, moRelease)
        gBarrierActive.store(false, moRelease)
        resetHooks()
        if dirExists(dir1): removeDir(dir1)
        if dirExists(dir2): removeDir(dir2)

      # Part A: buffered flush(sync = true) paused in ffSync MUST NOT block pure readers
      block:
        let v = openVolume(dir1).get()
        defer: v.close()
        discard v.put("k1", "v1").get()
        discard v.flush(sync = true).get()
        discard v.put("k2", "v2").get()

        gBarrierEntered.store(false, moRelease)
        gBarrierRelease.store(false, moRelease)
        gBarrierActive.store(true, moRelease)
        setFsFaultHook(barrierFaultHook)

        var doneOk: Atomic[bool]
        doneOk.store(false, moRelease)
        var thr: Thread[SyncBarrierArg]
        var joined = false
        createThread(thr, syncBarrierWriter, SyncBarrierArg(
          volId: v.id, doFlush: true, doneOk: addr doneOk
        ))
        defer:
          gBarrierRelease.store(true, moRelease)
          if not joined:
            joined = true
            joinThread(thr)
          setFsFaultHook(nil)

        while not gBarrierEntered.load(moAcquire):
          sleep(1)

        # Writer is now parked inside osSync("wal.cow"): every pure reader completes immediately!
        check v.readString("k1").get() == "v1"
        check v.readString("k2").get() == "v2"
        check v.exists("k1")
        check v.stat("k1").get().size == 2'u64
        let snap = v.snapshot().get()
        check v.readString(v.lookupAt(snap, "k1").get()).get() == "v1"
        v.releaseSnapshot(snap).get()
        let cur = v.openCursor().get()
        check cur.valid() and cur.key() == "k1"
        cur.close()
        check v.stats().liveKeys == 2

        gBarrierRelease.store(true, moRelease)
        joined = true
        joinThread(thr)
        setFsFaultHook(nil)
        check doneOk.load(moAcquire)
        check v.stats().pendingOps == 0

      # Part B: syncOnWrite = true put paused in ffSync MUST NOT block pure readers
      # AND MUST NOT expose the uncommitted key before fsync finishes (WAL-before-RAM)!
      block:
        let v2 = openVolume(dir2, syncOnWrite = true).get()
        defer: v2.close()
        discard v2.put("seed", "ok").get()

        gBarrierEntered.store(false, moRelease)
        gBarrierRelease.store(false, moRelease)
        gBarrierActive.store(true, moRelease)
        setFsFaultHook(barrierFaultHook)

        var doneOk: Atomic[bool]
        doneOk.store(false, moRelease)
        var thr: Thread[SyncBarrierArg]
        var joined = false
        createThread(thr, syncBarrierWriter, SyncBarrierArg(
          volId: v2.id, doFlush: false, doneOk: addr doneOk
        ))
        defer:
          gBarrierRelease.store(true, moRelease)
          if not joined:
            joined = true
            joinThread(thr)
          setFsFaultHook(nil)

        while not gBarrierEntered.load(moAcquire):
          sleep(1)

        check v2.readString("seed").get() == "ok"
        check not v2.exists("k3")
        check v2.stats().liveKeys == 1

        gBarrierRelease.store(true, moRelease)
        joined = true
        joinThread(thr)
        setFsFaultHook(nil)
        check doneOk.load(moAcquire)
        check v2.readString("k3").get() == "v3"
        check v2.stats().pendingOps == 0

    test "link() of snapshot-only BlockRef under syncOnWrite survives concurrent releaseSnapshot during ffSync":
      let dir = getTempDir() / ("nim_cow_link_snap_race_" & $getCurrentProcessId())
      if dirExists(dir): removeDir(dir)
      defer:
        gBarrierRelease.store(true, moRelease)
        gBarrierActive.store(false, moRelease)
        resetHooks()
        if dirExists(dir): removeDir(dir)

      block:
        let v = openVolume(dir, syncOnWrite = true).get()
        defer: v.close()
        discard v.put("k1", "snap-only-payload").get()
        let snap = v.snapshot().get()
        let h = v.lookupAt(snap, "k1").get()
        discard v.del("k1").get() # h is now owned solely by snap!

        gBarrierEntered.store(false, moRelease)
        gBarrierRelease.store(false, moRelease)
        gBarrierActive.store(true, moRelease)
        setFsFaultHook(barrierFaultHook)

        var doneOk: Atomic[bool]
        doneOk.store(false, moRelease)
        var thr: Thread[SyncBarrierArg]
        var joined = false
        createThread(thr, syncBarrierWriter, SyncBarrierArg(
          volId: v.id, doLink: true, linkHandle: h, doneOk: addr doneOk
        ))
        defer:
          gBarrierRelease.store(true, moRelease)
          if not joined:
            joined = true
            joinThread(thr)
          setFsFaultHook(nil)

        while not gBarrierEntered.load(moAcquire):
          sleep(1)

        # Release the sole snapshot owner while link() is blocked inside unlocked osSync!
        v.releaseSnapshot(snap).get()

        gBarrierRelease.store(true, moRelease)
        joined = true
        joinThread(thr)
        setFsFaultHook(nil)

        check doneOk.load(moAcquire)
        check v.readString("k2").get() == "snap-only-payload"
        check v.stats().liveBlocks == 1

      let vReopen = openVolume(dir).get()
      defer: vReopen.close()
      check vReopen.readString("k2").get() == "snap-only-payload"

    test "close(flushFirst = false) synchronizes on writeLock so in-flight syncOnWrite hooks run before onClose":
      let dir = getTempDir() / ("nim_cow_close_sync_race_" & $getCurrentProcessId())
      if dirExists(dir): removeDir(dir)
      defer:
        gBarrierRelease.store(true, moRelease)
        gBarrierActive.store(false, moRelease)
        resetHooks()
        if dirExists(dir): removeDir(dir)

      var hctx: CloseHookOrderCtx
      let v = openVolume(
        dir,
        syncOnWrite = true,
        hooks = VolumeHooks(
          ctx: addr hctx,
          onWrite: orderOnWrite,
          onFlush: orderOnFlush,
          onClose: orderOnClose,
        ),
      ).get()

      gBarrierEntered.store(false, moRelease)
      gBarrierRelease.store(false, moRelease)
      gBarrierActive.store(true, moRelease)
      setFsFaultHook(barrierFaultHook)

      var doneOk: Atomic[bool]
      doneOk.store(false, moRelease)
      var writerThr: Thread[SyncBarrierArg]
      var closerThr: Thread[uint32]
      var wJoined = false
      var cJoined = false
      createThread(writerThr, syncBarrierWriter, SyncBarrierArg(
        volId: v.id, doFlush: false, doneOk: addr doneOk
      ))
      defer:
        gBarrierRelease.store(true, moRelease)
        if not wJoined:
          wJoined = true
          joinThread(writerThr)
        if not cJoined:
          cJoined = true
          joinThread(closerThr)
        setFsFaultHook(nil)

      while not gBarrierEntered.load(moAcquire):
        sleep(1)

      createThread(closerThr, syncBarrierCloser, v.id)
      sleep(20)
      # Closer MUST NOT fire onClose while writer is still finishing its unlocked sync!
      check not hctx.closeSeen.load(moAcquire)

      gBarrierRelease.store(true, moRelease)
      wJoined = true
      joinThread(writerThr)
      cJoined = true
      joinThread(closerThr)
      setFsFaultHook(nil)

      check doneOk.load(moAcquire)
      check hctx.writesSeen.load(moAcquire) == 1
      check hctx.flushesSeen.load(moAcquire) == 1
      check hctx.closeSeen.load(moAcquire)
      check not hctx.sawWriteAfterClose.load(moAcquire)
      check not hctx.sawFlushAfterClose.load(moAcquire)

    test "maxBytes > 0 unlocks readers, keys, scanRange, and countRange during stalled syncOnWrite ffSync":
      let dir = getTempDir() / ("nim_cow_maxbytes_unlock_" & $getCurrentProcessId())
      if dirExists(dir): removeDir(dir)
      defer:
        gBarrierRelease.store(true, moRelease)
        gBarrierActive.store(false, moRelease)
        resetHooks()
        if dirExists(dir): removeDir(dir)

      # Generous quota (64 KiB) so single-op syncOnWrite unlocks stateLock across ffSync!
      let v = openVolume(dir, maxBytes = 65536'u64, syncOnWrite = true).get()
      defer: v.close()
      discard v.put("seed", "initial-value").get()

      gBarrierEntered.store(false, moRelease)
      gBarrierRelease.store(false, moRelease)
      gBarrierActive.store(true, moRelease)
      setFsFaultHook(barrierFaultHook)

      var doneOk: Atomic[bool]
      doneOk.store(false, moRelease)
      var writerThr: Thread[SyncBarrierArg]
      var joined = false
      createThread(writerThr, syncBarrierWriter, SyncBarrierArg(
        volId: v.id, doFlush: false, doneOk: addr doneOk
      ))
      defer:
        gBarrierRelease.store(true, moRelease)
        if not joined:
          joined = true
          joinThread(writerThr)
        setFsFaultHook(nil)

      while not gBarrierEntered.load(moAcquire):
        sleep(1)

      # While writer is stalled inside ffSync with maxBytes > 0, ALL read & scan
      # operations MUST complete immediately without blocking!
      check v.readString("seed").get() == "initial-value"
      check v.keys() == @["seed"]
      check v.scanRange("a", "z").get().len == 1
      check v.countRange("a", "z").get() == 1
      check v.stats().liveKeys == 1

      gBarrierRelease.store(true, moRelease)
      joined = true
      joinThread(writerThr)
      setFsFaultHook(nil)

      check doneOk.load(moAcquire)
      check v.readString("k3").get() == "v3"
      check v.keys() == @["k3", "seed"]

    test "SegmentStore readers complete unblocked during stalled append/syncSegment/sealIndex/writeMeta ffSync":
      let dir = getTempDir() / ("nim_cow_seg_locksplit_" & $getCurrentProcessId())
      if dirExists(dir): removeDir(dir)
      defer:
        gSegBarrierRelease.store(true, moRelease)
        gSegBarrierActive.store(false, moRelease)
        gSegBarrierFailAfter.store(false, moRelease)
        resetHooks()
        if dirExists(dir): removeDir(dir)

      let s = openSegmentStore(dir).get()
      defer: s.close()
      let loc1 = s.append(1'u64, "sealed-rec-payload", sync = true).get()
      s.sealIndex(1'u64, @[byte(10), byte(20), byte(30), byte(40)], sync = true).get()
      s.writeMeta("m1", @[byte(77), byte(88)], sync = true).get()
      let loc2 = s.append(2'u64, "live-seg-seed", sync = false).get()

      template verifyReadersUnblocked(opKind: SegBarrierOp, targetSeg: uint64, extMode: int) =
        block:
          let preSeg2Bytes = s.segmentDataBytes(2'u64)
          gSegBarrierMatchExt.store(extMode, moRelease)
          gSegBarrierFailAfter.store(false, moRelease)
          gSegBarrierEntered.store(false, moRelease)
          gSegBarrierRelease.store(false, moRelease)
          gSegBarrierActive.store(true, moRelease)
          setFsFaultHook(segBarrierFaultHook)

          var doneOk: Atomic[bool]
          doneOk.store(false, moRelease)
          var thr: Thread[SegBarrierArg]
          var joined = false
          createThread(thr, segBarrierWriter, SegBarrierArg(
            storeId: s.id, op: opKind, segId: targetSeg, doneOk: addr doneOk
          ))
          defer:
            gSegBarrierRelease.store(true, moRelease)
            if not joined:
              joined = true
              joinThread(thr)
            setFsFaultHook(nil)

          while not gSegBarrierEntered.load(moAcquire):
            sleep(1)

          # While writer is parked inside ffSync, EVERY read/metadata/index/stat
          # operation MUST complete immediately without stalling!
          check s.readString(loc1).get() == "sealed-rec-payload"
          check s.readString(loc2).get() == "live-seg-seed"
          check s.readIndex(1'u64).get() == @[byte(10), byte(20), byte(30), byte(40)]
          check s.preadIndexBody(1'u64, 1'i64, 2).get() == @[byte(20), byte(30)]
          check s.hasMeta("m1")
          check s.readMeta("m1").get() == @[byte(77), byte(88)]
          check s.hasIndex(1'u64)
          check s.listSegments().len >= 2
          check s.totalBytes() > 0'u64
          if opKind == sboAppendSync:
            # Uncommitted append MUST NOT bump segmentDataBytes before fsync completes!
            check s.segmentDataBytes(2'u64) == preSeg2Bytes

          gSegBarrierRelease.store(true, moRelease)
          joined = true
          joinThread(thr)
          setFsFaultHook(nil)
          check doneOk.load(moAcquire)

      # 1. append(sync = true) stalled on .dat ffSync
      verifyReadersUnblocked(sboAppendSync, 2'u64, 0)
      # 2. syncSegment() stalled on .dat ffSync
      discard s.append(2'u64, "unsynced-rec", sync = false).get()
      verifyReadersUnblocked(sboSyncSegment, 2'u64, 0)
      # 3. sealIndex() stalled on .idx.tmp ffSync
      verifyReadersUnblocked(sboSealIndex, 2'u64, 1)
      # 4. writeMeta() stalled on .meta.tmp ffSync
      verifyReadersUnblocked(sboWriteMeta, 0'u64, 2)
      check s.readMeta("manifest").get() == @[byte(9), byte(8), byte(7), byte(6)]
      # 5. dropSegment() stalled on .dat / tombstone ffUnlink (readers on seg 1 & 2 stay unblocked!)
      discard s.append(3'u64, "victim-to-drop", sync = false).get()
      verifyReadersUnblocked(sboDropSegment, 3'u64, 3)
      check not (3'u64 in s.listSegments())
      # 6. iterRecords() tail repair stalled on .dat ffTruncate (POSIX runs ftruncate unlocked!)
      when not defined(windows):
        discard s.append(4'u64, "repair-target", sync = true).get()
        s.crash(corruptTail = true, corruptSegId = 4'u64).get()
        verifyReadersUnblocked(sboIterRepair, 4'u64, 4)
        check s.append(4'u64, "after-repair", sync = true).isOk

    test "SegmentStore verifyExternalChanges=true read of repaired segment succeeds during stalled and failed ffTruncate":
      when not defined(windows):
        let dir = getTempDir() / ("nim_cow_seg_verext_trunc_" & $getCurrentProcessId())
        if dirExists(dir): removeDir(dir)
        defer:
          gSegBarrierRelease.store(true, moRelease)
          gSegBarrierActive.store(false, moRelease)
          gSegBarrierFailAfter.store(false, moRelease)
          resetHooks()
          if dirExists(dir): removeDir(dir)

        let s = openSegmentStore(dir, verifyExternalChanges = true).get()
        defer: s.close()
        let loc4 = s.append(4'u64, "valid-prefix-payload", sync = true).get()
        s.crash(corruptTail = true, corruptSegId = 4'u64).get()

        # Case 1: Fail ffTruncate after stalling — reading loc4 DURING the stall AND
        # AFTER ffTruncate fails must both succeed (no spurious cowCorrupt!).
        gSegBarrierMatchExt.store(4, moRelease)
        gSegBarrierFailAfter.store(true, moRelease)
        gSegBarrierEntered.store(false, moRelease)
        gSegBarrierRelease.store(false, moRelease)
        gSegBarrierActive.store(true, moRelease)
        setFsFaultHook(segBarrierFaultHook)

        var doneOk: Atomic[bool]
        doneOk.store(false, moRelease)
        var thr: Thread[SegBarrierArg]
        var joined = false
        createThread(thr, segBarrierWriter, SegBarrierArg(
          storeId: s.id, op: sboIterRepair, segId: 4'u64, doneOk: addr doneOk
        ))
        defer:
          gSegBarrierRelease.store(true, moRelease)
          if not joined:
            joined = true
            joinThread(thr)
          setFsFaultHook(nil)

        while not gSegBarrierEntered.load(moAcquire):
          sleep(1)

        # The repair drops committed bytes, so it publishes the next
        # `tailTruncCount` before it touches the file. The incarnation stays,
        # so the locator of the surviving record still reads it (never
        # `cowCorrupt`), and so does a wildcard locator.
        let anyInc4 = SegmentLoc(segId: loc4.segId, offset: loc4.offset, len: loc4.len)
        check s.readString(loc4).get() == "valid-prefix-payload"
        check s.readString(anyInc4).get() == "valid-prefix-payload"

        gSegBarrierRelease.store(true, moRelease)
        joined = true
        joinThread(thr)
        setFsFaultHook(nil)
        gSegBarrierFailAfter.store(false, moRelease)
        check not doneOk.load(moAcquire) # ffTruncate failed cleanly

        # Reading after failed ffTruncate must STILL succeed (tracked size restored!).
        check s.readString(loc4).get() == "valid-prefix-payload"
        check s.readString(anyInc4).get() == "valid-prefix-payload"

        # Retry iterRecords cleanly -> truncates torn tail & unpoisons segment 4!
        let rec = s.iterRecords(
          4'u64,
          proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} = true
        ).get()
        check rec.count == 1 and rec.truncatedTail
        check s.readString(loc4).get() == "valid-prefix-payload"
        check s.readString(anyInc4).get() == "valid-prefix-payload"
        let post = s.append(4'u64, "post-repair", sync = true).get()
        check post.incarnation == loc4.incarnation
        check post.tailTruncCount > loc4.tailTruncCount

    test "SegmentStore verifyExternalChanges=true read succeeds during live stalled append(sync=true) and after rollback":
      let dir = getTempDir() / ("nim_cow_seg_verext_race_" & $getCurrentProcessId())
      if dirExists(dir): removeDir(dir)
      defer:
        gSegBarrierRelease.store(true, moRelease)
        gSegBarrierActive.store(false, moRelease)
        gSegBarrierFailAfter.store(false, moRelease)
        resetHooks()
        if dirExists(dir): removeDir(dir)

      let s = openSegmentStore(dir, verifyExternalChanges = true).get()
      defer: s.close()
      let locSeed = s.append(1'u64, "verify-ext-seed", sync = true).get()

      # Part A: concurrent verifyExternalChanges=true read while append(sync=true)
      # has grown .dat on disk and is parked inside ffSync -> MUST NOT report cowCorrupt!
      block:
        gSegBarrierMatchExt.store(0, moRelease)
        gSegBarrierFailAfter.store(false, moRelease)
        gSegBarrierEntered.store(false, moRelease)
        gSegBarrierRelease.store(false, moRelease)
        gSegBarrierActive.store(true, moRelease)
        setFsFaultHook(segBarrierFaultHook)

        var doneOk: Atomic[bool]
        doneOk.store(false, moRelease)
        var thr: Thread[SegBarrierArg]
        var joined = false
        createThread(thr, segBarrierWriter, SegBarrierArg(
          storeId: s.id, op: sboAppendSync, segId: 1'u64, doneOk: addr doneOk
        ))
        defer:
          gSegBarrierRelease.store(true, moRelease)
          if not joined:
            joined = true
            joinThread(thr)
          setFsFaultHook(nil)

        while not gSegBarrierEntered.load(moAcquire):
          sleep(1)

        check s.readString(locSeed).get() == "verify-ext-seed"

        gSegBarrierRelease.store(true, moRelease)
        joined = true
        joinThread(thr)
        setFsFaultHook(nil)
        check doneOk.load(moAcquire)

      # Part B: append(sync=true) fails on ffSync -> rolls back + poisons seg 1;
      # concurrent read during stalled ffSync STILL succeeds cleanly without false cowCorrupt!
      block:
        gSegBarrierMatchExt.store(0, moRelease)
        gSegBarrierFailAfter.store(true, moRelease)
        gSegBarrierEntered.store(false, moRelease)
        gSegBarrierRelease.store(false, moRelease)
        gSegBarrierActive.store(true, moRelease)
        setFsFaultHook(segBarrierFaultHook)

        var doneOk: Atomic[bool]
        doneOk.store(false, moRelease)
        var thr: Thread[SegBarrierArg]
        var joined = false
        createThread(thr, segBarrierWriter, SegBarrierArg(
          storeId: s.id, op: sboAppendSync, segId: 1'u64, doneOk: addr doneOk
        ))
        defer:
          gSegBarrierRelease.store(true, moRelease)
          if not joined:
            joined = true
            joinThread(thr)
          setFsFaultHook(nil)

        while not gSegBarrierEntered.load(moAcquire):
          sleep(1)

        check s.readString(locSeed).get() == "verify-ext-seed"

        gSegBarrierRelease.store(true, moRelease)
        joined = true
        joinThread(thr)
        setFsFaultHook(nil)
        check not doneOk.load(moAcquire)
        # Segment 1 is poisoned after fsync failure, while existing committed record
        # remains intact on disk at its rolled-back size.
        check s.readString(locSeed).get() == "verify-ext-seed"

    test "SegmentStore crash() and closeChecked() racing with iterRecords callback calling append() never deadlock":
      let dir = getTempDir() / ("nim_cow_seg_iter_abba_" & $getCurrentProcessId())
      if dirExists(dir): removeDir(dir)
      defer:
        if dirExists(dir): removeDir(dir)

      # Case 1: crash() waiting on activeIters while iterRecords callback calls append()
      block:
        let s = openSegmentStore(dir, deleteData = true).get()
        defer: s.close()
        discard s.append(1'u64, "rec1", sync = true).get()

        var ctx = SegIterRaceCtx(storeId: s.id)
        ctx.inCb.store(false, moRelease)
        ctx.allowExitCb.store(false, moRelease)
        ctx.appendDone.store(false, moRelease)

        var iterThr: Thread[ptr SegIterRaceCtx]
        var crashThr: Thread[uint32]
        var iterStarted = false
        var crashStarted = false
        defer:
          ctx.allowExitCb.store(true, moRelease)
          if iterStarted:
            joinThread(iterThr)
          if crashStarted:
            joinThread(crashThr)
        createThread(iterThr, segIterReenterWorker, addr ctx)
        iterStarted = true
        while not ctx.inCb.load(moAcquire):
          sleep(1)
        createThread(crashThr, segCrashWorker, s.id)
        crashStarted = true
        sleep(20)
        ctx.allowExitCb.store(true, moRelease)
        joinThread(iterThr)
        iterStarted = false
        joinThread(crashThr)
        crashStarted = false
        check ctx.appendDone.load(moAcquire)

      # Case 2: closeChecked() waiting on activeIters while iterRecords callback calls append()
      block:
        let s = openSegmentStore(dir, deleteData = true).get()
        discard s.append(1'u64, "rec1", sync = true).get()

        var ctx = SegIterRaceCtx(storeId: s.id)
        ctx.inCb.store(false, moRelease)
        ctx.allowExitCb.store(false, moRelease)
        ctx.appendDone.store(false, moRelease)

        var iterThr: Thread[ptr SegIterRaceCtx]
        var closeThr: Thread[uint32]
        var iterStarted = false
        var closeStarted = false
        defer:
          ctx.allowExitCb.store(true, moRelease)
          if iterStarted:
            joinThread(iterThr)
          if closeStarted:
            joinThread(closeThr)
        createThread(iterThr, segIterReenterWorker, addr ctx)
        iterStarted = true
        while not ctx.inCb.load(moAcquire):
          sleep(1)
        createThread(closeThr, segCloseWorker, s.id)
        closeStarted = true
        sleep(20)
        ctx.allowExitCb.store(true, moRelease)
        joinThread(iterThr)
        iterStarted = false
        joinThread(closeThr)
        closeStarted = false
        check ctx.appendDone.load(moAcquire)

    test "Volume group commit coalesces 8 concurrent writers (put, del, commit, VolumeTx, flush) into 1 combined ffSync":
      let dir = getTempDir() / ("nim_cow_gc_coalesce_" & $getCurrentProcessId())
      if dirExists(dir): removeDir(dir)
      defer:
        gBarrierRelease.store(true, moRelease)
        gBarrierActive.store(false, moRelease)
        gGcFailOnSyncNum.store(0, moRelease)
        resetHooks()
        if dirExists(dir): removeDir(dir)

      block:
        let v = openVolume(dir, syncOnWrite = true).get()
        defer: v.close()
        discard v.put("del_me", "to-delete").get()
        discard v.put("tx_src", "tx-ok").get()
        let baseSeq = v.stats().durableFrameSeq

        gGcSyncCount.store(0, moRelease)
        gGcFailOnSyncNum.store(0, moRelease)
        gBarrierEntered.store(false, moRelease)
        gBarrierRelease.store(false, moRelease)
        gBarrierActive.store(true, moRelease)
        setFsFaultHook(barrierFaultHook)

        var leadOk: Atomic[bool]
        leadOk.store(false, moRelease)
        var leadThr: Thread[GcWorkerArg]
        var joinedLead = false
        createThread(leadThr, gcWorker, GcWorkerArg(
          volId: v.id, op: gwoPut, idx: 0, okFlag: addr leadOk
        ))

        var peerOk: array[8, Atomic[bool]]
        var delExist0, delExist1: Atomic[bool]
        var flushSeqOut: Atomic[uint64]
        var peers: array[8, Thread[GcWorkerArg]]
        var peersStarted = false
        defer:
          gBarrierRelease.store(true, moRelease)
          if not joinedLead:
            joinedLead = true
            joinThread(leadThr)
          if peersStarted:
            for i in 0 ..< 8:
              joinThread(peers[i])
          setFsFaultHook(nil)

        while not gBarrierEntered.load(moAcquire):
          sleep(1)

        # Leader 0 is stalled inside ffSync #1. Enqueue 8 diverse writers concurrently!
        for i in 0 ..< 8:
          peerOk[i].store(false, moRelease)
        delExist0.store(false, moRelease)
        delExist1.store(true, moRelease)
        flushSeqOut.store(0'u64, moRelease)
        createThread(peers[0], gcWorker, GcWorkerArg(volId: v.id, op: gwoPut, idx: 1, okFlag: addr peerOk[0]))
        createThread(peers[1], gcWorker, GcWorkerArg(volId: v.id, op: gwoPut, idx: 2, okFlag: addr peerOk[1]))
        createThread(peers[2], gcWorker, GcWorkerArg(volId: v.id, op: gwoPut, idx: 3, okFlag: addr peerOk[2]))
        createThread(peers[3], gcWorker, GcWorkerArg(volId: v.id, op: gwoDel, idx: 0, okFlag: addr peerOk[3], delExisted: addr delExist0))
        createThread(peers[4], gcWorker, GcWorkerArg(volId: v.id, op: gwoDel, idx: 1, okFlag: addr peerOk[4], delExisted: addr delExist1))
        createThread(peers[5], gcWorker, GcWorkerArg(volId: v.id, op: gwoBatch, idx: 5, okFlag: addr peerOk[5]))
        createThread(peers[6], gcWorker, GcWorkerArg(volId: v.id, op: gwoTxDisjoint, idx: 6, okFlag: addr peerOk[6]))
        createThread(peers[7], gcWorker, GcWorkerArg(volId: v.id, op: gwoFlush, idx: 7, okFlag: addr peerOk[7], flushSeq: addr flushSeqOut))
        peersStarted = true

        # Deterministically wait until all 8 peers are actually queued in gcHead!
        while v.groupCommitQueueLen() < 8:
          sleep(1)

        gBarrierRelease.store(true, moRelease)
        joinedLead = true
        joinThread(leadThr)
        for i in 0 ..< 8:
          joinThread(peers[i])
        peersStarted = false
        setFsFaultHook(nil)

        check leadOk.load(moAcquire)
        for i in 0 ..< 8:
          check peerOk[i].load(moAcquire)
        check delExist0.load(moAcquire) == true
        check delExist1.load(moAcquire) == false
        # 1 ffSync for Leader 0 + 1 SINGLE combined ffSync for all 8 queued peers!
        check gGcSyncCount.load(moAcquire) == 2
        check v.stats().durableFrameSeq == baseSeq + 2'u64
        check flushSeqOut.load(moAcquire) == baseSeq + 2'u64
        check v.stats().liveSnapshots == 0
        check not v.exists("del_me")
        check v.readString("gc_k_0").get() == "gc_v_0"
        check v.readString("gc_k_1").get() == "gc_v_1"
        check v.readString("gc_k_2").get() == "gc_v_2"
        check v.readString("gc_k_3").get() == "gc_v_3"
        check v.readString("gc_b1").get() == "vb1"
        check v.readString("gc_b2").get() == "vb1"
        check v.readString("gc_tx_key").get() == "tx-committed"

      # Reopen from disk to prove the single coalesced WAL frame replays cleanly!
      let v2 = openVolume(dir).get()
      defer: v2.close()
      check not v2.exists("del_me")
      check v2.readString("gc_k_0").get() == "gc_v_0"
      check v2.readString("gc_k_1").get() == "gc_v_1"
      check v2.readString("gc_k_2").get() == "gc_v_2"
      check v2.readString("gc_k_3").get() == "gc_v_3"
      check v2.readString("gc_b1").get() == "vb1"
      check v2.readString("gc_b2").get() == "vb1"
      check v2.readString("gc_tx_key").get() == "tx-committed"

    test "Volume group commit fsyncgate failure poisons WAL and leaves zero ghost writes across all waiting writers":
      let dir = getTempDir() / ("nim_cow_gc_fsyncgate_" & $getCurrentProcessId())
      if dirExists(dir): removeDir(dir)
      defer:
        gBarrierRelease.store(true, moRelease)
        gBarrierActive.store(false, moRelease)
        gGcFailOnSyncNum.store(0, moRelease)
        resetHooks()
        if dirExists(dir): removeDir(dir)

      block:
        let v = openVolume(dir, syncOnWrite = true).get()
        defer: v.close()
        discard v.put("keep", "intact").get()

        gGcSyncCount.store(0, moRelease)
        gGcFailOnSyncNum.store(2, moRelease) # Fail the combined group's ffSync #2!
        gBarrierEntered.store(false, moRelease)
        gBarrierRelease.store(false, moRelease)
        gBarrierActive.store(true, moRelease)
        setFsFaultHook(barrierFaultHook)

        var leadOk: Atomic[bool]
        leadOk.store(false, moRelease)
        var leadThr: Thread[GcWorkerArg]
        var joinedLead = false
        var pOk: array[4, Atomic[bool]]
        var pErr: array[4, Atomic[int]]
        var peers: array[4, Thread[GcWorkerArg]]
        var peersStarted = false
        createThread(leadThr, gcWorker, GcWorkerArg(
          volId: v.id, op: gwoPut, idx: 0, okFlag: addr leadOk
        ))
        defer:
          gBarrierRelease.store(true, moRelease)
          if not joinedLead:
            joinedLead = true
            joinThread(leadThr)
          if peersStarted:
            for i in 0 ..< 4:
              joinThread(peers[i])
          setFsFaultHook(nil)
          gGcFailOnSyncNum.store(0, moRelease)

        while not gBarrierEntered.load(moAcquire):
          sleep(1)

        for i in 0 ..< 4:
          pOk[i].store(false, moRelease)
          pErr[i].store(-1, moRelease)
        createThread(peers[0], gcWorker, GcWorkerArg(volId: v.id, op: gwoPut, idx: 11, okFlag: addr pOk[0], errKind: addr pErr[0]))
        createThread(peers[1], gcWorker, GcWorkerArg(volId: v.id, op: gwoPut, idx: 12, okFlag: addr pOk[1], errKind: addr pErr[1]))
        createThread(peers[2], gcWorker, GcWorkerArg(volId: v.id, op: gwoBatch, idx: 13, okFlag: addr pOk[2], errKind: addr pErr[2]))
        createThread(peers[3], gcWorker, GcWorkerArg(volId: v.id, op: gwoFlush, idx: 14, okFlag: addr pOk[3], errKind: addr pErr[3]))
        peersStarted = true
        while v.groupCommitQueueLen() < 4:
          sleep(1)

        gBarrierRelease.store(true, moRelease)
        joinedLead = true
        joinThread(leadThr)
        for i in 0 ..< 4:
          joinThread(peers[i])
        peersStarted = false
        setFsFaultHook(nil)
        gGcFailOnSyncNum.store(0, moRelease)

        check leadOk.load(moAcquire)
        for i in 0 ..< 4:
          check not pOk[i].load(moAcquire)
          check pErr[i].load(moAcquire) == ord(cowIo)
        check v.stats().walPoisoned
        check v.readString("keep").get() == "intact"
        check v.readString("gc_k_0").get() == "gc_v_0"
        check not v.exists("gc_k_11")
        check not v.exists("gc_k_12")
        check not v.exists("gc_b1")
        check not v.exists("gc_b2")

      let vReopen = openVolume(dir).get()
      defer: vReopen.close()
      check vReopen.readString("keep").get() == "intact"
      check vReopen.readString("gc_k_0").get() == "gc_v_0"
      check not vReopen.exists("gc_k_11")
      check not vReopen.exists("gc_b1")

    test "Volume group commit isolates intra-group maxKeys cowFull and VolumeTx cowVersionMismatch without aborting peers":
      let dir = getTempDir() / ("nim_cow_gc_isolate_" & $getCurrentProcessId())
      if dirExists(dir): removeDir(dir)
      defer:
        gBarrierRelease.store(true, moRelease)
        gBarrierActive.store(false, moRelease)
        gGcFailOnSyncNum.store(0, moRelease)
        resetHooks()
        if dirExists(dir): removeDir(dir)

      let v = openVolume(dir, maxKeys = 3'u64, syncOnWrite = true).get()
      defer: v.close()
      discard v.put("shared", "v1").get() # 1 / 3 keys

      gGcSyncCount.store(0, moRelease)
      gGcFailOnSyncNum.store(0, moRelease)
      gBarrierEntered.store(false, moRelease)
      gBarrierRelease.store(false, moRelease)
      gBarrierActive.store(true, moRelease)
      setFsFaultHook(barrierFaultHook)

      # Leader 0 inserts key 2 / 3 ("gc_k_0") and stalls in ffSync #1.
      var leadOk: Atomic[bool]
      leadOk.store(false, moRelease)
      var leadThr: Thread[GcWorkerArg]
      var joinedLead = false
      var pOk: array[4, Atomic[bool]]
      var pErr: array[4, Atomic[int]]
      var peers: array[4, Thread[GcWorkerArg]]
      var peersStarted = false
      createThread(leadThr, gcWorker, GcWorkerArg(volId: v.id, op: gwoPut, idx: 0, okFlag: addr leadOk))
      defer:
        gBarrierRelease.store(true, moRelease)
        if not joinedLead:
          joinedLead = true
          joinThread(leadThr)
        if peersStarted:
          for i in 0 ..< 4:
            joinThread(peers[i])
        setFsFaultHook(nil)

      while not gBarrierEntered.load(moAcquire):
        sleep(1)

      # Queue 4 peers (all VolumeTxs created & committed thread-locally!):
      # - 2 new-key puts ("gc_k_1", "gc_k_2"): exactly 1 fills slot 3/3, 1 gets cowFull!
      # - 2 conflicting VolumeTxs on "shared": exactly 1 commits, 1 gets cowVersionMismatch!
      for i in 0 ..< 4:
        pOk[i].store(false, moRelease)
        pErr[i].store(-1, moRelease)
      createThread(peers[0], gcWorker, GcWorkerArg(volId: v.id, op: gwoPut, idx: 1, okFlag: addr pOk[0], errKind: addr pErr[0]))
      createThread(peers[1], gcWorker, GcWorkerArg(volId: v.id, op: gwoPut, idx: 2, okFlag: addr pOk[1], errKind: addr pErr[1]))
      createThread(peers[2], gcWorker, GcWorkerArg(volId: v.id, op: gwoTxConflict, idx: 1, okFlag: addr pOk[2], errKind: addr pErr[2]))
      createThread(peers[3], gcWorker, GcWorkerArg(volId: v.id, op: gwoTxConflict, idx: 2, okFlag: addr pOk[3], errKind: addr pErr[3]))
      peersStarted = true
      while v.groupCommitQueueLen() < 4:
        sleep(1)

      gBarrierRelease.store(true, moRelease)
      joinedLead = true
      joinThread(leadThr)
      for i in 0 ..< 4:
        joinThread(peers[i])
      peersStarted = false
      setFsFaultHook(nil)

      check leadOk.load(moAcquire)
      check gGcSyncCount.load(moAcquire) == 2
      let putOkCount = (if pOk[0].load(moAcquire): 1 else: 0) + (if pOk[1].load(moAcquire): 1 else: 0)
      let putFullCount = (if pErr[0].load(moAcquire) == ord(cowFull): 1 else: 0) +
                         (if pErr[1].load(moAcquire) == ord(cowFull): 1 else: 0)
      check putOkCount == 1
      check putFullCount == 1

      let txOkCount = (if pOk[2].load(moAcquire): 1 else: 0) + (if pOk[3].load(moAcquire): 1 else: 0)
      let txConflictCount = (if pErr[2].load(moAcquire) == ord(cowVersionMismatch): 1 else: 0) +
                            (if pErr[3].load(moAcquire) == ord(cowVersionMismatch): 1 else: 0)
      check txOkCount == 1
      check txConflictCount == 1
      check v.stats().liveKeys == 3
      check v.stats().liveSnapshots == 0
      let sharedVal = v.readString("shared").get()
      check sharedVal == "from-tx1" or sharedVal == "from-tx2"

    test "Volume group commit drains every follower onWrite and leader onFlush before racing close() onClose":
      let dir = getTempDir() / ("nim_cow_gc_close_order_" & $getCurrentProcessId())
      if dirExists(dir): removeDir(dir)
      defer:
        gBarrierRelease.store(true, moRelease)
        gBarrierActive.store(false, moRelease)
        gGcFailOnSyncNum.store(0, moRelease)
        resetHooks()
        if dirExists(dir): removeDir(dir)

      var hctx: CloseHookOrderCtx
      let v = openVolume(
        dir,
        syncOnWrite = true,
        hooks = VolumeHooks(
          ctx: addr hctx,
          onWrite: orderOnWrite,
          onFlush: orderOnFlush,
          onClose: orderOnClose,
        ),
      ).get()

      gGcSyncCount.store(0, moRelease)
      gGcFailOnSyncNum.store(0, moRelease)
      gBarrierEntered.store(false, moRelease)
      gBarrierRelease.store(false, moRelease)
      gBarrierActive.store(true, moRelease)
      setFsFaultHook(barrierFaultHook)

      var leadOk: Atomic[bool]
      leadOk.store(false, moRelease)
      var leadThr: Thread[GcWorkerArg]
      var joinedLead = false
      var pOk: array[3, Atomic[bool]]
      var peers: array[3, Thread[GcWorkerArg]]
      var peersStarted = false
      var closerThr: Thread[uint32]
      var closerStarted = false
      createThread(leadThr, gcWorker, GcWorkerArg(volId: v.id, op: gwoPut, idx: 0, okFlag: addr leadOk))
      defer:
        gBarrierRelease.store(true, moRelease)
        if not joinedLead:
          joinedLead = true
          joinThread(leadThr)
        if peersStarted:
          for i in 0 ..< 3:
            joinThread(peers[i])
        if closerStarted:
          joinThread(closerThr)
        setFsFaultHook(nil)

      while not gBarrierEntered.load(moAcquire):
        sleep(1)

      for i in 0 ..< 3:
        pOk[i].store(false, moRelease)
        createThread(peers[i], gcWorker, GcWorkerArg(
          volId: v.id, op: gwoPut, idx: i + 1, okFlag: addr pOk[i]
        ))
      peersStarted = true
      while v.groupCommitQueueLen() < 3:
        sleep(1)

      # Release Leader 0 and race close() while peers commit!
      createThread(closerThr, syncBarrierCloser, v.id)
      closerStarted = true
      sleep(5)
      gBarrierRelease.store(true, moRelease)
      joinedLead = true
      joinThread(leadThr)
      for i in 0 ..< 3:
        joinThread(peers[i])
      peersStarted = false
      joinThread(closerThr)
      closerStarted = false
      setFsFaultHook(nil)

      check leadOk.load(moAcquire)
      check hctx.closeSeen.load(moAcquire)
      check not hctx.sawWriteAfterClose.load(moAcquire)
      check not hctx.sawFlushAfterClose.load(moAcquire)
      let committedCount = 1 +
        (if pOk[0].load(moAcquire): 1 else: 0) +
        (if pOk[1].load(moAcquire): 1 else: 0) +
        (if pOk[2].load(moAcquire): 1 else: 0)
      check hctx.writesSeen.load(moAcquire) == committedCount

      # Also verify empty commit(flushNow = false) on closed syncOnWrite volume returns cowClosed!
      var emptyBatch: WriteBatch
      let closedEmpty = v.commit(emptyBatch, flushNow = false)
      check closedEmpty.isErr and closedEmpty.error.kind == cowClosed

    test "Volume onClose flush(sync = true) delivers final onFlush synchronously even when external writers race":
      let dir = getTempDir() / ("nim_cow_onclose_flush_race_" & $getCurrentProcessId())
      if dirExists(dir): removeDir(dir)
      defer:
        if dirExists(dir): removeDir(dir)

      for round in 0 ..< 5:
        var ctx: CloseFlushCtx
        let v = openVolume(
          dir,
          deleteData = true,
          syncOnWrite = false,
          hooks = VolumeHooks(
            ctx: addr ctx,
            onFlush: closeFlushOnFlush,
            onClose: closeFlushOnClose,
          ),
        ).get()
        discard v.put("buffered", "must-flush-on-close").get()

        # Spawn external writers hammering flush(sync = true) while close() runs onClose -> flush(sync = true).
        var pOk: array[4, Atomic[bool]]
        var peers: array[4, Thread[GcWorkerArg]]
        for i in 0 ..< 4:
          pOk[i].store(false, moRelease)
          createThread(peers[i], gcWorker, GcWorkerArg(
            volId: v.id, op: gwoFlush, idx: i, okFlag: addr pOk[i]
          ))
        let cr = v.closeChecked(flushFirst = false)
        for i in 0 ..< 4:
          joinThread(peers[i])
        check cr.isOk
        check ctx.closeFlushOk.load(moAcquire)
        # Either an external flusher flushed before close, or onClose flushed synchronously;
        # in all cases onFlush MUST have fired strictly before onClose completed!
        check ctx.flushesBeforeCloseDone.load(moAcquire) >= 1
        check ctx.flushesSeen.load(moAcquire) == ctx.flushesBeforeCloseDone.load(moAcquire)

    test "SegmentStore onDrop hook runs outside writeLock so re-entrant writeMeta, append, and cascading dropSegment never deadlock":
      let dir = getTempDir() / ("nim_cow_seg_ondrop_reenter_" & $getCurrentProcessId())
      if dirExists(dir): removeDir(dir)
      defer:
        if dirExists(dir): removeDir(dir)

      for useDisk in [false, true]:
        var ctx: DropReenterCtx
        let s = openSegmentStore(
          dir = if useDisk: dir else: "",
          deleteData = useDisk,
          hooks = SegmentHooks(ctx: addr ctx, onDrop: reenterOnDrop),
        ).get()
        defer: s.close()
        discard s.append(1'u64, "seg1", sync = false).get()
        discard s.append(2'u64, "seg2", sync = false).get()
        s.dropSegment(1'u64).get()
        check ctx.dropsSeen.load(moAcquire) == 2
        check ctx.writeMetaOk.load(moAcquire)
        check ctx.appendOk.load(moAcquire)
        check ctx.cascadeOk.load(moAcquire)
        check s.readMeta("after_drop").get() == @[byte(42)]
        check s.listSegments() == @[3'u64]

    test "Volume group commit prevents speculative gckDel dirty-read on fsyncgate EIO and walPoisoned":
      let dir = getTempDir() / ("nim_cow_gc_del_eio_" & $getCurrentProcessId())
      if dirExists(dir): removeDir(dir)
      defer:
        gBarrierRelease.store(true, moRelease)
        gBarrierActive.store(false, moRelease)
        gGcFailOnSyncNum.store(0, moRelease)
        resetHooks()
        if dirExists(dir): removeDir(dir)

      block:
        let v = openVolume(dir, syncOnWrite = true).get()
        defer: v.close()
        discard v.put("del_me", "still-alive").get()

        gGcSyncCount.store(0, moRelease)
        gGcFailOnSyncNum.store(2, moRelease) # Fail combined group's ffSync #2 with EIO!
        gBarrierEntered.store(false, moRelease)
        gBarrierRelease.store(false, moRelease)
        gBarrierActive.store(true, moRelease)
        setFsFaultHook(barrierFaultHook)

        var leadOk: Atomic[bool]
        leadOk.store(false, moRelease)
        var leadThr: Thread[GcWorkerArg]
        var joinedLead = false
        var pOk: array[3, Atomic[bool]]
        var pErr: array[3, Atomic[int]]
        var pExisted: array[3, Atomic[bool]]
        var peers: array[3, Thread[GcWorkerArg]]
        var peersStarted = false
        createThread(leadThr, gcWorker, GcWorkerArg(
          volId: v.id, op: gwoPut, idx: 0, okFlag: addr leadOk
        ))
        defer:
          gBarrierRelease.store(true, moRelease)
          if not joinedLead:
            joinedLead = true
            joinThread(leadThr)
          if peersStarted:
            for i in 0 ..< 3:
              joinThread(peers[i])
          setFsFaultHook(nil)
          gGcFailOnSyncNum.store(0, moRelease)

        while not gBarrierEntered.load(moAcquire):
          sleep(1)

        for i in 0 ..< 3:
          pOk[i].store(false, moRelease)
          pErr[i].store(-1, moRelease)
          pExisted[i].store(true, moRelease)
        # Two concurrent del("del_me") + one del("never_existed") coalesced in one group!
        createThread(peers[0], gcWorker, GcWorkerArg(
          volId: v.id, op: gwoDel, idx: 0, okFlag: addr pOk[0], errKind: addr pErr[0], delExisted: addr pExisted[0]
        ))
        createThread(peers[1], gcWorker, GcWorkerArg(
          volId: v.id, op: gwoDel, idx: 0, okFlag: addr pOk[1], errKind: addr pErr[1], delExisted: addr pExisted[1]
        ))
        createThread(peers[2], gcWorker, GcWorkerArg(
          volId: v.id, op: gwoDel, idx: 1, okFlag: addr pOk[2], errKind: addr pErr[2], delExisted: addr pExisted[2]
        ))
        peersStarted = true
        while v.groupCommitQueueLen() < 3:
          sleep(1)

        gBarrierRelease.store(true, moRelease)
        joinedLead = true
        joinThread(leadThr)
        for i in 0 ..< 3:
          joinThread(peers[i])
        peersStarted = false
        setFsFaultHook(nil)
        gGcFailOnSyncNum.store(0, moRelease)

        check leadOk.load(moAcquire)
        # BOTH concurrent del("del_me") peers MUST fail with cowIo (zero dirty-read ok(false))!
        check not pOk[0].load(moAcquire)
        check pErr[0].load(moAcquire) == ord(cowIo)
        check not pOk[1].load(moAcquire)
        check pErr[1].load(moAcquire) == ord(cowIo)
        # Genuinely absent key still returns ok(false)!
        check pOk[2].load(moAcquire)
        check pExisted[2].load(moAcquire) == false
        check v.stats().walPoisoned
        check v.readString("del_me").get() == "still-alive"

        # Pre-existing walPoisoned: del("del_me") and put fail with cowIo; del("never_existed") -> ok(false).
        let dLive = v.del("del_me")
        check dLive.isErr and dLive.error.kind == cowIo
        let dMiss = v.del("never_existed")
        check dMiss.isOk and dMiss.value == false
        let pAfter = v.put("after_poison", "nope")
        check pAfter.isErr and pAfter.error.kind == cowIo

      let vReopen = openVolume(dir).get()
      defer: vReopen.close()
      check vReopen.readString("del_me").get() == "still-alive"
      check not vReopen.exists("after_poison")

    test "Volume group commit splits >16 MiB queued payload cleanly into multiple WAL frames":
      let dir = getTempDir() / ("nim_cow_gc_split16m_" & $getCurrentProcessId())
      if dirExists(dir): removeDir(dir)
      defer:
        gBarrierRelease.store(true, moRelease)
        gBarrierActive.store(false, moRelease)
        gGcFailOnSyncNum.store(0, moRelease)
        resetHooks()
        if dirExists(dir): removeDir(dir)

      block:
        let v = openVolume(dir, syncOnWrite = true).get()
        defer: v.close()
        let baseSeq = v.stats().durableFrameSeq

        gGcSyncCount.store(0, moRelease)
        gGcFailOnSyncNum.store(0, moRelease)
        gBarrierEntered.store(false, moRelease)
        gBarrierRelease.store(false, moRelease)
        gBarrierActive.store(true, moRelease)
        setFsFaultHook(barrierFaultHook)

        var leadOk: Atomic[bool]
        leadOk.store(false, moRelease)
        var leadThr: Thread[GcWorkerArg]
        var joinedLead = false
        var pOk: array[5, Atomic[bool]]
        var peers: array[5, Thread[GcWorkerArg]]
        var peersStarted = false
        createThread(leadThr, gcWorker, GcWorkerArg(
          volId: v.id, op: gwoPut, idx: 0, okFlag: addr leadOk
        ))
        defer:
          gBarrierRelease.store(true, moRelease)
          if not joinedLead:
            joinedLead = true
            joinThread(leadThr)
          if peersStarted:
            for i in 0 ..< 5:
              joinThread(peers[i])
          setFsFaultHook(nil)

        while not gBarrierEntered.load(moAcquire):
          sleep(1)

        # Queue 5 x 4 MiB = 20 MiB (> GroupCommitMaxPayloadBytes = 16 MiB) behind Leader 0!
        for i in 0 ..< 5:
          pOk[i].store(false, moRelease)
          createThread(peers[i], gcWorker, GcWorkerArg(
            volId: v.id, op: gwoPutBig4M, idx: i, okFlag: addr pOk[i]
          ))
        peersStarted = true
        while v.groupCommitQueueLen() < 5:
          sleep(1)

        gBarrierRelease.store(true, moRelease)
        joinedLead = true
        joinThread(leadThr)
        for i in 0 ..< 5:
          joinThread(peers[i])
        peersStarted = false
        setFsFaultHook(nil)

        check leadOk.load(moAcquire)
        for i in 0 ..< 5:
          check pOk[i].load(moAcquire)
        # 1 ffSync for Leader 0 + 2 split batches for the 20 MiB followers = 3 ffSyncs total!
        check gGcSyncCount.load(moAcquire) == 3
        check v.stats().durableFrameSeq == baseSeq + 3'u64

      let vReopen = openVolume(dir).get()
      defer: vReopen.close()
      check vReopen.readString("gc_k_0").get() == "gc_v_0"
      for i in 0 ..< 5:
        let s = vReopen.readString("gc_big_" & $i).get()
        check s.len == 4 * 1024 * 1024
        let ch = char(ord('A') + (i mod 26))
        check s[0] == ch and s[s.len - 1] == ch

suite "SegmentStore fsyncgate poisoned recovery re-dirty verification":
  test "iterRecords re-dirties unconfirmed range above syncedBytes via ffWrite strictly before ffSync":
    proc runRedirtyTest() =
      let dir = getTempDir() / ("nim_cow_seg_redirty_" & $getCurrentProcessId())
      if dirExists(dir): removeDir(dir)
      defer:
        resetHooks()
        if dirExists(dir): removeDir(dir)

      let s = openSegmentStore(dir).get()
      defer: s.close()
      let loc1 = s.append(1'u64, "synced-prefix-record", sync = true).get()
      let loc2 = s.append(1'u64, "unsynced-after-watermark", sync = false).get()

      # Fail syncSegment() with ffSync EIO -> poisons segment 1!
      armFault(dir, ffSync, after = 1, kind = cowIo)
      let badSync = s.syncSegment(1'u64)
      resetHooks()
      check badSync.isErr and badSync.error.kind == cowIo
      check s.syncSegment(1'u64).isErr # blind retry refused while poisoned

      # 1. If the re-dirty ffWrite inside iterRecords fails, segment 1 MUST stay poisoned!
      armFault(dir, ffWrite, after = 1, kind = cowIo)
      let failRec = s.iterRecords(
        1'u64,
        proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} = true
      )
      resetHooks()
      check failRec.isErr and failRec.error.kind == cowIo
      check s.syncSegment(1'u64).isErr # STILL poisoned!

      # 2. On clean iterRecords recovery, verify ffWrite (re-dirtying unconfirmed bytes)
      #    runs strictly BEFORE ffSync, and then syncSegment succeeds cleanly!
      gTargetDir = dir
      gTrace.setLen(0)
      setFsTraceHook(testTraceHook)
      let okRec = s.iterRecords(
        1'u64,
        proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} = true
      )
      setFsTraceHook(nil)
      check okRec.isOk and okRec.value.count == 2
      var writeIdx = -1
      var syncIdx = -1
      for idx, ev in gTrace:
        if ev.relPath.endsWith(".dat"):
          if ev.op == ffWrite and writeIdx < 0:
            writeIdx = idx
          elif ev.op == ffSync and syncIdx < 0:
            syncIdx = idx
      check writeIdx >= 0
      check syncIdx > writeIdx
      check s.syncSegment(1'u64).isOk
      check s.readString(loc1).get() == "synced-prefix-record"
      check s.readString(loc2).get() == "unsynced-after-watermark"
    runRedirtyTest()

  test "failed ffTruncate during iterRecords never resurrects failed-rollback ghost writes or bricks brand-new segments":
    proc runFailedTruncateRecoveryTest() =
      let dir = getTempDir() / ("nim_cow_seg_failtrunc_rec_" & $getCurrentProcessId())
      if dirExists(dir): removeDir(dir)
      defer:
        resetHooks()
        if dirExists(dir): removeDir(dir)

      let s = openSegmentStore(dir).get()
      defer: s.close()

      # Case 1: Existing segment fails append sync AND rollback truncate -> uncommitted ghost record on disk.
      let loc1 = s.append(1'u64, "committed-rec", sync = true).get()
      # Arm hook that fails BOTH the append ffSync and its rollback ffTruncate!
      proc failSyncAndTruncHook(
          op: FsFaultOp, path: string, extra: string, arg: int64
      ): Result[void, CowError] {.gcsafe, raises: [].} =
        if op in {ffSync, ffTruncate} and path.endsWith(".dat"):
          return err(cowErr(cowIo, "injected sync+truncate EIO"))
        ok()
      setFsFaultHook(failSyncAndTruncHook)
      let badAppend = s.append(1'u64, "ghost-must-never-commit", sync = true)
      setFsFaultHook(nil)
      check badAppend.isErr and badAppend.error.kind == cowIo

      # First iterRecords fails its ffTruncate -> MUST NOT promote ghost bytes into datSizes!
      armFault(dir, ffTruncate, after = 1, kind = cowIo)
      let failRec1 = s.iterRecords(
        1'u64,
        proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} = true
      )
      resetHooks()
      check failRec1.isErr and failRec1.error.kind == cowIo

      # Second iterRecords succeeds -> MUST deliver ONLY "committed-rec" (0 ghost records)!
      var seen1: seq[string]
      let okRec1 = s.iterRecords(
        1'u64,
        proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} =
          seen1.add(cowString(data))
          true
      ).get()
      check seen1 == @["committed-rec"]
      check okRec1.count == 1 and okRec1.truncatedTail
      check s.readString(loc1).get() == "committed-rec"

      # Case 2: Brand-new segment 2 fails first append sync AND rollback truncate!
      setFsFaultHook(failSyncAndTruncHook)
      let badFirst = s.append(2'u64, "uncommitted-first", sync = true)
      setFsFaultHook(nil)
      check badFirst.isErr and badFirst.error.kind == cowIo
      check not (2'u64 in s.listSegments())

      # First iterRecords fails its ffTruncate -> MUST NOT fabricate phantom datSizes entry!
      armFault(dir, ffTruncate, after = 1, kind = cowIo)
      let failRec2 = s.iterRecords(
        2'u64,
        proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} = true
      )
      resetHooks()
      check failRec2.isErr and failRec2.error.kind == cowIo
      check not (2'u64 in s.listSegments())

      # Second iterRecords succeeds cleanly (NOT bricked with cowCorrupt!) and allows fresh appends!
      let okRec2 = s.iterRecords(
        2'u64,
        proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} = true
      ).get()
      check okRec2.count == 0 and okRec2.validBytes == 0'i64 and okRec2.truncatedTail
      let loc2 = s.append(2'u64, "fresh-after-heal", sync = true).get()
      check s.readString(loc2).get() == "fresh-after-heal"
    runFailedTruncateRecoveryTest()

suite "VOPR-discovered power-loss durability regressions":
  test "sealIndex(sync=false) still syncs .dat and dir strictly before renaming .idx":
    proc runSealOrderingTest() =
      let dir = getTempDir() / ("nim_cow_vopr_seal_ord_" & $getCurrentProcessId())
      if dirExists(dir): removeDir(dir)
      defer:
        resetHooks()
        if dirExists(dir): removeDir(dir)
      let s = openSegmentStore(dir).get()
      defer: s.close()
      # Brand-new un-fsynced segment: neither .dat nor its dir entry is durable yet.
      discard s.append(1'u64, "unsynced-rec", sync = false).get()

      gTargetDir = dir
      gTrace.setLen(0)
      setFsTraceHook(testTraceHook)
      s.sealIndex(1'u64, cowBytes("idx-body"), sync = false).get()
      setFsTraceHook(nil)

      var datSyncIdx = -1
      var dirSyncIdx = -1
      var idxRenameIdx = -1
      for i, ev in gTrace:
        if ev.op == ffSync and ev.relPath.endsWith(".dat") and datSyncIdx < 0:
          datSyncIdx = i
        elif ev.op == ffFsyncDir and dirSyncIdx < 0:
          dirSyncIdx = i
        elif ev.op == ffRename and ev.relExtra.endsWith(".idx") and idxRenameIdx < 0:
          idxRenameIdx = i
      check datSyncIdx >= 0
      check dirSyncIdx >= 0
      check idxRenameIdx > datSyncIdx
      check idxRenameIdx > dirSyncIdx
    runSealOrderingTest()

  test "dropSegment enforces fsyncDir barriers around .drop creation, unlink, and rollback":
    proc runDropBarrierTest() =
      let dir = getTempDir() / ("nim_cow_vopr_drop_ord_" & $getCurrentProcessId())
      if dirExists(dir): removeDir(dir)
      defer:
        resetHooks()
        if dirExists(dir): removeDir(dir)
      let s = openSegmentStore(dir).get()
      defer: s.close()
      discard s.append(1'u64, "payload-1", sync = true).get()
      s.sealIndex(1'u64, cowBytes("idx-1"), sync = true).get()

      # 1. Clean dropSegment(syncDir=false) MUST STILL fsyncDir after create(.drop)
      #    and fsyncDir after unlinking .idx/.dat strictly BEFORE unlinking .drop!
      gTargetDir = dir
      gTrace.setLen(0)
      setFsTraceHook(testTraceHook)
      s.dropSegment(1'u64, syncDir = false).get()
      setFsTraceHook(nil)

      var createDropIdx = -1
      var unlinkDropIdx = -1
      var lastDataDropOpIdx = -1
      var fsyncDirs: seq[int]
      for i, ev in gTrace:
        if ev.op == ffCreate and ev.relPath.endsWith(".drop"):
          createDropIdx = i
        elif ev.op == ffUnlink and ev.relPath.endsWith(".drop"):
          unlinkDropIdx = i
        elif ev.op == ffFsyncDir:
          fsyncDirs.add(i)
        elif (ev.op == ffUnlink and (ev.relPath.endsWith(".idx") or ev.relPath.endsWith(".dat"))) or
             (ev.op == ffRename and (ev.relPath.endsWith(".idx") or ev.relPath.endsWith(".dat"))):
          lastDataDropOpIdx = i
      check createDropIdx >= 0
      check lastDataDropOpIdx > createDropIdx
      check unlinkDropIdx > lastDataDropOpIdx
      # Must have at least one fsyncDir between create(.drop) and data drop,
      # AND one fsyncDir between data drop and unlink(.drop)!
      var hasPreBarrier = false
      var hasPostBarrier = false
      for idx in fsyncDirs:
        if idx > createDropIdx and idx < lastDataDropOpIdx:
          hasPreBarrier = true
        if idx > lastDataDropOpIdx and idx < unlinkDropIdx:
          hasPostBarrier = true
      check hasPreBarrier
      check hasPostBarrier

      # 2. If Step A fsyncDir fails on a live segment, rollback MUST fsyncDir the
      #    unlinked .drop (otherwise failing rollback keeps segment pending drop).
      let loc2 = s.append(2'u64, "live-seg-2", sync = true).get()
      armFault(dir, ffFsyncDir, after = 1, kind = cowIo)
      gTrace.setLen(0)
      setFsTraceHook(testTraceHook)
      let failDrop = s.dropSegment(2'u64, syncDir = false)
      let tr = gTrace
      resetHooks()
      check failDrop.isErr and failDrop.error.kind == cowIo
      var rbUnlink = -1
      var rbDirSync = -1
      for i, ev in tr:
        if ev.op == ffUnlink and ev.relPath.endsWith(".drop"):
          rbUnlink = i
        elif ev.op == ffFsyncDir and rbUnlink >= 0 and rbDirSync < 0:
          rbDirSync = i
      check rbUnlink >= 0 and rbDirSync > rbUnlink
      check s.readString(loc2).get() == "live-seg-2"
    runDropBarrierTest()

  test "Collection.del and forceDelete honor flushNow=true on missing keys and reject poisoned WAL":
    proc runColFlushTest() =
      let dir = getTempDir() / ("nim_cow_vopr_col_del_" & $getCurrentProcessId())
      if dirExists(dir): removeDir(dir)
      defer:
        resetHooks()
        if dirExists(dir): removeDir(dir)
      type Rec = object
        tag: string
      let v = openVolume(dir, deleteData = true).get()
      defer: v.close()
      let col = openCollection[Rec](v, "recs", indexes = @[
        indexDef[Rec]("by_tag", func(r: Rec): seq[string] = @[r.tag])
      ]).get()
      discard v.flush(sync = true).get()

      # Buffered write + missing-key del(flushNow=true, sync=true) MUST flush & sync!
      discard v.put("buffered", "val").get()
      check v.stats().pendingOps == 1
      check not col.del("missing", flushNow = true, sync = true).get()
      check v.stats().pendingOps == 0 and v.stats().walSynced

      discard v.put("buffered2", "val2").get()
      check not col.forceDelete("missing", flushNow = true, sync = true).get()
      check v.stats().pendingOps == 0 and v.stats().walSynced

      # Poison WAL via ffSync EIO: missing-key del/forceDelete with flushNow=true MUST fail!
      discard v.put("p", "1").get()
      discard v.flush(sync = false).get()
      armFault(dir, ffSync, after = 1, kind = cowIo, suffix = "wal.cow")
      check v.flush(sync = true).isErr
      resetHooks()
      check v.stats().walPoisoned
      check col.del("missing", flushNow = true, sync = true).isErr
      check col.forceDelete("missing", flushNow = true, sync = true).isErr
    runColFlushTest()

  test "all-zero unsealed .dat recovers cleanly on openSegmentStore while bit-flipped header fails":
    proc runAllZeroDatTest() =
      let dir = getTempDir() / ("nim_cow_vopr_allzero_" & $getCurrentProcessId())
      if dirExists(dir): removeDir(dir)
      createDir(dir)
      defer:
        if dirExists(dir): removeDir(dir)
      # Unsealed 128-byte all-zero file (ext4 data=writeback unwritten Sector 0):
      writeFile(dir / "seg_0000000000000001.dat", newString(128))
      block:
        let s = openSegmentStore(dir).get()
        defer: s.close()
        check s.listSegments().len == 0
        let loc = s.append(1'u64, "fresh-after-zero", sync = true).get()
        check s.readString(loc).get() == "fresh-after-zero"
      # Non-zero corrupted header MUST still fail loudly with cowCorrupt!
      # Both header slots are bad, so no valid identity remains.
      var bad = readFile(dir / "seg_0000000000000001.dat")
      bad[0] = 'X'
      bad[SegHeaderSize div 2] = 'X'
      writeFile(dir / "seg_0000000000000001.dat", bad)
      let failOpen = openSegmentStore(dir)
      check failOpen.isErr and failOpen.error.kind == cowCorrupt
    runAllZeroDatTest()

# --- Milestone 1: crash-atomic installs, batched replication, OOM atomicity ---

proc m1DirFiles(dir: string): Table[string, seq[byte]] =
  for kind, p in walkDir(dir):
    if kind == pcFile:
      let name = extractFilename(p)
      if name != ".lock":
        result[name] = cowBytes(readFile(p))

proc m1FailCap777(cap: uint64): bool {.gcsafe, raises: [].} =
  cap == 777'u64

proc m1CountOps(op: FsFaultOp, relPath: string): int =
  for ev in gTrace:
    if ev.op == op and ev.relPath == relPath:
      inc result

suite "Milestone 1 crash-atomic installs, batched replication, OOM atomicity, and pre-append hooks":
  test "#3 applySnapshot(allowRollback) on a WAL-only seq-10 volume lands on seq 10 or seq 8 at every crash point":
    let baseDir = getTempDir() / ("nim_cow_m1_rollback_" & $getCurrentProcessId())
    if dirExists(baseDir): removeDir(baseDir)
    defer:
      resetHooks()
      if dirExists(baseDir): removeDir(baseDir)
    let srcDir = baseDir / "lead"
    let lead = openVolume(srcDir, deleteData = true).get()
    let side = openVolume().get()
    defer: side.close()
    for i in 1 .. 10:
      discard lead.put("k", "v" & $i).get()
      discard lead.put("n" & $i, $i).get()
      check lead.flush(sync = true).get() == uint64(i)
    check not fileExists(srcDir / "snapshot.cow")
    check side.applyFrames(lead.exportFrames().get(), stopAtSeq = 8'u64).get() == 8
    discard side.save().get()
    let snap8 = side.exportSnapshotEx().get()
    check snap8.snapSeq == 8'u64
    let lin = lead.stats().lineageId
    let initial = m1DirFiles(srcDir)
    gTargetDir = srcDir
    gTrace.setLen(0)
    setFsTraceHook(testTraceHook)
    check lead.applySnapshot(snap8.bytes, allowRollback = true).get() == 8'u64
    setFsTraceHook(nil)
    check lead.readString("k").get() == "v8" and not lead.exists("n9")
    lead.close()
    check not fileExists(srcDir / "rollback.cow") and not fileExists(srcDir / "rollback.cow.tmp")

    proc stateSeq(v: Volume): int =
      ## Returns 8 or 10 for an exact state, and -1 for any other state.
      let k = v.readString("k")
      if k.isErr:
        return -1
      let s = if k.value == "v10": 10 elif k.value == "v8": 8 else: -1
      if s < 0:
        return -1
      for i in 1 .. 10:
        if v.exists("n" & $i) != (i <= s):
          return -1
      s

    let images = synthesizeCrashImages(gTrace, initial)
    check images.len >= 8
    var seen8 = 0
    var seen10 = 0
    let crashDir = baseDir / "probe"
    for img in images:
      materializeDir(crashDir, img)
      let rv = openVolume(crashDir)
      check rv.isOk
      if rv.isOk:
        let v = rv.value
        let s = stateSeq(v)
        check s in [8, 10]
        check v.stats().lineageId == lin
        check v.stats().durableFrameSeq == uint64(max(s, 0))
        if s == 8: inc seen8
        if s == 10: inc seen10
        v.close()
        # Recovery finished any committed install, so no install file remains.
        check not fileExists(crashDir / "rollback.cow")
        check not fileExists(crashDir / "rollback.cow.tmp")
        let again = openVolume(crashDir).get()
        check stateSeq(again) == s
        again.close()
    check seen8 > 0 and seen10 > 0

  test "#3 a history-changing applySnapshot lands on the old or the new history at every crash point":
    let baseDir = getTempDir() / ("nim_cow_m1_newhist_" & $getCurrentProcessId())
    if dirExists(baseDir): removeDir(baseDir)
    defer:
      resetHooks()
      if dirExists(baseDir): removeDir(baseDir)
    let leader = openVolume().get()
    defer: leader.close()
    for i in 1 .. 5:
      discard leader.put("a" & $i, $i).get()
      discard leader.flush().get()
    discard leader.save().get()
    let snapA = leader.exportSnapshotEx().get()
    let dstDir = baseDir / "dst"
    let dst = openVolume(dstDir, deleteData = true).get()
    for i in 1 .. 3:
      discard dst.put("b" & $i, $i).get()
      discard dst.flush().get()
    let linB = dst.stats().lineageId
    let linA = leader.stats().lineageId
    check linA != linB
    let initial = m1DirFiles(dstDir)
    gTargetDir = dstDir
    gTrace.setLen(0)
    setFsTraceHook(testTraceHook)
    check dst.applySnapshot(snapA.bytes, sync = false).get() == 5'u64
    setFsTraceHook(nil)
    check dst.stats().lineageId == linA
    dst.close()
    let images = synthesizeCrashImages(gTrace, initial)
    var seenOld = 0
    var seenNew = 0
    let crashDir = baseDir / "probe"
    for img in images:
      materializeDir(crashDir, img)
      let rv = openVolume(crashDir)
      check rv.isOk
      if rv.isOk:
        let v = rv.value
        let isOld = v.exists("b3") and not v.exists("a1") and v.stats().lineageId == linB
        let isNew = v.exists("a5") and not v.exists("b1") and v.stats().lineageId == linA
        check isOld or isNew
        if isOld: inc seenOld
        if isNew: inc seenNew
        v.close()
    check seenOld > 0 and seenNew > 0

  test "#3 an install that fails after its commit point is finished by save() or by reopen":
    let baseDir = getTempDir() / ("nim_cow_m1_rbfail_" & $getCurrentProcessId())
    if dirExists(baseDir): removeDir(baseDir)
    defer:
      resetHooks()
      if dirExists(baseDir): removeDir(baseDir)
    for finishBySave in [true, false]:
      let dir = baseDir / ("v_" & $finishBySave)
      let v = openVolume(dir, deleteData = true).get()
      let side = openVolume().get()
      for i in 1 .. 10:
        discard v.put("k", "v" & $i).get()
        discard v.put("n" & $i, $i).get()
        discard v.flush().get()
      discard side.applyFrames(v.exportFrames().get(), stopAtSeq = 8'u64).get()
      discard side.save().get()
      let snap8 = side.exportSnapshotEx().get()
      side.close()
      armFault(dir, ffTruncate, suffix = "wal.cow")
      let r = v.applySnapshot(snap8.bytes, allowRollback = true)
      let fired = gFailTriggered
      resetHooks()
      check r.isErr and fired
      check fileExists(dir / "rollback.cow")
      # Live RAM shows the committed image, and WAL writes wait for the repair.
      check v.readString("k").get() == "v8" and not v.exists("n9")
      check v.stats().walPoisoned
      check v.flush().isErr
      if finishBySave:
        discard v.put("after", "x").get()
        check v.save().isOk
        check not fileExists(dir / "rollback.cow")
      v.close()
      let re = openVolume(dir).get()
      check re.readString("k").get() == "v8" and not re.exists("n9")
      check re.exists("after") == finishBySave
      check not fileExists(dir / "rollback.cow")
      re.close()

  test "#7 createDir syncs each new ancestor and returns fsyncDir errors":
    let base = getTempDir() / ("nim_cow_m1_mkdir_" & $getCurrentProcessId())
    if dirExists(base): removeDir(base)
    createDir(base)
    defer:
      resetHooks()
      if dirExists(base): removeDir(base)
    let target = base / "a" / "b" / "vol"
    armFault(base, ffFsyncDir, after = 1)
    let r = openVolume(target)
    let fired = gFailTriggered
    resetHooks()
    check r.isErr and r.error.kind == cowIo and fired
    removeDir(base / "a")
    gTargetDir = base
    gTrace.setLen(0)
    setFsTraceHook(testTraceHook)
    let v = openVolume(target).get()
    setFsTraceHook(nil)
    v.close()
    var synced: seq[string]
    for ev in gTrace:
      if ev.op == ffFsyncDir:
        synced.add(ev.relPath)
    check extractFilename(base) in synced
    check "a" in synced and ("a" / "b") in synced
    let segTarget = base / "c" / "d" / "segs"
    armFault(base, ffFsyncDir, after = 2)
    let sr = openSegmentStore(segTarget)
    let segFired = gFailTriggered
    resetHooks()
    check sr.isErr and sr.error.kind == cowIo and segFired

  test "#9 applyFrames appends a whole batch with one write and one fsync":
    let fdir = getTempDir() / ("nim_cow_m1_batch_" & $getCurrentProcessId())
    if dirExists(fdir): removeDir(fdir)
    defer:
      resetHooks()
      if dirExists(fdir): removeDir(fdir)
    let leader = openVolume().get()
    defer: leader.close()
    for i in 1 .. 6:
      discard leader.put("k" & $i, $i).get()
      discard leader.flush().get()
    let f = openVolume(fdir, deleteData = true).get()
    defer: f.close()
    gTargetDir = fdir
    gTrace.setLen(0)
    setFsTraceHook(testTraceHook)
    check f.applyFrames(leader.exportFrames().get()).get() == 6
    setFsTraceHook(nil)
    check m1CountOps(ffWrite, "wal.cow") == 1
    check m1CountOps(ffSync, "wal.cow") == 1
    check f.stats().durableFrameSeq == 6'u64
    for i in 7 .. 9:
      discard leader.put("k" & $i, $i).get()
      discard leader.flush().get()
    gTrace.setLen(0)
    setFsTraceHook(testTraceHook)
    check f.applyFrames(leader.exportFrames(sinceSeq = 6'u64).get(), sync = false).get() == 3
    setFsTraceHook(nil)
    check m1CountOps(ffWrite, "wal.cow") == 1
    check m1CountOps(ffSync, "wal.cow") == 0
    check f.stats().writtenFrameSeq == 9'u64 and f.stats().durableFrameSeq == 6'u64
    check f.flush(sync = true).get() == 9'u64
    check f.stats().durableFrameSeq == 9'u64
    # A failed write leaves the follower unchanged, and a retry applies.
    for i in 10 .. 11:
      discard leader.put("k" & $i, $i).get()
      discard leader.flush().get()
    let tail = leader.exportFrames(sinceSeq = 9'u64).get()
    let walBefore = f.stats().walBytes
    armFault(fdir, ffWrite, suffix = "wal.cow")
    let bad = f.applyFrames(tail)
    let fired = gFailTriggered
    resetHooks()
    check bad.isErr and fired
    check f.stats().writtenFrameSeq == 9'u64 and f.stats().walBytes == walBefore
    check not f.exists("k10")
    check f.applyFrames(tail).get() == 2
    check f.readString("k11").get() == "11"

  test "#10 batch commits reserve every block first: an allocation failure changes nothing":
    let baseDir = getTempDir() / ("nim_cow_m1_oom_" & $getCurrentProcessId())
    if dirExists(baseDir): removeDir(baseDir)
    setArenaAllocFaultHook(m1FailCap777)
    defer:
      setArenaAllocFaultHook(nil)
      if dirExists(baseDir): removeDir(baseDir)
    let big = newSeq[byte](777)
    proc batch3(): WriteBatch =
      result.put("a", newSeq[byte](10))
      result.put("b", big)
      result.put("c", newSeq[byte](5))
    template checkUntouched(v: Volume, before: CowStats) =
      let now = v.stats()
      check not v.exists("a") and not v.exists("b") and not v.exists("c")
      check now.pendingOps == before.pendingOps and now.writtenFrameSeq == before.writtenFrameSeq
      check now.walBytes == before.walBytes and now.liveKeys == before.liveKeys
    # 1. RAM volume, buffered commit.
    block:
      let v = openVolume().get()
      defer: v.close()
      discard v.put("seed", "s").get()
      let before = v.stats()
      check v.commit(batch3()).error.kind == cowFull
      checkUntouched(v, before)
    # 2-5. Disk volumes: buffered, flushNow + sync (group commit), flushNow
    #      without sync, and syncOnWrite.
    for mode in 0 .. 3:
      let dir = baseDir / ("disk_" & $mode)
      let v = openVolume(dir, deleteData = true, syncOnWrite = mode == 3).get()
      discard v.put("seed", "s").get()
      discard v.flush().get()
      let before = v.stats()
      let r =
        case mode
        of 0: v.commit(batch3())
        of 1: v.commit(batch3(), flushNow = true, sync = true)
        of 2: v.commit(batch3(), flushNow = true, sync = false)
        else: v.commit(batch3())
      check r.isErr and r.error.kind == cowFull
      checkUntouched(v, before)
      v.close()
      let re = openVolume(dir).get()
      check re.exists("seed") and not re.exists("a") and not re.exists("b")
      re.close()
    # 6. Transaction commit with flushNow.
    block:
      let v = openVolume(baseDir / "tx", deleteData = true).get()
      defer: v.close()
      let before = v.stats()
      let tx = v.beginTx().get()
      tx.put("a", newSeq[byte](10))
      tx.put("b", big)
      check tx.commit(flushNow = true).error.kind == cowFull
      check not tx.committed
      checkUntouched(v, before)
    # 7-8. Single put and patch with syncOnWrite.
    block:
      let v = openVolume(baseDir / "sow1", deleteData = true, syncOnWrite = true).get()
      defer: v.close()
      discard v.put("p", newSeq[byte](700)).get()
      let before = v.stats()
      check v.put("b", big).error.kind == cowFull
      check v.patch("p", 770, newSeq[byte](7)).error.kind == cowFull
      let now = v.stats()
      check now.writtenFrameSeq == before.writtenFrameSeq and now.walBytes == before.walBytes
      check v.readBytes("p").get().len == 700 and not v.exists("b")
    # 9. applyFrames.
    block:
      setArenaAllocFaultHook(nil)
      let leader = openVolume().get()
      defer: leader.close()
      discard leader.put("x", "1").get()
      discard leader.flush().get()
      discard leader.put("b", big).get()
      discard leader.flush().get()
      setArenaAllocFaultHook(m1FailCap777)
      let f = openVolume(baseDir / "follow", deleteData = true).get()
      defer: f.close()
      let before = f.stats()
      check f.applyFrames(leader.exportFrames().get()).error.kind == cowFull
      let now = f.stats()
      check now.writtenFrameSeq == before.writtenFrameSeq and now.walBytes == before.walBytes
      check not f.exists("x")
      setArenaAllocFaultHook(nil)
      check f.applyFrames(leader.exportFrames().get()).get() == 2
      check f.readBytes("b").get().len == 777

  test "#11 syncOnRotate syncs the previous segment before the next one's first record, and a failed sync writes nothing":
    let dir = getTempDir() / ("nim_cow_m1_rotate_" & $getCurrentProcessId())
    if dirExists(dir): removeDir(dir)
    defer:
      resetHooks()
      if dirExists(dir): removeDir(dir)
    let s = openSegmentStore(dir, deleteData = true, hooks = syncOnRotate()).get()
    defer: s.close()
    discard s.append(1'u64, "a1", sync = false).get()
    gTargetDir = dir
    gTrace.setLen(0)
    setFsTraceHook(testTraceHook)
    discard s.append(2'u64, "b1", sync = false).get()
    setFsTraceHook(nil)
    var syncIdx = -1
    var firstWrite2 = -1
    for i, ev in gTrace:
      if ev.op == ffSync and ev.relPath == "seg_0000000000000001.dat" and syncIdx < 0:
        syncIdx = i
      if ev.relPath == "seg_0000000000000002.dat" and ev.op in {ffCreate, ffWrite} and firstWrite2 < 0:
        firstWrite2 = i
    check syncIdx >= 0 and firstWrite2 > syncIdx
    # A failed sync of segment 2 stops the first append to segment 3.
    discard s.append(2'u64, "b2", sync = false).get()
    armFault(dir, ffSync, suffix = "seg_0000000000000002.dat")
    let bad = s.append(3'u64, "c1", sync = false)
    let fired = gFailTriggered
    resetHooks()
    check bad.isErr and bad.error.kind == cowIo and fired
    check 3'u64 notin s.listSegments()
    check not fileExists(dir / "seg_0000000000000003.dat")
    # Recover segment 2 (fsyncgate), then the retry writes exactly one record.
    discard s.iterRecords(
      2'u64, proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} = true
    ).get()
    discard s.append(3'u64, "c1", sync = false).get()
    var n = 0
    discard s.iterRecords(
      3'u64,
      proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} =
        {.cast(gcsafe).}:
          inc n
        true,
    ).get()
    check n == 1

# --- Milestone 2: read-only opens, hot backup, and streaming installs --------

proc m2CopyFile(src, dst: string) =
  writeFile(dst, readFile(src))

suite "Milestone 2 syscall and crash properties: read-only opens, hot backup, streaming installs":
  test "a read-only Volume and SegmentStore issue zero file-changing syscalls (open, read, verify, backup, close)":
    let baseDir = getTempDir() / ("nim_cow_m2_rotrace_" & $getCurrentProcessId())
    if dirExists(baseDir): removeDir(baseDir)
    defer:
      resetHooks()
      if dirExists(baseDir): removeDir(baseDir)
    let vDir = baseDir / "vol"
    let sDir = baseDir / "seg"
    block:
      let v = openVolume(vDir, deleteData = true).get()
      discard v.put("a", "1").get()
      discard v.save().get()
      discard v.put("b", "2").get()
      v.closeChecked(flushFirst = true).get()
      let s = openSegmentStore(sDir, deleteData = true).get()
      discard s.append(1'u64, "x", sync = true).get()
      s.sealSegment(1'u64).get()
      discard s.append(2'u64, "y", sync = true).get()
      s.writeMeta("m", "v").get()
      s.crash(corruptSegId = 2'u64, corruptTail = true).get()
      s.close()
    # Torn tails, leftover temp files and a pending drop: a writer would change each.
    writeFile(vDir / "wal.cow", readFile(vDir / "wal.cow") & "torn")
    writeFile(vDir / "wal.cow.tmp", "x")
    writeFile(sDir / "meta_t.meta.tmp", "x")
    writeFile(sDir / "seg_0000000000000001.drop", "")
    gTargetDir = baseDir
    gTrace.setLen(0)
    setFsTraceHook(testTraceHook)
    block:
      let v = openVolume(vDir, readOnly = true).get()
      check v.readString("b").get() == "2"
      check v.verify().isOk
      check v.backupTo(getTempDir() / ("nim_cow_m2_rotrace_bk_" & $getCurrentProcessId())).isOk
      v.closeChecked(flushFirst = true).get()
      let s = openSegmentStore(sDir, readOnly = true).get()
      check s.listSegments() == @[2'u64]
      check s.verify().isOk
      s.closeChecked().get()
    setFsTraceHook(nil)
    removeFile(getTempDir() / ("nim_cow_m2_rotrace_bk_" & $getCurrentProcessId()))
    check gTrace.len == 0

  test "backupTo without unflushed writes issues zero syscalls in the volume directory":
    let baseDir = getTempDir() / ("nim_cow_m2_bktrace_" & $getCurrentProcessId())
    if dirExists(baseDir): removeDir(baseDir)
    defer:
      resetHooks()
      if dirExists(baseDir): removeDir(baseDir)
    let vDir = baseDir / "vol"
    let v = openVolume(vDir, deleteData = true).get()
    defer: v.close()
    for i in 1 .. 20:
      discard v.put("k" & $i, "v" & $i).get()
    discard v.flush().get()
    gTargetDir = vDir
    gTrace.setLen(0)
    setFsTraceHook(testTraceHook)
    check v.backupTo(baseDir / "image.cow").get() == 1'u64
    setFsTraceHook(nil)
    check gTrace.len == 0

  test "applySnapshotFromFile(allowRollback) lands on the old or the new state at every crash point":
    let baseDir = getTempDir() / ("nim_cow_m2_ffrollback_" & $getCurrentProcessId())
    if dirExists(baseDir): removeDir(baseDir)
    defer:
      resetHooks()
      if dirExists(baseDir): removeDir(baseDir)
    createDir(baseDir)
    let srcDir = baseDir / "lead"
    let lead = openVolume(srcDir, deleteData = true).get()
    let side = openVolume().get()
    defer: side.close()
    for i in 1 .. 10:
      discard lead.put("k", "v" & $i).get()
      discard lead.put("n" & $i, $i).get()
      check lead.flush(sync = true).get() == uint64(i)
    check side.applyFrames(lead.exportFrames().get(), stopAtSeq = 8'u64).get() == 8
    let img = baseDir / "seq8.cow"
    check side.backupTo(img).get() == 8'u64
    let lin = lead.stats().lineageId
    let initial = m1DirFiles(srcDir)
    gTargetDir = srcDir
    gTrace.setLen(0)
    setFsTraceHook(testTraceHook)
    check lead.applySnapshotFromFile(img, allowRollback = true).get() == 8'u64
    setFsTraceHook(nil)
    check lead.readString("k").get() == "v8" and not lead.exists("n9")
    lead.close()
    check not fileExists(srcDir / "rollback.cow") and not fileExists(srcDir / "rollback.cow.tmp")

    proc stateSeq(v: Volume): int =
      let k = v.readString("k")
      if k.isErr:
        return -1
      let s = if k.value == "v10": 10 elif k.value == "v8": 8 else: -1
      if s < 0:
        return -1
      for i in 1 .. 10:
        if v.exists("n" & $i) != (i <= s):
          return -1
      s

    let images = synthesizeCrashImages(gTrace, initial)
    check images.len >= 8
    var seen8 = 0
    var seen10 = 0
    let crashDir = baseDir / "probe"
    for imgFiles in images:
      materializeDir(crashDir, imgFiles)
      let rv = openVolume(crashDir)
      check rv.isOk
      if rv.isOk:
        let v = rv.value
        let s = stateSeq(v)
        check s in [8, 10]
        check v.stats().lineageId == lin
        if s == 8: inc seen8
        if s == 10: inc seen10
        v.close()
        check not fileExists(crashDir / "rollback.cow")
    check seen8 > 0 and seen10 > 0

  test "a history-changing applySnapshotFromFile lands on the old or the new history at every crash point":
    let baseDir = getTempDir() / ("nim_cow_m2_ffhist_" & $getCurrentProcessId())
    if dirExists(baseDir): removeDir(baseDir)
    defer:
      resetHooks()
      if dirExists(baseDir): removeDir(baseDir)
    createDir(baseDir)
    let leader = openVolume().get()
    defer: leader.close()
    for i in 1 .. 5:
      discard leader.put("a" & $i, $i).get()
      discard leader.flush().get()
    let img = baseDir / "a.cow"
    check leader.backupTo(img).get() == 5'u64
    let dstDir = baseDir / "dst"
    let dst = openVolume(dstDir, deleteData = true).get()
    for i in 1 .. 3:
      discard dst.put("b" & $i, $i).get()
      discard dst.flush().get()
    let linB = dst.stats().lineageId
    let linA = leader.stats().lineageId
    check linA != linB
    let initial = m1DirFiles(dstDir)
    gTargetDir = dstDir
    gTrace.setLen(0)
    setFsTraceHook(testTraceHook)
    check dst.applySnapshotFromFile(img, sync = false).get() == 5'u64
    setFsTraceHook(nil)
    dst.close()
    var seenOld = 0
    var seenNew = 0
    let crashDir = baseDir / "probe"
    for imgFiles in synthesizeCrashImages(gTrace, initial):
      materializeDir(crashDir, imgFiles)
      let rv = openVolume(crashDir)
      check rv.isOk
      if rv.isOk:
        let v = rv.value
        let isOld = v.exists("b3") and not v.exists("a1") and v.stats().lineageId == linB
        let isNew = v.exists("a5") and not v.exists("b1") and v.stats().lineageId == linA
        check isOld or isNew
        if isOld: inc seenOld
        if isNew: inc seenNew
        v.close()
    check seenOld > 0 and seenNew > 0

  test "applySnapshotFromFile that fails after its commit point is finished by save() or by reopen":
    let baseDir = getTempDir() / ("nim_cow_m2_fffail_" & $getCurrentProcessId())
    if dirExists(baseDir): removeDir(baseDir)
    defer:
      resetHooks()
      if dirExists(baseDir): removeDir(baseDir)
    createDir(baseDir)
    for finishBySave in [true, false]:
      let dir = baseDir / ("v_" & $finishBySave)
      let v = openVolume(dir, deleteData = true).get()
      let side = openVolume().get()
      for i in 1 .. 10:
        discard v.put("k", "v" & $i).get()
        discard v.put("n" & $i, $i).get()
        discard v.flush().get()
      discard side.applyFrames(v.exportFrames().get(), stopAtSeq = 8'u64).get()
      let img = baseDir / ("seq8_" & $finishBySave & ".cow")
      check side.backupTo(img).get() == 8'u64
      side.close()
      armFault(dir, ffTruncate, suffix = "wal.cow")
      let r = v.applySnapshotFromFile(img, allowRollback = true)
      let fired = gFailTriggered
      resetHooks()
      check r.isErr and fired
      check fileExists(dir / "rollback.cow")
      check v.readString("k").get() == "v8" and not v.exists("n9")
      check v.stats().walPoisoned
      if finishBySave:
        discard v.put("after", "x").get()
        check v.save().isOk
        check not fileExists(dir / "rollback.cow")
      v.close()
      let re = openVolume(dir).get()
      check re.readString("k").get() == "v8" and not re.exists("n9")
      check re.exists("after") == finishBySave
      check not fileExists(dir / "rollback.cow")
      re.close()

  test "a forward install after an unfinished committed install finishes the old one first, so reopen keeps the newer image":
    let baseDir = getTempDir() / ("nim_cow_m2_pendingfwd_" & $getCurrentProcessId())
    if dirExists(baseDir): removeDir(baseDir)
    defer:
      resetHooks()
      if dirExists(baseDir): removeDir(baseDir)
    createDir(baseDir)
    for fromFile in [false, true]:
      let dir = baseDir / ("v_" & $fromFile)
      let v = openVolume(dir, deleteData = true).get()
      let side = openVolume().get()
      for i in 1 .. 10:
        discard v.put("k", "v" & $i).get()
        discard v.flush().get()
      discard side.applyFrames(v.exportFrames().get(), stopAtSeq = 6'u64).get()
      let img6 = baseDir / ("seq6_" & $fromFile & ".cow")
      check side.backupTo(img6).get() == 6'u64
      # Leave the rollback install of seq 6 committed but unfinished.
      armFault(dir, ffTruncate, suffix = "wal.cow")
      check v.applySnapshotFromFile(img6, allowRollback = true).isErr
      resetHooks()
      check fileExists(dir / "rollback.cow")
      # Install a newer image of the same history (seq 9) on top.
      discard side.put("k", "side-v9").get()
      check side.flush().get() == 7'u64
      discard side.put("k", "side-v9b").get()
      discard side.flush().get()
      discard side.put("k", "side-v9c").get()
      check side.flush().get() == 9'u64
      let img9 = baseDir / ("seq9_" & $fromFile & ".cow")
      check side.backupTo(img9).get() == 9'u64
      side.close()
      let r =
        if fromFile: v.applySnapshotFromFile(img9)
        else: v.applySnapshot(cowBytes(readFile(img9)))
      check r.get() == 9'u64
      check not fileExists(dir / "rollback.cow")
      check v.readString("k").get() == "side-v9c"
      v.close()
      let re = openVolume(dir).get()
      check re.readString("k").get() == "side-v9c"
      check re.stats().writtenFrameSeq == 9'u64
      re.close()

# --- Cold audit: rollback install, forward install, durable sequence, dirs ---

type AuditFault = object
  op: FsFaultOp
  suffix: string ## Relative path of the target. Empty matches any path.
  used: bool

var gAuditFaults: seq[AuditFault]
var gAuditFired: int

proc auditFaultHook(
    op: FsFaultOp, path: string, extra: string, arg: int64
): Result[void, CowError] {.gcsafe, raises: [].} =
  ## Fails the first call of each armed `(op, suffix)` once.
  {.cast(gcsafe).}:
    if gTargetDir.len == 0 or not (path.len >= gTargetDir.len and path[0 ..< gTargetDir.len] == gTargetDir):
      return ok()
    for i in 0 ..< gAuditFaults.len:
      if not gAuditFaults[i].used and gAuditFaults[i].op == op and
          (gAuditFaults[i].suffix.len == 0 or relOf(gTargetDir, path) == gAuditFaults[i].suffix):
        gAuditFaults[i].used = true
        inc gAuditFired
        return err(cowErr(cowIo, "injected " & $op & " failure on " & relOf(gTargetDir, path)))
  ok()

proc armAuditFaults(dir: string, faults: openArray[(FsFaultOp, string)]) =
  gTargetDir = dir
  gAuditFaults.setLen(0)
  gAuditFired = 0
  for f in faults:
    gAuditFaults.add(AuditFault(op: f[0], suffix: f[1]))
  setFsFaultHook(auditFaultHook)

proc auditVolumeAt10(dir: string): tuple[v: Volume, snap8: seq[byte]] =
  ## A disk volume at seq 10 (`k = v10`, keys `n1..n10`) and a seq-8 image of
  ## the same history.
  let v = openVolume(dir, deleteData = true).get()
  let side = openVolume().get()
  defer: side.close()
  for i in 1 .. 10:
    discard v.put("k", "v" & $i).get()
    discard v.put("n" & $i, $i).get()
    discard v.flush(sync = true).get()
  discard side.applyFrames(v.exportFrames().get(), stopAtSeq = 8'u64).get()
  discard side.save().get()
  (v, side.exportSnapshotEx().get().bytes)

proc auditSeqOf(v: Volume): int =
  ## Returns 8 or 10 for an exact state of `auditVolumeAt10`, else -1.
  let k = v.readString("k")
  if k.isErr:
    return -1
  let s = if k.value == "v10": 10 elif k.value == "v8": 8 else: -1
  if s < 0:
    return -1
  for i in 1 .. 10:
    if v.exists("n" & $i) != (i <= s):
      return -1
  s

proc firstTraceIdx(op: FsFaultOp, relPath: string, fromIdx = 0): int =
  result = -1
  for i in fromIdx ..< gTrace.len:
    if gTrace[i].op == op and (relPath.len == 0 or gTrace[i].relPath == relPath):
      return i

suite "Cold audit: crash-safe installs, durable sequence and directory syncs":
  test "#1 a failed rename of rollback.cow to snapshot.cow keeps rollback.cow, and a reopen installs it":
    let baseDir = getTempDir() / ("nim_cow_audit1_" & $getCurrentProcessId())
    if dirExists(baseDir): removeDir(baseDir)
    defer:
      resetHooks()
      if dirExists(baseDir): removeDir(baseDir)
    let dir = baseDir / "v"
    var (v, snap8) = auditVolumeAt10(dir)
    # The install renames `rollback.cow.tmp` to `rollback.cow` first, then
    # (after the WAL is empty) `rollback.cow` to `snapshot.cow`.
    armAuditFaults(dir, [(ffRename, "rollback.cow")])
    let r = v.applySnapshot(snap8, allowRollback = true)
    let fired = gAuditFired
    resetHooks()
    check r.isErr and fired == 1
    # The committed image survives the failed rename.
    check fileExists(dir / "rollback.cow")
    check getFileSize(dir / "wal.cow") == 0
    # A power loss now keeps exactly these files. Reopen them elsewhere.
    let probe = baseDir / "probe"
    materializeDir(probe, m1DirFiles(dir))
    block:
      let re = openVolume(probe).get()
      check auditSeqOf(re) == 8
      check not fileExists(probe / "rollback.cow")
      re.close()
    v.close()
    let re = openVolume(dir).get()
    defer: re.close()
    check auditSeqOf(re) == 8
    check not fileExists(dir / "rollback.cow")

  test "#2 a failed commit-point sync whose cleanup also fails never empties the WAL":
    let baseDir = getTempDir() / ("nim_cow_audit2_" & $getCurrentProcessId())
    if dirExists(baseDir): removeDir(baseDir)
    defer:
      resetHooks()
      if dirExists(baseDir): removeDir(baseDir)
    for finishBySave in [true, false]:
      let dir = baseDir / ("v_" & $finishBySave)
      var (v, snap8) = auditVolumeAt10(dir)
      let walBefore = readFile(dir / "wal.cow")
      armAuditFaults(dir, [(ffFsyncDir, ""), (ffUnlink, "rollback.cow")])
      let r = v.applySnapshot(snap8, allowRollback = true)
      let fired = gAuditFired
      resetHooks()
      check r.isErr and fired == 2
      # The name `rollback.cow` is possibly not durable, so the WAL stays.
      check readFile(dir / "wal.cow") == walBefore
      check fileExists(dir / "rollback.cow")
      # RAM shows the image that a reopen installs, and WAL writes wait.
      check auditSeqOf(v) == 8
      check v.stats().walPoisoned
      check v.flush(sync = true).isErr
      # Each file state that a crash can keep reopens to seq 10 or seq 8.
      for withRollback in [true, false]:
        var files = m1DirFiles(dir)
        if not withRollback:
          files.del("rollback.cow")
        let probe = baseDir / "probe"
        materializeDir(probe, files)
        let pv = openVolume(probe).get()
        check auditSeqOf(pv) == (if withRollback: 8 else: 10)
        pv.close()
      if finishBySave:
        discard v.put("after", "x").get()
        check v.save().isOk
        check not fileExists(dir / "rollback.cow")
      v.close()
      let re = openVolume(dir).get()
      check re.readString("k").get() == "v8" and not re.exists("n9")
      check re.exists("after") == finishBySave
      re.close()

  test "#2 a reopen syncs the directory before it empties the WAL of a pending rollback.cow":
    let baseDir = getTempDir() / ("nim_cow_audit2b_" & $getCurrentProcessId())
    if dirExists(baseDir): removeDir(baseDir)
    defer:
      resetHooks()
      if dirExists(baseDir): removeDir(baseDir)
    let dir = baseDir / "v"
    var (v, snap8) = auditVolumeAt10(dir)
    armAuditFaults(dir, [(ffTruncate, "wal.cow")])
    check v.applySnapshot(snap8, allowRollback = true).isErr
    resetHooks()
    check fileExists(dir / "rollback.cow")
    v.close()
    gTargetDir = dir
    gTrace.setLen(0)
    setFsTraceHook(testTraceHook)
    let re = openVolume(dir).get()
    setFsTraceHook(nil)
    defer: re.close()
    check auditSeqOf(re) == 8
    let syncIdx = firstTraceIdx(ffFsyncDir, "")
    let truncIdx = firstTraceIdx(ffTruncate, "wal.cow")
    check syncIdx >= 0 and truncIdx >= 0 and syncIdx < truncIdx

  test "#3 a forward applySnapshot(sync = false) syncs the directory after the snapshot rename and before the WAL shrinks":
    let baseDir = getTempDir() / ("nim_cow_audit3_" & $getCurrentProcessId())
    if dirExists(baseDir): removeDir(baseDir)
    defer:
      resetHooks()
      if dirExists(baseDir): removeDir(baseDir)
    let dir = baseDir / "f"
    let f = openVolume(dir, deleteData = true).get()
    for i in 1 .. 10:
      discard f.put("n" & $i, $i).get()
      discard f.flush(sync = true).get()
    # A leader of the same history at seq 12.
    let leader = openVolume().get()
    defer: leader.close()
    discard leader.applyFrames(f.exportFrames().get()).get()
    for i in 11 .. 12:
      discard leader.put("n" & $i, $i).get()
      discard leader.flush().get()
    discard leader.save().get()
    let snap12 = leader.exportSnapshotEx().get()
    check snap12.snapSeq == 12'u64
    let initial = m1DirFiles(dir)
    gTargetDir = dir
    gTrace.setLen(0)
    setFsTraceHook(testTraceHook)
    check f.applySnapshot(snap12.bytes, sync = false).get() == 12'u64
    setFsTraceHook(nil)
    f.close()
    let renIdx = firstTraceIdx(ffRename, "snapshot.cow.tmp")
    check renIdx >= 0 and gTrace[renIdx].relExtra == "snapshot.cow"
    let syncIdx = firstTraceIdx(ffFsyncDir, "", renIdx + 1)
    let truncIdx = firstTraceIdx(ffTruncate, "wal.cow", renIdx + 1)
    check syncIdx > renIdx and truncIdx > syncIdx
    # No crash image loses one of the ten durable frames.
    let probe = baseDir / "probe"
    for img in synthesizeCrashImages(gTrace, initial):
      materializeDir(probe, img)
      let rv = openVolume(probe)
      check rv.isOk
      if rv.isOk:
        let pv = rv.value
        for i in 1 .. 10:
          check pv.exists("n" & $i)
        pv.close()

  test "#4 applySnapshotFromFile refuses a source footer that changes after the verification pass":
    let baseDir = getTempDir() / ("nim_cow_audit4_" & $getCurrentProcessId())
    if dirExists(baseDir): removeDir(baseDir)
    createDir(baseDir)
    defer:
      setArenaAllocFaultHook(nil)
      if dirExists(baseDir): removeDir(baseDir)
    let src = openVolume().get()
    defer: src.close()
    for i in 1 .. 4:
      discard src.put("s" & $i, "src-" & $i).get()
      discard src.flush().get()
    discard src.save().get()
    let srcPath = baseDir / "image.cow"
    check src.backupTo(srcPath).get() == 4'u64
    let image = readFile(srcPath)
    var mutatePath {.global.}: string
    mutatePath = srcPath
    proc flipFooterOnce(cap: uint64): bool {.gcsafe, raises: [].} =
      {.cast(gcsafe).}:
        if mutatePath.len > 0:
          try:
            var data = readFile(mutatePath)
            data[^1] = char(uint8(data[^1]) xor 0xFF'u8)
            writeFile(mutatePath, data)
          except CatchableError, IOError:
            discard
          mutatePath = ""
      false
    for mode in ["disk-forward", "disk-rollback", "ram"]:
      writeFile(srcPath, image)
      mutatePath = srcPath
      let dir = baseDir / mode
      let dst =
        if mode == "ram": openVolume().get()
        else: openVolume(dir, deleteData = true).get()
      if mode == "disk-rollback":
        for i in 1 .. 6:
          discard dst.put("d" & $i, $i).get()
          discard dst.flush(sync = true).get()
      setArenaAllocFaultHook(flipFooterOnce)
      let r = dst.applySnapshotFromFile(srcPath, allowRollback = mode == "disk-rollback")
      setArenaAllocFaultHook(nil)
      check mutatePath.len == 0
      check r.isErr and r.error.kind == cowCorrupt
      check not dst.exists("s1")
      if mode == "ram":
        dst.close()
        continue
      check dst.exists("d1") == (mode == "disk-rollback")
      check not fileExists(dir / "snapshot.cow.tmp") and not fileExists(dir / "rollback.cow.tmp")
      check not fileExists(dir / "rollback.cow")
      dst.close()
      # The directory reopens with its old state.
      let re = openVolume(dir).get()
      check not re.exists("s1") and re.exists("d1") == (mode == "disk-rollback")
      re.close()
    # The same file installs once it is stable again.
    writeFile(srcPath, image)
    let ok1 = openVolume().get()
    defer: ok1.close()
    check ok1.applySnapshotFromFile(srcPath).get() == 4'u64
    check ok1.readString("s4").get() == "src-4"

  test "#19 flush(sync = true) promotes durableFrameSeq only after the directory sync succeeds":
    let dir = getTempDir() / ("nim_cow_audit19_" & $getCurrentProcessId())
    if dirExists(dir): removeDir(dir)
    defer:
      resetHooks()
      if dirExists(dir): removeDir(dir)
    let v = openVolume(dir, deleteData = true).get()
    defer: v.close()
    discard v.put("a", "1").get()
    check v.flush(sync = false).get() == 1'u64
    check v.stats().durableFrameSeq == 0'u64
    armAuditFaults(dir, [(ffFsyncDir, "")])
    let r = v.flush(sync = true)
    let fired = gAuditFired
    resetHooks()
    check r.isErr and fired == 1
    # `wal.cow` was synced, but its name is possibly not durable.
    check v.stats().durableFrameSeq == 0'u64 and not v.stats().walSynced
    check v.exportFramesEx().get().lastSeq == 0'u64
    check v.flush(sync = true).get() == 1'u64
    check v.stats().durableFrameSeq == 1'u64 and v.stats().walSynced

  test "#33 a retry after a failed parent sync syncs the parent of an empty store directory again":
    let base = getTempDir() / ("nim_cow_audit33_" & $getCurrentProcessId())
    if dirExists(base): removeDir(base)
    createDir(base)
    defer:
      resetHooks()
      if dirExists(base): removeDir(base)
    for kind in ["volume", "segments"]:
      let target = base / kind / "a" / "store"
      # 1. A failed sync removes the empty directories that the open made.
      armAuditFaults(base, [(ffFsyncDir, "")])
      let failed =
        if kind == "volume": openVolume(target).isErr
        else: openSegmentStore(target).isErr
      resetHooks()
      check failed and gAuditFired == 1
      check not dirExists(base / kind)
      # 2. If the directories stay (for example the removal failed), the next
      #    open of the empty store syncs the parent again.
      createDir(target)
      gTargetDir = base
      gTrace.setLen(0)
      setFsTraceHook(testTraceHook)
      if kind == "volume":
        openVolume(target).get().close()
      else:
        openSegmentStore(target).get().close()
      setFsTraceHook(nil)
      check firstTraceIdx(ffFsyncDir, kind / "a") >= 0

  test "#34 deleteMeta(sync = true) and syncAll retry the directory sync of an earlier unlink":
    let dir = getTempDir() / ("nim_cow_audit34_" & $getCurrentProcessId())
    if dirExists(dir): removeDir(dir)
    defer:
      resetHooks()
      if dirExists(dir): removeDir(dir)
    let s = openSegmentStore(dir, deleteData = true).get()
    defer: s.close()
    for useSyncAll in [false, true]:
      s.writeMeta("m", "body").get()
      armAuditFaults(dir, [(ffFsyncDir, "")])
      let r = s.deleteMeta("m", sync = true)
      let fired = gAuditFired
      resetHooks()
      check r.isErr and fired == 1
      check not fileExists(dir / "meta_m.meta")
      gTargetDir = dir
      gTrace.setLen(0)
      setFsTraceHook(testTraceHook)
      if useSyncAll:
        check s.syncAll().isOk
      else:
        # The file is already gone, and the retry still syncs the directory.
        check s.deleteMeta("m", sync = true).get() == false
      setFsTraceHook(nil)
      check firstTraceIdx(ffFsyncDir, "") >= 0
      # Once the sync succeeded, an absent name needs no new sync.
      gTrace.setLen(0)
      setFsTraceHook(testTraceHook)
      check s.deleteMeta("m", sync = true).get() == false
      setFsTraceHook(nil)
      check firstTraceIdx(ffFsyncDir, "") < 0

# --- Convergence audit: recovery, flush, install and segment repair faults ---

import std/importutils
import ../cow/private/cmem
import ../cow/private/wal

var gConvProbeVol: Volume
var gConvProbeOn = false
var gConvDurableAtDirSync: seq[uint64]

proc convDurableProbeHook(
    op: FsFaultOp, path: string, extra: string, arg: int64
): Result[void, CowError] {.gcsafe, raises: [].} =
  ## Records `durableFrameSeq` at each directory sync, then runs the armed
  ## audit faults.
  {.cast(gcsafe).}:
    if gConvProbeOn and op == ffFsyncDir:
      gConvDurableAtDirSync.add(gConvProbeVol.stats().durableFrameSeq)
  auditFaultHook(op, path, extra, arg)

proc liveFileSize(path: string): int64 =
  ## Queries the live file size via an open handle. On Windows NTFS,
  ## `std/os.getFileSize(path)` uses `FindFirstFileW` (directory index cache),
  ## which can report a stale size for an open, un-fsynced file.
  let f = open(path, fmRead)
  defer: f.close()
  f.getFileSize()

var gConvMetaStore: SegmentStore
var gConvMetaVerify: seq[CowErrorKind]
var gConvMetaVerifyOk = 0
when defined(windows) and compileOption("threads"):
  var gConvMetaStart: Atomic[bool]

  proc convWinVerifyWorker(storeId: uint32) {.thread.} =
    while not gConvMetaStart.load(moAcquire):
      sleep(1)
    let sr = segmentStoreById(storeId)
    if sr.isErr:
      {.cast(gcsafe).}:
        gConvMetaVerify.add(sr.error.kind)
      return
    let r = sr.value.verify()
    {.cast(gcsafe).}:
      if r.isOk:
        inc gConvMetaVerifyOk
      else:
        gConvMetaVerify.add(r.error.kind)

proc convVerifyAfterMetaUnlink(
    op: FsFaultOp, path: string, data: openArray[byte], extra: string, arg: int64
) {.gcsafe, raises: [].} =
  ## Runs `verify` just after the unlink of a metadata file, before
  ## `deleteMeta` continues. On Windows, `deleteMeta` holds the reader drain
  ## across the unlink, so we trigger a concurrent thread instead of calling
  ## `verify` synchronously on the thread that holds the lock.
  {.cast(gcsafe).}:
    if op == ffUnlink and path.endsWith("meta_m.meta"):
      when defined(windows) and compileOption("threads"):
        gConvMetaStart.store(true, moRelease)
      elif not defined(windows):
        let r = gConvMetaStore.verify()
        if r.isOk:
          inc gConvMetaVerifyOk
        else:
          gConvMetaVerify.add(r.error.kind)

var gConvReadStore: SegmentStore
var gConvReadAt = -1'i64
var gConvReadBusy = false
var gConvReadPay = ""
var gConvReadNewLoc: SegmentLoc
var gConvReadFired = 0
when defined(windows) and compileOption("threads"):
  var gConvWinRepairStart: Atomic[bool]

  proc convWinRepairWorker(args: tuple[storeId: uint32, pay: string]) {.thread.} =
    while not gConvWinRepairStart.load(moAcquire):
      sleep(1)
    let sr = segmentStoreById(args.storeId)
    if sr.isErr:
      return
    let s = sr.value
    let ir = s.iterRecords(1'u64,
      proc(l: SegmentLoc, d: openArray[byte]): bool {.gcsafe, raises: [].} = true)
    if ir.isOk and ir.value.truncatedTail:
      let ar = s.append(1'u64, args.pay, sync = true)
      if ar.isOk:
        {.cast(gcsafe).}:
          gConvReadNewLoc = ar.value
          inc gConvReadFired

  proc convWinRepairOnRead(path: string, offset: int64, length: int) {.gcsafe, raises: [].} =
    {.cast(gcsafe).}:
      if gConvReadAt < 0 or offset != gConvReadAt or
          not path.endsWith("seg_0000000000000001.dat"):
        return
      gConvReadAt = -1
      gConvWinRepairStart.store(true, moRelease)

proc convRepairOnRead(path: string, offset: int64, length: int) {.gcsafe, raises: [].} =
  ## At the armed offset of segment 1, just before the read: a scan from
  ## offset 0 cuts the bad tail and adds 1 to `tailTruncCount`, and an append
  ## puts a new record at that offset.
  {.cast(gcsafe).}:
    if gConvReadBusy or gConvReadAt < 0 or offset != gConvReadAt or
        not path.endsWith("seg_0000000000000001.dat"):
      return
    gConvReadBusy = true
    gConvReadAt = -1
    let s = gConvReadStore
    let ir = s.iterRecords(1'u64,
      proc(l: SegmentLoc, d: openArray[byte]): bool {.gcsafe, raises: [].} = true)
    if ir.isOk and ir.value.truncatedTail:
      let ar = s.append(1'u64, gConvReadPay, sync = true)
      if ar.isOk:
        gConvReadNewLoc = ar.value
        inc gConvReadFired
    gConvReadBusy = false

proc convWalFrames(wal: string): seq[string] =
  ## Splits the bytes of a valid `wal.cow` into its frames.
  var pos = 0
  while pos < wal.len:
    var h: WalHeader
    doAssert checkWalHeader(wal.toOpenArrayByte(pos, pos + WalHeaderSize - 1), h) == whcValid
    let n = WalHeaderSize + int(h.payloadLen)
    result.add(wal[pos ..< pos + n])
    pos += n

proc convFollowerAt10(dir: string): tuple[f: Volume, snap12: seq[byte]] =
  ## A disk follower at seq 10 (keys `n1..n10`, each frame synced) and a
  ## seq-12 image of the same history.
  let f = openVolume(dir, deleteData = true).get()
  for i in 1 .. 10:
    discard f.put("n" & $i, $i).get()
    discard f.flush(sync = true).get()
  let leader = openVolume().get()
  defer: leader.close()
  discard leader.applyFrames(f.exportFrames().get()).get()
  for i in 11 .. 12:
    discard leader.put("n" & $i, $i).get()
    discard leader.flush().get()
  discard leader.save().get()
  (f, leader.exportSnapshotEx().get().bytes)

suite "Convergence audit: recovery, flush and install durability, segment repair and metadata races":
  test "#C2 a failed directory sync after crash(corruptTail = true) cuts the tail but keeps durableFrameSeq":
    let dir = getTempDir() / ("nim_cow_conv2_" & $getCurrentProcessId())
    if dirExists(dir): removeDir(dir)
    defer:
      resetHooks()
      if dirExists(dir): removeDir(dir)
    block:
      let v = openVolume(dir, deleteData = true).get()
      defer: v.close()
      for i in 1 .. 2:
        discard v.put("s" & $i, $i).get()
        discard v.flush(sync = true).get()
      discard v.put("u", "unsynced").get()
      discard v.flush(sync = false).get()
      check v.stats().durableFrameSeq == 2'u64 and v.stats().writtenFrameSeq == 3'u64
      let walLen = liveFileSize(dir / "wal.cow")
      check walLen == int64(v.stats().walBytes)
      armAuditFaults(dir, [(ffFsyncDir, "")])
      let r = v.crash(corruptTail = true)
      let fired = gAuditFired
      resetHooks()
      check r.isErr and fired == 1
      # The recovery cut the torn tail and synced `wal.cow`, but the name of
      # the file is possibly not durable. Frame 3 is not durable yet.
      check liveFileSize(dir / "wal.cow") == walLen
      check v.stats().durableFrameSeq == 2'u64 and not v.stats().walSynced
      check v.stats().writtenFrameSeq == 3'u64 and not v.stats().walPoisoned
      check v.exportFramesEx().get().lastSeq == 2'u64
      # The next frame follows frame 3 at the end of the cut file.
      discard v.put("after", "x").get()
      check v.flush(sync = true).get() == 4'u64
      check v.stats().durableFrameSeq == 4'u64
      check v.verify().isOk
    let re = openVolume(dir).get()
    defer: re.close()
    check re.stats().writtenFrameSeq == 4'u64
    for k in ["s1", "s2", "u", "after"]:
      check re.exists(k)

  test "#C3 flush(sync = true) and closeChecked(flushFirst = true) work after a forward install with no wal.cow fails its directory sync":
    let dir = getTempDir() / ("nim_cow_conv3_" & $getCurrentProcessId())
    if dirExists(dir): removeDir(dir)
    defer:
      resetHooks()
      if dirExists(dir): removeDir(dir)
    let leader = openVolume().get()
    defer: leader.close()
    discard leader.save().get()
    let snap0 = leader.exportSnapshotEx().get()
    check snap0.snapSeq == 0'u64
    block:
      let f = openVolume(dir, deleteData = true).get()
      # The follower takes the history of the leader with a seq-0 snapshot.
      check f.applySnapshot(snap0.bytes).get() == 0'u64
      check fileExists(dir / "snapshot.cow") and not fileExists(dir / "wal.cow")
      for i in 1 .. 3:
        discard leader.put("k" & $i, $i).get()
        discard leader.flush().get()
      discard leader.save().get()
      let snap3 = leader.exportSnapshotEx().get()
      armAuditFaults(dir, [(ffFsyncDir, "")])
      let r = f.applySnapshot(snap3.bytes)
      let fired = gAuditFired
      resetHooks()
      check r.isErr and fired == 1
      check not fileExists(dir / "wal.cow")
      check f.stats().durableFrameSeq == 0'u64 and not f.stats().walSynced
      # The retry has no WAL data to sync. It syncs the directory only.
      gTargetDir = dir
      gTrace.setLen(0)
      setFsTraceHook(testTraceHook)
      check f.flush(sync = true).get() == 3'u64
      setFsTraceHook(nil)
      check firstTraceIdx(ffFsyncDir, "") >= 0 and firstTraceIdx(ffSync, "wal.cow") < 0
      check f.stats().durableFrameSeq == 3'u64 and f.stats().walSynced
      check not fileExists(dir / "wal.cow")
      check f.closeChecked(flushFirst = true).isOk
    # The same failure, then a close with `flushFirst = true` and no flush.
    let dir2 = dir & "_close"
    if dirExists(dir2): removeDir(dir2)
    defer:
      if dirExists(dir2): removeDir(dir2)
    block:
      let f = openVolume(dir2, deleteData = true).get()
      check f.applySnapshot(snap0.bytes).get() == 0'u64
      armAuditFaults(dir2, [(ffFsyncDir, "")])
      check f.applySnapshot(leader.exportSnapshotEx().get().bytes).isErr
      resetHooks()
      check f.closeChecked(flushFirst = true).isOk
    for d in [dir, dir2]:
      let re = openVolume(d).get()
      check re.stats().writtenFrameSeq == 3'u64 and re.readString("k3").get() == "3"
      re.close()

  test "#C4 an install never shows a frame as durable before the directory sync of its commit point":
    let baseDir = getTempDir() / ("nim_cow_conv4_" & $getCurrentProcessId())
    if dirExists(baseDir): removeDir(baseDir)
    defer:
      gConvProbeOn = false
      gConvProbeVol = Volume()
      resetHooks()
      if dirExists(baseDir): removeDir(baseDir)
    # 1. A rollback install whose commit-point sync and cleanup both fail.
    block:
      let dir = baseDir / "rollback"
      var (v, snap8) = auditVolumeAt10(dir)
      check v.stats().durableFrameSeq == 10'u64
      armAuditFaults(dir, [(ffFsyncDir, ""), (ffUnlink, "rollback.cow")])
      let r = v.applySnapshot(snap8, allowRollback = true)
      let fired = gAuditFired
      resetHooks()
      check r.isErr and fired == 2
      check auditSeqOf(v) == 8 and v.stats().walPoisoned
      # A power loss can remove the name `rollback.cow`, so no frame of the
      # history in RAM is durable.
      check v.stats().durableFrameSeq == 0'u64 and not v.stats().walSynced
      check v.save().isOk
      check v.stats().durableFrameSeq == 8'u64
      v.close()
    # 2. A forward install: other threads see `durableFrameSeq` while the
    #    directory sync runs. A failed sync keeps it, and a retry promotes it.
    for failSync in [false, true]:
      let dir = baseDir / ("forward_" & $failSync)
      var (f, snap12) = convFollowerAt10(dir)
      check f.stats().durableFrameSeq == 10'u64
      gTargetDir = dir
      gAuditFaults.setLen(0)
      gAuditFired = 0
      if failSync:
        gAuditFaults.add(AuditFault(op: ffFsyncDir, suffix: ""))
      gConvProbeVol = f
      gConvDurableAtDirSync.setLen(0)
      gConvProbeOn = true
      setFsFaultHook(convDurableProbeHook)
      let r = f.applySnapshot(snap12)
      gConvProbeOn = false
      gConvProbeVol = Volume()
      resetHooks()
      check gConvDurableAtDirSync.len >= 1
      for seen in gConvDurableAtDirSync:
        check seen == 10'u64
      if failSync:
        check r.isErr
        check f.stats().durableFrameSeq == 10'u64 and not f.stats().walSynced
        check f.flush(sync = true).get() == 12'u64
      else:
        check r.get() == 12'u64
      check f.stats().durableFrameSeq == 12'u64 and f.stats().walSynced
      f.close()
      let re = openVolume(dir).get()
      check re.stats().writtenFrameSeq == 12'u64 and re.exists("n12")
      re.close()

  test "#C5 verify accepts stale frames before the live frames, and refuses a stale frame after a live frame":
    let dir = getTempDir() / ("nim_cow_conv5_" & $getCurrentProcessId())
    if dirExists(dir): removeDir(dir)
    defer:
      resetHooks()
      if dirExists(dir): removeDir(dir)
    var (f, snap12) = convFollowerAt10(dir)
    defer: f.close()
    # The WAL cannot shrink, so it keeps frames 1..10 before the next frame.
    armAuditFaults(dir, [(ffTruncate, "wal.cow")])
    let r = f.applySnapshot(snap12)
    let fired = gAuditFired
    resetHooks()
    check r.isErr and fired == 1
    discard f.put("live", "13").get()
    check f.flush(sync = true).get() == 13'u64
    let wal = readFile(dir / "wal.cow")
    let frames = convWalFrames(wal)
    check frames.len == 11
    check f.verify().isOk
    # Move frame 1 after frame 13. The size, each checksum and the last frame
    # stay correct, so only the order shows the damage.
    let moved = frames[1 .. 9].join("") & frames[10] & frames[0]
    check moved.len == wal.len
    writeFile(dir / "wal.cow", moved)
    let bad = f.verify()
    check bad.isErr and bad.error.kind == cowCorrupt
    writeFile(dir / "wal.cow", wal)
    check f.verify().isOk

  test "#C7 iterRecords with startOffset > 0 on a segment without a header changes nothing":
    let dir = getTempDir() / ("nim_cow_conv7_" & $getCurrentProcessId())
    if dirExists(dir): removeDir(dir)
    defer:
      resetHooks()
      if dirExists(dir): removeDir(dir)
    proc failSyncAndTrunc(
        op: FsFaultOp, path: string, extra: string, arg: int64
    ): Result[void, CowError] {.gcsafe, raises: [].} =
      if (op == ffSync or op == ffTruncate) and path.endsWith(".dat"):
        return err(cowErr(cowIo, "injected " & $op & " failure on new segment"))
      ok()
    let cb = proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} = true
    # Disk: a failed first append leaves a poisoned file with no tracked size.
    block:
      let s = openSegmentStore(dir).get()
      defer: s.close()
      setFsFaultHook(failSyncAndTrunc)
      check s.append(1'u64, "hello", sync = true).isErr
      setFsFaultHook(nil)
      let datP = dir / "seg_0000000000000001.dat"
      let before = readFile(datP)
      check before.len > 0
      let r = s.iterRecords(1'u64, cb, startOffset = uint32(SegHeaderSize))
      check r.isErr and r.error.kind == cowInvalidArg
      check readFile(datP) == before
      check s.append(1'u64, "blocked", sync = true).isErr
      # A scan from offset 0 repairs the segment.
      check s.iterRecords(1'u64, cb).get().truncatedTail
      check s.readString(s.append(1'u64, "ok", sync = true).get()).get() == "ok"
    # RAM: no public operation leaves fewer than `SegHeaderSize` bytes, so
    # make that state directly.
    block:
      let s = openSegmentStore().get()
      defer: s.close()
      discard s.append(1'u64, "hello").get()
      privateAccess(SegmentStore)
      privateAccess(typeof(s.raw[]))
      privateAccess(typeof(s.raw.ramData.data[0]))
      privateAccess(typeof(s.raw.datSizes.data[0]))
      proc ramLen(s: SegmentStore): int =
        for i in 0 ..< s.raw.ramData.len:
          if s.raw.ramData[i].segId == 1'u64:
            return s.raw.ramData[i].buf.len
        -1
      for i in 0 ..< s.raw.ramData.len:
        if s.raw.ramData[i].segId == 1'u64:
          s.raw.ramData[i].buf.setLen(10)
      for i in 0 ..< s.raw.datSizes.len:
        if s.raw.datSizes[i].segId == 1'u64:
          s.raw.datSizes[i].incarnation = 0'u64
          s.raw.datSizes[i].size = 10'u64
      s.raw.poisonedSegs.add(1'u64)
      let r = s.iterRecords(1'u64, cb, startOffset = uint32(SegHeaderSize))
      check r.isErr and r.error.kind == cowInvalidArg
      check ramLen(s) == 10 and s.stats().poisonedSegments == 1
      check s.iterRecords(1'u64, cb).get().truncatedTail
      check ramLen(s) == 0 and s.stats().poisonedSegments == 0

  test "#C8 deleteMeta stops the tracking before the unlink, so a concurrent verify never sees a missing file":
    let dir = getTempDir() / ("nim_cow_conv8_" & $getCurrentProcessId())
    if dirExists(dir): removeDir(dir)
    defer:
      resetHooks()
      gConvMetaStore = SegmentStore()
      if dirExists(dir): removeDir(dir)
    let s = openSegmentStore(dir, deleteData = true).get()
    defer: s.close()
    # 1. A failed unlink keeps the tracking.
    s.writeMeta("m", "body").get()
    let metaBytes = s.stats().metaBytes
    armAuditFaults(dir, [(ffUnlink, "meta_m.meta")])
    let failed = s.deleteMeta("m")
    let fired = gAuditFired
    resetHooks()
    check failed.isErr and fired == 1
    check s.listMeta().get() == @["m"] and s.stats().metaBytes == metaBytes
    check s.verify().isOk
    # 2. `verify` runs just after the unlink, before `deleteMeta` returns.
    gConvMetaStore = s
    gConvMetaVerify.setLen(0)
    gConvMetaVerifyOk = 0
    gTargetDir = dir
    when defined(windows):
      when compileOption("threads"):
        gConvMetaStart.store(false, moRelaxed)
        var vt: Thread[uint32]
        createThread(vt, convWinVerifyWorker, s.id())
        setFsTraceHook(convVerifyAfterMetaUnlink)
        check s.deleteMeta("m").get()
        setFsTraceHook(nil)
        gConvMetaStart.store(true, moRelease)
        joinThread(vt)
        gConvMetaStore = SegmentStore()
        check gConvMetaVerifyOk == 1 and gConvMetaVerify.len == 0
      else:
        check s.deleteMeta("m").get()
        gConvMetaStore = SegmentStore()
        check s.verify().isOk
    else:
      setFsTraceHook(convVerifyAfterMetaUnlink)
      check s.deleteMeta("m").get()
      setFsTraceHook(nil)
      gConvMetaStore = SegmentStore()
      check gConvMetaVerifyOk == 1 and gConvMetaVerify.len == 0
    check s.listMeta().get().len == 0 and s.stats().metaBytes == 0'u64

  test "#C9 a failed sync after the header write of a tail repair keeps the new identity, so a retry repairs the segment":
    let dir = getTempDir() / ("nim_cow_conv9_" & $getCurrentProcessId())
    if dirExists(dir): removeDir(dir)
    defer:
      resetHooks()
      if dirExists(dir): removeDir(dir)
    let cb = proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} = true
    block:
      let s = openSegmentStore(dir, deleteData = true).get()
      defer: s.close()
      for i in 1 .. 3:
        discard s.append(1'u64, "rec-" & $i, sync = true).get()
      s.crash(corruptSegId = 1'u64, corruptTail = true).get()
      # The first sync of the `.dat` in the repair follows the header write.
      armFault(dir, ffSync, after = 1, suffix = "seg_0000000000000001.dat")
      let r = s.iterRecords(1'u64, cb)
      let triggered = gFailTriggered
      resetHooks()
      check triggered and r.isErr and r.error.kind == cowIo
      check s.stats().poisonedSegments == 1
      check s.append(1'u64, "blocked").isErr
      let retry = s.iterRecords(1'u64, cb)
      check retry.isOk
      if retry.isOk:
        check retry.value.count == 3 and retry.value.truncatedTail
      check s.stats().poisonedSegments == 0
      check s.readString(s.append(1'u64, "after", sync = true).get()).get() == "after"
      check s.verify().isOk
    let re = openSegmentStore(dir).get()
    defer: re.close()
    check re.iterRecords(1'u64, cb).get().count == 4

  test "#C10 a repair and an append between the identity check and the read give cowStaleHandle to a cursor and a read":
    let dir = getTempDir() / ("nim_cow_conv10_" & $getCurrentProcessId())
    if dirExists(dir): removeDir(dir)
    defer:
      resetHooks()
      gConvReadStore = SegmentStore()
      if dirExists(dir): removeDir(dir)
    let datP = dir / "seg_0000000000000001.dat"
    # 1. A cursor reads the place of a torn tail.
    block:
      let s = openSegmentStore(dir, deleteData = true).get()
      defer: s.close()
      for i in 1 .. 3:
        discard s.append(1'u64, "c" & $i, sync = true).get()
      let goodLen = s.segmentDataBytes(1'u64)
      s.crash(corruptSegId = 1'u64, corruptTail = true).get()
      let tornLen = s.segmentDataBytes(1'u64)
      let c = s.openSegmentCursor(1'u64).get()
      check c.dataString() == "c1"
      gConvReadStore = s
      gConvReadFired = 0
      # The new record fills the place of the torn tail exactly.
      gConvReadPay = repeat('N', int(tornLen - goodLen) - SegRecordHeaderSize)
      gConvReadAt = int64(goodLen)
      setFsReadHook(convRepairOnRead)
      check c.next() and c.dataString() == "c2"
      check c.next() and c.dataString() == "c3"
      check not c.next()
      setFsReadHook(nil)
      gConvReadStore = SegmentStore()
      check gConvReadFired == 1
      check c.status().isErr and c.status().error.kind == cowStaleHandle
      c.close()
      check gConvReadNewLoc.tailTruncCount == 1'u32
      check s.readString(gConvReadNewLoc).get() == gConvReadPay
    # 2. A read of a locator whose record a repair cuts and an append replaces
    #    with a longer record.
    block:
      let s = openSegmentStore(dir, deleteData = true).get()
      defer: s.close()
      discard s.append(1'u64, "d1", sync = true).get()
      let l2 = s.append(1'u64, "d2", sync = true).get()
      # Damage the payload of the last record, so a scan cuts it.
      var bytes = readFile(datP)
      let p = int(l2.offset) + SegRecordHeaderSize
      bytes[p] = char(uint8(bytes[p]) xor 0xFF'u8)
      writeFile(datP, bytes)
      gConvReadStore = s
      gConvReadFired = 0
      gConvReadPay = "a-longer-payload"
      gConvReadAt = int64(l2.offset)
      when defined(windows):
        # On Windows, `iterRecords` drains `activeReads` before truncating, so
        # a concurrent repair runs on another thread and waits for `s.read(l2)`
        # instead of interleaving inside it.
        when compileOption("threads"):
          gConvWinRepairStart.store(false, moRelaxed)
          var rt: Thread[tuple[storeId: uint32, pay: string]]
          createThread(rt, convWinRepairWorker, (s.id(), gConvReadPay))
          setFsReadHook(convWinRepairOnRead)
          let rd = s.read(l2)
          setFsReadHook(nil)
          gConvWinRepairStart.store(true, moRelease)
          joinThread(rt)
          gConvReadStore = SegmentStore()
          check gConvReadFired == 1
          check rd.isErr and rd.error.kind in {cowBitRot, cowCorrupt, cowStaleHandle}
          check gConvReadNewLoc.offset == l2.offset
          check s.readString(gConvReadNewLoc).get() == gConvReadPay
        else:
          let rd = s.read(l2)
          gConvReadStore = SegmentStore()
          check rd.isErr and rd.error.kind == cowBitRot
      else:
        setFsReadHook(convRepairOnRead)
        let rd = s.read(l2)
        setFsReadHook(nil)
        gConvReadStore = SegmentStore()
        check gConvReadFired == 1
        check rd.isErr and rd.error.kind == cowStaleHandle
        check gConvReadNewLoc.offset == l2.offset
        check s.readString(gConvReadNewLoc).get() == gConvReadPay
