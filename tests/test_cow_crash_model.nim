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

import std/[os, tables, unittest]
when compileOption("threads"):
  import std/[atomics, typedthreads]
import ../cow
import ../cow/private/fsops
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

proc synthesizeCrashImages(trace: seq[TraceEvent]): seq[Table[string, seq[byte]]] =
  ## Mini-ALICE POSIX crash-image generator:
  ## Tracks durable file data (committed by `ffSync`) and durable directory entries
  ## (committed by `ffFsyncDir`). At every barrier and intermediate step, emits:
  ## - durable baseline (all un-fsynced writes/dir-ops dropped),
  ## - each prefix of un-fsynced ops,
  ## - torn half-writes of each un-fsynced `ffWrite`, and
  ## - out-of-order single-op subsets (e.g. un-fsynced rename/create landing ahead
  ##   of another un-fsynced write, modeling ext4/xfs page-cache reordering).
  var durable = initTable[string, seq[byte]]()
  var live = initTable[string, seq[byte]]()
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

  proc barrierFaultHook(
      op: FsFaultOp, path: string, extra: string, arg: int64
  ): Result[void, CowError] {.gcsafe, raises: [].} =
    if op == ffSync and path.len >= 7 and path[path.len - 7 .. ^1] == "wal.cow":
      if gBarrierActive.exchange(false, moAcquireRelease):
        gBarrierEntered.store(true, moRelease)
        while not gBarrierRelease.load(moAcquire):
          sleep(1)
    ok()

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
