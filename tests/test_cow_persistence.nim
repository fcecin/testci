## Persistence, compaction, garbage-tail recovery, replication, and point-in-time
## time-travel tests for `nim-cow`.

import std/[os, unittest]
import ../cow

proc countSync(ctx: pointer, v: Volume, ev: VolumeFlushEvent) {.nimcall, gcsafe, raises: [].} =
  if ev.synced: inc cast[ptr int](ctx)[]

proc liveFileSize(path: string): int64 =
  ## Queries the live file size via an open handle. On Windows NTFS,
  ## `std/os.getFileSize(path)` uses `FindFirstFileW` (parent directory index),
  ## which can report a stale `0` for a newly created, open, un-fsynced file.
  let f = open(path, fmRead)
  defer: f.close()
  f.getFileSize()

suite "nim-cow persistence, WAL recovery, replication, and point-in-time replay":
  test "directory persistence survives close/reopen, drops unflushed writes, and compacts on save()":
    let dir = getTempDir() / ("nim_cow_test_persist_" & $getCurrentProcessId())
    defer:
      if dirExists(dir):
        removeDir(dir)

    # Session 1: flush 2 durable frames + leave 1 unflushed write behind!
    block:
      let v = openVolume(dir = dir, deleteData = true).get()
      discard v.put(1'u64, "alpha").get()
      discard v.put(2'u64, "beta").get()
      check v.flush(sync = true).get() == 1'u64

      discard v.patch(1'u64, 0, cowBytes("A")).get()
      discard v.del(2'u64).get()
      check v.flush(sync = true).get() == 2'u64

      # Unflushed write -> MUST vanish when closed without flushFirst!
      discard v.put(3'u64, "unflushed-ghost").get()
      v.close(flushFirst = false)

    # Session 2: reopen from WAL, verify exact durable state, then compact via save()!
    block:
      let v = openVolume(dir = dir).get()
      check:
        v.stats().durableFrameSeq == 2'u64
        v.readString(v.lookup(1'u64).get()).get() == "Alpha"
        not v.exists(2'u64)
        not v.exists(3'u64)

      discard v.put(4'u64, "delta").get()
      check v.save().get() == 3'u64
      check v.stats().walBytes == 0 # WAL rotated/truncated after snapshot!
      discard v.put(5'u64, "post-save").get()
      check v.flush(sync = true).get() == 4'u64
      v.close()

    # Session 3: reopen from snapshot.cow + post-save wal.cow!
    block:
      let v = openVolume(dir = dir).get()
      check:
        v.stats().durableFrameSeq == 4'u64
        v.readString(v.lookup(1'u64).get()).get() == "Alpha"
        v.readString(v.lookup(4'u64).get()).get() == "delta"
        v.readString(v.lookup(5'u64).get()).get() == "post-save"
      v.close()

  test "automatic compaction keeps the old snapshot and new WAL on bit rot":
    let dir = getTempDir() / ("nim_cow_auto_bitrot_" & $getCurrentProcessId())
    defer:
      if dirExists(dir): removeDir(dir)
    proc countSave(ctx: pointer, v: Volume, ev: VolumeSaveEvent) {.nimcall, gcsafe, raises: [].} =
      inc cast[ptr int](ctx)[]
    for location in ["", dir]:
      var saves = 0
      let v = openVolume(location, verifyOnRead = false, autoCompactWalBytes = 1,
                         autoCompactWalRatio = 0, hooks = VolumeHooks(ctx: addr saves, onSave: countSave)).get()
      defer: v.close()
      let h = v.put("base", "hello").get()
      check v.save().get() == 1
      let snapshot = v.exportSnapshot().get()
      v.injectBitRot(h).get()
      discard v.put("new", "safe").get()
      # Flush succeeds independently of best-effort compaction.
      check v.flush().get() == 2
      check:
        v.stats().bitRotDetected == 1
        saves == 1
        v.exportSnapshot().get() == snapshot
        v.exportFrames(1).get().len > 0
      check v.crash().get().recoveredSeq == 2
      check v.readString("base").get() == "hello"
      check v.readString("new").get() == "safe"

  test "linking one block to multiple keys preserves sharing on replay at quota":
    let dir = getTempDir() / ("nim_cow_link_replay_" & $getCurrentProcessId())
    defer:
      if dirExists(dir): removeDir(dir)
    let vol = openVolume(dir, maxBytes = 5).get()
    defer: vol.close()
    let h = vol.alloc("hello").get()
    discard vol.link(h, "").get()
    discard vol.link(h, "alias").get()
    check vol.link(h, "").get().version == 2
    discard vol.flush().get()
    let follower = openVolume(maxBytes = 5).get()
    defer: follower.close()
    let applied = follower.applyFrames(vol.exportFrames().get())
    check applied.isOk and follower.stats().liveBlocks == 1
    vol.close()
    let reopened = openVolume(dir, maxBytes = 5)
    require reopened.isOk
    let recovered = reopened.get()
    defer: recovered.close()
    check:
      recovered.lookup("").get() == recovered.lookup("alias").get()
      recovered.stat("").get().version == 2
      recovered.readString("alias").get() == "hello"
      recovered.stats().liveBytes == 5

  test "link writes the bytes if only a snapshot still refers to the block":
    let vol = openVolume(maxBytes = 5).get()
    defer: vol.close()
    discard vol.put("anchor", "").get()
    let h = vol.put("key", "hello").get()
    let snap = vol.snapshot().get()
    discard vol.del("key").get()
    discard vol.link(h, "restored").get()
    vol.releaseSnapshot(snap).get()
    discard vol.flush().get()
    discard vol.crash().get()
    check vol.readString("restored").get() == "hello"
    check not vol.exists("key")

  test "corrupted garbage tail on disk is truncated cleanly by CRC32 on reopen":
    let dir = getTempDir() / ("nim_cow_test_garbagetail_" & $getCurrentProcessId())
    defer:
      if dirExists(dir):
        removeDir(dir)

    block:
      let v = openVolume(dir = dir, deleteData = true).get()
      discard v.put("good", "intact").get()
      check v.flush(sync = true).get() == 1'u64
      v.close()

    # Append corrupt partial bytes directly to wal.cow (simulating power cut).
    let f = open(dir / "wal.cow", fmAppend)
    let junk = [byte('C'), byte('W'), byte('A'), byte('L'), 1, 0, 0, 0, 99, 88, 77]
    discard f.writeBuffer(unsafeAddr junk[0], junk.len)
    f.close()

    let v2 = openVolume(dir = dir).get()
    defer: v2.close()
    check:
      v2.stats().durableFrameSeq == 1'u64
      v2.readString(v2.lookup("good").get()).get() == "intact"
      # Reopening truncated the corrupt tail so subsequent flushes append cleanly!
      v2.put("after", "clean").isOk
      v2.flush(sync = true).get() == 2'u64

  test "volatile replay needs a saved baseline before appending durable frames":
    let leader = openVolume().get()
    defer: leader.close()
    for key in ["one", "two", "three"]:
      discard leader.put(key, key).get()
      discard leader.flush().get()
    let stream = leader.exportFrames().get()
    for action in ["apply", "commit", "flush"]:
      let v = openVolume().get()
      defer: v.close()
      check v.applyFrames(stream, stopAtSeq = 1).get() == 1
      let durableBytes = v.stats().walBytes
      check v.applyFrames(stream, stopAtSeq = 2, persist = false).get() == 1
      check v.readString("two").get() == "two"
      # Volatile replay advances `writtenFrameSeq` only. The durable export
      # stops at the recorded frame, and the volatile frame is not in the WAL.
      check v.stats().writtenFrameSeq == 2'u64 and v.stats().durableFrameSeq == 1'u64
      let durableOnly = v.exportFramesEx()
      check durableOnly.isOk and durableOnly.get().lastSeq == 1'u64
      let incomplete = v.exportFramesEx(includeUnsynced = true)
      check incomplete.isErr and incomplete.error.kind == cowSeqGap
      case action
      of "apply":
        let applied = v.applyFrames(stream)
        check applied.isErr and applied.error.kind == cowSeqGap
        check not v.exists("three")
      of "commit":
        var batch: WriteBatch
        batch.put("local", "data")
        let committed = v.commit(batch, flushNow = true)
        check committed.isErr and committed.error.kind == cowSeqGap
        check not v.exists("local")
      else:
        discard v.put("local", "data").get()
        let flushed = v.flush()
        check flushed.isErr and flushed.error.kind == cowSeqGap
        check v.stats().pendingOps == 1
      check v.stats().walBytes == durableBytes
      check v.crash().isOk
      check v.keys() == @["one"]
      check v.applyFrames(stream, stopAtSeq = 2, persist = false).get() == 1
      check v.save().get() == 2
      check v.applyFrames(stream).get() == 1
      check v.crash().get().recoveredSeq == 3
      check v.keys() == @["one", "three", "two"]

  test "WAL writers cannot commit through a detached file or recreate a lost prefix":
    let dir = getTempDir() / ("nim_cow_wal_writer_" & $getCurrentProcessId())
    defer:
      if dirExists(dir): removeDir(dir)
    let wal = dir / "wal.cow"
    let saved = dir / "saved"
    let leader = openVolume().get()
    defer: leader.close()
    for k in ["base", "next"]:
      discard leader.put(k, k).get()
      discard leader.flush().get()
    let frames = leader.exportFrames().get()
    for action in ["flush", "batch", "apply", "reopen"]:
      var syncs = 0
      let hooks = VolumeHooks(ctx: addr syncs, onFlush: countSync)
      var v = openVolume(dir, deleteData = true, hooks = hooks, verifyExternalChanges = true).get()
      defer: v.close()
      discard v.put("base", "base").get()
      discard v.flush().get()
      if action == "reopen":
        v.close()
        v = openVolume(dir, hooks = hooks, verifyExternalChanges = true).get()
      let original = readFile(wal)
      moveFile(wal, saved)
      if action != "reopen": writeFile(wal, original)
      case action
      of "batch":
        var batch: WriteBatch
        batch.put("next", "next")
        check v.commit(batch, flushNow = true).isErr
        check not v.exists("next")
      of "apply":
        check v.applyFrames(frames).isErr
        check not v.exists("next")
      else:
        discard v.put("next", "next").get()
        check v.flush().isErr
        check v.stats().pendingOps == 1
      check v.stats().durableFrameSeq == 1
      check syncs == 1
      check readFile(saved) == original
      if action == "reopen":
        check not fileExists(wal)
      else:
        check readFile(wal) == original
      v.close()
      removeFile(saved)

  test "an empty flush reports known WAL loss until save repairs it":
    let dir = getTempDir() / ("nim_cow_failed_wal_" & $getCurrentProcessId())
    defer:
      if dirExists(dir): removeDir(dir)
    for repair in [false, true]:
      let v = openVolume(dir, deleteData = true, verifyExternalChanges = true).get()
      defer: v.close()
      discard v.put("base", "original").get()
      check v.flush().get() == 1
      moveFile(dir / "wal.cow", dir / "detached")
      var batch: WriteBatch
      batch.put("extra", "uncommitted")
      check v.commit(batch, flushNow = true).isErr
      check v.stats().pendingOps == 0
      check v.flush().isErr
      check not fileExists(dir / "wal.cow")
      if repair:
        check v.save().get() == 1
        check v.flush().get() == 1
        discard v.crash().get()
        check v.readString("base").get() == "original"
        check not v.exists("extra")
        v.closeChecked(flushFirst = true).get()
      else:
        check v.closeChecked(flushFirst = true).isErr
        check v.closeChecked().isErr
      removeFile(dir / "detached")

  test "sync-only flush validates buffered WAL data and retries without a false event":
    let dir = getTempDir() / ("nim_cow_buffered_wal_" & $getCurrentProcessId())
    defer:
      if dirExists(dir): removeDir(dir)
    let wal = dir / "wal.cow"
    let saved = dir / "saved"
    for change in ["missing", "copy", "short", "long"]:
      var syncs = 0
      let v = openVolume(dir, deleteData = true, verifyExternalChanges = true,
        hooks = VolumeHooks(ctx: addr syncs, onFlush: countSync)).get()
      defer: v.close()
      discard v.put("k", "value").get()
      check v.flush(sync = false).get() == 1
      let original = readFile(wal)
      case change
      of "short": writeFile(wal, original[0 ..< original.high])
      of "long": writeFile(wal, original & "tail")
      else:
        moveFile(wal, saved)
        if change == "copy": writeFile(wal, original)
      check v.flush().isErr
      check syncs == 0
      if change == "missing":
        check v.closeChecked(flushFirst = true).isErr
        check not fileExists(wal)
        check syncs == 0
        moveFile(saved, wal)
      else:
        if change == "copy":
          removeFile(wal)
          moveFile(saved, wal)
        else:
          writeFile(wal, original)
        v.closeChecked(flushFirst = true).get()
        check syncs == 1
      let reopened = openVolume(dir).get()
      defer: reopened.close()
      check reopened.readString("k").get() == "value"

  test "WAL sync and append need the original snapshot and last frame":
    let dir = getTempDir() / ("nim_cow_wal_prefix_" & $getCurrentProcessId())
    defer:
      if dirExists(dir): removeDir(dir)
    let other = openVolume().get()
    defer: other.close()
    discard other.put("k", "other").get()
    discard other.flush().get()
    let otherLog = cowString(other.exportFrames().get())
    discard other.save().get()
    let otherSnap = cowString(other.exportSnapshot().get())

    for change in ["missing snapshot", "short snapshot", "different snapshot", "different log"]:
      for action in ["sync", "append", "reopen"]:
        var v = openVolume(dir, deleteData = true, verifyExternalChanges = true).get()
        defer: v.close()
        discard v.put("k", "first").get()
        let wal = dir / "wal.cow"
        let path = if change == "different log": wal else: dir / "snapshot.cow"
        if path == wal:
          discard v.flush(sync = false).get()
        else:
          discard v.save().get()
          if action == "sync":
            discard v.put("buffered", "data").get()
            discard v.flush(sync = false).get()
        if action == "reopen":
          v.close()
          v = openVolume(dir, verifyExternalChanges = true).get()
        let good = readFile(path)
        let before = v.stats()
        case change
        of "missing snapshot": removeFile(path)
        of "short snapshot": writeFile(path, good[0 ..< good.high])
        else:
          let replacement = if path == wal: otherLog else: otherSnap
          require good.len == replacement.len and good != replacement
          writeFile(path, replacement)
        if action != "sync":
          discard v.put("next", "value").get()
        check v.flush().isErr
        check v.stats().durableFrameSeq == before.durableFrameSeq
        check v.stats().pendingOps == int(action != "sync")
        check liveFileSize(wal) == before.walBytes
        if change == "missing snapshot": check not fileExists(path)
        writeFile(path, good)
        # `flush(sync = false)` advanced `writtenFrameSeq` but not
        # `durableFrameSeq`, so the repaired flush and save count from the
        # last written frame.
        if action == "sync":
          check v.flush().get() == before.writtenFrameSeq
        else:
          check v.save().get() == before.writtenFrameSeq + 1
        discard v.crash().get()
        check v.readString("k").get() == "first"
        if action != "sync": check v.readString("next").get() == "value"

  test "an unexpected snapshot cannot supersede a WAL-only volume":
    let dir = getTempDir() / ("nim_cow_unexpected_snapshot_" & $getCurrentProcessId())
    defer:
      if dirExists(dir): removeDir(dir)
    let other = openVolume().get()
    defer: other.close()
    discard other.put("k", "other").get()
    check other.save().get() == 1
    let image = other.exportSnapshot().get()
    for action in ["first", "sync", "reopen"]:
      var v = openVolume(dir, deleteData = true, verifyExternalChanges = true).get()
      defer: v.close()
      discard v.put("k", "local").get()
      if action != "first":
        discard v.flush(sync = action == "reopen").get()
      if action == "reopen":
        v.close()
        v = openVolume(dir, verifyExternalChanges = true).get()
        discard v.put("next", "value").get()
      let wal = dir / "wal.cow"
      let path = dir / "snapshot.cow"
      let before = v.stats()
      writeFile(path, cowString(image))
      check v.flush().isErr
      check v.stats().durableFrameSeq == before.durableFrameSeq
      check v.stats().pendingOps == before.pendingOps
      check cowBytes(readFile(path)) == image
      if action == "first": check not fileExists(wal)
      else: check liveFileSize(wal) == before.walBytes
      removeFile(path)
      if action == "sync": discard v.flush().get()
      else: discard v.save().get()
      discard v.crash().get()
      check v.readString("k").get() == "local"
      if action == "reopen": check v.readString("next").get() == "value"

  test "WAL export refuses a missing final frame or a discontinuous middle":
    let dir = getTempDir() / ("nim_cow_export_gap_" & $getCurrentProcessId())
    defer:
      if dirExists(dir): removeDir(dir)
    let v = openVolume(dir).get()
    defer: v.close()
    for key in ["a", "b", "c"]:
      discard v.put(key, key).get()
      discard v.flush().get()
    let wal = dir / "wal.cow"
    let good = readFile(wal)
    let frameLen = good.len div 3
    # One torn frame and one intact but duplicated frame of the same length.
    for damaged in [good[0 ..< good.high], good[0 ..< frameLen] & good[0 ..< frameLen] &
        good[2 * frameLen .. ^1]]:
      writeFile(wal, damaged)
      let exported = v.exportFramesEx()
      check exported.isErr and exported.error.kind == cowSeqGap
    writeFile(wal, good)
    check v.exportFramesEx().get().bytes == cowBytes(good)

  test "WAL export compares each requested frame with the leader's original":
    let dir = getTempDir() / ("nim_cow_wal_swap_" & $getCurrentProcessId())
    defer:
      if dirExists(dir): removeDir(dir)
    let other = openVolume().get()
    defer: other.close()
    var v = openVolume(dir).get()
    defer: v.close()
    for k in ["a", "b", "c"]:
      discard v.put(k, k).get()
      discard v.flush().get()
      discard other.put(k, if k == "b": "x" else: k).get()
      discard other.flush().get()
    let wal = dir / "wal.cow"
    let good = readFile(wal)
    let different = cowString(other.exportFrames().get())
    require good.len == different.len and good != different
    for reopen in [false, true]:
      if reopen:
        v.close()
        v = openVolume(dir).get()
      writeFile(wal, different)
      check v.exportFrames().isErr
      check v.exportFramesEx(1).isErr
      # Frame 3 has the same payload, but its header has the lineage of
      # `other`, and the frame CRC covers the header fields.
      check v.exportFrames(2).isErr
      check readFile(wal) == different
      writeFile(wal, good)
      check v.exportFrames().get() == cowBytes(good)

  test "snapshot export refuses missing, damaged and unrelated images":
    let dir = getTempDir() / ("nim_cow_snapshot_swap_" & $getCurrentProcessId())
    defer:
      if dirExists(dir): removeDir(dir)
    let other = openVolume().get()
    defer: other.close()
    discard other.put("k", "other").get()
    discard other.save().get()
    let different = cowString(other.exportSnapshot().get())
    var v = openVolume(dir).get()
    defer: v.close()
    check v.exportSnapshot().get().len == 0
    discard v.put("k", "first").get()
    discard v.save().get()
    let path = dir / "snapshot.cow"
    let good = readFile(path)
    require good.len == different.len and good != different
    var damaged = good
    damaged[24] = char(uint8(damaged[24]) xor 1'u8)
    for source in ["save", "reopen", "apply"]:
      if source == "reopen":
        v.close()
        v = openVolume(dir).get()
      elif source == "apply":
        discard v.applySnapshot(cowBytes(different)).get()
        check v.exportSnapshot().get() == cowBytes(different)
        discard v.applySnapshot(cowBytes(good)).get()
      removeFile(path)
      check v.exportSnapshot().isErr
      check not fileExists(path)
      for data in ["", good[0 ..< good.high], damaged, different]:
        writeFile(path, data)
        check v.exportSnapshot().isErr
        check readFile(path) == data
      writeFile(path, good)
      check v.exportSnapshot().get() == cowBytes(good)
      check v.readString("k").get() == "first"

  test "leader-follower replication streaming and point-in-time recovery (stopAtSeq)":
    let leader = openVolume().get()
    let follower = openVolume().get()
    let timeMachine = openVolume().get()
    defer:
      leader.close()
      follower.close()
      timeMachine.close()

    # Frame 1
    discard leader.put("acct", "100").get()
    check leader.flush().get() == 1'u64
    # Frame 2
    discard leader.put("acct", "250").get()
    discard leader.put("note", "bonus").get()
    check leader.flush().get() == 2'u64
    # Frame 3
    discard leader.del("note").get()
    discard leader.put("acct", "0").get()
    check leader.flush().get() == 3'u64

    # Stream incremental frames to follower (1..2, then 3)
    let streamAll = leader.exportFrames(sinceSeq = 0'u64).get()
    check follower.applyFrames(streamAll, stopAtSeq = 2'u64).get() == 2
    check:
      follower.readString(follower.lookup("acct").get()).get() == "250"
      follower.readString(follower.lookup("note").get()).get() == "bonus"
      follower.stats().durableFrameSeq == 2'u64

    let tail = leader.exportFrames(sinceSeq = 2'u64).get()
    check follower.applyFrames(tail).get() == 1
    check:
      follower.readString(follower.lookup("acct").get()).get() == "0"
      not follower.exists("note")
      follower.stats().durableFrameSeq == 3'u64

    # Point-in-time time-travel to exact frame #1!
    check timeMachine.applyFrames(streamAll, stopAtSeq = 1'u64).get() == 1
    check:
      timeMachine.readString(timeMachine.lookup("acct").get()).get() == "100"
      not timeMachine.exists("note")

  test "first save heals deleted WAL, applySnapshot sync=false syncs dir on flush/closeChecked, empty commit honors flushNow/closed, and obsolete WAL corruption does not brick intact snapshot":
    let baseDir = getTempDir() / ("nim_cow_durability_regressions_" & $getCurrentProcessId())
    if dirExists(baseDir): removeDir(baseDir)
    defer:
      if dirExists(baseDir): removeDir(baseDir)

    # 1. Regression (H4): after buffered flush + deleted wal.cow + another write,
    #    the VERY FIRST save() must heal directly into snapshot.cow rather than
    #    failing pre-flush and requiring a second save() call.
    block:
      let d1 = baseDir / "h4_heal"
      let v = openVolume(d1, deleteData = true, verifyExternalChanges = true).get()
      defer: v.close()
      discard v.put("a", "1").get()
      check v.flush(sync = false).get() == 1'u64
      removeFile(d1 / "wal.cow")
      check v.flush(sync = true).isErr
      discard v.put("b", "2").get()
      check v.save().get() == 2'u64
      discard v.crash().get()
      check:
        v.readString("a").get() == "1"
        v.readString("b").get() == "2"

    # 2. Regression (H5): applySnapshot(..., sync = false) leaves walDirSynced=false
    #    (and WAL truncation unsynced when wal.cow existed); a subsequent flush(sync=true)
    #    or closeChecked(flushFirst=true) must sync directory/WAL and emit synced onFlush.
    block:
      let src = openVolume().get()
      defer: src.close()
      discard src.put("k", "v1").get()
      discard src.save().get()
      let snap1 = src.exportSnapshot().get()
      discard src.put("k", "v2").get()
      discard src.save().get()
      let snap2 = src.exportSnapshot().get()

      for useClose in [false, true]:
        let d2 = baseDir / ("h5_" & $useClose)
        var syncs = 0
        let dst = openVolume(
          d2,
          deleteData = true,
          hooks = VolumeHooks(ctx: addr syncs, onFlush: countSync),
        ).get()
        defer: dst.close()
        # Adopt the history of `src` first. An install from another history
        # always uses the synced two-phase protocol.
        check dst.applySnapshot(snap1).get() == 1'u64
        discard dst.put("old", "x").get()
        discard dst.flush(sync = true).get()
        check syncs == 1
        # Forward applySnapshot with sync=false (same history: deferred dir sync)
        check dst.applySnapshot(snap2, sync = false).get() == 2'u64
        if useClose:
          dst.closeChecked(flushFirst = true).get()
          check syncs == 2
        else:
          check dst.flush(sync = true).get() == 2'u64
          check syncs == 2
          # A rollback always uses the synced two-phase `rollback.cow` install,
          # even with sync=false, so the next flush(sync=true) has nothing to sync.
          check dst.applySnapshot(snap1, allowRollback = true, sync = false).get() == 1'u64
          check dst.flush(sync = true).get() == 1'u64
          check syncs == 2
          check dst.flush(sync = true).get() == 1'u64
          check syncs == 2

    # 3. Regression (M1): Volume.commit on an empty WriteBatch must still reject a
    #    closed volume with cowClosed and flush pending ops when flushNow = true.
    block:
      let d3 = baseDir / "m1_empty_commit"
      let v = openVolume(d3, deleteData = true).get()
      discard v.put("a", "1").get()
      check v.stats().pendingOps == 1
      var empty: WriteBatch
      v.commit(empty, flushNow = true, sync = true).get()
      check:
        v.stats().pendingOps == 0
        v.stats().durableFrameSeq == 1'u64
      v.close()
      let closedRes = v.commit(empty)
      check closedRes.isErr and closedRes.error.kind == cowClosed

    # 4. Regression: an obsolete bit-flip inside pre-snapshot WAL frames (<= snapSeq)
    #    must NOT brick reopen when snapshot.cow is already intact at snapSeq and no
    #    post-snapshot frames (> snapSeq) exist, while post-snapshot mid-WAL corruption
    #    is still refused loudly with cowCorrupt.
    block:
      let d4 = baseDir / "obsolete_wal_corrupt"
      var v = openVolume(d4, deleteData = true).get()
      discard v.put("a", "1").get()
      discard v.flush(sync = true).get() # seq 1
      discard v.put("b", "2").get()
      discard v.flush(sync = true).get() # seq 2
      discard v.put("c", "3").get()
      discard v.flush(sync = true).get() # seq 3
      let oldWal = readFile(d4 / "wal.cow")
      check v.save().get() == 3'u64
      v.close()
      # Restore obsolete wal.cow (frames 1..3) and flip a byte in frame 1's payload
      var damagedOldWal = oldWal
      damagedOldWal[30] = char(uint8(damagedOldWal[30]) xor 0xFF'u8)
      writeFile(d4 / "wal.cow", damagedOldWal)
      # Snapshot at seq 3 is intact and all WAL frames are <= 3 -> recovers cleanly!
      let v2 = openVolume(d4).get()
      check:
        v2.readString("a").get() == "1"
        v2.readString("b").get() == "2"
        v2.readString("c").get() == "3"
        v2.stats().walBytes == 0'i64
      # Now add post-snapshot frames 4 and 5 and corrupt frame 4 -> MUST refuse!
      discard v2.put("d", "4").get()
      discard v2.flush(sync = true).get() # seq 4
      discard v2.put("e", "5").get()
      discard v2.flush(sync = true).get() # seq 5
      v2.close()
      var postWal = readFile(d4 / "wal.cow")
      postWal[30] = char(uint8(postWal[30]) xor 0xFF'u8)
      writeFile(d4 / "wal.cow", postWal)
      let failOpen = openVolume(d4)
      check failOpen.isErr and failOpen.error.kind == cowCorrupt

  test "default verifyExternalChanges=false protects CRC32, save/export, and reopen while opt-in catches live unlink":
    let dir = getTempDir() / ("nim_cow_verify_ext_" & $getCurrentProcessId())
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)
    block:
      let v = openVolume(dir, deleteData = true).get()
      defer: v.close()
      discard v.put("k1", "value-1").get()
      check v.save().get() == 1'u64
      check:
        v.stats().walBaseSeq == 1'u64
        v.stats().walSynced
        not v.stats().walPoisoned
      discard v.put("k2", "value-2").get()
      check v.flush(sync = false).get() == 2'u64
      check not v.stats().walSynced
      check v.flush(sync = true).get() == 2'u64
      check:
        v.stats().walBaseSeq == 1'u64
        v.stats().walSynced
        not v.stats().walPoisoned
      # Corrupt snapshot.cow externally: save/exportSnapshot always verify the base!
      var snapData = readFile(dir / "snapshot.cow")
      snapData[snapData.len - 1] = char(uint8(snapData[^1]) xor 1'u8)
      writeFile(dir / "snapshot.cow", snapData)
      let ex = v.exportSnapshot()
      check ex.isErr and ex.error.kind in {cowCorrupt, cowBitRot}
    # Reopen always verifies snapshot.cow regardless of verifyExternalChanges!
    let reopen = openVolume(dir)
    check reopen.isErr and reopen.error.kind in {cowCorrupt, cowBitRot}
