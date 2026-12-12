## Persistence, compaction, garbage-tail recovery, replication, and point-in-time
## time-travel tests for `nim-cow`.

import std/[os, unittest]
import ../cow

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
