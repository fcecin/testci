## Adversarial systems-hardening tests for `nim-cow`:
## * Exclusive OS directory locking (`flock`) for both `Volume` and `SegmentStore`.
## * Mid-WAL bit-rot detection (`corruptMiddle`) vs genuine torn tail truncation.
## * `patch` ENOSPC preserves intact bytes and CRC32.
## * Proportional `autoCompactWalRatio` prevents write amplification.
## * `SegmentStore` atomic `writeMeta`/`readMeta`, `preadIndexBody`, and O(1) `totalBytes`.
## * Multithreaded `volumeById` vs concurrent `=destroy` stress test.

import std/[os, strutils, unittest]
when compileOption("threads"):
  import std/atomics
import ../cow

when compileOption("threads"):
  var gStressStop: Atomic[bool]
  var gStressReady: Atomic[int]
  var gStressVolId: Atomic[uint32]
  var gStressHits: Atomic[int]
  var gStressAttempts: Atomic[int]

  proc lookupWorker() {.thread.} =
    discard gStressReady.fetchAdd(1, moRelease)
    while not gStressStop.load(moAcquire):
      let id = gStressVolId.load(moAcquire)
      if id != 0'u32:
        discard gStressAttempts.fetchAdd(1, moRelaxed)
        let r = volumeById(id)
        if r.isOk:
          discard r.value.stats()
          discard gStressHits.fetchAdd(1, moRelaxed)

suite "nim-cow adversarial systems hardening":
  test "exclusive OS directory lock rejects dual openVolume and releases cleanly on close":
    let dir = getTempDir() / ("nim_cow_test_flock_vol_" & $getCurrentProcessId())
    if dirExists(dir):
      removeDir(dir)
    defer:
      if dirExists(dir):
        removeDir(dir)

    let v1 = openVolume(dir = dir).get()
    let v2Res = openVolume(dir = dir)
    check:
      v2Res.isErr
      "already locked" in $v2Res.error

    v1.close()
    let v3Res = openVolume(dir = dir)
    check v3Res.isOk
    v3Res.value.close()

  test "exclusive OS directory lock rejects dual openSegmentStore and releases on close":
    let dir = getTempDir() / ("nim_cow_test_flock_seg_" & $getCurrentProcessId())
    if dirExists(dir):
      removeDir(dir)
    defer:
      if dirExists(dir):
        removeDir(dir)

    let s1 = openSegmentStore(dir = dir).get()
    let s2Res = openSegmentStore(dir = dir)
    check:
      s2Res.isErr
      "already locked" in $s2Res.error

    s1.close()
    let s3Res = openSegmentStore(dir = dir)
    check s3Res.isOk
    s3Res.value.close()

  test "mid-WAL bit-rot is rejected instead of silently truncating later committed frames":
    let dir = getTempDir() / ("nim_cow_test_mid_wal_corrupt_" & $getCurrentProcessId())
    if dirExists(dir):
      removeDir(dir)
    defer:
      if dirExists(dir):
        removeDir(dir)

    var frame1Len = 0
    block writer:
      let v = openVolume(dir = dir).get()
      discard v.put("k1", "frame-one").get()
      discard v.flush(sync = true).get()
      frame1Len = v.stats().walBytes
      discard v.put("k2", "frame-two-victim").get()
      discard v.flush(sync = true).get()
      discard v.put("k3", "frame-three-intact").get()
      discard v.flush(sync = true).get()
      v.close()

    # Flip 1 bit inside frame #2 payload while leaving frame #1 and frame #3 intact!
    let walFile = dir / "wal.cow"
    var raw = readFile(walFile)
    let corruptIdx = frame1Len + 26 # inside frame #2 payload
    raw[corruptIdx] = char(uint8(raw[corruptIdx]) xor 0xFF'u8)
    writeFile(walFile, raw)

    # Default reopen MUST fail loudly instead of silently erasing frame #3!
    let badOpen = openVolume(dir = dir)
    check:
      badOpen.isErr
      "middle of WAL" in $badOpen.error

    # Explicit opt-in recovery truncates cleanly back to frame #1.
    let recVol = openVolume(dir = dir, allowTruncateCorruptMidWal = true).get()
    defer: recVol.close()
    check:
      recVol.exists("k1")
      not recVol.exists("k2")
      not recVol.exists("k3")
      recVol.stats().durableFrameSeq == 1'u64

  test "patch ENOSPC preserves existing block bytes and CRC32 without corruption":
    let v = openVolume(maxBytes = 20'u64, verifyOnRead = true).get()
    defer: v.close()

    let h = v.put("k", "0123456789").get() # 10 bytes
    # Growing to 25 bytes exceeds 20-byte quota -> MUST fail cleanly!
    let pRes = v.patch("k", 5, cowBytes("abcdefghijklmnopqrst"))
    check pRes.isErr
    check v.readString(h).get() == "0123456789"
    check v.stats().bitRotDetected == 0'u64

  test "proportional autoCompactWalRatio prevents snapshot write amplification":
    let dir = getTempDir() / ("nim_cow_test_ratio_compact_" & $getCurrentProcessId())
    if dirExists(dir):
      removeDir(dir)
    defer:
      if dirExists(dir):
        removeDir(dir)

    # liveBytes ~ 4 KiB, min threshold 256B, ratio 2 -> effective threshold ~ 8 KiB
    let v = openVolume(dir = dir, autoCompactWalBytes = 256, autoCompactWalRatio = 2).get()
    defer: v.close()

    let bigVal = newSeq[byte](4096)
    discard v.put("big", bigVal).get()
    discard v.flush(sync = false).get()
    # First flush wrote ~4.1 KiB (< 8 KiB = 2 * 4 KiB) -> MUST NOT prematurely compact!
    check:
      v.stats().snapshotBytes == 0
      v.stats().walBytes > 4096

    # Adding another 4.5 KiB crosses 2 * liveBytes -> triggers clean compaction!
    discard v.put("big", bigVal).get()
    discard v.flush(sync = false).get()
    check:
      v.stats().snapshotBytes > 4096
      v.stats().walBytes == 0

  test "SegmentStore atomic writeMeta/readMeta, preadIndexBody, and O(1) totalBytes":
    for mode in ["ram", "disk"]:
      let dir = if mode == "disk": getTempDir() / ("nim_cow_test_seg_hardening_" & $getCurrentProcessId()) else: ""
      if dir.len > 0 and dirExists(dir):
        removeDir(dir)
      defer:
        if dir.len > 0 and dirExists(dir):
          removeDir(dir)

      let s = openSegmentStore(dir = dir).get()
      let loc1 = s.append(1'u64, cowBytes("hello-world"), sync = true).get()
      let loc2 = s.append(1'u64, cowBytes("second-rec"), sync = false).get()
      check:
        s.read(loc1).get() == cowBytes("hello-world")
        s.read(loc2).get() == cowBytes("second-rec")
        s.totalBytes() == s.segmentBytes(1'u64)
        s.totalBytes() > 0'u64

      let idxPayload = cowBytes("0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ")
      check s.sealIndex(1'u64, idxPayload, sync = true).isOk
      let totalWithIdx = s.totalBytes()
      check totalWithIdx > uint64(idxPayload.len)

      # Targeted preadIndexBody reads exact sub-range without full index decode
      check s.preadIndexBody(1'u64, 10'i64, 6).get() == cowBytes("ABCDEF")
      check s.preadIndexBody(1'u64, 30'i64, 100).get() == cowBytes("UVWXYZ")

      # Atomic metadata manifest survives reopen and rejects corruption
      check not s.hasMeta("manifest")
      check s.writeMeta("manifest", cowBytes("gen=1;segs=1"), sync = true).isOk
      check s.hasMeta("manifest")
      check s.readMeta("manifest").get() == cowBytes("gen=1;segs=1")

      # Overwrite manifest atomically
      check s.writeMeta("manifest", cowBytes("gen=2;segs=1,2"), sync = true).isOk
      check s.readMeta("manifest").get() == cowBytes("gen=2;segs=1,2")

      if dir.len > 0:
        s.close()
        let s2 = openSegmentStore(dir = dir).get()
        check:
          s2.totalBytes() == totalWithIdx
          s2.readMeta("manifest").get() == cowBytes("gen=2;segs=1,2")
          s2.preadIndexBody(1'u64, 10'i64, 6).get() == cowBytes("ABCDEF")
        check s2.dropSegment(1'u64, syncDir = true).isOk
        check s2.totalBytes() == 0'u64
        s2.close()
      else:
        check s.dropSegment(1'u64).isOk
        check s.totalBytes() == 0'u64
        s.close()

  when compileOption("threads"):
    test "multithreaded volumeById vs concurrent Volume destroy never resurrects UAF":
      gStressStop.store(false, moRelease)
      gStressReady.store(0, moRelease)
      gStressVolId.store(0'u32, moRelease)
      gStressHits.store(0, moRelease)
      gStressAttempts.store(0, moRelease)

      var t1, t2: Thread[void]
      createThread(t1, lookupWorker)
      createThread(t2, lookupWorker)

      while gStressReady.load(moAcquire) < 2:
        sleep(1)

      # Hold the first volume until lookup workers observe at least one live hit,
      # proving workers are actively racing before slamming rapid destroy cycles.
      block warmup:
        let v0 = openVolume().get()
        gStressVolId.store(v0.id, moRelease)
        discard v0.put("x", "y").get()
        while gStressHits.load(moAcquire) == 0:
          sleep(1)
      gStressVolId.store(0'u32, moRelease)

      for _ in 0 ..< 500:
        block life:
          let v = openVolume().get()
          gStressVolId.store(v.id, moRelease)
          discard v.put("x", "y").get()
          # Deliberately let `=destroy` drop the last handle WITHOUT `close()` first
          # so the lookup threads race directly with `handleRefs 1 -> 0` + `destroyState`!
        gStressVolId.store(0'u32, moRelease)

      gStressStop.store(true, moRelease)
      joinThread(t1)
      joinThread(t2)
      check:
        gStressHits.load(moAcquire) > 0
        gStressAttempts.load(moAcquire) > 0
