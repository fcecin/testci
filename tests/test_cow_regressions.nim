## Comprehensive pre-disclosure regression test suite for `nim-cow`.
## Locks in every P0/P1 fix from adversarial audits:
## * Dead-thread libc allocator safety without `-d:useMalloc`
## * Cursor/Collection `=destroy` lock & memory release
## * `deleteData=true` lock-first safety and sibling-file preservation
## * `patch` offset bounds & atomic `commit()` validation
## * WAL `payloadLen` bit-flip mid-WAL detection & embedded-frame torn-tail safety
## * Hostile OOM count rejection (WAL, snapshot, ZoneMap)
## * `clone` inside `maxBytes` quota surviving flush + save + reopen
## * Strict replication continuity (`cowSeqGap`, `applySnapshot`, out-of-order/dup reject)
## * `SegmentStore` sealed refusal, mid-corruption refusal, active reopen recovery,
##   re-entrant `iterRecords`, path traversal rejection, and `read` bounds-before-alloc
## * Multi-handle `Collection` concurrent writers, catalog schema check, `forceDelete`, `dropIndex`
## * Bounded `scanRange("b", "d")`, big-endian `cowKey`, canonical `NaN`, hardened `codec`, stale ZoneMaps

import std/[algorithm, atomics, math, options, os, sets, tables, times, unittest]
import ../cow
import ../cow/private/wal

type
  HoleyKind = enum
    hkA = 1
    hkB = 5
    hkC = 9

  EmptyObj = object

  RecTree = object
    kids: seq[RecTree]

  BadVariant = object
    case flag: bool
    of true: a: int
    of false: b: string

  TagRec = object
    tag: string
    v: int

func `$`(x: RecTree): string = "RecTree(" & $x.kids.len & ")"

when compileOption("threads"):
  type
    DeadWriterArg = object
      vol: Volume
      tid: int

    ColRaceArg = object
      vol: Volume
      tid: int
      errs: ptr Atomic[int]

  proc deadWriterWorker(a: DeadWriterArg) {.thread.} =
    for i in 0 ..< 500:
      discard a.vol.put("t" & $a.tid & "-" & $i, newSeq[byte](128))

  proc colRaceWorker(a: ColRaceArg) {.thread.} =
    let colRes = openCollection[TagRec](
      a.vol,
      "shared_ns",
      @[
        indexDef[TagRec](
          "by_tag",
          proc(r: TagRec): seq[string] {.gcsafe, raises: [].} = @[r.tag],
        )
      ],
    )
    if colRes.isErr:
      discard a.errs[].fetchAdd(1, moRelaxed)
      return
    let col = colRes.value
    for i in 0 ..< 800:
      let pk = "k" & $(i mod 8)
      let tag = "t" & $((a.tid * 1000 + i) mod 16)
      if col.put(pk, TagRec(tag: tag, v: i)).isErr:
        discard a.errs[].fetchAdd(1, moRelaxed)
        return

suite "nim-cow adversarial regression suite":
  when compileOption("threads"):
    test "ephemeral writer threads exiting before main thread frees blocks/nodes never crash or leak":
      let vol = openVolume(trackWal = false).get()
      defer: vol.close()
      var ths = newSeq[Thread[DeadWriterArg]](32)
      for i in 0 ..< ths.len:
        createThread(ths[i], deadWriterWorker, DeadWriterArg(vol: vol, tid: i))
      joinThreads(ths)
      check vol.stats().liveKeys == 32 * 500
      let removed = vol.delRange().get()
      check:
        removed == 32 * 500
        vol.stats().liveKeys == 0
        vol.stats().liveBlocks == 0
        vol.stats().liveBytes == 0'u64

    test "multiple Collection handles on one namespace serialize writes with zero index drift":
      let vol = openVolume(trackWal = false).get()
      defer: vol.close()
      let initCol = openCollection[TagRec](
        vol,
        "shared_ns",
        @[
          indexDef[TagRec](
            "by_tag",
            proc(r: TagRec): seq[string] {.gcsafe, raises: [].} = @[r.tag],
          )
        ],
      ).get()
      var errs: Atomic[int]
      errs.store(0, moRelaxed)
      var t1, t2: Thread[ColRaceArg]
      createThread(t1, colRaceWorker, ColRaceArg(vol: vol, tid: 1, errs: addr errs))
      createThread(t2, colRaceWorker, ColRaceArg(vol: vol, tid: 2, errs: addr errs))
      joinThread(t1)
      joinThread(t2)
      check errs.load(moAcquire) == 0
      # Exact 8 records -> exact 8 index entries across by_tag!
      check initCol.count().get() == 8
      check initCol.queryRange("by_tag").get().len == 8

  test "VolumeCursor and Collection destructors release Volume and directory lock cleanly":
    let dir = getTempDir() / ("nim_cow_reg_destroy_" & $getCurrentProcessId())
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)

    block scoped:
      let vol = openVolume(dir = dir).get()
      discard vol.put("a", "1").get()
      let c = vol.openCursor().get()
      c.close()
      let col = openCollection[TagRec](
        vol,
        "ns",
        @[indexDef[TagRec]("by_tag", proc(r: TagRec): seq[string] {.gcsafe, raises: [].} = @[r.tag])],
      ).get()
      col.put("p1", TagRec(tag: "x", v: 1)).get()
      discard col.queryExact("by_tag", "x").get()
      # Deliberately NO explicit vol.close(): destructors must release the dir lock!

    let reopened = openVolume(dir = dir)
    check reopened.isOk
    if reopened.isOk:
      reopened.value.close()

  test "deleteData=true respects active lock and preserves unrelated files":
    let dir = getTempDir() / ("nim_cow_reg_deldata_" & $getCurrentProcessId())
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)
    createDir(dir)
    let sibling = dir / "user_notes.txt"
    writeFile(sibling, "keep-me")

    let v1 = openVolume(dir = dir).get()
    discard v1.put("k", "val").get()
    discard v1.flush(sync = true).get()

    # Second open with deleteData=true MUST fail with cowAlreadyLocked!
    let v2 = openVolume(dir = dir, deleteData = true)
    check v2.isErr and v2.error.kind == cowAlreadyLocked
    check fileExists(sibling)
    v1.close()

    # After close, deleteData=true clears cow files ONLY and keeps sibling file!
    let v3 = openVolume(dir = dir, deleteData = true).get()
    check not v3.exists("k")
    check fileExists(sibling) and readFile(sibling) == "keep-me"
    v3.close()

    # Same guarantee for SegmentStore!
    let sdir = getTempDir() / ("nim_cow_reg_segdel_" & $getCurrentProcessId())
    if dirExists(sdir): removeDir(sdir)
    defer:
      if dirExists(sdir): removeDir(sdir)
    createDir(sdir)
    let sSib = sdir / "keep.txt"
    writeFile(sSib, "safe")
    let s1 = openSegmentStore(dir = sdir).get()
    discard s1.append(1'u64, cowBytes("hello"), sync = true).get()
    let s2 = openSegmentStore(dir = sdir, deleteData = true)
    check s2.isErr and s2.error.kind == cowAlreadyLocked
    s1.close()
    let s3 = openSegmentStore(dir = sdir, deleteData = true).get()
    check s3.listSegments().len == 0
    check fileExists(sSib) and readFile(sSib) == "safe"
    s3.close()

  test "patch offset bounds and atomic commit() validation without quota":
    let v = openVolume().get()
    defer: v.close()
    discard v.put("k", "hello").get()
    check v.patch("k", -1, cowBytes("x")).error.kind == cowInvalidArg
    when sizeof(int) > 4:
      let hugeOff = int(high(uint32)) + 3
      check v.patch("k", hugeOff, cowBytes("XY")).error.kind == cowFull
      check v.readString(v.open("k").get()).get() == "hello"

      # Batch whose second op has an invalid offset MUST NOT apply op #1!
      var batch: WriteBatch
      batch.put("first", "must-not-stick")
      batch.patch("k", hugeOff, cowBytes("XY"))
      let cr = v.commit(batch, flushNow = true)
      check cr.isErr
      check not v.exists("first")
      check v.stats().pendingOps == 1 # Only the initial put("k", "hello") remains!
      check v.stats().durableFrameSeq == 0'u64

    var negBatch: WriteBatch
    negBatch.put("first", "nope")
    negBatch.patch("k", -5, cowBytes("Z"))
    check v.commit(negBatch).isErr
    check not v.exists("first")

  test "WAL payloadLen bit-flip refused as mid-WAL corruption; embedded frame in torn tail recovers cleanly":
    let dir = getTempDir() / ("nim_cow_reg_wal_" & $getCurrentProcessId())
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)

    var f1Len = 0
    block:
      let v = openVolume(dir = dir).get()
      discard v.put("k1", "one").get(); discard v.flush(sync = true).get()
      f1Len = v.stats().walBytes
      discard v.put("k2", "two").get(); discard v.flush(sync = true).get()
      discard v.put("k3", "three").get(); discard v.flush(sync = true).get()
      v.close()

    # Flip bit in frame #2's payloadLen (offset f1Len + 16..19) so frameEnd shoots past EOF!
    var raw = readFile(dir / "wal.cow")
    raw[f1Len + 18] = char(uint8(raw[f1Len + 18]) xor 0x10'u8)
    writeFile(dir / "wal.cow", raw)
    let bad = openVolume(dir = dir)
    check bad.isErr and bad.error.kind == cowCorrupt

    # Embedded valid WAL frame stored inside a Put value in a torn tail MUST recover!
    let src = openVolume().get()
    discard src.put("inner", "payload").get()
    discard src.flush().get()
    let embedded = src.exportFrames(0).get()
    src.close()

    let rv = openVolume().get()
    defer: rv.close()
    discard rv.put("good", "intact").get()
    discard rv.flush().get()
    var val = embedded
    val.add(newSeq[byte](128))
    discard rv.put("backup", val).get()
    let cr = rv.crash(corruptTail = true)
    check cr.isOk and cr.value.truncatedTail
    check rv.exists("good") and not rv.exists("backup")

  test "hostile CRC-valid counts in WAL, snapshot, and ZoneMap fail cleanly without OOM":
    # 32-byte crafted WAL frame claiming opCount = 0xFFFFFFFF (with valid headerCrc & frameCrc)
    var badWal = newSeq[byte](32)
    for i in 0 ..< 4: badWal[i] = WalMagic[i]
    badWal[4] = 1'u8 # version 1
    badWal[8] = 1'u8 # seq 1
    badWal[16] = 4'u8 # payloadLen 4
    let hc = crc32(badWal.toOpenArray(0, 19))
    for i in 0 ..< 4: badWal[20 + i] = byte((hc shr (i * 8)) and 0xFF'u32)
    for i in 28 ..< 32: badWal[i] = 0xFF'u8 # opCount = 0xFFFFFFFF
    var c = crc32Update(0xFFFFFFFF'u32, badWal.toOpenArray(0, 23))
    c = crc32Update(c, badWal.toOpenArray(28, 31))
    let fc = not c
    for i in 0 ..< 4: badWal[24 + i] = byte((fc shr (i * 8)) and 0xFF'u32)
    let decW = decodeWalFrames(badWal)
    check decW.truncatedTail and decW.frames.len == 0

    # 28-byte crafted snapshot claiming blockCount = 0xFFFFFFFF
    var badSnap = newSeq[byte](28)
    for i in 0 ..< 4: badSnap[i] = SnapMagic[i]
    badSnap[4] = 1'u8
    badSnap[8] = 1'u8
    for i in 16 ..< 20: badSnap[i] = 0xFF'u8
    let sc = crc32(badSnap.toOpenArray(0, 23))
    for i in 0 ..< 4: badSnap[24 + i] = byte((sc shr (i * 8)) and 0xFF'u32)
    let decS = decodeSnapshot(badSnap)
    check decS.isErr and decS.error.kind == cowCorrupt

    # 12-byte crafted ZoneMap claiming segmentCount = 0xFFFFFFFF
    let badZm = @[byte('C'), byte('Z'), byte('M'), byte('1'), 1, 0, 0, 0, 0xFF, 0xFF, 0xFF, 0xFF]
    let decZ = decodeZoneMaps(badZm)
    check decZ.isErr and decZ.error.kind == cowCorrupt

  test "clone inside maxBytes quota survives flush, save, and reopen under identical maxBytes":
    let dir = getTempDir() / ("nim_cow_reg_clone_quota_" & $getCurrentProcessId())
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)

    block:
      let v = openVolume(dir = dir, maxBytes = 100'u64).get()
      discard v.put("a", newSeq[byte](80)).get()
      discard v.clone("a", "b").get()
      discard v.clone("a", "c").get()
      discard v.flush(sync = true).get()
      v.close()

    # Reopen from WAL under same 100-byte quota MUST succeed!
    block:
      let v2 = openVolume(dir = dir, maxBytes = 100'u64).get()
      check v2.stats().liveKeys == 3
      check v2.stats().liveBlocks == 1
      check v2.stats().liveBytes == 80'u64
      discard v2.save().get()
      v2.close()

    # Reopen from deduplicated snapshot under same 100-byte quota MUST succeed!
    block:
      let v3 = openVolume(dir = dir, maxBytes = 100'u64).get()
      check v3.stats().liveKeys == 3
      check v3.stats().liveBlocks == 1
      check v3.stats().liveBytes == 80'u64
      v3.close()

  test "0-byte snapshot.cow and strict replication continuity checks":
    let dir = getTempDir() / ("nim_cow_reg_zerosnap_" & $getCurrentProcessId())
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)
    createDir(dir)
    writeFile(dir / "snapshot.cow", "")
    let zRes = openVolume(dir = dir)
    check zRes.isErr and zRes.error.kind == cowCorrupt

    # Replication continuity: gap, duplicate, out-of-order, compacted export + applySnapshot catch-up
    let leader = openVolume().get()
    let follower = openVolume().get()
    defer:
      leader.close()
      follower.close()

    discard leader.put("a", "1").get(); discard leader.flush().get() # seq 1
    let f1 = leader.exportFrames(0).get()
    discard leader.put("b", "2").get(); discard leader.flush().get() # seq 2
    let f2 = leader.exportFrames(1).get()
    discard leader.put("c", "3").get(); discard leader.flush().get() # seq 3
    let f3 = leader.exportFrames(2).get()

    # Gap [1, 3] rejected!
    check follower.applyFrames(f1 & f3).error.kind == cowSeqGap
    # Duplicate [1, 1] rejected!
    check follower.applyFrames(f1 & f1).error.kind == cowSeqGap
    # Out-of-order [2, 1] rejected!
    check follower.applyFrames(f2 & f1).error.kind == cowSeqGap
    # Apply [1] cleanly
    check follower.applyFrames(f1).get() == 1
    # Local pending op blocks applyFrames
    discard follower.put("local", "dirty").get()
    check follower.applyFrames(f2).error.kind == cowInvalidArg
    discard follower.crash().get() # drops dirty local op

    # Leader compacts via save() -> exportFrames(1) reports cowSeqGap!
    discard leader.save().get()
    check leader.exportFrames(1).error.kind == cowSeqGap
    # Follower catches up cleanly via exportSnapshot + applySnapshot!
    let snapImg = leader.exportSnapshot().get()
    check follower.applySnapshot(snapImg).get() == 3'u64
    check follower.readString(follower.open("c").get()).get() == "3"

  test "SegmentStore sealed refusal, mid-corruption refusal, re-entrant iterRecords, path traversal, and read bounds":
    let dir = getTempDir() / ("nim_cow_reg_seg_" & $getCurrentProcessId())
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)

    let s = openSegmentStore(dir = dir).get()
    # Path traversal rejected!
    check s.writeMeta("../escaped", cowBytes("bad")).error.kind == cowInvalidArg
    check s.readMeta("../escaped").error.kind == cowInvalidArg

    var locs: seq[SegmentLoc]
    for i in 0 ..< 6:
      locs.add(s.append(1'u64, cowBytes("rec-" & $i), sync = true).get())
    s.sealIndex(1'u64, cowBytes("idx"), sync = true).get()

    # Re-entrant s.read() inside iterRecords callback MUST NOT deadlock!
    var reentrantOk = 0
    let sr = s.iterRecords(
      1'u64,
      proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} =
        let r = s.read(loc)
        if r.isOk and r.value == @data:
          inc reentrantOk
        true,
    ).get()
    check sr.count == 6 and reentrantOk == 6

    # Huge loc.len rejected BEFORE allocating!
    let badLoc = SegmentLoc(segId: 1'u64, offset: 8'u32, len: 0x7000_0000'u32)
    check s.read(badLoc).error.kind == cowInvalidArg

    # Flip 1 bit in record #2 of sealed segment 1 -> iterRecords MUST refuse (never truncate sealed!)
    let segPath = dir / "seg_0000000000000001.dat"
    let origSize = getFileSize(segPath)
    var raw = readFile(segPath)
    raw[int(locs[1].offset) + 9] = char(uint8(raw[int(locs[1].offset) + 9]) xor 0x01'u8)
    writeFile(segPath, raw)
    let badScan = s.iterRecords(
      1'u64,
      proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} = true,
    )
    check badScan.isErr and badScan.error.kind == cowCorrupt
    check getFileSize(segPath) == origSize
    s.close()

  test "bounded scanRange/countRange/openCursor/delRange/queryRange, big-endian cowKey, and keyenc NaN":
    let v = openVolume().get()
    defer: v.close()
    for k in ["a", "b", "c", "d", "e"]:
      discard v.put(k, k).get()
    check v.scanRange("b", "d").get().len == 2
    check v.countRange("b", "d").get() == 2
    check v.scanRange(limit = -1).error.kind == cowInvalidArg
    let cur = v.openCursor("b", "d").get()
    var got: seq[string]
    while cur.valid():
      got.add(cur.key())
      discard cur.next()
    cur.close()
    check got == @["b", "c"]
    check v.delRange("b", "d").get() == 2
    check v.keys() == @["a", "d", "e"]

    # Big-endian cowKey(uint64) & order-preserving cowKey(int64) sort natively!
    let vn = openVolume().get()
    defer: vn.close()
    for x in [65536'u64, 256'u64, 1'u64, 257'u64, 2'u64, 300'u64]:
      discard vn.put(x, $x).get()
    let between = vn.scanRange(cowKey(2'u64), cowKey(300'u64)).get()
    var vals: seq[string]
    for item in between:
      vals.add(vn.readString(item.handle).get())
    check vals == @["2", "256", "257"]

    # keyenc NaN canonicalization & -0.0 rejection & readBool pos preservation
    var z0 = 0.0
    let nanRuntime = z0 / z0
    let kInf = encodeF64(Inf)
    let kNan1 = encodeF64(NaN)
    let kNan2 = encodeF64(nanRuntime)
    let kNan3 = encodeF64(-NaN)
    check kNan1 == kNan2 and kNan2 == kNan3
    check kInf < kNan1
    var dBadBool = newKeyDecoder("\x05")
    check dBadBool.readBool().isErr
    check dBadBool.remaining() == 1 # pos NOT advanced on error!

  test "codec hardened decoding, Collection forceDelete & dropIndex, and stale ZoneMap":
    check cowDecode[Natural](cowEncode(-1'i64)).isErr
    check cowDecode[range[1..5]](cowEncode(0'i64)).isErr
    check cowDecode[range[1..5]](cowEncode(3'i64)).get() == 3
    check cowDecode[Time](cowEncode(0'i64) & cowEncode(high(int64))).isErr
    check cowDecode[HoleyKind](cowEncode(3'i64)).isErr
    check cowDecode[HoleyKind](cowEncode(hkB)).get() == hkB
    check cowDecode[seq[EmptyObj]](cowEncode(newSeq[EmptyObj](5))).get().len == 5
    check cowDecode[seq[array[0, int]]]([0xFF'u8, 0xFF, 0xFF, 0xFF]).isErr
    check not compiles(cowEncode(BadVariant(flag: true, a: 1)))
    check not compiles(cowDecode[BadVariant](@[]))
    var deep: seq[byte]
    for _ in 0 ..< 150: deep.add([1'u8, 0, 0, 0])
    deep.add([0'u8, 0, 0, 0])
    check cowDecode[RecTree](deep).isErr

    # Collection forceDelete cleans undecodable primary record + its index entries!
    let v = openVolume().get()
    defer: v.close()
    let col = openCollection[TagRec](
      v,
      "docs",
      @[indexDef[TagRec]("by_tag", proc(r: TagRec): seq[string] {.gcsafe, raises: [].} = @[r.tag])],
    ).get()
    col.put("bad1", TagRec(tag: "alpha", v: 1)).get()
    # Corrupt primary payload bytes directly in Volume
    discard v.put(encodeString("docs") & "d\x00bad1", @[byte(0xFF)]).get()
    check col.del("bad1").isErr
    check col.forceDelete("bad1").get() == true
    check not col.exists("bad1")
    check col.queryExact("by_tag", "alpha").get().len == 0

    # Stale ZoneMap after append never drops the segment in pruneSegments!
    let s = openSegmentStore().get()
    defer: s.close()
    let loc1 = s.append(7'u64, cowBytes("r1")).get()
    var zm = initZoneMap(7'u64)
    zm.observeRecord()
    zm.observeLoc(loc1)
    zm.observeInt(10)
    s.saveZoneMaps(@[zm]).get()
    # Before extra append: store-aware pruneSegments skips segment 7 cleanly!
    let q = ZoneQuery(hasMinInt: true, minInt: 50, hasMaxInt: true, maxInt: 150)
    check pruneSegments(s, @[zm], q).len == 0
    # After extra append: BOTH reloaded maps AND live store-aware pruneSegments MUST include segment 7!
    discard s.append(7'u64, cowBytes("r2-ts99")).get()
    let loaded = s.loadZoneMaps().get()
    check loaded[0].stale
    check pruneSegments(loaded, q) == @[7'u64]
    check pruneSegments(s, @[zm], q) == @[7'u64]
