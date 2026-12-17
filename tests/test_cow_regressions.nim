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

import std/[atomics, deques, hashes, heapqueue, locks, math, options, os, rlocks, sets, strutils, tables, times, unittest]
import ../cow
import ../cow/btree
from ../cow/segments import SegHeaderSize, mixSegmentFingerprint
import ../cow/private/wal
import ./priv_rtti_helper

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

  BasePoly = object of RootObj
    id: int32

  SubVariant = object of BasePoly
    case flag: bool
    of true: x: int32
    of false: y: string

  BadUnion {.union.} = object
    a: int32
    b: float32

  BadBitfield = object
    flags {.bitsize: 3.}: uint8

  FloatRangeRec = object
    prob: range[0.0..1.0]

  RecNode = object
    name: string
    kids: seq[RecNode]

  TagRec = object
    tag: string
    v: int

  PosItem = object
    sku: string
    qty: Positive

  PosOrder = object
    id: int
    items: seq[PosItem]

  AliasDeque = Deque[int]

  GenUnion[T] {.union.} = object
    a: T
    b: float64

  AliasGenUnion = GenUnion[int64]

  BaseBitfield = object of RootObj
    flags {.bitsize: 4.}: uint32
    x: int

  ChildBitfield = object of BaseBitfield
    y: int

  DistTable = distinct Table[string, int]
  DistOption = distinct Option[int]
  DistOpt = distinct Opt[int]
  DistHashSet = distinct HashSet[string]
  DistOrderedTable = distinct OrderedTable[string, int]
  DistOrderedSet = distinct OrderedSet[string]
  DistDeque = distinct Deque[int]
  DistCountTable = distinct CountTable[string]
  DistHeapQueue = distinct HeapQueue[int]
  DistAtomic = distinct Atomic[int]
  DistGenUnion = distinct GenUnion[int64]

  GenBits[T] = object
    f {.bitsize: 3.}: uint8
    x: T
  DistGenBits = distinct GenBits[int64]

  StyleUnion {.uNion.} = object
    a: int32
    b: float32
  StyleBits = object
    f {.bitSize: 3.}: uint8
  StyleIncomp {.incompletestruct.} = object
    x: int

  union = object
    x: int
  incompleteStruct = object
    y: string

  ObjWithSeqFloat = object
    vals: seq[float64]
    tag: int

  OrderWithOpt = object
    qty: Positive
    note: Opt[string]

  ArrOrderWithOpt = object
    items: array[2, OrderWithOpt]

  PlainRangePod = object
    qty: Positive
    x: int

  OrderWithReqPod {.requiresInit.} = object
    qty: Positive
    x: int

  OrderWithOptInt = object
    qty: Positive
    note: Opt[int]

  DistDigest32 = distinct array[32, byte]
  DistZeroBytes = distinct array[0, byte]
  Arr2OfZeroBytes = array[2, array[0, byte]]

func hash(o: ObjWithSeqFloat): Hash =
  hash(o.vals) !& hash(o.tag)

func `$`(x: RecTree): string = "RecTree(" & $x.kids.len & ")"
func `$`(x: RecNode): string = "RecNode(" & x.name & "," & $x.kids.len & ")"

when compileOption("threads"):
  type
    DeadWriterArg = object
      vol: Volume
      tid: int

    SegDeadWriterArg = object
      store: SegmentStore
      tid: int
      errs: ptr Atomic[int]

    ColRaceArg = object
      vol: Volume
      tid: int
      errs: ptr Atomic[int]

    ColGetRaceArg = object
      vol: Volume
      stopFlag: ptr Atomic[bool]
      errs: ptr Atomic[int]

  proc deadWriterWorker(a: DeadWriterArg) {.thread.} =
    for i in 0 ..< 500:
      discard a.vol.put("t" & $a.tid & "-" & $i, newSeq[byte](128))

  proc segDeadWriterWorker(a: SegDeadWriterArg) {.thread.} =
    let segId = uint64(a.tid + 1)
    for i in 0 ..< 40:
      if a.store.append(segId, cowBytes("seg-" & $a.tid & "-" & $i), sync = false).isErr:
        discard a.errs[].fetchAdd(1, moRelaxed)
        return
    if a.store.writeMeta("m" & $a.tid, cowBytes("ok-" & $a.tid), sync = false).isErr:
      discard a.errs[].fetchAdd(1, moRelaxed)

  proc colGetRaceWriter(a: ColGetRaceArg) {.thread.} =
    let colRes = openCollection[TagRec](
      a.vol,
      "get_race_ns",
      @[indexDef[TagRec]("by_tag", proc(r: TagRec): seq[string] {.gcsafe, raises: [].} = @[r.tag])],
    )
    if colRes.isErr:
      discard a.errs[].fetchAdd(1, moRelaxed)
      return
    let col = colRes.value
    var i = 0
    while not a.stopFlag[].load(moAcquire):
      if col.put("anchor", TagRec(tag: "t" & $(i and 7), v: i)).isErr:
        discard a.errs[].fetchAdd(1, moRelaxed)
        return
      inc i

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
      check v.readString(v.lookup("k").get()).get() == "hello"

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
    check follower.readString(follower.lookup("c").get()).get() == "3"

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
    let badLoc = SegmentLoc(segId: 1'u64, offset: uint32(SegHeaderSize), len: 0x7000_0000'u32)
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
    check cowDecode[seq[tuple[]]](@[0xFF'u8, 0xFF, 0xFF, 0xFF]).isErr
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

  when compileOption("threads"):
    test "SegmentStore ephemeral writer threads exiting before main reads/drops never crash (RAM & disk)":
      for mode in ["ram", "disk"]:
        let dir =
          if mode == "disk": getTempDir() / ("nim_cow_reg_seg_dead_" & $getCurrentProcessId())
          else: ""
        if dir.len > 0 and dirExists(dir): removeDir(dir)
        defer:
          if dir.len > 0 and dirExists(dir): removeDir(dir)

        let s = openSegmentStore(dir = dir).get()
        var errs: Atomic[int]
        errs.store(0, moRelaxed)
        var ths = newSeq[Thread[SegDeadWriterArg]](16)
        for i in 0 ..< ths.len:
          createThread(ths[i], segDeadWriterWorker, SegDeadWriterArg(store: s, tid: i, errs: addr errs))
        joinThreads(ths)
        check errs.load(moAcquire) == 0
        check s.listSegments().len == 16
        for i in 0 ..< 16:
          check s.readMeta("m" & $i).get() == cowBytes("ok-" & $i)
          check s.dropSegment(uint64(i + 1)).isOk
        s.close()

    test "Collection.get is atomic under concurrent overwrites (zero cowStaleHandle)":
      let vol = openVolume(trackWal = false).get()
      defer: vol.close()
      let col = openCollection[TagRec](
        vol,
        "get_race_ns",
        @[indexDef[TagRec]("by_tag", proc(r: TagRec): seq[string] {.gcsafe, raises: [].} = @[r.tag])],
      ).get()
      col.put("anchor", TagRec(tag: "t0", v: 0)).get()

      var stopFlag: Atomic[bool]
      var errs: Atomic[int]
      stopFlag.store(false, moRelaxed)
      errs.store(0, moRelaxed)
      var wt: Thread[ColGetRaceArg]
      createThread(wt, colGetRaceWriter, ColGetRaceArg(vol: vol, stopFlag: addr stopFlag, errs: addr errs))

      var okReads = 0
      var staleReads = 0
      for _ in 0 ..< 10_000:
        let r = col.get("anchor")
        if r.isOk:
          inc okReads
        else:
          if r.error.kind == cowStaleHandle:
            inc staleReads
          else:
            discard errs.fetchAdd(1, moRelaxed)
      stopFlag.store(true, moRelease)
      joinThread(wt)
      check:
        errs.load(moAcquire) == 0
        staleReads == 0
        okReads == 10_000

  test "Volume atomic crash under pinned reader with maxBytes, applySnapshot guards, O(1) snaps, and cursor =copy guard":
    # VolumeCursorObj must reject copying at compile time (`=copy` / `=dup` {.error.})!
    check not compiles(block:
      var a, b: VolumeCursorObj
      `=copy`(a, b)
    )

    # Atomic crash() under maxBytes while an unlocked readView pins an old block!
    let v = openVolume(maxBytes = 256'u64, verifyOnRead = true).get()
    defer: v.close()
    let h = v.put("k", newSeq[byte](200)).get()
    discard v.flush().get()
    var crashOk = false
    let vr = v.readView(
      h,
      proc(bytes: openArray[byte]) {.gcsafe, raises: [].} =
        if bytes.len == 200:
          let cr = v.crash()
          crashOk = cr.isOk
    )
    check vr.isOk and crashOk
    check v.exists("k") and v.stats().liveBytes == 200'u64

    # applySnapshot oversized for follower maxBytes must NOT wipe follower state!
    let bigSrc = openVolume().get()
    defer: bigSrc.close()
    discard bigSrc.put("huge", newSeq[byte](1024)).get()
    discard bigSrc.save().get()
    let bigSnap = bigSrc.exportSnapshot().get()

    let smallF = openVolume(maxBytes = 256'u64).get()
    defer: smallF.close()
    discard smallF.put("keep", "alive").get()
    discard smallF.flush().get()
    check smallF.applySnapshot(bigSnap).error.kind == cowFull
    check smallF.readString(smallF.lookup("keep").get()).get() == "alive"

    # applySnapshot refuses pending local writes AND sequence rollback unless allowRollback = true
    let srcLow = openVolume().get()
    defer: srcLow.close()
    discard srcLow.put("r", "v1").get()
    discard srcLow.save().get() # seq 1
    let snapSeq1 = srcLow.exportSnapshot().get()

    let follower = openVolume().get()
    defer: follower.close()
    discard follower.put("f1", "a").get(); discard follower.flush().get()
    discard follower.put("f2", "b").get(); discard follower.flush().get() # seq 2
    discard follower.put("dirty", "unflushed").get()
    check follower.applySnapshot(snapSeq1, allowRollback = true).error.kind == cowInvalidArg
    discard follower.crash().get()
    check follower.applySnapshot(snapSeq1).error.kind == cowSeqGap
    check follower.applySnapshot(snapSeq1, allowRollback = true).get() == 1'u64
    check follower.exists("r") and not follower.exists("f2")

    # O(1) snapshot slot reuse across 2,000 snapshots
    let sv = openVolume(trackWal = false).get()
    defer: sv.close()
    discard sv.put("a", "1").get()
    var snaps = newSeqOfCap[SnapId](512)
    for _ in 0 ..< 512:
      snaps.add(sv.snapshot().get())
    for s in snaps:
      check sv.releaseSnapshot(s).isOk
    check sv.stats().liveSnapshots == 0
    for _ in 0 ..< 512:
      let sid = sv.snapshot().get()
      check sv.releaseSnapshot(sid).isOk
    check sv.stats().liveSnapshots == 0

  test "SegmentStore 1-bit flip refusal on zero records, .idx corrupt open refusal, meta_ prefix, and reserved names":
    let dir = getTempDir() / ("nim_cow_reg_seg2_" & $getCurrentProcessId())
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)

    block:
      let s = openSegmentStore(dir = dir).get()
      # Foreign .meta file in directory must be preserved by deleteData and never collide with writeMeta!
      writeFile(dir / "foreign_asset.meta", "unity-guid")
      check s.writeMeta("CON", cowBytes("nope")).error.kind == cowInvalidArg
      check s.writeMeta("nul", cowBytes("nope")).error.kind == cowInvalidArg
      check s.writeMeta("com1", cowBytes("nope")).error.kind == cowInvalidArg
      check s.writeMeta("manifest", cowBytes("v1"), sync = true).isOk
      check fileExists(dir / "meta_manifest.meta")
      for _ in 0 ..< 20:
        discard s.append(1'u64, newSeq[byte](256), sync = true).get()
      s.close()

    # Flip 1 bit in record #2 length header of an ALL-ZERO active segment -> MUST refuse, never truncate!
    let segPath = dir / "seg_0000000000000001.dat"
    let origSize = getFileSize(segPath)
    var raw = readFile(segPath)
    # Record 0 starts at SegHeaderSize (20), size = 16 + 256 = 272 -> record 1 starts at 292
    let rec1LenOff = SegHeaderSize + SegRecordHeaderSize + 256 + 4
    raw[rec1LenOff] = char(uint8(raw[rec1LenOff]) xor 0x01'u8)
    writeFile(segPath, raw)
    let badOpen = openSegmentStore(dir = dir)
    check badOpen.isErr and badOpen.error.kind == cowCorrupt
    check getFileSize(segPath) == origSize

    # Restore valid .dat, seal .idx, then corrupt .idx -> openSegmentStore MUST reject corrupt .idx!
    raw[rec1LenOff] = char(uint8(raw[rec1LenOff]) xor 0x01'u8)
    writeFile(segPath, raw)
    block:
      let s2 = openSegmentStore(dir = dir).get()
      check s2.sealIndex(1'u64, cowBytes("index-body"), sync = true).isOk
      s2.close()
    let idxPath = dir / "seg_0000000000000001.idx"
    var idxRaw = readFile(idxPath)
    idxRaw[^1] = char(uint8(idxRaw[^1]) xor 0x01'u8)
    writeFile(idxPath, idxRaw)
    check openSegmentStore(dir = dir).error.kind == cowCorrupt

    # deleteData=true removes nim-cow files while preserving foreign_asset.meta!
    let s3 = openSegmentStore(dir = dir, deleteData = true).get()
    check fileExists(dir / "foreign_asset.meta")
    check not fileExists(dir / "meta_manifest.meta")
    s3.close()

  test "Collection shadow-generation rebuild/autoSync rollback, IndexDef.version, recursive type, put budget, and scanPrimary":
    let v = openVolume().get()
    defer: v.close()

    # Recursive record type compiles & round-trips through openCollection!
    let rc = openCollection[RecNode](v, "tree").get()
    rc.put("root", RecNode(name: "r", kids: @[RecNode(name: "c1"), RecNode(name: "c2")])).get()
    check rc.get("root").get().kids.len == 2

    # put rejects records exceeding maxRecordBytes symmetrically with get!
    let bc = openCollection[TagRec](v, "budget", maxRecordBytes = 32).get()
    check bc.put("huge", TagRec(tag: repeat("x", 100), v: 1)).error.kind == cowCodec
    check not bc.exists("huge")
    bc.put("ok", TagRec(tag: "hi", v: 7)).get()
    check bc.get("ok").get().v == 7

    # IndexDef.version bump triggers cowSchemaMismatch and migrates cleanly with autoSyncIndexes!
    let idxV1 = @[
      indexDef[TagRec]("by_tag", proc(r: TagRec): seq[string] {.gcsafe, raises: [].} = @[r.tag], version = 1'u32),
      indexDef[TagRec]("by_v", proc(r: TagRec): seq[string] {.gcsafe, raises: [].} = @[encodeI64(int64(r.v))], version = 1'u32),
    ]
    let c1 = openCollection[TagRec](v, "ver_ns", idxV1).get()
    for i in 0 ..< 20:
      c1.put("k" & align($i, 2, '0'), TagRec(tag: (if i mod 2 == 0: "a" else: "b"), v: i)).get()
    check c1.keys().get().len == 20
    check c1.scanPrimary("k05", "k10").get().len == 5

    let idxV2 = @[
      indexDef[TagRec]("by_tag", proc(r: TagRec): seq[string] {.gcsafe, raises: [].} = @["v2:" & r.tag], version = 2'u32),
      idxV1[1],
    ]
    check openCollection[TagRec](v, "ver_ns", idxV2).error.kind == cowSchemaMismatch
    let c2 = openCollection[TagRec](v, "ver_ns", idxV2, autoSyncIndexes = true).get()
    check c2.queryExact("by_tag", "v2:a").get().len == 10
    check c2.queryExact("by_tag", "a").get().len == 0

    # Failed rebuildIndex AND failed autoSyncIndexes migration preserve old catalog & indexes 100%!
    discard v.put(encodeString("ver_ns") & "d\x00k00", @[byte(0xFF)]).get()
    check c2.rebuildIndex("by_tag").error.kind == cowCodec
    # Non-corrupt half ("v2:b") still returns all 10 records!
    check c2.queryExact("by_tag", "v2:b").get().len == 10
    # Failed autoSync migration dropping by_v and adding by_tag v3 must leave idxV2 intact for rollback!
    let idxV3 = @[
      indexDef[TagRec]("by_tag", proc(r: TagRec): seq[string] {.gcsafe, raises: [].} = @["v3:" & r.tag], version = 3'u32),
    ]
    check openCollection[TagRec](v, "ver_ns", idxV3, autoSyncIndexes = true).error.kind == cowCodec
    let rolledBack = openCollection[TagRec](v, "ver_ns", idxV2).get()
    check rolledBack.queryExact("by_tag", "v2:b").get().len == 10
    check rolledBack.queryRange("by_v", encodeI64(1), encodeI64(20)).get().len == 19

    # rebuildIndex(flushNow = true) on trackWal = false RAM volume refuses BEFORE wiping index!
    let vr = openVolume(dir = "", trackWal = false).get()
    defer: vr.close()
    let cr = openCollection[TagRec](vr, "nowal", @[idxV1[0]]).get()
    cr.put("a", TagRec(tag: "t", v: 1)).get()
    check cr.rebuildIndex("by_tag", flushNow = true).error.kind == cowInvalidArg
    check cr.queryExact("by_tag", "t").get().len == 1

  test "codec float subranges, disallowed types, cowEncodeResult, duplicate keys, and decodeFrom pos restore":
    # Float subrange bounds enforced even under -d:danger, including NaN!
    # Float subrange codec checks (including valid self-describing object with out-of-range float)
    type FloatRaw = object
      prob: float64
    check cowDecode[FloatRangeRec](cowEncode(FloatRangeRec(prob: 0.5))).get().prob == 0.5
    check cowDecode[FloatRangeRec](cowEncode(FloatRaw(prob: 1.5))).error.kind == cowCodec
    check cowDecode[FloatRangeRec](cowEncode(FloatRaw(prob: -0.1))).error.kind == cowCodec
    check cowDecode[FloatRangeRec](cowEncode(FloatRaw(prob: NaN))).error.kind == cowCodec
    check cowDecode[FloatRangeRec](cowEncode(FloatRaw(prob: Inf))).error.kind == cowCodec
    check cowDecode[FloatRangeRec](cowEncode(1.5'f64)).error.kind == cowCodec

    # Inherited case object, union, bitfield, CountTable, Deque, HeapQueue compile-rejected!
    check not compiles(cowEncode(SubVariant(id: 1, flag: true, x: 2)))
    check not compiles(cowDecode[SubVariant](@[]))
    check not compiles(cowEncode(BadUnion(a: 1)))
    check not compiles(cowEncode(BadBitfield(flags: 1)))
    check not compiles(cowEncode(initCountTable[string]()))
    check not compiles(cowEncode(initDeque[int]()))
    check not compiles(cowEncode(initHeapQueue[int]()))

    # cowEncodeResult enforces depth and byte budgets without aborting
    var deepNode = RecTree()
    for _ in 0 ..< 40:
      deepNode = RecTree(kids: @[deepNode])
    check cowEncodeResult(deepNode).error.kind == cowCodec
    check cowEncodeResult(repeat("a", 200), maxBytes = 64).error.kind == cowCodec

    # Duplicate keys in Table / HashSet rejected cleanly
    var dupTbl: seq[byte]
    encodeInto(dupTbl, 2'u32)
    encodeInto(dupTbl, "dup")
    encodeInto(dupTbl, 1'i64)
    encodeInto(dupTbl, "dup")
    encodeInto(dupTbl, 2'i64)
    check cowDecode[Table[string, int64]](dupTbl).error.kind == cowCodec

    var dupSet: seq[byte]
    encodeInto(dupSet, 2'u32)
    encodeInto(dupSet, "dup")
    encodeInto(dupSet, "dup")
    check cowDecode[HashSet[string]](dupSet).error.kind == cowCodec

    # decodeFrom restores pos on failure
    let prefixBytes = cowEncode(42'i64) & @[byte(0x01)] # truncated second int64
    var pos = 0
    var gotI64 = 0'i64
    check decodeFrom(prefixBytes, pos, gotI64).isOk and gotI64 == 42'i64
    check pos == 8
    var gotI64b = 0'i64
    check decodeFrom(prefixBytes, pos, gotI64b).isErr
    check pos == 8

  test "keyenc pos/descending/error-pos, ZoneMap same-size rewrite & Bloom checks, arena empty-slice bitrot, and BTree generic heap-key":
    # keyenc pos() preserved on error across string/bytes/descString/descBytes + descending encoders
    var d1 = newKeyDecoder("\x01\x01\x01") # unterminated escaped string
    check d1.readString().isErr and d1.pos() == 0
    check d1.readBytes().isErr and d1.pos() == 0
    var d2 = newKeyDecoder("\xFE\xFE") # unterminated desc string
    check d2.readDescString().isErr and d2.pos() == 0
    check d2.readDescBytes().isErr and d2.pos() == 0
    check encodeDescI8(10'i8) < encodeDescI8(-10'i8)
    check encodeDescI16(100'i16) < encodeDescI16(-100'i16)
    check encodeDescI32(1000'i32) < encodeDescI32(-1000'i32)
    check encodeDescU8(200'u8) < encodeDescU8(10'u8)
    check encodeDescU16(2000'u16) < encodeDescU16(10'u16)
    check encodeDescU32(20000'u32) < encodeDescU32(10'u32)
    var dd = newKeyDecoder(
      encodeDescI8(-5'i8) & encodeDescI16(1234'i16) & encodeDescI32(-99999'i32) &
      encodeDescU8(250'u8) & encodeDescU16(60000'u16) & encodeDescU32(123456'u32)
    )
    check dd.readDescI8().get() == -5'i8
    check dd.readDescI16().get() == 1234'i16
    check dd.readDescI32().get() == -99999'i32
    check dd.readDescU8().get() == 250'u8
    check dd.readDescU16().get() == 60000'u16
    check dd.readDescU32().get() == 123456'u32

    # ZoneMap same-size rewritten segment detected as stale via fingerprint!
    let s = openSegmentStore().get()
    defer: s.close()
    let locA = s.append(9'u64, cowBytes("AAAA-1111")).get()
    var zm = initZoneMap(9'u64, @[(field: "f", expectedItems: 10, fpRate: NaN)])
    zm.observeRecord()
    zm.observeLoc(locA)
    zm.observeInt(10)
    s.saveZoneMaps(@[zm]).get()
    let beforeRewrite = s.loadZoneMaps().get()
    let q = ZoneQuery(hasMinInt: true, minInt: 90, hasMaxInt: true, maxInt: 100)
    check not beforeRewrite[0].stale
    check pruneSegments(s, beforeRewrite, q).len == 0
    # Drop and rewrite segment 9 with DIFFERENT content of the EXACT SAME byte length!
    check s.dropSegment(9'u64).isOk
    discard s.append(9'u64, cowBytes("BBBB-9999")).get()
    let reloaded = s.loadZoneMaps().get()
    check reloaded[0].stale
    check pruneSegments(reloaded, q) == @[9'u64]
    check pruneSegments(s, beforeRewrite, q) == @[9'u64]

    # Duplicate segId rejected by decodeZoneMaps
    let dupZm = encodeZoneMaps(@[zm, zm])
    check decodeZoneMaps(dupZm).error.kind == cowCorrupt

    # arena.injectBitRot on empty slice(len, len) must NOT write OOB (flips CRC safely)!
    let av = openVolume(verifyOnRead = true).get()
    defer: av.close()
    let hFull = av.put("z", "hello").get()
    let emptySlice = hFull.slice(5, 5).get()
    check av.injectBitRot(emptySlice).isOk
    check av.readString(hFull).error.kind == cowBitRot

    # BTree generic non-string heap keys + BTreeCursor move-assignment zero-leak
    type PairKey = tuple[a: string, b: int]
    var bt = initBTree[PairKey, int]()
    for i in 0 ..< 200:
      discard bt.put(("k" & $i, i), i)
    var cur = initCursor(bt)
    for _ in 0 ..< 50:
      cur = initCursor(bt)
      check cur.seekFirst()
    cur.close()
    bt.clear()
    check bt.len == 0

  test "Pass 3 regressions: codec ranges/aliases/NaN, index stale dropIndex & orphan cleanup, segment incarnation header & ZoneMap validation":
    # 1. Codec: non-zero range fields inside seq/Table/HashSet compile & round-trip!
    let ordIn = PosOrder(id: 7, items: @[PosItem(sku: "a", qty: 3), PosItem(sku: "b", qty: 9)])
    let ordOut = cowDecode[PosOrder](cowEncode(ordIn)).get()
    check ordOut == ordIn
    var tblIn = initTable[string, PosItem]()
    tblIn["k1"] = PosItem(sku: "s", qty: 5)
    check cowDecode[Table[string, PosItem]](cowEncode(tblIn)).get()["k1"].qty == 5
    var hsIn = initHashSet[range[5..9]]()
    hsIn.incl(7)
    check 7 in cowDecode[HashSet[range[5..9]]](cowEncode(hsIn)).get()

    # 2. Codec: type aliases, inherited bitfields, and sync primitives rejected at compile time!
    check not compiles(cowEncode(default(AliasDeque)))
    check not compiles(cowDecode[AliasDeque](@[]))
    check not compiles(cowEncode(default(AliasGenUnion)))
    check not compiles(cowDecode[AliasGenUnion](@[]))
    check not compiles(cowEncode(default(ChildBitfield)))
    check not compiles(cowDecode[ChildBitfield](@[]))
    check not compiles(cowEncode(default(Lock)))
    check not compiles(cowDecode[Lock](@[]))
    check not compiles(cowEncode(default(RLock)))
    check not compiles(cowEncode(default(Cond)))
    check not compiles(cowEncode(default(AtomicFlag)))

    # 3. Codec: NaN keys rejected in O(1) for Table, OrderedTable, HashSet, OrderedSet!
    var nanTblBytes: seq[byte]
    encodeInto(nanTblBytes, 1'u32)
    encodeInto(nanTblBytes, NaN)
    encodeInto(nanTblBytes, 1'u8)
    check cowDecode[Table[float, uint8]](nanTblBytes).error.kind == cowCodec
    check cowDecode[OrderedTable[float, uint8]](nanTblBytes).error.kind == cowCodec
    var nanSetBytes: seq[byte]
    encodeInto(nanSetBytes, 1'u32)
    encodeInto(nanSetBytes, NaN)
    check cowDecode[HashSet[float]](nanSetBytes).error.kind == cowCodec
    check cowDecode[OrderedSet[float]](nanSetBytes).error.kind == cowCodec
    var badTbl = initTable[float, uint8]()
    badTbl[NaN] = 1'u8
    check cowEncodeResult(badTbl).error.kind == cowCodec

    # 4. Index: stale handle dropIndex / rebuildIndex / rebuildAllIndexes refuse with cowSchemaMismatch,
    #    and failed migration/rebuild scrubs partial shadow index keys leaving 0 orphans!
    let iv = openVolume().get()
    defer: iv.close()
    let exTag = proc(r: TagRec): seq[string] {.gcsafe, raises: [].} = @[r.tag]
    let exV = proc(r: TagRec): seq[string] {.gcsafe, raises: [].} = @[encodeI64(int64(r.v))]
    let colA = openCollection[TagRec](iv, "stale_ns", @[indexDef[TagRec]("by_tag", exTag)]).get()
    for i in 0 ..< 20:
      colA.put("k" & align($i, 2, '0'), TagRec(tag: "t" & $(i mod 4), v: i)).get()
    let colB = openCollection[TagRec](
      iv, "stale_ns",
      @[indexDef[TagRec]("by_tag", exTag), indexDef[TagRec]("by_v", exV)],
      autoSyncIndexes = true,
    ).get()
    check colA.dropIndex("by_v").error.kind == cowSchemaMismatch
    check colA.rebuildIndex("by_tag").error.kind == cowSchemaMismatch
    check colA.rebuildAllIndexes().error.kind == cowSchemaMismatch
    check colB.queryExact("by_v", encodeI64(7)).get().len == 1
    let idxBaseCount = iv.countPrefix(encodeString("stale_ns") & "i\x00").get()
    # Poison one primary record so rebuild/migration fails -> must leave 0 orphan shadow keys!
    let savedGood = iv.readKeyBytes(encodeString("stale_ns") & "d\x00k19").get()
    discard iv.put(encodeString("stale_ns") & "d\x00k19", @[byte(0xFF)]).get()
    check colB.rebuildIndex("by_tag").error.kind == cowCodec
    check iv.countPrefix(encodeString("stale_ns") & "i\x00").get() == idxBaseCount
    check colB.rebuildAllIndexes().error.kind == cowCodec
    check iv.countPrefix(encodeString("stale_ns") & "i\x00").get() == idxBaseCount
    let exTagV2 = proc(r: TagRec): seq[string] {.gcsafe, raises: [].} = @["v2:" & r.tag]
    check openCollection[TagRec](
      iv, "stale_ns",
      @[indexDef[TagRec]("by_tag", exTagV2, version = 2'u32)],
      autoSyncIndexes = true,
    ).error.kind == cowCodec
    check iv.countPrefix(encodeString("stale_ns") & "i\x00").get() == idxBaseCount
    discard iv.put(encodeString("stale_ns") & "d\x00k19", savedGood).get()

    # 5. Segments + ZoneMap: same-size middle-record rewrite detected via 64-bit incarnation
    #    even for unsaved observeLoc maps, header bitflips refused, and saveZoneMaps validates inputs!
    let tmpSeg = getTempDir() / ("cow_p3_seg_" & $epochTime().int64)
    removeDir(tmpSeg)
    defer: removeDir(tmpSeg)
    block:
      let s = openSegmentStore(dir = tmpSeg).get()
      var liveZm = initZoneMap(7'u64, @[
        (field: "topic", expectedItems: 16, fpRate: 0.01),
        (field: "topic", expectedItems: 16, fpRate: 0.01), # duplicate deduplicated!
      ])
      check liveZm.blooms.len == 1
      for i in 0 ..< 5:
        let body = if i == 2: "MID-AAA-" & repeat('x', 150) else: "REC-" & $i & "-" & repeat('x', 150)
        let loc = s.append(7'u64, cowBytes(body), sync = true).get()
        liveZm.observeRecord()
        liveZm.observeLoc(loc)
        liveZm.observeInt(10)
        liveZm.observeField("topic", "ALPHA")
      check liveZm.segFingerprint != 0'u64
      s.saveZoneMaps(@[liveZm], sync = true).get()
      let loaded = s.loadZoneMaps().get()
      let q = ZoneQuery(clauses: @[ZoneFieldClause(field: "topic", values: @["OMEGA"])])
      check pruneSegments(s, loaded, q).len == 0
      check pruneSegments(s, @[liveZm], q).len == 0

      # Drop & rewrite segment 7 with IDENTICAL byte length & ONLY middle record (#2) changed!
      check s.dropSegment(7'u64).isOk
      for i in 0 ..< 5:
        let body = if i == 2: "MID-ZZZ-" & repeat('x', 150) else: "REC-" & $i & "-" & repeat('x', 150)
        discard s.append(7'u64, cowBytes(body), sync = true).get()
      check s.loadZoneMaps().get()[0].stale
      check pruneSegments(s, loaded, q) == @[7'u64]
      check pruneSegments(s, @[liveZm], q) == @[7'u64] # unsaved observeLoc also detects staleness!

      # saveZoneMaps rejects invalid zone maps upfront with cowInvalidArg!
      check s.saveZoneMaps(@[liveZm, liveZm]).error.kind == cowInvalidArg
      var badBloomZm = initZoneMap(8'u64)
      badBloomZm.blooms.add(FieldBloom(field: "bad"))
      check s.saveZoneMaps(@[badBloomZm]).error.kind == cowInvalidArg
      var badRangeZm = initZoneMap(9'u64)
      badRangeZm.hasIntRange = true
      badRangeZm.minInt = 100
      badRangeZm.maxInt = 10
      check s.saveZoneMaps(@[badRangeZm]).error.kind == cowInvalidArg
      s.close()

    # Flip 1 bit in the .dat header incarnation field (byte 10) -> MUST be refused by headerCrc!
    let datP = tmpSeg / "seg_0000000000000007.dat"
    var datRaw = readFile(datP)
    datRaw[10] = char(uint8(datRaw[10]) xor 0x01'u8)
    writeFile(datP, datRaw)
    check openSegmentStore(dir = tmpSeg).error.kind == cowCorrupt

  test "Pass 4 regressions: iterRecords torn-tail ABA, crash(corruptTail) poison guard, and user-defined File/Channel/Lock/Thread codec types":
    # 1. iterRecords torn-tail ABA (disk & RAM): dropping and recreating segment to the
    #    EXACT same byte length inside onRecord must NOT truncate or clobber new incarnation!
    let tmpAba = getTempDir() / ("cow_p4_aba_" & $epochTime().int64)
    removeDir(tmpAba)
    defer: removeDir(tmpAba)
    for dir in [tmpAba, ""]:
      let s = openSegmentStore(dir = dir, deleteData = dir.len > 0).get()
      let seg = 7'u64
      discard s.append(seg, newSeq[byte](100), sync = false).get()
      s.crash(corruptSegId = seg, corruptTail = true).get()
      # Immediate append behind unrecovered torn tail must be refused until iterRecords recovers!
      check s.append(seg, cowBytes("blocked"), sync = false).error.kind == cowIo
      let oldLen = s.segmentDataBytes(seg)
      let oldFp = s.segmentFingerprint(seg)
      var newPayload = newSeq[byte](int(oldLen) - SegHeaderSize - SegRecordHeaderSize)
      for i in 0 ..< newPayload.len: newPayload[i] = 0x5A'u8
      var newLoc: SegmentLoc
      var didReenter = false
      let ir = s.iterRecords(
        seg,
        proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} =
          {.cast(gcsafe).}:
            if not didReenter:
              didReenter = true
              s.dropSegment(seg).get()
              newLoc = s.append(seg, newPayload, sync = false).get()
          true,
      ).get()
      check didReenter
      check ir.truncatedTail
      check s.segmentDataBytes(seg) == oldLen
      check s.read(newLoc).get() == newPayload
      check s.segmentFingerprint(seg) == mixSegmentFingerprint(newLoc.incarnation, oldLen)
      check s.segmentFingerprint(seg) != oldFp
      s.close()

    # 2. User-defined objects named File / Channel / Lock / Thread must NOT be falsely rejected!
    type
      Channel = object
        id: int
        name: string
      File = object
        path: string
        size: int64
      Lock = object
        owner: string
      Thread = object
        title: string
    check cowDecode[Channel](cowEncode(Channel(id: 1, name: "g"))).get().name == "g"
    check cowDecode[File](cowEncode(File(path: "/x", size: 9))).get().size == 9
    check cowDecode[Lock](cowEncode(Lock(owner: "n1"))).get().owner == "n1"
    check cowDecode[Thread](cowEncode(Thread(title: "hi"))).get().title == "hi"

  test "Pass 5 regressions: 0-byte .idx rejection, crash() poison persistence & segId=0, distinct generics, seq[float] NaN keys, Opt+range objects, and style-insensitive pragmas":
    # 1. 0-byte .idx sidecar must be rejected on openSegmentStore with cowCorrupt.
    let tmpIdx = getTempDir() / ("cow_p5_idx_" & $epochTime().int64)
    removeDir(tmpIdx)
    defer: removeDir(tmpIdx)
    block:
      let s = openSegmentStore(dir = tmpIdx, deleteData = true).get()
      discard s.append(1'u64, cowBytes("hello"), sync = true).get()
      s.sealIndex(1'u64, cowBytes("idx"), sync = true).get()
      s.close()
    writeFile(tmpIdx / "seg_0000000000000001.idx", "")
    check openSegmentStore(dir = tmpIdx).error.kind == cowCorrupt

    # 2. crash() preserves segment poison across subsequent clean crash() calls,
    #    and crash(corruptSegId = 0, corruptTail = true) targets segId 0 cleanly.
    let tmpCrash = getTempDir() / ("cow_p5_crash_" & $epochTime().int64)
    removeDir(tmpCrash)
    defer: removeDir(tmpCrash)
    for dir in [tmpCrash, ""]:
      let s = openSegmentStore(dir = dir, deleteData = dir.len > 0).get()
      discard s.append(0'u64, cowBytes("rec-zero-0"), sync = true).get()
      let lenBefore = s.segmentDataBytes(0'u64)
      s.crash(corruptSegId = 0'u64, corruptTail = true).get()
      check s.segmentDataBytes(0'u64) > lenBefore
      check s.append(0'u64, cowBytes("blocked-1"), sync = false).error.kind == cowIo
      # A second clean crash() must NOT clear poison before torn-tail recovery.
      s.crash().get()
      check s.append(0'u64, cowBytes("blocked-2"), sync = false).error.kind == cowIo
      let ir = s.iterRecords(
        0'u64,
        proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} =
          true,
      ).get()
      check ir.truncatedTail
      check ir.count == 1
      # Once recovered, append succeeds cleanly again.
      check s.append(0'u64, cowBytes("after-rec"), sync = false).isOk
      s.close()

    # 3. distinct generic stdlib containers encode wire-identically across Nim 2.2.x & 2.4.x
    #    and disallowed distinct generic types are rejected at compile time.
    block:
      var t = initTable[string, int]()
      t["hello"] = 42
      let b1 = cowEncode(t)
      let b2 = cowEncode(DistTable(t))
      check b1 == b2
      check Table[string, int](cowDecode[DistTable](b1).get())["hello"] == 42

      let bo1 = cowEncode(some(42))
      let bo2 = cowEncode(DistOption(some(42)))
      check bo1 == bo2
      check Option[int](cowDecode[DistOption](bo1).get()).get() == 42

      let bop1 = cowEncode(Opt.some(99))
      let bop2 = cowEncode(DistOpt(Opt.some(99)))
      check bop1 == bop2
      check Opt[int](cowDecode[DistOpt](bop1).get()).get() == 99

      let hs = toHashSet(["a", "b"])
      check cowEncode(hs) == cowEncode(DistHashSet(hs))
      var ot = initOrderedTable[string, int]()
      ot["k"] = 7
      check cowEncode(ot) == cowEncode(DistOrderedTable(ot))
      var os = initOrderedSet[string]()
      os.incl("z")
      check cowEncode(os) == cowEncode(DistOrderedSet(os))

      check not compiles(cowEncode(default(DistDeque)))
      check not compiles(cowDecode[DistDeque](@[]))
      check not compiles(cowEncode(default(DistCountTable)))
      check not compiles(cowEncode(default(DistHeapQueue)))
      check not compiles(cowEncode(default(DistAtomic)))
      check not compiles(cowEncode(default(DistGenUnion)))
      check not compiles(cowDecode[DistGenUnion](@[]))
      check not compiles(cowEncode(default(DistGenBits)))
      check not compiles(cowDecode[DistGenBits](@[]))

    # 4. NaN keys inside seq[float64] and objects containing seq[float64] are rejected
    #    on both encode and hostile duplicate-entry decode.
    block:
      var tSeq = initTable[seq[float64], int]()
      tSeq[@[NaN]] = 1
      check cowEncodeResult(tSeq).error.kind == cowCodec
      var otSeq = initOrderedTable[seq[float64], int]()
      otSeq[@[NaN]] = 1
      check cowEncodeResult(otSeq).error.kind == cowCodec
      var hsSeq = initHashSet[seq[float64]]()
      hsSeq.incl(@[NaN])
      check cowEncodeResult(hsSeq).error.kind == cowCodec
      var osSeq = initOrderedSet[seq[float64]]()
      osSeq.incl(@[NaN])
      check cowEncodeResult(osSeq).error.kind == cowCodec
      var tObj = initTable[ObjWithSeqFloat, int]()
      tObj[ObjWithSeqFloat(vals: @[1.0, NaN], tag: 3)] = 1
      check cowEncodeResult(tObj).error.kind == cowCodec

      var evilTbl: seq[byte]
      encodeInto(evilTbl, 2'u32)
      encodeInto(evilTbl, @[NaN])
      encodeInto(evilTbl, 1)
      encodeInto(evilTbl, @[NaN])
      encodeInto(evilTbl, 2)
      check cowDecode[Table[seq[float64], int]](evilTbl).error.kind == cowCodec
      check cowDecode[OrderedTable[seq[float64], int]](evilTbl).error.kind == cowCodec

      var evilSet: seq[byte]
      encodeInto(evilSet, 2'u32)
      encodeInto(evilSet, @[NaN])
      encodeInto(evilSet, @[NaN])
      check cowDecode[HashSet[seq[float64]]](evilSet).error.kind == cowCodec
      check cowDecode[OrderedSet[seq[float64]]](evilSet).error.kind == cowCodec

    # 5. Objects combining Opt[T] with non-zero range fields compile & round-trip cleanly.
    block:
      let o1 = OrderWithOpt(qty: 5, note: Opt.some("rush"))
      check cowDecode[OrderWithOpt](cowEncode(o1)).get() == o1
      check cowDecode[OrderWithOpt](@[0'u8]).error.kind == cowCodec
      let ao = ArrOrderWithOpt(items: [o1, OrderWithOpt(qty: 2, note: Opt.none(string))])
      check cowDecode[ArrOrderWithOpt](cowEncode(ao)).get() == ao
      var oo0: Opt[OrderWithOpt]
      check cowDecode[Opt[OrderWithOpt]](cowEncode(Opt.some(o1))).get().get() == o1
      check cowDecode[Opt[OrderWithOpt]](cowEncode(oo0)).get().isNone
      var opt0: Option[OrderWithOpt]
      check cowDecode[Option[OrderWithOpt]](cowEncode(some(o1))).get().get() == o1
      check cowDecode[Option[OrderWithOpt]](cowEncode(opt0)).get().isNone

    # 6. Style-insensitive union/bitsize/incompleteStruct pragma rejection + plain user names allowed.
    check not compiles(cowEncode(default(StyleUnion)))
    check not compiles(cowDecode[StyleUnion](@[]))
    check not compiles(cowEncode(default(StyleBits)))
    check not compiles(cowDecode[StyleBits](@[]))
    check not compiles(cowEncode(default(StyleIncomp)))
    check not compiles(cowDecode[StyleIncomp](@[]))
    check cowDecode[union](cowEncode(union(x: 77))).get().x == 77
    check cowDecode[incompleteStruct](cowEncode(incompleteStruct(y: "ok"))).get().y == "ok"

  test "Pass 6 regressions: per-segment truncGen ABA & cross-seg isolation, RootObj private RTTI, Collection[Opt+range], readVal POD range/Opt, and seq[array[0, E]]":
    # 1. RAM same-segment torn-tail ABA (exact torn-tail length regrowth, same incarnation)
    #    must NOT truncate newly committed record!
    block:
      let s = openSegmentStore().get()
      discard s.append(1'u64, newSeq[byte](20), sync = false).get()
      let goodLen = s.segmentDataBytes(1'u64)
      s.crash(corruptSegId = 1'u64, corruptTail = true).get()
      let tornLen = s.segmentDataBytes(1'u64)
      let tornTailBytes = int(tornLen - goodLen)
      doAssert tornTailBytes > SegRecordHeaderSize
      var newPay = newSeq[byte](tornTailBytes - SegRecordHeaderSize)
      for i in 0 ..< newPay.len: newPay[i] = 0x5A'u8
      var newLoc: SegmentLoc
      var didReenter = false
      let ir = s.iterRecords(
        1'u64,
        proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} =
          {.cast(gcsafe).}:
            if not didReenter:
              didReenter = true
              discard s.iterRecords(
                1'u64,
                proc(l2: SegmentLoc, d2: openArray[byte]): bool {.gcsafe, raises: [].} = true,
              ).get()
              newLoc = s.append(1'u64, newPay, sync = false).get()
          true,
      ).get()
      check didReenter
      check ir.truncatedTail
      check s.segmentDataBytes(1'u64) == tornLen
      check s.read(newLoc).get() == newPay
      s.close()

    # 2. Cross-segment truncGen isolation & close() must NOT mask mid-segment cowCorrupt!
    block:
      let tmpDir = getTempDir() / ("cow_p6_mask_" & $epochTime().int64)
      removeDir(tmpDir)
      defer: removeDir(tmpDir)
      let s = openSegmentStore(dir = tmpDir, deleteData = true).get()
      discard s.append(1'u64, cowBytes("aaaa"), sync = true).get()
      let l1 = s.append(1'u64, cowBytes("bbbb"), sync = true).get()
      discard s.append(1'u64, cowBytes("cccc"), sync = true).get()
      discard s.append(2'u64, cowBytes("dddd"), sync = true).get()
      s.crash(corruptSegId = 2'u64, corruptTail = true).get()
      # Corrupt a byte inside record 1 of segment 1 on disk.
      let p1 = tmpDir / "seg_0000000000000001.dat"
      var raw = readFile(p1)
      raw[int(l1.offset) + SegRecordHeaderSize] =
        char(uint8(raw[int(l1.offset) + SegRecordHeaderSize]) xor 0xFF'u8)
      writeFile(p1, raw)
      # Recovering unrelated seg 2 inside seg 1's onRecord must NOT mask seg 1's cowCorrupt!
      let rCross = s.iterRecords(
        1'u64,
        proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} =
          {.cast(gcsafe).}:
            discard s.iterRecords(
              2'u64,
              proc(l2: SegmentLoc, d2: openArray[byte]): bool {.gcsafe, raises: [].} = true,
            ).get()
          true,
      )
      check rCross.error.kind == cowCorrupt
      # Closing the store during onRecord must also NOT mask seg 1's cowCorrupt!
      let rClose = s.iterRecords(
        1'u64,
        proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} =
          {.cast(gcsafe).}:
            s.close()
          true,
      )
      check rClose.error.kind == cowCorrupt

    # 3. Cross-module private-field `object of RootObj` preserves m_type RTTI (of & method).
    block:
      let c1 = makePrivRttiChild(42, "hello")
      var dec1 = cowDecode[PrivRttiChild](cowEncode(c1)).get()
      check privRttiVals(dec1) == (42, "hello")
      check isPrivRttiChild(dec1)
      check describePrivRtti(dec1) == "child:hello"

      let c2 = makePrivOptRttiChild(7, Opt.some("note"))
      var dec2 = cowDecode[PrivOptRttiChild](cowEncode(c2)).get()
      check privOptRttiVals(dec2) == (Positive(7), Opt.some("note"))
      check isPrivOptRttiChild(dec2)

      let w = makeWrapPrivOptRtti(3, Opt.none(string))
      var decW = cowDecode[WrapPrivOptRtti](cowEncode(w)).get()
      check checkWrapPrivOptRtti(decW)

    # 4. Collection[OrderWithOpt] compiles & works across openCollection/put/get/getAt/each/rebuild/del.
    block:
      let v = openVolume().get()
      let col = openCollection[OrderWithOpt](
        v,
        "p6_orders",
        indexes = [
          indexDef[OrderWithOpt](
            "qty",
            proc(o: OrderWithOpt): seq[string] = @[encodeU64(uint64(o.qty))],
          )
        ],
      ).get()
      let o1 = OrderWithOpt(qty: 5, note: Opt.some("rush"))
      let o2 = OrderWithOpt(qty: 2, note: Opt.none(string))
      col.put("k1", o1).get()
      col.put("k2", o2).get()
      check col.get("k1").get() == o1
      check col.get("missing").error.kind == cowNotFound
      let snap = v.snapshot().get()
      col.put("k1", OrderWithOpt(qty: 9, note: Opt.none(string))).get()
      check col.getAt(snap, "k1").get() == o1
      check col.get("k1").get().qty == 9
      v.releaseSnapshot(snap).get()
      var seen = 0
      check col.eachPrimary(
        proc(pk: string, val: OrderWithOpt): bool {.gcsafe, raises: [].} =
          inc seen
          true
      ).get() == 2
      check seen == 2
      discard col.rebuildIndex("qty").get()
      check col.del("k2").get()
      v.close()

    # 5. Volume.readVal[T] compiles & round-trips POD range / requiresInit / Opt+range structs.
    block:
      let v = openVolume().get()
      let pr = PlainRangePod(qty: 4, x: -9)
      let hr = v.putVal("pr", pr).get()
      check readVal[PlainRangePod](v, hr).get() == pr
      check readVal[PlainRangePod](hr).get() == pr

      let rq = OrderWithReqPod(qty: 8, x: 11)
      let hrq = v.putVal("rq", rq).get()
      check readVal[OrderWithReqPod](v, hrq).get() == rq
      check readVal[OrderWithReqPod](hrq).get() == rq

      let oi = OrderWithOptInt(qty: 3, note: Opt.some(77))
      let hoi = v.putVal("oi", oi).get()
      check readVal[OrderWithOptInt](v, hoi).get() == oi
      check readVal[OrderWithOptInt](hoi).get() == oi
      v.close()

    # 6. seq[array[0, E]] rejected consistently across Nim 2.2.x & 2.4.x.
    check not compiles(cowEncode(default(seq[array[0, byte]])))
    check not compiles(cowDecode[seq[array[0, byte]]](@[]))
    check not compiles(cowEncode(default(seq[array[0, int]])))
    check not compiles(cowDecode[seq[array[0, int]]](@[]))

  test "Pass 7 regressions: monotonic truncGen across crash(), readVal[array/distinct array] on Nim 2.4.x, and seq of distinct/nested zero-len arrays":
    # 1. crash(corruptTail = false) must NOT reset per-segment truncGen back to 0 (RAM & disk).
    let tmpCrashAba = getTempDir() / ("cow_p7_crash_aba_" & $epochTime().int64)
    removeDir(tmpCrashAba)
    defer: removeDir(tmpCrashAba)
    for dir in ["", tmpCrashAba]:
      let s = openSegmentStore(dir = dir, deleteData = dir.len > 0).get()
      discard s.append(1'u64, newSeq[byte](20), sync = false).get()
      let goodLen = s.segmentDataBytes(1'u64)
      s.crash(corruptSegId = 1'u64, corruptTail = true).get()
      let tornLen = s.segmentDataBytes(1'u64)
      let tornTailBytes = int(tornLen - goodLen)
      var newPay = newSeq[byte](tornTailBytes - SegRecordHeaderSize)
      for i in 0 ..< newPay.len: newPay[i] = 0x3C'u8
      var newLoc: SegmentLoc
      var didReenter = false
      let ir = s.iterRecords(
        1'u64,
        proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} =
          {.cast(gcsafe).}:
            if not didReenter:
              didReenter = true
              discard s.iterRecords(
                1'u64,
                proc(l2: SegmentLoc, d2: openArray[byte]): bool {.gcsafe, raises: [].} = true,
              ).get()
              newLoc = s.append(1'u64, newPay, sync = dir.len > 0).get()
              s.crash(corruptTail = false).get()
          true,
      ).get()
      check didReenter
      if dir.len == 0:
        check ir.truncatedTail
      check s.segmentDataBytes(1'u64) == tornLen
      check s.read(newLoc).get() == newPay
      s.close()

    # 2. Volume.readVal works for array[32, byte] and distinct array[32, byte] on Nim 2.2.x & 2.4.x.
    block:
      let v = openVolume().get()
      var rawArr: array[32, byte]
      for i in 0 ..< 32: rawArr[i] = byte(i * 7 + 1)
      let h1 = v.putVal("arr32", rawArr).get()
      check readVal[array[32, byte]](v, h1).get() == rawArr
      check readVal[array[32, byte]](h1).get() == rawArr
      let dArr = DistDigest32(rawArr)
      let h2 = v.putVal("darr32", dArr).get()
      check array[32, byte](readVal[DistDigest32](v, h2).get()) == rawArr
      check array[32, byte](readVal[DistDigest32](h2).get()) == rawArr
      v.close()

    # 3. seq[distinct array[0, E]] and seq[array[N, array[0, E]]] rejected at compile time.
    check not compiles(cowEncode(default(seq[DistZeroBytes])))
    check not compiles(cowDecode[seq[DistZeroBytes]](@[]))
    check not compiles(cowEncode(default(seq[Arr2OfZeroBytes])))
    check not compiles(cowDecode[seq[Arr2OfZeroBytes]](@[]))

  test "Pass 8 regressions: callback handle-drop UAFs, holey enum defaults, re-entrant close hook order, empty VolumeTx validation, and CWAL torn-tail budget":
    # 1. Dropping the last Volume handle inside readView / readKeyView must NOT UAF or leak.
    block:
      var v = openVolume().get()
      let h = v.put("k", "hello").get()
      var got = ""
      let r1 = v.readView(
        h,
        proc(bytes: openArray[byte]) {.gcsafe, raises: [].} =
          {.cast(gcsafe).}:
            got = cowString(bytes)
            v = Volume()
      )
      check r1.isOk and got == "hello"

      var v2 = openVolume().get()
      discard v2.put("k2", "world").get()
      var got2 = ""
      let r2 = v2.readKeyView(
        "k2",
        proc(bytes: openArray[byte]) {.gcsafe, raises: [].} =
          {.cast(gcsafe).}:
            got2 = cowString(bytes)
            v2 = Volume()
      )
      check r2.isOk and got2 == "world"

    # 2. Dropping the last SegmentStore handle inside iterRecords must NOT UAF (RAM & disk).
    let tmpIterDrop = getTempDir() / ("cow_p8_iterdrop_" & $epochTime().int64)
    removeDir(tmpIterDrop)
    defer: removeDir(tmpIterDrop)
    for dir in ["", tmpIterDrop]:
      var s = openSegmentStore(dir = dir, deleteData = dir.len > 0).get()
      discard s.append(1'u64, "rec1").get()
      var seen = ""
      let ir = s.iterRecords(
        1'u64,
        proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} =
          {.cast(gcsafe).}:
            seen = cowString(data)
            s = SegmentStore()
          true,
      )
      check ir.isOk and seen == "rec1"

    # 3. Holey enum with tuple-negative / const-ordinal must NOT fabricate illegal 0 default;
    #    zero-containing enum subrange MUST allow default on schema evolution.
    block:
      const BaseOrd = 10
      type
        TupleNegEnum = enum
          tneErr = (-1, "err")
          tneOk = (1, "ok")
        ConstEnum = enum
          ceA = BaseOrd
          ceB = 20
        Palette = enum
          palRed = 0
          palGreen = 1
          palBlue = 2
        WarmPalette = range[palRed .. palGreen]
        V1 = object
          id*: int
        V2Neg = object
          id*: int
          st*: TupleNegEnum
        V2Const = object
          id*: int
          code*: ConstEnum
        V2Sub = object
          id*: int
          color*: WarmPalette
      let rawV1 = cowEncode(V1(id: 42))
      check cowDecode[V2Neg](rawV1).error.kind == cowCodec
      check cowDecode[V2Const](rawV1).error.kind == cowCodec
      let decSub = cowDecode[V2Sub](rawV1).get()
      check decSub.id == 42 and decSub.color == palRed

    # 4. Re-entrant v.close() inside onWrite/onFlush must NEVER fire onFlush/onSave after onClose.
    let tmpHookOrder = getTempDir() / ("cow_p8_hookorder_" & $epochTime().int64)
    removeDir(tmpHookOrder)
    defer: removeDir(tmpHookOrder)
    block:
      var events: seq[string]
      proc cbWrite(ctx: pointer, v: Volume, ev: VolumeWriteEvent): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
        cast[ptr seq[string]](ctx)[].add("write")
        v.close()
        ok()
      proc cbFlush(ctx: pointer, v: Volume, ev: VolumeFlushEvent) {.nimcall, gcsafe, raises: [].} =
        cast[ptr seq[string]](ctx)[].add("flush")
      proc cbSave(ctx: pointer, v: Volume, ev: VolumeSaveEvent) {.nimcall, gcsafe, raises: [].} =
        cast[ptr seq[string]](ctx)[].add("save")
      proc cbClose(ctx: pointer, v: Volume): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
        cast[ptr seq[string]](ctx)[].add("close")
        ok()
      let v = openVolume(
        dir = tmpHookOrder,
        deleteData = true,
        syncOnWrite = true,
        autoCompactWalBytes = 1,
        hooks = VolumeHooks(
          ctx: addr events,
          onWrite: cbWrite,
          onFlush: cbFlush,
          onSave: cbSave,
          onClose: cbClose,
        ),
      ).get()
      discard v.put("a", "12345678").get()
      check events == @["write", "close"]

    # 5. Empty-batch VolumeTx.commit() must detect v.crash() and concurrent writes to read keys.
    block:
      let v = openVolume().get()
      defer: v.close()
      discard v.put("k", "unflushed").get()
      let tx1 = v.beginTx().get()
      check tx1.readString("k").get() == "unflushed"
      discard v.crash().get()
      check tx1.commit().error.kind == cowVersionMismatch

      discard v.put("k", "v1").get()
      let tx2 = v.beginTx().get()
      check tx2.readString("k").get() == "v1"
      discard v.put("k", "v2").get()
      check tx2.commit().error.kind == cowVersionMismatch

    # 6. Torn WAL tail containing >65 KiB of repeated "CWAL" bytes must NOT trigger false corruptMiddle.
    let tmpCwal = getTempDir() / ("cow_p8_cwal_" & $epochTime().int64)
    removeDir(tmpCwal)
    defer: removeDir(tmpCwal)
    block:
      let v = openVolume(dir = tmpCwal, deleteData = true).get()
      discard v.put("ok", "good").get()
      discard v.flush(sync = true).get()
      v.close()
      # Append a damaged torn frame header followed by 80 KiB of "CWAL" bytes (not valid frames).
      let wp = tmpCwal / "wal.cow"
      var raw = readFile(wp)
      var junk = newString(80 * 1024)
      for i in 0 ..< junk.len:
        junk[i] = "CWAL"[i mod 4]
      raw.add("BAD!")
      raw.add(junk)
      writeFile(wp, raw)
      let v2 = openVolume(dir = tmpCwal).get()
      defer: v2.close()
      check v2.readString("ok").get() == "good"

    # 7. Collection.rebuildAllIndexes(flushNow = true) leaves zero pendingOps even with orphan gens.
    block:
      type Rec8 = object
        tag*: string
      let v = openVolume().get()
      defer: v.close()
      let c = openCollection[Rec8](
        v, "r8",
        indexes = @[indexDef[Rec8]("by_tag", func(r: Rec8): seq[string] = @[r.tag])],
      ).get()
      c.put("1", Rec8(tag: "x"), flushNow = true).get()
      # Plant an orphan index key under the index prefix.
      discard v.put("r8\x00i\x00" & encodeString("by_tag") & encodeU64(999'u64) & "orphan", "").get()
      discard c.rebuildAllIndexes(flushNow = true).get()
      check v.stats().pendingOps == 0
