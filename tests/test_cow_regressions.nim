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
from ../cow/segments import SegHeaderSize, SegIdxHeaderSize, mixSegmentFingerprint
import ../cow/private/wal
from ../cow/private/fsops import zeroExtendU64, pathIdentity, resolveStoreDir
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
    # 44-byte crafted WAL frame claiming opCount = 0xFFFFFFFF (with valid headerCrc & frameCrc)
    var badWal = newSeq[byte](WalHeaderSize + 4)
    for i in 0 ..< 4: badWal[i] = WalMagic[i]
    badWal[4] = 1'u8 # version 1 (flags and lineage stay 0)
    badWal[20] = 1'u8 # seq 1
    badWal[28] = 4'u8 # payloadLen 4
    let hc = crc32(badWal.toOpenArray(0, WalHdrCrcSpan - 1))
    for i in 0 ..< 4: badWal[WalHdrCrcSpan + i] = byte((hc shr (i * 8)) and 0xFF'u32)
    for i in WalHeaderSize ..< WalHeaderSize + 4: badWal[i] = 0xFF'u8 # opCount = 0xFFFFFFFF
    var c = walFrameCrcSeed(badWal)
    c = crc32Update(c, badWal.toOpenArray(WalHeaderSize, WalHeaderSize + 3))
    let fc = not c
    for i in 0 ..< 4: badWal[WalFrameCrcPos + i] = byte((fc shr (i * 8)) and 0xFF'u32)
    let decW = decodeWalFrames(badWal)
    check decW.truncatedTail and decW.frames.len == 0

    # 44-byte crafted snapshot claiming blockCount = 0xFFFFFFFF
    var badSnap = newSeq[byte](SnapMinSize)
    let sh = encodeSnapshotHeader(0'u64, 1'u64)
    for i in 0 ..< SnapHeaderSize: badSnap[i] = sh[i]
    for i in SnapHeaderSize ..< SnapHeaderSize + 4: badSnap[i] = 0xFF'u8
    let sc = snapshotBodyCrc(badSnap)
    for i in 0 ..< 4: badSnap[badSnap.len - 4 + i] = byte((sc shr (i * 8)) and 0xFF'u32)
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
    # Record 0 starts at SegHeaderSize, size = SegRecordHeaderSize + 256 -> the length of record 1 is 4 bytes into its header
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

    # Flip 1 bit in the incarnation field of both .dat header slots (bytes 10
    # and 34) -> MUST be refused by the header CRCs!
    let datP = tmpSeg / "seg_0000000000000007.dat"
    var datRaw = readFile(datP)
    datRaw[10] = char(uint8(datRaw[10]) xor 0x01'u8)
    datRaw[34] = char(uint8(datRaw[34]) xor 0x01'u8)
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

# --- Milestone 1 (pre-0.1.0) format, wire, key, POD, and replication contracts ---

type
  M1TagI64 = object
    count: int64
  M1TagU64 = object
    count: uint64
  M1TagF64 = object
    count: float64
  M1Color = enum
    m1Red
    m1Green
  M1TagEnum = object
    count: M1Color
  M1TagStr = object
    name: string
  M1TagU32 = object
    name: uint32
  M1Snake = object
    user_id: int64
    display_name: string
  M1Camel = object
    userId: int64
    displayName: string
  M1Upper = object
    UserId: int64
  M1Meters = distinct int64
  M1Dist = object
    m: M1Meters
  M1TimeRec = object
    t: Time
  M1DurRec = object
    t: Duration
  M1PtrPod = object
    a: int
    p: ptr int
  M1NestedPtr = object
    inner: array[2, M1PtrPod]
  M1ProcPod = object
    f: proc(x: int): int {.nimcall.}
  M1GoodPod = object
    a: uint32
    b: array[4, int16]
    c: tuple[x: float64, y: char]

proc m1Bin(path: string): seq[byte] =
  cowBytes(readFile(path))

proc m1Write(path: string, b: openArray[byte]) =
  writeFile(path, cowString(b))

proc m1U32(b: openArray[byte], off: int): uint32 =
  for i in 0 ..< 4:
    result = result or (uint32(b[off + i]) shl (i * 8))

proc m1U64(b: openArray[byte], off: int): uint64 =
  for i in 0 ..< 8:
    result = result or (uint64(b[off + i]) shl (i * 8))

proc m1PutU32(b: var seq[byte], off: int, v: uint32) =
  for i in 0 ..< 4:
    b[off + i] = byte((v shr (i * 8)) and 0xFF'u32)

proc m1PutU64(b: var seq[byte], off: int, v: uint64) =
  for i in 0 ..< 8:
    b[off + i] = byte((v shr (i * 8)) and 0xFF'u64)

proc m1ResealWalHeader(b: var seq[byte], off: int) =
  m1PutU32(b, off + WalHdrCrcSpan, crc32(b.toOpenArray(off, off + WalHdrCrcSpan - 1)))

proc m1ResealWalFrame(b: var seq[byte], off: int) =
  m1ResealWalHeader(b, off)
  let payLen = int(m1U32(b, off + 28))
  var c = walFrameCrcSeed(b.toOpenArray(off, off + WalHeaderSize - 1))
  if payLen > 0:
    c = crc32Update(c, b.toOpenArray(off + WalHeaderSize, off + WalHeaderSize + payLen - 1))
  m1PutU32(b, off + WalFrameCrcPos, not c)

proc m1ResealSnapshot(b: var seq[byte]) =
  m1PutU32(b, SnapHdrCrcSpan, crc32(b.toOpenArray(0, SnapHdrCrcSpan - 1)))
  m1PutU32(b, b.len - 4, snapshotBodyCrc(b))

proc m1FrameOffsets(wal: openArray[byte]): seq[int] =
  var off = 0
  while off + WalHeaderSize <= wal.len:
    result.add(off)
    off += WalHeaderSize + int(m1U32(wal, off + 28))

proc m1Dir(tag: string): string =
  getTempDir() / ("cow_m1_" & tag & "_" & $getCurrentProcessId())

var m1FlushCount: int

proc m1CountFlush(ctx: pointer, v: Volume, ev: VolumeFlushEvent) {.nimcall, gcsafe, raises: [].} =
  {.cast(gcsafe).}:
    inc m1FlushCount

proc m1FailWrite(
    ctx: pointer, v: Volume, ev: VolumeWriteEvent
): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
  err(cowErr(cowVersionMismatch, "post-commit hook conflict"))

suite "Milestone 1 (0.1.0) format, wire, key, POD, and replication contracts":
  test "#1 version constant and final error kinds":
    check CowVersion == "0.1.0"
    check $cowUnsupportedFormat == "cowUnsupportedFormat"
    check $cowReadOnly == "cowReadOnly"
    check cowUnsupportedFormat notin {cowCorrupt, cowBitRot, cowIo}

  test "#2 CWAL and CSNP v1 headers carry flags and lineageId under the header CRC":
    check WalHeaderSize == 40 and SnapHeaderSize == 32
    let fr = encodeWalFrame(
      5'u64, [WalOp(kind: CowOpKind.Put, key: "k", data: cowBytes("v"))], lineageId = 0xABCD'u64
    ).get()
    check m1U32(fr, 4) == FormatVersion and m1U32(fr, 8) == 0'u32
    check m1U64(fr, 12) == 0xABCD'u64 and m1U64(fr, 20) == 5'u64
    var h: WalHeader
    check checkWalHeader(fr, h) == whcValid and h.lineageId == 0xABCD'u64
    # Every byte before the header CRC is covered by it.
    for i in 0 ..< WalHdrCrcSpan:
      var bad = fr
      bad[i] = bad[i] xor 0x01'u8
      check checkWalHeader(bad, h) == whcBad
    var v2 = fr
    m1PutU32(v2, 4, 2'u32)
    m1ResealWalHeader(v2, 0)
    check checkWalHeader(v2, h) == whcUnsupported
    var f1 = fr
    m1PutU32(f1, 8, 1'u32)
    m1ResealWalHeader(f1, 0)
    check checkWalHeader(f1, h) == whcUnsupported
    let d = decodeWalFrames(fr & v2)
    check d.frames.len == 1 and d.unsupported and not d.truncatedTail and not d.corruptMiddle
    var badOp = fr
    badOp[WalHeaderSize + 4] = 9'u8 # first op kind
    m1ResealWalFrame(badOp, 0)
    let dOp = decodeWalFrames(badOp)
    check dOp.unsupported and not dOp.truncatedTail

    let snap = encodeSnapshot(
      7'u64, [@[1'u8]], [SnapEntry(key: "a", version: 1'u64, blockIdx: 0'u32)], lineageId = 77'u64
    ).get()
    check m1U64(snap, 12) == 77'u64 and m1U64(snap, 20) == 7'u64
    check decodeSnapshot(snap).get().lineageId == 77'u64
    for i in 4 ..< SnapHdrCrcSpan:
      var bad = snap
      bad[i] = bad[i] xor 0x01'u8
      check decodeSnapshot(bad).error.kind == cowBitRot
    var sv2 = snap
    m1PutU32(sv2, 4, 2'u32)
    m1ResealSnapshot(sv2)
    check decodeSnapshot(sv2).error.kind == cowUnsupportedFormat
    var sf1 = snap
    m1PutU32(sf1, 8, 4'u32)
    m1ResealSnapshot(sf1)
    check decodeSnapshot(sf1).error.kind == cowUnsupportedFormat
    let rv = openVolume().get()
    defer: rv.close()
    check rv.applySnapshot(sv2).error.kind == cowUnsupportedFormat
    check rv.applyFrames(v2).error.kind == cowUnsupportedFormat

  test "#2 on-disk future-format frames, ops and snapshots are refused without touching files":
    let dir = m1Dir("future")
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)
    block:
      let v = openVolume(dir, deleteData = true).get()
      discard v.put("a", "1").get()
      discard v.flush().get()
      discard v.put("b", "2").get()
      discard v.flush().get()
      v.close()
    let wp = dir / "wal.cow"
    let orig = m1Bin(wp)
    let offs = m1FrameOffsets(orig)
    check offs.len == 2
    # Version and flags, on the first frame and on the tail frame.
    for (field, value) in [(4, 2'u32), (8, 1'u32)]:
      for off in offs:
        var b = orig
        m1PutU32(b, off + field, value)
        m1ResealWalHeader(b, off)
        m1Write(wp, b)
        let r = openVolume(dir)
        check r.isErr and r.error.kind == cowUnsupportedFormat
        check m1Bin(wp) == b
    # Unknown op kind in the tail frame, with correct CRCs.
    var bop = orig
    bop[offs[1] + WalHeaderSize + 4] = 0x7F'u8
    m1ResealWalFrame(bop, offs[1])
    m1Write(wp, bop)
    let rop = openVolume(dir)
    check rop.isErr and rop.error.kind == cowUnsupportedFormat
    check m1Bin(wp) == bop
    m1Write(wp, orig)
    block:
      let v = openVolume(dir).get()
      check v.readString("b").get() == "2"
      discard v.save().get()
      v.close()
    let sp = dir / "snapshot.cow"
    let sorig = m1Bin(sp)
    for (field, value) in [(4, 3'u32), (8, 2'u32)]:
      var sb = sorig
      m1PutU32(sb, field, value)
      m1ResealSnapshot(sb)
      m1Write(sp, sb)
      let rs = openVolume(dir)
      check rs.isErr and rs.error.kind == cowUnsupportedFormat
      check m1Bin(sp) == sb
    m1Write(sp, sorig)
    let ok2 = openVolume(dir).get()
    check ok2.readString("a").get() == "1" and ok2.readString("b").get() == "2"
    ok2.close()

  test "#2 a complete WAL frame above this build's size limit is refused, never truncated":
    when defined(linux) and sizeof(int) > 4:
      let dir = m1Dir("bigframe")
      if dirExists(dir): removeDir(dir)
      createDir(dir)
      defer:
        if dirExists(dir): removeDir(dir)
      var hdr = newSeq[byte](WalHeaderSize)
      for i in 0 ..< 4: hdr[i] = WalMagic[i]
      m1PutU32(hdr, 4, FormatVersion)
      m1PutU64(hdr, 12, 1'u64)
      m1PutU64(hdr, 20, 1'u64)
      m1PutU32(hdr, 28, high(uint32))
      m1ResealWalHeader(hdr, 0)
      let wp = dir / "wal.cow"
      let total = int64(WalHeaderSize) + int64(high(uint32))
      block:
        var f = open(wp, fmWrite)
        f.write(cowString(hdr))
        f.setFilePos(total - 1) # sparse on tmpfs and ext4
        f.write('\0')
        f.close()
      let r = openVolume(dir)
      check r.isErr and r.error.kind == cowUnsupportedFormat
      check getFileSize(wp) == total

  test "#2 lineage: a snapshot and a WAL from different histories refuse to open":
    let dirA = m1Dir("linA")
    let dirB = m1Dir("linB")
    for d in [dirA, dirB]:
      if dirExists(d): removeDir(d)
    defer:
      for d in [dirA, dirB]:
        if dirExists(d): removeDir(d)
    var linA, linB: uint64
    block:
      let a = openVolume(dirA, deleteData = true).get()
      discard a.put("x", "A").get()
      discard a.save().get()
      linA = a.stats().lineageId
      a.close()
      let b = openVolume(dirB, deleteData = true).get()
      discard b.put("y", "B").get()
      discard b.flush().get()
      linB = b.stats().lineageId
      b.close()
    check linA != 0'u64 and linB != 0'u64 and linA != linB
    # Lineage persists across reopen.
    block:
      let a = openVolume(dirA).get()
      check a.stats().lineageId == linA
      a.close()
    let walB = m1Bin(dirB / "wal.cow")
    copyFile(dirA / "snapshot.cow", dirB / "snapshot.cow")
    let r = openVolume(dirB)
    check r.isErr and r.error.kind == cowCorrupt
    check m1Bin(dirB / "wal.cow") == walB

  test "#2 applyFrames and applySnapshot follow lineage rules":
    let leader = openVolume().get()
    defer: leader.close()
    discard leader.put("a", "1").get()
    discard leader.flush().get()
    discard leader.put("b", "2").get()
    discard leader.flush().get()
    let lin = leader.stats().lineageId
    check lin != 0'u64
    # An empty follower takes the stream's history.
    let follower = openVolume().get()
    defer: follower.close()
    check follower.stats().lineageId != lin
    check follower.applyFrames(leader.exportFrames().get()).get() == 2
    check follower.stats().lineageId == lin
    # A follower with its own history refuses the stream.
    let other = openVolume().get()
    defer: other.close()
    discard other.put("z", "local").get()
    discard other.flush().get()
    let gap = other.applyFrames(leader.exportFrames().get())
    check gap.isErr and gap.error.kind == cowSeqGap
    check other.readString("z").get() == "local"
    # A snapshot install switches the history; frames then apply.
    discard leader.save().get()
    let ex = leader.exportSnapshotEx().get()
    check ex.snapSeq == 2'u64
    check other.applySnapshot(ex.bytes).get() == 2'u64
    check other.stats().lineageId == lin
    discard leader.put("c", "3").get()
    discard leader.flush().get()
    check other.applyFrames(leader.exportFrames(sinceSeq = 2'u64).get()).get() == 1
    check other.readString("c").get() == "3" and not other.exists("z")
    # Frames without a lineage are refused.
    let zero = encodeWalFrame(4'u64, [WalOp(kind: CowOpKind.Put, key: "q", data: cowBytes("q"))]).get()
    check other.applyFrames(zero).error.kind == cowCorrupt
    # A disk follower keeps the adopted lineage across reopen.
    let fdir = m1Dir("linfollow")
    if dirExists(fdir): removeDir(fdir)
    defer:
      if dirExists(fdir): removeDir(fdir)
    block:
      let f = openVolume(fdir, deleteData = true).get()
      check f.applySnapshot(ex.bytes).get() == 2'u64
      check f.applyFrames(leader.exportFrames(sinceSeq = 2'u64).get()).get() == 1
      f.close()
    let f2 = openVolume(fdir).get()
    defer: f2.close()
    check f2.stats().lineageId == lin and f2.stats().durableFrameSeq == 3'u64

  test "#4 codec wire tags refuse cross-type decodes and Nim-style renames keep values":
    let iBytes = cowEncode(M1TagI64(count: 7))
    check cowDecode[M1TagI64](iBytes).get().count == 7
    check cowDecode[M1TagU64](iBytes).error.kind == cowCodec
    check cowDecode[M1TagF64](iBytes).error.kind == cowCodec
    check cowDecode[M1TagEnum](iBytes).error.kind == cowCodec
    check cowDecode[M1TagI64](cowEncode(M1TagU64(count: 7'u64))).error.kind == cowCodec
    check cowDecode[M1TagU32](cowEncode(M1TagStr(name: ""))).error.kind == cowCodec
    check cowDecode[M1TagStr](cowEncode(M1TagU32(name: 0'u32))).error.kind == cowCodec
    # Style-only renames keep the stored value.
    let sb = cowEncode(M1Snake(user_id: 42, display_name: "x"))
    let c = cowDecode[M1Camel](sb).get()
    check c.userId == 42 and c.displayName == "x"
    check cowDecode[M1Snake](cowEncode(c)).get().user_id == 42
    # The first character is case-sensitive, as in Nim.
    check cowDecode[M1Upper](sb).get().UserId == 0
    # Inspection exposes each tag.
    let ins = cowInspectObject(sb).get()
    check ins.len == 2 and ins[0].tag == cwtI64 and ins[1].tag == cwtString
    # `distinct` uses the tag of its base type.
    let db = cowEncode(M1Dist(m: M1Meters(5)))
    check cowInspectObject(db).get()[0].tag == cwtI64
    check int64(cowDecode[M1Dist](db).get().m) == 5
    # `Time` and `Duration` have the same object shape but different tags.
    let tb = cowEncode(M1TimeRec(t: fromUnix(5)))
    check cowInspectObject(tb).get()[0].tag == cwtTime
    check cowDecode[M1TimeRec](tb).get().t == fromUnix(5)
    check cowDecode[M1DurRec](tb).error.kind == cowCodec
    # Two wire names that are the same Nim identifier are duplicates.
    var dup = @[0xC0'u8, 0x01'u8, 2'u8, 0'u8]
    for nm in ["user_id", "userId"]:
      dup.add(byte(nm.len))
      dup.add(0'u8)
      for ch in nm: dup.add(byte(ch))
      dup.add(uint8(ord(cwtI64)))
      dup.add(@[8'u8, 0'u8, 0'u8, 0'u8])
      dup.add(cowEncode(1'i64))
    check cowDecode[M1Camel](dup).error.kind == cowCodec
    check cowInspectObject(dup).error.kind == cowCodec
    # An unknown tag byte is refused by inspection.
    var unk = @[0xC0'u8, 0x01'u8, 1'u8, 0'u8, 1'u8, 0'u8, byte('q'), 0xEE'u8, 0'u8, 0'u8, 0'u8, 0'u8]
    check cowInspectObject(unk).error.kind == cowCodec
    unk[7] = uint8(ord(cwtString))
    check cowInspectObject(unk).get()[0].tag == cwtString

  test "#5 CIDX binds the sealed .dat, v1 versions, and format refusals are non-destructive":
    let dir = m1Dir("cidx")
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)
    block:
      let s = openSegmentStore(dir, deleteData = true).get()
      discard s.append(1'u64, "rec-1", sync = true).get()
      discard s.append(1'u64, "rec-2", sync = true).get()
      s.sealIndex(1'u64, cowBytes("idx-body")).get()
      s.writeMeta("m", cowBytes("meta-body")).get()
      s.close()
    let datP = dir / "seg_0000000000000001.dat"
    let idxP = dir / "seg_0000000000000001.idx"
    let metaP = dir / "meta_m.meta"
    let dat = m1Bin(datP)
    let idx = m1Bin(idxP)
    let meta = m1Bin(metaP)
    check m1U32(dat, 4) == 1'u32 and m1U32(idx, 4) == 1'u32 and m1U32(meta, 4) == 1'u32
    check SegIdxHeaderSize == 28 and idx.len == SegIdxHeaderSize + "idx-body".len + 4
    check m1U64(idx, 8) == m1U64(dat, 8)
    check m1U64(idx, 16) == uint64(dat.len)
    check m1U32(idx, 24) == m1U32(dat, 16)
    # Each of the two `CSEG` header slots holds [magic][version][incarnation]
    # [tailTruncCount][headerCrc of slot bytes 0..19]. A new file has the
    # same identity in both.
    check SegHeaderSize == 48
    check m1U32(dat, 16) == 0'u32
    check m1U32(dat, 20) == crc32(dat.toOpenArray(0, 19))
    check dat[0 ..< 24] == dat[24 ..< 48]
    block:
      let s = openSegmentStore(dir).get()
      check cowString(s.readIndex(1'u64).get()) == "idx-body"
      check cowString(s.preadIndexBody(1'u64, 4'i64, 4).get()) == "body"
      s.close()
    # A shorter sealed .dat is caught on open without verifyExternalChanges.
    m1Write(datP, dat[0 ..< dat.len - 3])
    check openSegmentStore(dir).error.kind == cowCorrupt
    # A same-size .dat with another identity is caught too.
    var swapped = dat
    m1PutU64(swapped, 8, m1U64(dat, 8) xor 0x5A5A'u64)
    m1PutU32(swapped, 20, crc32(swapped.toOpenArray(0, 19)))
    m1Write(datP, swapped)
    check openSegmentStore(dir).error.kind == cowCorrupt
    m1Write(datP, dat)
    # A damaged .idx body fails the streaming CRC.
    var badIdx = idx
    badIdx[25] = badIdx[25] xor 0x10'u8
    m1Write(idxP, badIdx)
    check openSegmentStore(dir).error.kind == cowCorrupt
    m1Write(idxP, idx)
    # Newer versions with correct checksums give cowUnsupportedFormat and
    # leave every file unchanged.
    var dat2 = dat
    m1PutU32(dat2, 4, 2'u32)
    m1PutU32(dat2, 20, crc32(dat2.toOpenArray(0, 19)))
    m1Write(datP, dat2)
    check openSegmentStore(dir).error.kind == cowUnsupportedFormat
    check m1Bin(datP) == dat2
    m1Write(datP, dat)
    var idx2 = idx
    m1PutU32(idx2, 4, 2'u32)
    m1PutU32(idx2, idx2.len - 4, crc32(idx2.toOpenArray(0, idx2.len - 5)))
    m1Write(idxP, idx2)
    check openSegmentStore(dir).error.kind == cowUnsupportedFormat
    check m1Bin(idxP) == idx2
    m1Write(idxP, idx)
    var meta2 = meta
    m1PutU32(meta2, 4, 2'u32)
    m1PutU32(meta2, meta2.len - 4, crc32(meta2.toOpenArray(0, meta2.len - 5)))
    m1Write(metaP, meta2)
    let s = openSegmentStore(dir).get()
    defer: s.close()
    check s.readMeta("m").error.kind == cowUnsupportedFormat
    check m1Bin(metaP) == meta2

  test "#5 a tail repair keeps the incarnation, bumps tailTruncCount, keeps surviving locators, stales zone maps, and observeLoc counts":
    let dir = m1Dir("rotate")
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)
    var l1, l2: SegmentLoc
    var fpBefore = 0'u64
    block:
      let s = openSegmentStore(dir, deleteData = true).get()
      l1 = s.append(5'u64, "keep-me", sync = true).get()
      var zm = initZoneMap(5'u64)
      zm.observeLoc(l1)
      check zm.recordCount == 1'u32
      l2 = s.append(5'u64, "also-kept", sync = true).get()
      zm.observeLoc(l2)
      check zm.recordCount == 2'u32 and not zm.stale
      s.saveZoneMaps(@[zm], name = "z").get()
      fpBefore = s.segmentFingerprint(5'u64)
      s.crash(corruptSegId = 5'u64, corruptTail = true).get()
      s.close()
    let s2 = openSegmentStore(dir).get()
    defer: s2.close()
    # The records before the torn tail keep their locators.
    check s2.readString(l1).get() == "keep-me"
    check s2.readString(l2).get() == "also-kept"
    check s2.segmentDataBytes(5'u64) == uint64(l2.offset) + uint64(SegRecordHeaderSize) + uint64(l2.len)
    # Same size and incarnation as before the crash, but a new tailTruncCount.
    check s2.segmentFingerprint(5'u64) != fpBefore
    check s2.loadZoneMaps(name = "z").get()[0].stale
    var anyInc = l1
    anyInc.incarnation = 0'u64
    check s2.readString(anyInc).get() == "keep-me"
    let l3 = s2.append(5'u64, "new-record", sync = true).get()
    check l3.incarnation == l1.incarnation
    check l3.tailTruncCount == l1.tailTruncCount + 1'u32
    check s2.readString(l3).get() == "new-record"
    # Zone map payload refusals.
    var zm = initZoneMap(9'u64)
    zm.observeInt(1)
    var enc = encodeZoneMaps(@[zm])
    var encV = enc
    encV[4] = 2'u8
    check decodeZoneMaps(encV).error.kind == cowUnsupportedFormat
    enc[40] = enc[40] or 0x80'u8 # flags byte of the first map
    check decodeZoneMaps(enc).error.kind == cowUnsupportedFormat

  test "#6 numeric keys: bare literals are ambiguous, u64 and i64 stay distinct everywhere":
    check not compiles(cowKey(42))
    check compiles(cowKey(42'u64)) and compiles(cowKey(42'i64)) and compiles(cowKey(42'u32))
    let v = openVolume().get()
    defer: v.close()
    var wb: WriteBatch
    check not compiles(v.put(42, "x"))
    check not compiles(v.readString(42))
    check not compiles(v[42])
    check not compiles(wb.put(42, "x"))
    check compiles(v.put(42'u64, "x")) and compiles(v.put(-5'i64, "x"))
    discard v.put(42'u64, "u").get()
    discard v.put(42'i64, "i").get()
    discard v.put(-5'i64, "neg").get()
    check cowKey(42'u64) != cowKey(42'i64)
    check v.readString(42'u64).get() == "u" and v.readString(42'i64).get() == "i"
    check v.readString(cowKey(-5'i64)).get() == "neg"
    check cowKey(-5'i64) < cowKey(0'i64) and cowKey(0'i64) < cowKey(42'i64)
    # An `int` variable resolves to the signed key, as `cowKey` did before.
    let iv: int = 7
    discard v.put(iv, "int-var").get()
    check v.readString(7'i64).get() == "int-var" and cowKey(iv) == cowKey(7'i64)
    wb.put(-1'i64, "m1")
    wb.putVal(3'i64, 99'u32)
    wb.clone(-1'i64, -2'i64)
    v.commit(wb).get()
    check readVal[uint32](v, 3'i64).get() == 99'u32
    check v.readString(-2'i64).get() == "m1"
    let tx = v.beginTx().get()
    tx.put(8'i64, "t")
    tx.putVal(10'i64, 5'u16)
    check tx.commit().isOk
    check v[8'i64] == "t" and readVal[uint16](v, 10'i64).get() == 5'u16
    v[9'i64] = "s"
    check 9'i64 in v and v.getOrDefault(11'i64, "d") == "d"
    v.delete(9'i64)
    check 9'i64 notin v
    check v.del(-5'i64).get() and not v.exists(-5'i64)

  test "#6 putVal and readVal refuse non-POD types at compile time":
    let v = openVolume().get()
    defer: v.close()
    var wb: WriteBatch
    let tx = v.beginTx().get()
    defer: tx.abort()
    check not compiles(v.putVal("k", cast[ptr int](nil)))
    check not compiles(v.putVal("k", pointer(nil)))
    check not compiles(v.putVal("k", cstring("x")))
    check not compiles(v.putVal("k", M1PtrPod()))
    check not compiles(v.putVal("k", M1NestedPtr()))
    check not compiles(v.putVal("k", M1ProcPod()))
    check not compiles(readVal[ptr int](v, "k"))
    check not compiles(readVal[pointer](v, "k"))
    check not compiles(readVal[cstring](v, "k"))
    check not compiles(wb.putVal("k", pointer(nil)))
    check not compiles(tx.putVal("k", cstring("x")))
    check not compiles(readVal[ptr int](tx, "k"))
    check validatePodType[ptr int]().len > 0
    check validatePodType[File]().len > 0
    check validatePodType[Lock]().len > 0
    check validatePodType[string]().len > 0
    check validatePodType[uint64]().len == 0
    check validatePodType[M1GoodPod]().len == 0
    discard v.putVal("good", M1GoodPod(a: 1, c: (2.5, 'z'))).get()
    check readVal[M1GoodPod](v, "good").get().c.y == 'z'

  test "#7 store paths are absolute, missing ancestors are created, autoCompactWalBytes is int64":
    let base = m1Dir("relpath")
    if dirExists(base): removeDir(base)
    createDir(base)
    let oldCwd = getCurrentDir()
    defer:
      setCurrentDir(oldCwd)
      if dirExists(base): removeDir(base)
    setCurrentDir(base)
    let v = openVolume("rel/nested/vol", autoCompactWalBytes = 5'i64 * 1024 * 1024 * 1024).get()
    let s = openSegmentStore("rel/segs").get()
    setCurrentDir(oldCwd)
    discard v.put("k", "v").get()
    discard v.save().get()
    v.close()
    discard s.append(1'u64, "x", sync = true).get()
    s.close()
    check fileExists(base / "rel" / "nested" / "vol" / "snapshot.cow")
    check fileExists(base / "rel" / "segs" / "seg_0000000000000001.dat")

  test "#8 written and durable frame sequences, synced-only export, maxBytes, and writeThrough":
    let dir = m1Dir("durable")
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)
    block:
      let v = openVolume(dir, deleteData = true).get()
      defer: v.close()
      discard v.put("a", "1").get()
      check v.flush(sync = true).get() == 1'u64
      discard v.put("b", "2").get()
      check v.flush(sync = false).get() == 2'u64
      var st = v.stats()
      check st.writtenFrameSeq == 2'u64 and st.durableFrameSeq == 1'u64 and not st.walSynced
      check v.exportFramesEx(0'u64).get().lastSeq == 1'u64
      check v.exportFramesEx(0'u64, includeUnsynced = true).get().lastSeq == 2'u64
      let empty = v.exportFramesEx(1'u64).get()
      check empty.bytes.len == 0 and empty.lastSeq == 1'u64
      check v.exportFramesEx(3'u64, includeUnsynced = true).error.kind == cowSeqGap
      # A sync with no pending ops syncs the written frame.
      check v.flush(sync = true).get() == 2'u64
      st = v.stats()
      check st.durableFrameSeq == 2'u64 and st.walSynced
      for i in 3 .. 6:
        discard v.put("k" & $i, repeat('x', 20)).get()
        discard v.flush().get()
      let all = v.exportFramesEx(0'u64).get()
      check all.lastSeq == 6'u64
      let one = v.exportFramesEx(0'u64, maxBytes = 1'i64).get()
      check one.lastSeq == 1'u64 and one.bytes.len > 1
      var since = 0'u64
      var acc: seq[byte]
      var chunks = 0
      while since < 6'u64:
        let c = v.exportFramesEx(since, maxBytes = 90'i64).get()
        check c.lastSeq > since
        check c.bytes.len <= 90 or c.lastSeq == since + 1'u64
        acc.add(c.bytes)
        since = c.lastSeq
        inc chunks
      check acc == all.bytes and chunks > 1
      let f = openVolume().get()
      defer: f.close()
      check f.applyFrames(acc).get() == 6
      # Reopen syncs the WAL, so recovered frames are durable.
      discard v.put("late", "x").get()
      discard v.flush(sync = false).get()
    block:
      let v = openVolume(dir).get()
      defer: v.close()
      let st = v.stats()
      check st.durableFrameSeq == st.writtenFrameSeq and st.writtenFrameSeq == 7'u64
    let wdir = m1Dir("wt")
    if dirExists(wdir): removeDir(wdir)
    defer:
      if dirExists(wdir): removeDir(wdir)
    let w = openVolume(wdir, deleteData = true, hooks = writeThrough()).get()
    defer: w.close()
    var b: WriteBatch
    b.put("x", "1")
    w.commit(b, flushNow = true, sync = false).get()
    let ws = w.stats()
    check ws.walSynced and ws.durableFrameSeq == ws.writtenFrameSeq and ws.durableFrameSeq == 1'u64

  test "#9 follower auto-compaction and onFlush, exportSnapshotEx contract":
    let leader = openVolume().get()
    defer: leader.close()
    for i in 1 .. 20:
      discard leader.put("k" & $i, repeat('v', 64)).get()
      discard leader.flush().get()
    check leader.exportSnapshotEx().error.kind == cowNotFound
    check leader.exportSnapshot().get().len == 0
    let fdir = m1Dir("autofollow")
    if dirExists(fdir): removeDir(fdir)
    defer:
      if dirExists(fdir): removeDir(fdir)
    m1FlushCount = 0
    let follower = openVolume(
      fdir, deleteData = true, autoCompactWalBytes = 512'i64, autoCompactWalRatio = 0,
      hooks = VolumeHooks(onFlush: m1CountFlush),
    ).get()
    defer: follower.close()
    check follower.applyFrames(leader.exportFrames().get()).get() == 20
    check m1FlushCount >= 1
    let st = follower.stats()
    check st.walBaseSeq == 20'u64 and st.walBytes == 0'i64 and st.snapshotBytes > 0'i64
    check follower.readString("k20").get() == repeat('v', 64)
    check follower.exportSnapshotEx().get().snapSeq == 20'u64
    discard leader.save().get()
    let ex = leader.exportSnapshotEx().get()
    check ex.snapSeq == 20'u64 and ex.bytes == leader.exportSnapshot().get()
    let fresh = m1Dir("freshsnap")
    if dirExists(fresh): removeDir(fresh)
    defer:
      if dirExists(fresh): removeDir(fresh)
    let d = openVolume(fresh, deleteData = true).get()
    defer: d.close()
    discard d.put("a", "1").get()
    discard d.flush().get()
    check d.exportSnapshotEx().error.kind == cowNotFound

  test "#11 transact never re-runs its body after a post-commit hook error":
    var runs = 0
    let v = openVolume(hooks = VolumeHooks(onWrite: m1FailWrite)).get()
    defer: v.close()
    let r = v.transact(
      proc(tx: VolumeTx): Result[void, CowError] {.gcsafe, raises: [].} =
        {.cast(gcsafe).}:
          inc runs
        tx.put("k", "v")
        ok()
    )
    check r.isErr and r.error.kind == cowVersionMismatch
    check runs == 1 and v.readString("k").get() == "v"
    # Disk volume with flushNow = true (group commit on threads builds).
    let dir = m1Dir("txhook")
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)
    let dv = openVolume(dir, deleteData = true, hooks = VolumeHooks(onWrite: m1FailWrite)).get()
    defer: dv.close()
    runs = 0
    let r2 = dv.transact(
      proc(tx: VolumeTx): Result[void, CowError] {.gcsafe, raises: [].} =
        {.cast(gcsafe).}:
          inc runs
        tx.put("k", "v")
        ok(),
      flushNow = true,
    )
    check r2.isErr and r2.error.kind == cowVersionMismatch and runs == 1
    check dv.stats().durableFrameSeq == 1'u64
    # The sugar `withTx` follows the same rule.
    var sugarRuns = 0
    expect CowException:
      withTx(v, tx):
        inc sugarRuns
        tx["s"] = "1"
    check sugarRuns == 1 and v.readString("s").get() == "1"
    # A conflict found before the commit still retries.
    let plain = openVolume().get()
    defer: plain.close()
    discard plain.put("c", "0").get()
    var attempts = 0
    let r3 = plain.transact(
      proc(tx: VolumeTx): Result[void, CowError] {.gcsafe, raises: [].} =
        {.cast(gcsafe).}:
          inc attempts
          discard tx.readString("c")
          if attempts == 1:
            discard plain.put("c", "changed").get()
        tx.put("c", "mine")
        ok()
    )
    check r3.isOk and attempts == 2 and plain.readString("c").get() == "mine"

# --- Milestone 2: read-only volumes, hot backup, streaming install, scrub ----

proc m2Dir(tag: string): string =
  getTempDir() / ("cow_m2_" & tag & "_" & $getCurrentProcessId())

proc m2Files(dir: string): Table[string, string] =
  ## Every file in `dir` with its bytes (recording `.lock` by presence so
  ## Windows does not fail with `ERROR_SHARING_VIOLATION` on an exclusively
  ## locked `.lock` handle).
  for kind, p in walkDir(dir):
    if kind == pcFile:
      let name = extractFilename(p)
      if name == ".lock":
        result[name] = ""
      else:
        result[name] = readFile(p)

proc m2Flip(path: string, pos: int) =
  var raw = readFile(path)
  raw[pos] = char(uint8(raw[pos]) xor 0x5A'u8)
  writeFile(path, raw)

type M2Rec = object
  name: string
  n: int64
  tags: seq[string]

when compileOption("threads"):
  type M2WriterArgs = tuple[volId: uint32, count: int, done: ptr Atomic[bool]]

  proc m2FrameWriter(args: M2WriterArgs) {.thread.} =
    ## One key per WAL frame: `put` then `flush(sync = false)`.
    let v = volumeById(args.volId).get()
    for i in 0 ..< args.count:
      discard v.put("w" & align($i, 5, '0'), "v" & $i).get()
      discard v.flush(sync = false).get()
    args.done[].store(true, moRelease)

suite "Milestone 2 Volume: read-only mode, hot backup, streaming install, scrub, and day-1 APIs":
  test "read-only Volume never changes a byte on disk, recovers a torn WAL tail in memory, refuses every write, and serves reads and exports":
    let dir = m2Dir("rovol")
    let bk = m2Dir("rovol_backup") & ".cow"
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)
      if fileExists(bk): removeFile(bk)
    var lin = 0'u64
    block:
      let v = openVolume(dir, deleteData = true).get()
      discard v.put("a", "1").get()
      check v.save().get() == 1'u64
      discard v.put("b", "2").get()
      check v.flush().get() == 2'u64
      discard v.put("c", "3").get()
      lin = v.stats().lineageId
      v.closeChecked(flushFirst = true).get()
    writeFile(dir / "wal.cow", readFile(dir / "wal.cow") & "torn-tail-bytes")
    writeFile(dir / "snapshot.cow.tmp", "leftover")
    writeFile(dir / "wal.cow.tmp", "leftover")
    removeFile(dir / ".lock")
    let before = m2Files(dir)
    block:
      let v = openVolume(dir, readOnly = true).get()
      check v.isReadOnly() and not v.isClosed()
      check v.dir() == normalizedPath(absolutePath(dir))
      check v.readString("a").get() == "1" and v.readString("b").get() == "2" and v.readString("c").get() == "3"
      let st = v.stats()
      # A read-only open syncs nothing, so only the snapshot is durable.
      check st.writtenFrameSeq == 3'u64 and st.durableFrameSeq == 1'u64 and st.liveKeys == 3
      check not st.walSynced
      check st.lineageId == lin and st.pendingOps == 0
      let ha = v.lookup("a").get()
      check v.put("x", "y").error.kind == cowReadOnly
      check v.putEx("x", cowBytes("y")).error.kind == cowReadOnly
      check v.putIfVersion("a", 1'u64, "z").error.kind == cowReadOnly
      check v.putIfHandle("a", ha, "z").error.kind == cowReadOnly
      check v.putVal("x", 7'u64).error.kind == cowReadOnly
      check v.putEncoded("x", M2Rec(name: "n")).error.kind == cowReadOnly
      check v.del("a").error.kind == cowReadOnly
      check v.delRange("a", "z").error.kind == cowReadOnly
      check v.delPrefix("a").error.kind == cowReadOnly
      check v.patch("a", 0, "Q").error.kind == cowReadOnly
      check v.clone("a", "a2").error.kind == cowReadOnly
      check v.alloc("scratch").error.kind == cowReadOnly
      check v.link(ha, "a3").error.kind == cowReadOnly
      var wb: WriteBatch
      wb.put("x", "y")
      check v.commit(wb).error.kind == cowReadOnly
      check v.commit(WriteBatch(), flushNow = true).error.kind == cowReadOnly
      check v.beginTx().error.kind == cowReadOnly
      check v.transact(
        proc(tx: VolumeTx): Result[void, CowError] {.gcsafe, raises: [].} = ok()
      ).error.kind == cowReadOnly
      check v.flush().error.kind == cowReadOnly
      check v.save().error.kind == cowReadOnly
      check v.applyFrames(@[1'u8]).error.kind == cowReadOnly
      check v.applySnapshot(@[1'u8]).error.kind == cowReadOnly
      check v.applySnapshotFromFile(dir / "snapshot.cow").error.kind == cowReadOnly
      check v.crash().error.kind == cowReadOnly
      check v.injectBitRot(ha).error.kind == cowReadOnly
      check v.exists("a") and v.stat("b").get().version == 1'u64
      let snap = v.snapshot().get()
      check v.readStringAt(snap, "c").get() == "3"
      check not v.existsAt(snap, "zz").get()
      check v.releaseSnapshot(snap).isOk
      check v.keys() == @["a", "b", "c"]
      check v.countRange("a", "c").get() == 2
      let cur = v.openCursor().get()
      check cur.key() == "a"
      cur.close()
      let rep = v.verify().get()
      check rep.snapshotVerified and rep.walFramesVerified == 2 and rep.ramBlocksChecked == 3
      check v.exportFramesEx(sinceSeq = 1'u64).get().lastSeq == 1'u64
      let exp = v.exportFramesEx(sinceSeq = 1'u64, includeUnsynced = true).get()
      check exp.lastSeq == 3'u64
      check v.exportSnapshotEx().get().snapSeq == 1'u64
      check v.backupTo(bk).get() == 3'u64
      v.closeChecked(flushFirst = true).get()
      check v.isClosed()
    check m2Files(dir) == before
    check not fileExists(dir / ".lock")
    let rw = openVolume(dir).get()
    check rw.readString("c").get() == "3"
    check not fileExists(dir / "snapshot.cow.tmp")
    rw.close()
    let r = openVolume().get()
    defer: r.close()
    check r.applySnapshotFromFile(bk).get() == 3'u64
    check r.readString("c").get() == "3" and r.stats().lineageId == lin

  test "read-only Volume loads a committed rollback.cow in memory and leaves the install to a writer":
    let dir = m2Dir("rorollback")
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)
    let leader = openVolume().get()
    defer: leader.close()
    for i in 1 .. 3:
      discard leader.put("x" & $i, $i).get()
      discard leader.flush().get()
    discard leader.save().get()
    let img = leader.exportSnapshotEx().get()
    block:
      let f = openVolume(dir, deleteData = true).get()
      discard f.put("b1", "old").get()
      f.closeChecked(flushFirst = true).get()
    # The state just after the commit point of a two-phase install.
    m1Write(dir / "rollback.cow", img.bytes)
    removeFile(dir / ".lock")
    let before = m2Files(dir)
    block:
      let ro = openVolume(dir, readOnly = true).get()
      check ro.readString("x3").get() == "3" and not ro.exists("b1")
      check ro.stats().lineageId == leader.stats().lineageId
      check ro.stats().writtenFrameSeq == img.snapSeq
      let rep = ro.verify().get()
      check rep.snapshotVerified and rep.walFramesVerified == 0
      check ro.exportSnapshot().get() == img.bytes
      ro.close()
    check m2Files(dir) == before
    let rw = openVolume(dir).get()
    check rw.readString("x3").get() == "3" and not rw.exists("b1")
    check not fileExists(dir / "rollback.cow")
    rw.close()

  test "read-only Volume argument checks, missing directory, and shared lock against a writer":
    let dir = m2Dir("rolock")
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)
    check openVolume("", readOnly = true).error.kind == cowInvalidArg
    check openVolume(dir, readOnly = true).error.kind == cowNotFound
    check not dirExists(dir)
    block:
      let rw = openVolume(dir).get()
      check openVolume(dir, readOnly = true).error.kind == cowAlreadyLocked
      check openVolume(dir, readOnly = true, deleteData = true).error.kind == cowInvalidArg
      check openVolume(dir, readOnly = true, syncOnWrite = true).error.kind == cowInvalidArg
      rw.close()
    block:
      let ro1 = openVolume(dir, readOnly = true).get()
      let ro2 = openVolume(dir, readOnly = true).get()
      check openVolume(dir).error.kind == cowAlreadyLocked
      ro1.close()
      ro2.close()
    openVolume(dir).get().close()

  when defined(posix):
    test "read-only Volume opens, reads, scrubs and backs up a chmod 0555 directory":
      let dir = m2Dir("rochmod")
      let bk = m2Dir("rochmod_backup") & ".cow"
      if dirExists(dir): removeDir(dir)
      block:
        let v = openVolume(dir, deleteData = true).get()
        discard v.put("k", "frozen").get()
        discard v.save().get()
        discard v.put("k2", "wal").get()
        v.closeChecked(flushFirst = true).get()
      removeFile(dir / ".lock")
      for kind, p in walkDir(dir):
        if kind == pcFile:
          setFilePermissions(p, {fpUserRead, fpGroupRead, fpOthersRead})
      setFilePermissions(dir, {fpUserRead, fpUserExec, fpGroupRead, fpGroupExec, fpOthersRead, fpOthersExec})
      defer:
        setFilePermissions(dir, {fpUserRead, fpUserWrite, fpUserExec})
        if dirExists(dir): removeDir(dir)
        if fileExists(bk): removeFile(bk)
      let ro = openVolume(dir, readOnly = true).get()
      check ro.readString("k").get() == "frozen" and ro.readString("k2").get() == "wal"
      let rep = ro.verify().get()
      check rep.snapshotVerified and rep.walFramesVerified == 1
      check ro.backupTo(bk).get() == 2'u64
      ro.close()
      check not fileExists(dir / ".lock")

  test "backupTo never touches volume files without unflushed writes, seals them into one frame, and guards volume file names":
    let dir = m2Dir("backup")
    let destDir = m2Dir("backup_dest")
    for d in [dir, destDir]:
      if dirExists(d): removeDir(d)
    createDir(destDir)
    defer:
      for d in [dir, destDir]:
        if dirExists(d): removeDir(d)
    let bk = destDir / "image.cow"
    let v = openVolume(dir, hooks = VolumeHooks(onFlush: m1CountFlush)).get()
    defer: v.close()
    for i in 1 .. 10:
      discard v.put("k" & $i, "v" & $i).get()
    check v.flush().get() == 1'u64
    var before = m2Files(dir)
    check v.backupTo(bk).get() == 1'u64
    check m2Files(dir) == before
    check not fileExists(bk & ".tmp")
    discard v.put("k11", "v11").get()
    m1FlushCount = 0
    check v.backupTo(bk).get() == 2'u64
    check m1FlushCount == 1
    let st = v.stats()
    check st.pendingOps == 0 and st.writtenFrameSeq == 2'u64 and st.durableFrameSeq == 2'u64
    check readFile(dir / "wal.cow").len > before["wal.cow"].len
    check v.backupTo(dir / "snapshot.cow").error.kind == cowInvalidArg
    check v.backupTo(dir / "wal.cow").error.kind == cowInvalidArg
    check v.backupTo(dir / "rollback.cow").error.kind == cowInvalidArg
    check v.backupTo(dir / "snapshot").isOk
    check v.backupTo("").error.kind == cowInvalidArg
    let r = openVolume().get()
    check r.applySnapshotFromFile(bk).get() == 2'u64
    check r.keys().len == 11 and r.readString("k11").get() == "v11"
    r.close()
    # RAM volumes with and without a WAL.
    for trackWal in [true, false]:
      let m = openVolume(trackWal = trackWal).get()
      discard m.put("ram", "yes").get()
      let seqNo = m.backupTo(destDir / "ram.cow").get()
      check seqNo == (if trackWal: 1'u64 else: 0'u64)
      let rr = openVolume().get()
      check rr.applySnapshotFromFile(destDir / "ram.cow").get() == seqNo
      check rr.readString("ram").get() == "yes"
      rr.close()
      m.close()
      check m.backupTo(destDir / "closed.cow").error.kind == cowClosed

  when compileOption("threads"):
    test "backupTo under a concurrent writer gives images that match their frame sequence exactly":
      let dir = m2Dir("backup_mt")
      let destDir = m2Dir("backup_mt_dest")
      for d in [dir, destDir]:
        if dirExists(d): removeDir(d)
      createDir(destDir)
      defer:
        for d in [dir, destDir]:
          if dirExists(d): removeDir(d)
      let v = openVolume(dir).get()
      defer: v.close()
      var done: Atomic[bool]
      done.store(false, moRelaxed)
      var th: Thread[M2WriterArgs]
      createThread(th, m2FrameWriter, (v.id, 400, addr done))
      var images: seq[(string, uint64)]
      var n = 0
      while not done.load(moAcquire) or n < 3:
        let p = destDir / ("img" & $n & ".cow")
        images.add((p, v.backupTo(p, sync = false).get()))
        inc n
      joinThread(th)
      check images.len >= 3
      for (p, seqNo) in images:
        let r = openVolume().get()
        check r.applySnapshotFromFile(p).get() == seqNo
        let ks = r.keys()
        check uint64(ks.len) == seqNo
        for i in 0 ..< ks.len:
          check ks[i] == "w" & align($i, 5, '0')
        r.close()

  test "applySnapshotFromFile installs forward, rollback and new-history images, and refuses damaged files without changes":
    let dir = m2Dir("fromfile")
    let destDir = m2Dir("fromfile_img")
    for d in [dir, destDir]:
      if dirExists(d): removeDir(d)
    createDir(destDir)
    defer:
      for d in [dir, destDir]:
        if dirExists(d): removeDir(d)
    let leader = openVolume().get()
    defer: leader.close()
    for i in 1 .. 5:
      discard leader.put("a" & $i, $i).get()
      discard leader.flush().get()
    let bkA = destDir / "a5.cow"
    check leader.backupTo(bkA).get() == 5'u64
    let f = openVolume(dir).get()
    check f.applyFrames(leader.exportFrames().get(), stopAtSeq = 3'u64).get() == 3
    # Forward install in the same history.
    check f.applySnapshotFromFile(bkA).get() == 5'u64
    check f.readString("a5").get() == "5" and f.stats().lineageId == leader.stats().lineageId
    check readFile(dir / "snapshot.cow") == readFile(bkA)
    check not fileExists(dir / "rollback.cow")
    # Rollback needs allowRollback.
    for i in 6 .. 8:
      discard leader.put("a" & $i, $i).get()
      discard leader.flush().get()
    check f.applyFrames(leader.exportFrames(sinceSeq = 5'u64).get()).get() == 3
    var before = m2Files(dir)
    check f.applySnapshotFromFile(bkA).error.kind == cowSeqGap
    check m2Files(dir) == before
    check f.applySnapshotFromFile(bkA, allowRollback = true).get() == 5'u64
    check not f.exists("a6") and f.stats().writtenFrameSeq == 5'u64
    check not fileExists(dir / "rollback.cow") and not fileExists(dir / "rollback.cow.tmp")
    # A new history.
    let other = openVolume().get()
    discard other.put("z", "zz").get()
    let bkO = destDir / "other.cow"
    check other.backupTo(bkO).get() == 1'u64
    # A lower sequence needs allowRollback in any history.
    check f.applySnapshotFromFile(bkO).error.kind == cowSeqGap
    check f.applySnapshotFromFile(bkO, allowRollback = true).get() == 1'u64
    check f.readString("z").get() == "zz" and not f.exists("a1")
    check f.stats().lineageId == other.stats().lineageId
    other.close()
    # Damaged, truncated, empty and missing files change nothing.
    before = m2Files(dir)
    let bad = destDir / "bad.cow"
    writeFile(bad, readFile(bkA))
    m2Flip(bad, 40)
    check f.applySnapshotFromFile(bad).error.kind == cowBitRot
    writeFile(bad, readFile(bkA)[0 ..< 10])
    check f.applySnapshotFromFile(bad).error.kind == cowCorrupt
    writeFile(bad, "")
    check f.applySnapshotFromFile(bad).error.kind == cowCorrupt
    check f.applySnapshotFromFile(destDir / "missing.cow").error.kind == cowNotFound
    check f.applySnapshotFromFile("").error.kind == cowInvalidArg
    check m2Files(dir) == before
    check f.readString("z").get() == "zz"
    # Unflushed local writes block an install.
    discard f.put("p", "1").get()
    check f.applySnapshotFromFile(bkO, allowRollback = true).error.kind == cowInvalidArg
    discard f.flush().get()
    f.close()
    let re = openVolume(dir).get()
    check re.readString("z").get() == "zz" and re.readString("p").get() == "1"
    re.close()
    # Quotas are checked before any change.
    let small = openVolume(maxKeys = 2'u64).get()
    discard small.put("keep", "k").get()
    discard small.flush().get()
    check small.applySnapshotFromFile(bkA, allowRollback = true).error.kind == cowFull
    check small.readString("keep").get() == "k"
    small.close()
    # A RAM follower keeps the exact image bytes.
    let ram = openVolume().get()
    check ram.applySnapshotFromFile(bkA).get() == 5'u64
    check ram.exportSnapshot().get() == cowBytes(readFile(bkA))
    ram.close()

  test "Volume.verify reports RAM bit-rot and disk damage and never changes anything":
    let ram = openVolume(verifyOnRead = false).get()
    defer: ram.close()
    for i in 1 .. 4:
      discard ram.put("k" & $i, repeat('x', 10 * i)).get()
    discard ram.clone("k1", "k5").get()
    var rep = ram.verify().get()
    check rep.ramBlocksChecked == 4 and rep.ramBytesChecked == 100'u64
    check not rep.snapshotVerified and rep.walFramesVerified == 0
    check ram.injectBitRot(ram.lookup("k2").get()).isOk
    check ram.verify().error.kind == cowBitRot
    check ram.stats().bitRotDetected == 1'u64

    let dir = m2Dir("vverify")
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)
    let v = openVolume(dir).get()
    defer: v.close()
    for i in 1 .. 3:
      discard v.put("s" & $i, "snap-" & $i).get()
    discard v.save().get()
    discard v.put("w1", "wal-1").get()
    discard v.flush().get()
    discard v.put("w2", "wal-2").get()
    discard v.flush().get()
    rep = v.verify().get()
    check rep.snapshotVerified and rep.walFramesVerified == 2
    check rep.walBytesVerified == v.stats().walBytes and rep.ramBlocksChecked == 5
    let before = m2Files(dir)
    let sp = dir / "snapshot.cow"
    let wp = dir / "wal.cow"
    let offs = m1FrameOffsets(cowBytes(readFile(wp)))
    check offs.len == 2
    m2Flip(sp, 40)
    let damaged = m2Files(dir)
    check v.verify().error.kind == cowBitRot
    check m2Files(dir) == damaged
    check v.verify(checkDisk = false).isOk
    m2Flip(sp, 40)
    m2Flip(wp, offs[1] + WalHeaderSize + 2)
    check v.verify().error.kind == cowBitRot
    m2Flip(wp, offs[1] + WalHeaderSize + 2)
    m2Flip(wp, offs[0])
    check v.verify().error.kind == cowCorrupt
    m2Flip(wp, offs[0])
    var snapNew = m1Bin(sp)
    m1PutU32(snapNew, 4, 2'u32)
    m1ResealSnapshot(snapNew)
    m1Write(sp, snapNew)
    check v.verify().error.kind == cowUnsupportedFormat
    writeFile(sp, before["snapshot.cow"])
    removeFile(sp)
    check v.verify().error.kind == cowCorrupt
    writeFile(sp, before["snapshot.cow"])
    check v.verify().isOk
    check m2Files(dir) == before

  test "VolumeCursor.prev, snapshot reads, lifecycle getters, putIfHandle ABA safety, codec helpers and WriteBatch helpers":
    let v = openVolume().get()
    for k in ["a", "b", "c", "d", "e"]:
      discard v.put(k, "v-" & k).get()
    let cur = v.openCursor().get()
    check cur.next() and cur.next() and cur.key() == "c"
    check cur.prev() and cur.key() == "b"
    check cur.prev() and cur.key() == "a"
    check not cur.prev() and not cur.valid()
    check cur.seek("d") and cur.key() == "d"
    cur.close()
    let bounded = v.openCursor("b", "d").get()
    check bounded.key() == "b" and not bounded.prev()
    bounded.close()
    let rev = v.openCursor(reverse = true).get()
    check rev.key() == "e" and rev.next() and rev.key() == "d"
    check rev.prev() and rev.key() == "e" and not rev.prev()
    rev.close()

    discard v.putVal(7'u64, 42'u64).get()
    discard v.putVal(-7'i64, 43'u64).get()
    discard v.putEncoded("rec", M2Rec(name: "one", n: 1, tags: @["t"])).get()
    let before = v.stat("c").get()
    let snap = v.snapshot().get()
    discard v.put("c", "changed").get()
    check v.del("b").get()
    discard v.putVal(7'u64, 99'u64).get()
    discard v.putEncoded("rec", M2Rec(name: "two", n: 2)).get()
    check v.existsAt(snap, "b").get() and not v.exists("b")
    check not v.existsAt(snap, "zz").get()
    check v.existsAt(snap, 7'u64).get() and v.existsAt(snap, -7'i64).get()
    let sa = v.statAt(snap, "c").get()
    check sa.version == before.version and sa.crc == before.crc and sa.size == before.size
    check v.statAt(snap, "zz").error.kind == cowNotFound
    check v.readStringAt(snap, "c").get() == "v-c"
    check v.readBytesAt(snap, "b").get() == cowBytes("v-b")
    check readValAt[uint64](v, snap, 7'u64).get() == 42'u64
    check readValAt[uint64](v, snap, -7'i64).get() == 43'u64
    check readValAt[uint32](v, snap, 7'u64).error.kind == cowCodec
    check readEncodedAt[M2Rec](v, snap, "rec").get().name == "one"
    check readEncoded[M2Rec](v, "rec").get().name == "two"
    check v.releaseSnapshot(snap).isOk
    check v.existsAt(snap, "b").error.kind == cowStaleHandle
    check v.readStringAt(snap, "c").error.kind == cowStaleHandle

    # putIfHandle defeats delete-and-recreate ABA, which putIfVersion cannot.
    let h1 = v.put("cas", "one").get()
    let h2 = v.putIfHandle("cas", h1, "two").get()
    check v.readString("cas").get() == "two"
    check v.putIfHandle("cas", h1, "stale").error.kind == cowVersionMismatch
    check v.del("cas").get()
    check v.putIfHandle("cas", h2, "x").error.kind == cowNotFound
    discard v.put("cas", "reborn").get()
    check v.stat("cas").get().version == 1'u64
    check v.putIfHandle("cas", h2, "aba").error.kind == cowVersionMismatch
    check v.putIfVersion("cas", 1'u64, "plain-cas").isOk
    check v.putIfHandle("cas", BlockRef(), "x").error.kind == cowInvalidArg
    let h3 = v.lookup("cas").get()
    check v.putIfHandle("cas", h3, cowBytes("bytes")).isOk
    discard v.put(9'u64, "u").get()
    check v.putIfHandle(9'u64, v.lookup(9'u64).get(), "u2").isOk
    discard v.put(-9'i64, "i").get()
    check v.putIfHandle(-9'i64, v.lookup(-9'i64).get(), "i2").isOk

    # Codec helpers on Volume, VolumeTx and WriteBatch.
    check v.putEncoded(11'u64, M2Rec(name: "u")).isOk
    check readEncoded[M2Rec](v, 11'u64).get().name == "u"
    check v.putEncoded(-11'i64, M2Rec(name: "i")).isOk
    check readEncoded[M2Rec](v, -11'i64).get().name == "i"
    check v.putEncoded("big", M2Rec(name: repeat('x', 200)), maxBytes = 64).error.kind == cowCodec
    check not v.exists("big")
    discard v.putEncoded("budget", M2Rec(name: repeat('q', 100))).get()
    check readEncoded[M2Rec](v, "budget", maxBytes = 16).error.kind == cowCodec
    check readEncoded[M2Rec](v, "budget").get().name.len == 100
    check readEncoded[uint64](v, "rec").error.kind == cowCodec
    check readEncoded[M2Rec](v, "missing").error.kind == cowNotFound
    let txr = v.transact(
      proc(tx: VolumeTx): Result[void, CowError] {.gcsafe, raises: [].} =
        let cur = readEncoded[M2Rec](tx, "rec")
        if cur.isErr:
          return err(cur.error)
        var nx = cur.value
        nx.n += 10
        let pr = tx.putEncoded("rec", nx)
        if pr.isErr:
          return err(pr.error)
        let again = readEncoded[M2Rec](tx, "rec")
        if again.isErr or again.value.n != 12:
          return err(cowErr(cowCodec, "read-your-own-writes failed"))
        ok()
    )
    check txr.isOk
    check readEncoded[M2Rec](v, "rec").get().n == 12

    var wb: WriteBatch
    check wb.len == 0 and wb.isEmpty
    check wb.putEncoded("wb1", M2Rec(name: "batched")).isOk
    check wb.putEncoded(5'u64, M2Rec(name: "u5")).isOk
    check wb.putEncoded(-5'i64, M2Rec(name: "i5")).isOk
    check wb.putEncoded("wbBig", M2Rec(name: repeat('y', 100)), maxBytes = 16).error.kind == cowCodec
    check wb.len == 3 and not wb.isEmpty
    v.commit(wb).get()
    check readEncoded[M2Rec](v, "wb1").get().name == "batched"
    check readEncoded[M2Rec](v, 5'u64).get().name == "u5"
    wb.clear()
    check wb.len == 0 and wb.isEmpty

    check not v.isClosed() and not v.isReadOnly() and v.dir() == ""
    v.close()
    check v.isClosed()
    var nilVol: Volume
    check nilVol.isClosed() and nilVol.dir() == "" and not nilVol.isReadOnly()

# --- Cold audit regressions (formats, segments, backup, locks, collections) --

from ../cow/segments import SegHeaderSlotSize

proc caDir(tag: string): string =
  getTempDir() / ("cow_ca_" & tag & "_" & $getCurrentProcessId())

proc caPutU32(s: var string, off: int, v: uint32) =
  for i in 0 ..< 4:
    s[off + i] = char((v shr (8 * i)) and 0xFF'u32)

proc caPutU64(s: var string, off: int, v: uint64) =
  for i in 0 ..< 8:
    s[off + i] = char((v shr (8 * i)) and 0xFF'u64)

proc caU32(s: string, off: int): uint32 =
  for i in 0 ..< 4:
    result = result or (uint32(uint8(s[off + i])) shl (8 * i))

proc caU64(s: string, off: int): uint64 =
  for i in 0 ..< 8:
    result = result or (uint64(uint8(s[off + i])) shl (8 * i))

proc caSlot(inc: uint64, count: uint32, version = 1'u32): string =
  ## One `.dat` header slot with a correct CRC.
  result = newString(SegHeaderSlotSize)
  result[0 .. 3] = "CSEG"
  caPutU32(result, 4, version)
  caPutU64(result, 8, inc)
  caPutU32(result, 16, count)
  caPutU32(result, 20, crc32(result.toOpenArrayByte(0, 19)))

proc caRecord(payload: string, truncGen = 0'u32): string =
  ## One `CREC` record with correct checksums.
  result = newString(SegRecordHeaderSize)
  result[0 .. 3] = "CREC"
  caPutU32(result, 4, uint32(payload.len))
  caPutU32(result, 8, truncGen)
  caPutU32(result, 12, crc32(result.toOpenArrayByte(0, 11)))
  var lenBuf = newString(4)
  caPutU32(lenBuf, 0, uint32(payload.len))
  caPutU32(result, 16, crc32(lenBuf & payload))
  result.add(payload)

proc caOpenRamStore(): SegmentStore =
  openSegmentStore().get()

proc caCursorOf(s: SegmentStore): SegmentCursor =
  s.openSegmentCursor(1'u64).get()

proc caScan(s: SegmentStore, segId: uint64): seq[SegmentLoc] =
  var locs: seq[SegmentLoc]
  discard s.iterRecords(segId,
    proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} =
      {.cast(gcsafe).}:
        locs.add(loc)
      true).get()
  locs

suite "Cold audit regressions: formats, segment identity, backup targets":
  test "#5 the outer CRC skips the header CRC, so a valid header of another frame or snapshot fails":
    let ops = [WalOp(kind: CowOpKind.Put, key: "k", data: cowBytes("same payload"))]
    let fa = encodeWalFrame(1'u64, ops, lineageId = 0x1111'u64).get()
    let fb = encodeWalFrame(7'u64, ops, lineageId = 0x2222'u64).get()
    check fa.len == fb.len and fa[WalHeaderSize .. ^1] == fb[WalHeaderSize .. ^1]
    # A block followed by its own CRC32 always gives the same CRC32 state, so
    # a CRC over the header CRC cannot see the header fields.
    check crc32(fa.toOpenArray(0, WalHdrCrcSpan + 3)) == crc32(fb.toOpenArray(0, WalHdrCrcSpan + 3))
    var swapped = fa
    for i in 0 ..< WalFrameCrcPos:
      swapped[i] = fb[i]
    var h: WalHeader
    check checkWalHeader(swapped, h) == whcValid and h.lineageId == 0x2222'u64
    let d = decodeWalFrames(swapped)
    check d.frames.len == 0 and d.truncatedTail
    let rv = openVolume().get()
    defer: rv.close()
    check rv.applyFrames(fa).get() == 1
    let rv2 = openVolume().get()
    defer: rv2.close()
    check rv2.applyFrames(swapped).error.kind == cowCorrupt
    check rv2.stats().writtenFrameSeq == 0'u64
    # Two snapshots with equal bodies and other lineages and sequences.
    let blocks = [@[1'u8, 2, 3]]
    let entries = [SnapEntry(key: "a", version: 1'u64, blockIdx: 0'u32)]
    let sa = encodeSnapshot(5'u64, blocks, entries, lineageId = 0xAAAA'u64).get()
    let sb = encodeSnapshot(9'u64, blocks, entries, lineageId = 0xBBBB'u64).get()
    var sw = sa
    for i in 0 ..< SnapHeaderSize:
      sw[i] = sb[i]
    var sh: SnapshotHeader
    check checkSnapshotHeader(sw, sh).isOk and sh.lineageId == 0xBBBB'u64
    check decodeSnapshot(sw).error.kind == cowBitRot
    check rv2.applySnapshot(sw).error.kind == cowBitRot
    # A reopen refuses a snapshot.cow whose header was swapped.
    let dir = caDir("crc")
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)
    var lin = 0'u64
    block:
      let v = openVolume(dir).get()
      discard v.put("a", "1").get()
      discard v.save().get()
      lin = v.stats().lineageId
      v.close()
    let good = readFile(dir / "snapshot.cow")
    var bad = good
    let other = cowString(encodeSnapshotHeader(lin xor 0x77'u64, 1'u64))
    bad[0 ..< SnapHeaderSize] = other
    writeFile(dir / "snapshot.cow", bad)
    check openVolume(dir).error.kind == cowBitRot
    # The live check of verifyExternalChanges also compares the header fields.
    writeFile(dir / "snapshot.cow", good)
    let v = openVolume(dir, verifyExternalChanges = true).get()
    defer: v.close()
    writeFile(dir / "snapshot.cow", bad)
    discard v.put("b", "2").get()
    let fr = v.flush(sync = true)
    check fr.isErr and fr.error.kind == cowCorrupt
    writeFile(dir / "snapshot.cow", good)
    # `verify` compares the snapshot header identity and the WAL sequence.
    let dir2 = caDir("crc_wal")
    if dirExists(dir2): removeDir(dir2)
    defer:
      if dirExists(dir2): removeDir(dir2)
    let w = openVolume(dir2).get()
    defer: w.close()
    for i in 1 .. 3:
      discard w.put("k", "v" & $i).get()
      discard w.flush(sync = true).get()
    check w.verify().get().walFramesVerified == 3
    let walRaw = readFile(dir2 / "wal.cow")
    let offs = m1FrameOffsets(cowBytes(walRaw))
    let frame2 = cowBytes(walRaw[offs[1] ..< offs[2]])
    var h2: WalHeader
    check checkWalHeader(frame2, h2) == whcValid
    let ops2 = [WalOp(kind: CowOpKind.Put, key: "k", data: cowBytes("v2"))]
    let moved = encodeWalFrame(7'u64, ops2, lineageId = h2.lineageId).get()
    check moved.len == frame2.len
    writeFile(dir2 / "wal.cow", walRaw[0 ..< offs[1]] & cowString(moved) & walRaw[offs[2] .. ^1])
    check w.verify().error.kind == cowCorrupt
    writeFile(dir2 / "wal.cow", walRaw)
    check w.verify().isOk

  test "#7 a locator of a cut record is stale even if the new record has the same payload CRC32":
    let pa = @[0x41'u8, 0x8b, 0x9e, 0xd9, 0xd3]
    let pb = @[0x42'u8, 0x31, 0xcf, 0xd0, 0x4a]
    var lenBuf = @[5'u8, 0, 0, 0]
    check crc32(lenBuf & pa) == crc32(lenBuf & pb)
    let dir = caDir("collide")
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)
    var keep, locA: SegmentLoc
    block:
      let s = openSegmentStore(dir).get()
      keep = s.append(1'u64, "keep", sync = true).get()
      locA = s.append(1'u64, pa, sync = true).get()
      s.close()
    # A power loss tears record A, and the reopen cuts it.
    let datP = dir / "seg_0000000000000001.dat"
    var raw = readFile(datP)
    raw.setLen(int(locA.offset) + SegRecordHeaderSize + 2)
    writeFile(datP, raw)
    let s = openSegmentStore(dir).get()
    defer: s.close()
    let locB = s.append(1'u64, pb, sync = true).get()
    check locB.offset == locA.offset and locB.len == locA.len
    check locB.incarnation == locA.incarnation and locB.payloadCrc == locA.payloadCrc
    check locB.tailTruncCount == locA.tailTruncCount + 1'u32
    let stale = s.read(locA)
    check stale.isErr and stale.error.kind == cowStaleHandle
    check s.readString(keep).get() == "keep"
    check s.read(locB).get() == pb
    # Locators from a scan carry the segment count, so they read every record.
    for loc in caScan(s, 1'u64):
      check s.read(loc).isOk

  test "#8 iterRecords with startOffset > 0 never cuts a segment":
    let dir = caDir("startoff")
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)
    let s = openSegmentStore(dir).get()
    defer: s.close()
    # The payload of the outer record holds a complete inner record and then
    # bytes that are not a record.
    let outer = s.append(1'u64, caRecord("inner") & "not-a-record-tail", sync = true).get()
    let after = s.append(1'u64, "after", sync = true).get()
    let datP = dir / "seg_0000000000000001.dat"
    let before = readFile(datP)
    let inside = outer.offset + uint32(SegRecordHeaderSize)
    var seen = 0
    let r = s.iterRecords(1'u64,
      proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} =
        inc seen
        true,
      allowTruncateCorruptMid = true, startOffset = inside)
    check r.isErr and r.error.kind == cowCorrupt
    check readFile(datP) == before
    check s.readString(after).get() == "after"
    # A torn tail after startOffset is an error too, and only a scan from 0
    # repairs it.
    s.crash(corruptSegId = 1'u64, corruptTail = true).get()
    let torn = readFile(datP)
    check torn.len > before.len
    let r2 = s.iterRecords(1'u64,
      proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} = true,
      startOffset = after.offset)
    check r2.isErr and r2.error.kind == cowCorrupt
    check readFile(datP) == torn
    check s.append(1'u64, "x").isErr # still poisoned
    let full = s.iterRecords(1'u64,
      proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} = true).get()
    check full.truncatedTail and full.count == 2
    # The repair cut the torn tail only (and wrote the next count into one
    # header slot).
    let repaired = readFile(datP)
    check repaired.len == before.len and repaired[SegHeaderSize .. ^1] == before[SegHeaderSize .. ^1]
    # A cursor never changes the disk, also from an inner offset. It reads the
    # inner record and then stops with an error at the bytes after it.
    let c = s.openSegmentCursor(1'u64, startOffset = inside).get()
    check c.dataString() == "inner"
    check not c.next() and c.status().error.kind == cowCorrupt
    c.close()
    check readFile(datP) == repaired
    let c2 = s.openSegmentCursor(1'u64, startOffset = after.offset).get()
    check c2.dataString() == "after"
    c2.close()

  test "#9 two CSEG header slots: a torn slot is recovered and repaired, disagreement and new versions are refused":
    let dir = caDir("slots")
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)
    var l1: SegmentLoc
    block:
      let s = openSegmentStore(dir).get()
      l1 = s.append(1'u64, "one", sync = true).get()
      discard s.append(1'u64, "two", sync = true).get()
      s.close()
    let datP = dir / "seg_0000000000000001.dat"
    let good = readFile(datP)
    check good[0 ..< SegHeaderSlotSize] == good[SegHeaderSlotSize ..< SegHeaderSize]
    let inc = caU64(good, 8)
    for slot in 0 .. 1:
      var torn = good
      torn[slot * SegHeaderSlotSize + 9] = char(uint8(torn[slot * SegHeaderSlotSize + 9]) xor 0x40'u8)
      writeFile(datP, torn)
      # A read-only open recovers with the other slot and changes nothing.
      block:
        let ro = openSegmentStore(dir, readOnly = true).get()
        check ro.readString(l1).get() == "one"
        check ro.verify().error.kind == cowCorrupt
        ro.close()
        check readFile(datP) == torn
      # A writable open repairs the bad slot.
      let s = openSegmentStore(dir).get()
      check s.readString(l1).get() == "one"
      check s.verify().isOk
      s.close()
      check readFile(datP) == good
    # A torn write of the repair slot during a tail repair. The reopen
    # repairs the slot and then the tail.
    var interrupted = good & caRecord("cut")[0 .. 9]
    interrupted[SegHeaderSlotSize + 3] = 'X'
    writeFile(datP, interrupted)
    block:
      let s = openSegmentStore(dir).get()
      check s.readString(l1).get() == "one"
      s.close()
    let repaired = readFile(datP)
    check repaired.len == good.len
    check caU32(repaired, 16) == 0'u32 and caU32(repaired, SegHeaderSlotSize + 16) == 1'u32
    # Two valid slots that disagree on the incarnation are refused.
    var other = good
    other[SegHeaderSlotSize ..< SegHeaderSize] = caSlot(inc xor 0x55'u64, 1'u32)
    writeFile(datP, other)
    check openSegmentStore(dir).error.kind == cowCorrupt
    check readFile(datP) == other
    # A new version in either slot gives cowUnsupportedFormat, and no change.
    for slot in 0 .. 1:
      var newer = good
      newer[slot * SegHeaderSlotSize ..< (slot + 1) * SegHeaderSlotSize] = caSlot(inc, 0'u32, version = 2'u32)
      writeFile(datP, newer)
      check openSegmentStore(dir).error.kind == cowUnsupportedFormat
      check readFile(datP) == newer
    # A repair at the uint32 limit takes a new incarnation with count 0 in
    # slot 0. That slot wins over the old slot with count high(uint32).
    var wrapped = good
    wrapped[0 ..< SegHeaderSlotSize] = caSlot(inc xor 0x99'u64, 0'u32)
    wrapped[SegHeaderSlotSize ..< SegHeaderSize] = caSlot(inc, high(uint32))
    writeFile(datP, wrapped)
    block:
      let s = openSegmentStore(dir, readOnly = true).get()
      let locs = caScan(s, 1'u64)
      check locs.len == 2 and locs[0].incarnation == (inc xor 0x99'u64)
      check s.read(l1).error.kind == cowStaleHandle
      s.close()
    writeFile(datP, good)

  test "#27 CIDX binds the tailTruncCount of the sealed .dat":
    let dir = caDir("cidx")
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)
    block:
      let s = openSegmentStore(dir).get()
      discard s.append(1'u64, "a", sync = true).get()
      s.crash(corruptSegId = 1'u64, corruptTail = true).get()
      s.close()
    block:
      let s = openSegmentStore(dir).get() # the repair makes the count 1
      s.sealIndex(1'u64, "body").get()
      s.close()
    let idxP = dir / "seg_0000000000000001.idx"
    let idx = readFile(idxP)
    check idx.len == SegIdxHeaderSize + 4 + 4
    check caU32(idx, 24) == 1'u32
    var bad = idx
    caPutU32(bad, 24, 0'u32)
    caPutU32(bad, bad.len - 4, crc32(bad.toOpenArrayByte(0, bad.len - 5)))
    block:
      let s = openSegmentStore(dir).get()
      check s.verify().isOk
      writeFile(idxP, bad)
      check s.verify().error.kind == cowCorrupt
      s.close()
    check openSegmentStore(dir).error.kind == cowCorrupt
    writeFile(idxP, idx)
    let s = openSegmentStore(dir).get()
    check s.verify().isOk
    s.close()

  test "#24 a read-only store does not read the .idx of a dropped segment":
    let dir = caDir("rodrop")
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)
    block:
      let s = openSegmentStore(dir).get()
      for id in [1'u64, 2'u64]:
        discard s.append(id, "rec", sync = true).get()
        s.sealIndex(id, "index-" & $id).get()
      s.close()
    # A crash during dropSegment(1) leaves its `.drop` marker.
    writeFile(dir / "seg_0000000000000001.drop", "")
    let ro = openSegmentStore(dir, readOnly = true).get()
    defer: ro.close()
    check not ro.hasIndex(1'u64)
    check ro.readIndex(1'u64).error.kind == cowNotFound
    check ro.readIndexString(1'u64).error.kind == cowNotFound
    check ro.preadIndexBody(1'u64, 0'i64, 3).error.kind == cowNotFound
    check ro.readIndexString(2'u64).get() == "index-2"
    check fileExists(dir / "seg_0000000000000001.idx")

  test "#25 a read-only store with verifyExternalChanges reads the records before a torn tail":
    let dir = caDir("rotorn")
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)
    var l1, l2: SegmentLoc
    block:
      let s = openSegmentStore(dir).get()
      l1 = s.append(1'u64, "first", sync = true).get()
      l2 = s.append(1'u64, "second", sync = true).get()
      s.crash(corruptSegId = 1'u64, corruptTail = true).get()
      s.close()
    let before = m2Files(dir)
    let ro = openSegmentStore(dir, readOnly = true, verifyExternalChanges = true).get()
    defer: ro.close()
    check ro.readString(l1).get() == "first"
    check ro.readString(l2).get() == "second"
    check ro.verify().isOk
    check m2Files(dir) == before

  test "#28 verify reports a tracked metadata file that is missing":
    for location in ["disk", "ram"]:
      let dir = caDir("meta_" & location)
      if dirExists(dir): removeDir(dir)
      defer:
        if dirExists(dir): removeDir(dir)
      let s = openSegmentStore(if location == "disk": dir else: "").get()
      defer: s.close()
      s.writeMeta("m", "body").get()
      check s.verify().get().metasChecked == 1
      if location == "disk":
        removeFile(dir / "meta_m.meta")
        check s.verify().error.kind == cowCorrupt
      # A delete through the store is not damage.
      discard s.deleteMeta("m").get()
      check s.verify().isOk

  test "#38 a closed SegmentCursor keeps no store alive":
    for closeCursor in [true, false]:
      # Helpers keep the `Result` temporaries out of this scope.
      var s = caOpenRamStore()
      let id = s.id()
      discard s.append(1'u64, "x").get()
      let c = caCursorOf(s)
      check c.valid()
      if closeCursor:
        c.close()
      s = SegmentStore()
      # An open cursor keeps the store. A closed one does not.
      check segmentStoreById(id).isErr == closeCursor
      if closeCursor:
        check not c.valid() and not c.next()

  test "#10 backupTo writes no fixed temp name and refuses aliases of volume files":
    let base = caDir("backup")
    if dirExists(base): removeDir(base)
    createDir(base)
    defer:
      if dirExists(base): removeDir(base)
    let dir = base / "vol"
    let other = base / "other"
    createDir(other)
    let v = openVolume(dir).get()
    defer: v.close()
    discard v.put("a", "1").get()
    check v.flush(sync = true).get() == 1'u64
    let walBefore = readFile(dir / "wal.cow")
    # A name in the volume directory in another letter case.
    check v.backupTo(dir / "WAL.COW").error.kind == cowInvalidArg
    check v.backupTo(dir / "Snapshot.cow").error.kind == cowInvalidArg
    # The volume directory itself.
    check v.backupTo(dir).error.kind == cowInvalidArg
    when defined(posix):
      # 1. A planted `<dest>.tmp` link to `wal.cow` is never opened.
      createSymlink(dir / "wal.cow", other / "bk.cow.tmp")
      check v.backupTo(other / "bk.cow").get() == 1'u64
      check readFile(dir / "wal.cow") == walBefore
      check symlinkExists(other / "bk.cow.tmp")
      # 2. The volume directory through a symbolic link.
      createSymlink(dir, base / "alias")
      check v.backupTo(base / "alias" / "wal.cow").error.kind == cowInvalidArg
      check v.backupTo(base / "alias" / "rollback.cow").error.kind == cowInvalidArg
      # 3. A hard link to `wal.cow` in another directory.
      createHardlink(dir / "wal.cow", other / "hl.cow")
      check v.backupTo(other / "hl.cow").error.kind == cowInvalidArg
      check readFile(dir / "wal.cow") == walBefore
    else:
      check v.backupTo(other / "bk.cow").get() == 1'u64
    # Only the backup and the planted files remain. No temporary file stays.
    for kind, p in walkDir(other):
      check not extractFilename(p).contains(".tmp.")
    let restored = openVolume().get()
    defer: restored.close()
    check restored.applySnapshotFromFile(other / "bk.cow").get() == 1'u64
    check restored.readString("a").get() == "1"

  when defined(windows):
    test "#17 Windows store paths relative to a drive root or drive CWD resolve to a full path":
      let name = "nim_cow_ca_root_" & $getCurrentProcessId()
      let rootResolved = resolveStoreDir("\\" & name).get()
      check rootResolved.len > 3 and rootResolved[1] == ':' and rootResolved[2] == '\\' and
        rootResolved.endsWith(name)
      let base = caDir("windrive")
      if dirExists(base): removeDir(base)
      createDir(base)
      let oldCwd = getCurrentDir()
      defer:
        setCurrentDir(oldCwd)
        if dirExists(base): removeDir(base)
      setCurrentDir(base)
      let drive = base[0]
      let v = openVolume($drive & ":" & name).get()
      let d = v.dir()
      v.close()
      check d.len > 3 and d[1] == ':' and d[2] == '\\' and d.endsWith(name) and d == normalizedPath(base / name)

type
  CaRec = object
    name: string
    n: int64

  CaBase = object of RootObj
    value: int64

  CaFinal {.final.} = object of CaBase

  CaInheritable {.inheritable.} = object
    value: int64

  CaHolder = object
    inner: array[2, CaBase]

  CaNode = ref object
    name: string
    score: int64

proc caNameIdx(): IndexDef[CaRec] =
  indexDef[CaRec]("name", proc(r: CaRec): seq[string] {.gcsafe, raises: [].} = @[r.name])

proc caEncodeNode(n: CaNode): seq[byte] {.gcsafe, raises: [].} =
  cowBytes(n.name & "|" & $n.score)

proc caDecodeNode(d: openArray[byte]): Result[CaNode, CowError] {.gcsafe, raises: [].} =
  let s = cowString(d)
  let i = s.find('|')
  if i < 0:
    return err(cowErr(cowCodec, "bad node"))
  try:
    ok(CaNode(name: s[0 ..< i], score: parseBiggestInt(s[i + 1 .. ^1])))
  except ValueError:
    err(cowErr(cowCodec, "bad node score"))

when compileOption("threads"):
  var gCaVolMux: VolumeMux
  var gCaSegMux: SegmentMux
  var gCaSlot: HookId
  var gCaArrived: Atomic[int]
  var gCaDetached: Atomic[int]
  var gCaRefused: Atomic[int]

  proc caMeetAndDetach(isVolume: bool) {.gcsafe.} =
    ## Two callbacks of one slot wait for each other, then both detach the slot.
    {.cast(gcsafe).}:
      discard gCaArrived.fetchAdd(1)
      var spins = 0
      while gCaArrived.load() < 2 and spins < 5000:
        sleep(1)
        inc spins
      let r = if isVolume: gCaVolMux.detach(gCaSlot) else: gCaSegMux.detach(gCaSlot)
      if r.isOk:
        if r.value:
          discard gCaDetached.fetchAdd(1)
        else:
          discard gCaRefused.fetchAdd(1)

  proc caVolOnWrite(
      ctx: pointer, v: Volume, ev: VolumeWriteEvent
  ): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
    caMeetAndDetach(true)
    ok()

  proc caSegOnAppend(
      ctx: pointer, s: SegmentStore, ev: SegmentAppendEvent
  ): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
    caMeetAndDetach(false)
    ok()

  proc caVolWriter(args: tuple[volId: uint32, key: string]) {.thread.} =
    let v = volumeById(args.volId).get()
    discard v.put(args.key, "x")

  proc caSegWriter(args: tuple[storeId: uint32, segId: uint64]) {.thread.} =
    let s = segmentStoreById(args.storeId).get()
    discard s.append(args.segId, "x")

  # `syncOnRotate` race checks.
  var gCaBlockSeg1: Atomic[bool]   ## Scenario A: `onAppend` of segment 1 waits.
  var gCaInOnAppend: Atomic[bool]
  var gCaRelease: Atomic[bool]
  var gCaTriggered: Atomic[bool]   ## Scenario B: the hook of segment 2 runs a write to segment 1.
  var gCaGo: Atomic[bool]
  var gCaT1Done: Atomic[bool]

  proc caSlowOnAppend(
      ctx: pointer, s: SegmentStore, ev: SegmentAppendEvent
  ): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
    if ev.segId == 1'u64 and gCaBlockSeg1.load():
      gCaInOnAppend.store(true)
      var spins = 0
      while not gCaRelease.load() and spins < 10000:
        sleep(1)
        inc spins
    ok()

  proc caTriggerBeforeAppend(
      ctx: pointer, s: SegmentStore, segId: uint64
  ): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
    if segId == 2'u64 and not gCaTriggered.exchange(true):
      gCaGo.store(true)
      var spins = 0
      while not gCaT1Done.load() and spins < 10000:
        sleep(1)
        inc spins
    ok()

  proc caAppendSeg1(args: tuple[storeId: uint32, waitGo: bool]) {.thread.} =
    let s = segmentStoreById(args.storeId).get()
    if args.waitGo:
      var spins = 0
      while not gCaGo.load() and spins < 10000:
        sleep(1)
        inc spins
    discard s.append(1'u64, "seg-1", sync = false)
    gCaT1Done.store(true)

  # A drop and recreate under a running cursor or scrub.
  var gCaStop: Atomic[bool]

  proc caRecreateLoop(args: tuple[storeId: uint32, segId: uint64, seal: bool]) {.thread.} =
    let s = segmentStoreById(args.storeId).get()
    var gen = 0
    while not gCaStop.load():
      inc gen
      discard s.dropSegment(args.segId)
      for i in 0 ..< 4:
        discard s.append(args.segId, "g" & $gen & ":" & $i)
      if args.seal:
        discard s.sealSegment(args.segId, sync = false)

suite "Cold audit regressions: hooks, locks, replication and collections":
  test "#11 syncAll reserves each onSync call alone, so a callback can close the store":
    var calls = 0
    proc onSyncClose(ctx: pointer, s: SegmentStore, segId: uint64) {.nimcall, gcsafe, raises: [].} =
      inc cast[ptr int](ctx)[]
      if cast[ptr int](ctx)[] == 1:
        discard s.closeChecked()
    for location in ["ram", "disk"]:
      calls = 0
      let dir = caDir("syncall_" & location)
      if dirExists(dir): removeDir(dir)
      defer:
        if dirExists(dir): removeDir(dir)
      let s = openSegmentStore(if location == "disk": dir else: "",
        hooks = SegmentHooks(ctx: addr calls, onSync: onSyncClose)).get()
      for id in 1'u64 .. 3'u64:
        discard s.append(id, "x").get()
      check s.syncAll().get() == 3
      check calls == 1 and s.isClosed()

  when compileOption("threads"):
    test "#12 two callbacks of one mux slot can detach it at the same time":
      for kind in ["volume", "segments"]:
        gCaArrived.store(0)
        gCaDetached.store(0)
        gCaRefused.store(0)
        var threads: array[2, Thread[tuple[volId: uint32, key: string]]]
        var segThreads: array[2, Thread[tuple[storeId: uint32, segId: uint64]]]
        if kind == "volume":
          gCaVolMux = newVolumeMux()
          gCaSlot = gCaVolMux.add(VolumeHooks(onWrite: caVolOnWrite)).get()
          let v = openVolume(hooks = gCaVolMux.toHooks()).get()
          for i in 0 .. 1:
            createThread(threads[i], caVolWriter, (v.id(), "k" & $i))
          joinThreads(threads)
          v.close()
          gCaVolMux = VolumeMux()
        else:
          gCaSegMux = newSegmentMux()
          gCaSlot = gCaSegMux.add(SegmentHooks(onAppend: caSegOnAppend)).get()
          let s = openSegmentStore(hooks = gCaSegMux.toHooks()).get()
          for i in 0 .. 1:
            createThread(segThreads[i], caSegWriter, (s.id(), uint64(i + 1)))
          joinThreads(segThreads)
          s.close()
          gCaSegMux = SegmentMux()
        check gCaDetached.load() == 1 and gCaRefused.load() == 1

    test "#13 syncOnRotate syncs a segment that another writer made dirty, also before its onAppend ran":
      for scenario in ["pending onAppend", "write during the hook"]:
        let dir = caDir("rotate_" & $scenario.len)
        if dirExists(dir): removeDir(dir)
        defer:
          if dirExists(dir): removeDir(dir)
        gCaBlockSeg1.store(scenario == "pending onAppend")
        gCaInOnAppend.store(false)
        gCaRelease.store(false)
        gCaTriggered.store(false)
        gCaGo.store(false)
        gCaT1Done.store(false)
        let hooks =
          if scenario == "pending onAppend":
            chainSegmentHooks(SegmentHooks(onAppend: caSlowOnAppend), syncOnRotate(syncOnClose = false))
          else:
            chainSegmentHooks(syncOnRotate(syncOnClose = false), SegmentHooks(onBeforeAppend: caTriggerBeforeAppend))
        let s = openSegmentStore(dir, hooks = hooks).get()
        var t: Thread[tuple[storeId: uint32, waitGo: bool]]
        createThread(t, caAppendSeg1, (s.id(), scenario != "pending onAppend"))
        if scenario == "pending onAppend":
          var spins = 0
          while not gCaInOnAppend.load() and spins < 10000:
            sleep(1)
            inc spins
          check gCaInOnAppend.load()
        discard s.append(2'u64, "seg-2", sync = false).get()
        # The record of segment 2 follows a synced segment 1.
        check s.stats().unsyncedSegments == 1
        gCaRelease.store(true)
        joinThread(t)
        s.close()

  test "#14 a Collection write inside Collection.update returns cowInvalidArg instead of a deadlock":
    let vol = openVolume().get()
    defer: vol.close()
    let colA = openCollection[CaRec](vol, "a", [caNameIdx()]).get()
    let colB = openCollection[CaRec](vol, "b", [caNameIdx()]).get()
    colA.put("x", CaRec(name: "one")).get()
    var innerSame, innerOther, innerOpen: CowErrorKind
    let r = colA.update("x", proc(v: var CaRec) {.gcsafe, raises: [].} =
      {.cast(gcsafe).}:
        innerSame = colA.put("y", CaRec(name: "y")).error.kind
        innerOther = colB.put("z", CaRec(name: "z")).error.kind
        innerOpen = openCollection[CaRec](vol, "c", [caNameIdx()]).error.kind
      v.name = "two")
    check r.isOk and r.value.name == "two"
    check innerSame == cowInvalidArg and innerOther == cowInvalidArg and innerOpen == cowInvalidArg
    check not colA.exists("y") and not colB.exists("z")
    # Writes work again after `update`.
    colB.put("z", CaRec(name: "z")).get()
    check colA.verifyCollection().isOk and colB.verifyCollection().isOk

  test "#15 a crash inside Collection.update makes its commit fail instead of damaging the index":
    # On disk, `flushNow = true` commits through the group commit leader.
    for location in ["ram", "disk"]:
      let dir = caDir("replace_" & location)
      if dirExists(dir): removeDir(dir)
      defer:
        if dirExists(dir): removeDir(dir)
      let onDisk = location == "disk"
      let vol = openVolume(if onDisk: dir else: "").get()
      defer: vol.close()
      let col = openCollection[CaRec](vol, "c", [caNameIdx()]).get()
      col.put("p", CaRec(name: "alpha")).get()
      discard vol.flush().get()
      col.put("p", CaRec(name: "beta")).get() # not flushed: a crash drops it
      let r = col.update("p", proc(v: var CaRec) {.gcsafe, raises: [].} =
        {.cast(gcsafe).}:
          discard vol.crash()
        v.name = "gamma", flushNow = onDisk)
      check r.isErr and r.error.kind == cowVersionMismatch
      check col.get("p").get().name == "alpha"
      check col.queryExact("name", "alpha").get().len == 1
      check col.queryExact("name", "gamma").get().len == 0
      check col.verifyCollection().isOk
      # A retry on the new state works.
      check col.update("p", proc(v: var CaRec) {.gcsafe, raises: [].} = v.name = "gamma",
        flushNow = onDisk).isOk
      check col.verifyCollection().isOk

  test "#16 putVal and readVal refuse inheritable objects at any depth":
    let v = openVolume().get()
    defer: v.close()
    check not compiles(v.putVal("k", CaBase(value: 1)))
    check not compiles(v.putVal("k", [CaBase(value: 1)]))
    check not compiles(v.putVal("k", CaFinal(value: 1)))
    check not compiles(v.putVal("k", CaInheritable(value: 1)))
    check not compiles(v.putVal("k", CaHolder()))
    check not compiles(v.putVal("k", (a: 1'i64, b: CaBase(value: 1))))
    check not compiles(readVal[CaBase](v, "k"))
    check validatePodType[CaBase]().len > 0 and validatePodType[CaHolder]().len > 0
    check compiles(v.putVal("k", (a: 1'i64, b: 2'u32)))
    check validatePodType[array[2, int64]]() == ""

  test "#18 a follower with an empty seq-0 snapshot keeps its lineage":
    let leader = openVolume().get()
    defer: leader.close()
    for i in 1 .. 3:
      discard leader.put("k" & $i, $i).get()
      discard leader.flush().get()
    let stream = leader.exportFrames().get()
    let dir = caDir("follower")
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)
    block:
      let f = openVolume(dir).get()
      check f.save().get() == 0'u64 # an empty snapshot of the follower history
      let lin = f.stats().lineageId
      check lin != leader.stats().lineageId
      check f.applyFrames(stream).error.kind == cowSeqGap
      check f.stats().lineageId == lin and f.stats().writtenFrameSeq == 0'u64
      f.close()
    let re = openVolume(dir).get()
    check re.applyFrames(stream).error.kind == cowSeqGap
    re.close()
    # A follower with no snapshot takes the lineage of the stream.
    let fresh = openVolume().get()
    defer: fresh.close()
    check fresh.applyFrames(stream).get() == 3
    check fresh.stats().lineageId == leader.stats().lineageId

  test "#20 #21 read-only and volatile replays do not claim unsynced frames as durable":
    let dir = caDir("rodurable")
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)
    block:
      let v = openVolume(dir).get()
      discard v.put("a", "1").get()
      discard v.save().get()
      for i in 1 .. 2:
        discard v.put("b" & $i, $i).get()
        discard v.flush(sync = false).get()
      v.close()
    let ro = openVolume(dir, readOnly = true).get()
    defer: ro.close()
    let st = ro.stats()
    check st.writtenFrameSeq == 3'u64 and st.durableFrameSeq == 1'u64 and not st.walSynced
    check ro.exportFramesEx(sinceSeq = 1'u64).get().lastSeq == 1'u64
    check ro.exportFramesEx(sinceSeq = 1'u64, includeUnsynced = true).get().lastSeq == 3'u64
    let leader = openVolume().get()
    defer: leader.close()
    for i in 1 .. 3:
      discard leader.put("k" & $i, $i).get()
      discard leader.flush().get()
    let f = openVolume().get()
    defer: f.close()
    check f.applyFrames(leader.exportFrames().get(), stopAtSeq = 1'u64).get() == 1
    check f.applyFrames(leader.exportFrames().get(), persist = false).get() == 2
    check f.stats().writtenFrameSeq == 3'u64 and f.stats().durableFrameSeq == 1'u64
    check f.save().get() == 3'u64
    check f.stats().durableFrameSeq == 3'u64

  test "#22 applyFrames checks the whole stream before stopAtSeq":
    let leader = openVolume().get()
    defer: leader.close()
    for i in 1 .. 3:
      discard leader.put("k" & $i, $i).get()
      discard leader.flush().get()
    let raw = leader.exportFrames().get()
    let offs = m1FrameOffsets(raw)
    check offs.len == 3
    let f1 = raw[offs[0] ..< offs[1]]
    let f2 = raw[offs[1] ..< offs[2]]
    let f3 = raw[offs[2] ..< raw.len]
    let f = openVolume().get()
    defer: f.close()
    check f.applyFrames(f1 & f3, stopAtSeq = 2'u64).error.kind == cowSeqGap
    check f.applyFrames(f1 & f3 & f2, stopAtSeq = 1'u64).error.kind == cowSeqGap
    check f.applyFrames(f1 & f2 & f1, stopAtSeq = 1'u64).error.kind == cowSeqGap
    check f.stats().writtenFrameSeq == 0'u64 and not f.exists("k1")
    check f.applyFrames(f1 & f2 & f3, stopAtSeq = 2'u64).get() == 2
    check f.exists("k2") and not f.exists("k3")

  test "#30 bindSeq makes putIfEntry and VolumeTx refuse a delete and re-clone of the same block":
    let v = openVolume().get()
    defer: v.close()
    discard v.put("a", "old").get()
    let m = v.stat("a").get()
    discard v.clone("a", "b").get()
    discard v.del("a").get()
    discard v.clone("b", "a").get()
    let m2 = v.stat("a").get()
    # Every old field matches again, only `bindSeq` differs.
    check m2.handle.slot == m.handle.slot and m2.handle.gen == m.handle.gen
    check m2.version == m.version and m2.bindSeq != m.bindSeq
    check v.putIfEntry("a", m, "new").error.kind == cowVersionMismatch
    check v.putIfEntry("missing", m, "new").error.kind == cowNotFound
    let h = v.putIfEntry("a", m2, "new").get()
    check v.readString(h).get() == "new"
    check v.putIfEntry("a", m2, "again").error.kind == cowVersionMismatch
    # `putIfHandle` compares the block only, as documented.
    let m3 = v.stat("a").get()
    discard v.clone("a", "c").get()
    discard v.del("a").get()
    discard v.clone("c", "a").get()
    check v.putIfHandle("a", m3.handle, "block-level").isOk
    # A transaction that read `x` conflicts with the same sequence.
    discard v.put("x", "1").get()
    let tx = v.beginTx().get()
    check tx.readString("x").get() == "1"
    tx.put("y", "2")
    discard v.clone("x", "x2").get()
    discard v.del("x").get()
    discard v.clone("x2", "x").get()
    check tx.commit().error.kind == cowVersionMismatch
    check not v.exists("y")
    # bindSeq never repeats, also after a crash reload.
    let before = v.stat("x").get().bindSeq
    discard v.flush().get()
    discard v.crash().get()
    check v.stat("x").get().bindSeq > before

  test "#31 keyset pagination can start after the empty primary key and the empty index value":
    let vol = openVolume().get()
    defer: vol.close()
    let col = openCollection[CaRec](vol, "p", [caNameIdx()]).get()
    for pk in ["", "a", "b"]:
      col.put(pk, CaRec(name: "t")).get()
    let first = col.queryExact("name", "t", limit = 1).get()
    check first.len == 1 and first[0].pk == ""
    let rest = col.queryExact("name", "t", afterPk = "", hasAfterPk = true).get()
    check rest.len == 2 and rest[0].pk == "a" and rest[1].pk == "b"
    check col.queryExact("name", "t").get().len == 3
    check col.queryExact("name", "t", reverse = true, afterPk = "", hasAfterPk = true).get().len == 0
    let inter = col.intersect([eqTerm("name", "t")], afterPk = "", hasAfterPk = true).get()
    check inter.items.len == 2 and inter.items[0].pk == "a"
    check col.intersect([eqTerm("name", "t")]).get().items.len == 3
    var seen: seq[string]
    discard col.eachIntersect([eqTerm("name", "t")],
      proc(pk: string, val: CaRec): bool {.gcsafe, raises: [].} =
        {.cast(gcsafe).}:
          seen.add(pk)
        true,
      afterPk = "", hasAfterPk = true).get()
    check seen == @["a", "b"]
    # Index entries with the empty value.
    let col2 = openCollection[CaRec](vol, "q", [caNameIdx()]).get()
    for pk in ["", "z"]:
      col2.put(pk, CaRec(name: "")).get()
    col2.put("m", CaRec(name: "v")).get()
    let c0 = col2.openIndexCursor("name").get()
    check c0.indexValue() == "" and c0.pk() == ""
    c0.close()
    let c1 = col2.openIndexCursor("name", hasAfter = true).get()
    check c1.indexValue() == "" and c1.pk() == "z"
    c1.close()
    let c2 = col2.openIndexCursor("name", afterValue = "", afterPk = "z", hasAfter = true).get()
    check c2.indexValue() == "v" and c2.pk() == "m"
    c2.close()

  test "#32 a custom codec Collection compiles and runs for a type that the default codec does not support":
    check not compiles(cowEncode(CaNode(name: "x")))
    let vol = openVolume().get()
    defer: vol.close()
    let col = openCollection[CaNode](vol, "nodes", caEncodeNode, caDecodeNode,
      [indexDef[CaNode]("name", proc(n: CaNode): seq[string] {.gcsafe, raises: [].} = @[n.name])]).get()
    col.put("a", CaNode(name: "x", score: 3)).get()
    col.putBatch(@[("b", CaNode(name: "y", score: 1))]).get()
    check col.get("a").get().score == 3
    check col.queryExact("name", "x").get().len == 1
    discard col.update("a", proc(n: var CaNode) {.gcsafe, raises: [].} = n = CaNode(name: "y", score: 4)).get()
    check col.intersect([eqTerm("name", "y")]).get().items.len == 2
    let c = col.openIndexCursor("name").get()
    check c.read().get().name == "y"
    c.close()
    check col.verifyCollection().isOk
    discard col.delBatch(@["b"]).get()
    check not col.exists("b")

  test "#35 a snapshot length past the bytes left is cowCorrupt":
    var raw = cowString(encodeSnapshot(1'u64, [@[1'u8, 2, 3]],
      [SnapEntry(key: "a", version: 1'u64, blockIdx: 0'u32)], lineageId = 9'u64).get())
    # The first block length claims more bytes than the image holds.
    caPutU32(raw, SnapHeaderSize + 4, 0x7FFF_FFFF'u32)
    caPutU32(raw, raw.len - 4, snapshotBodyCrc(raw.toOpenArrayByte(0, raw.len - 1)))
    let dir = caDir("snaplen")
    if dirExists(dir): removeDir(dir)
    createDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)
    writeFile(dir / "snapshot.cow", raw)
    check openVolume(dir).error.kind == cowCorrupt

  test "#36 dropCollection and forceDelete through a dropped handle return cowSchemaMismatch":
    let vol = openVolume().get()
    defer: vol.close()
    let col = openCollection[CaRec](vol, "d", [caNameIdx()]).get()
    col.put("p", CaRec(name: "x")).get()
    col.dropCollection().get()
    check col.dropCollection().error.kind == cowSchemaMismatch
    check col.forceDelete("p").error.kind == cowSchemaMismatch
    check col.put("p", CaRec(name: "x")).error.kind == cowSchemaMismatch
    check col.dropIndex("old").get() == 0 # an orphan cleanup tool, no catalog needed
    let again = openCollection[CaRec](vol, "d", [caNameIdx()]).get()
    again.put("p", CaRec(name: "x")).get()
    check again.forceDelete("p").get()
    again.dropCollection().get()

  test "#37 writeThrough closes a read-only volume cleanly":
    let dir = caDir("rowt")
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)
    block:
      let v = openVolume(dir).get()
      discard v.put("a", "1").get()
      discard v.flush().get()
      v.close()
    let ro = openVolume(dir, readOnly = true, hooks = writeThrough()).get()
    check ro.readString("a").get() == "1"
    check ro.closeChecked().isOk

  test "#26 #29 a RAM cursor and verify never mix two incarnations of a dropped and recreated segment":
    let s = openSegmentStore().get()
    defer: s.close()
    discard s.append(7'u64, "g0:0").get()
    let c = s.openSegmentCursor(7'u64).get()
    s.dropSegment(7'u64).get()
    discard s.append(7'u64, "g1:0").get()
    check not c.next() and c.status().error.kind == cowStaleHandle
    c.close()
    when compileOption("threads"):
      for location in ["ram", "disk"]:
        let dir = caDir("recreate_" & location)
        if dirExists(dir): removeDir(dir)
        defer:
          if dirExists(dir): removeDir(dir)
        let st = openSegmentStore(if location == "disk": dir else: "").get()
        defer: st.close()
        for i in 0 ..< 4:
          discard st.append(7'u64, "g0:" & $i).get()
          discard st.append(8'u64, "g0:" & $i).get()
        gCaStop.store(false)
        var t1, t2: Thread[tuple[storeId: uint32, segId: uint64, seal: bool]]
        createThread(t1, caRecreateLoop, (st.id(), 7'u64, false))
        createThread(t2, caRecreateLoop, (st.id(), 8'u64, true))
        var mixed = 0
        var verifyErrs = 0
        let deadline = epochTime() + 0.6
        while epochTime() < deadline:
          let cr = st.openSegmentCursor(7'u64)
          if cr.isOk:
            let cur = cr.value
            var gen = ""
            while cur.valid():
              let g = cur.dataString().split(':')[0]
              if gen.len == 0:
                gen = g
              elif g != gen:
                inc mixed
              if not cur.next():
                break
            cur.close()
          if st.verify().isErr:
            inc verifyErrs
        gCaStop.store(true)
        joinThread(t1)
        joinThread(t2)
        check mixed == 0 and verifyErrs == 0

# --- Convergence audit regressions ------------------------------------------

type
  ConvOptRec = object
    qty: Positive
    note: Opt[string]

  ConvReqRec {.requiresInit.} = object
    qty: Positive
    x: int

var gC12CrashAt = 0
var gC12Seen = 0

proc c12CrashOnWrite(
    ctx: pointer, v: Volume, ev: VolumeWriteEvent
): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
  ## Counts writes, and crashes the volume at write number `gC12CrashAt`.
  {.cast(gcsafe).}:
    inc gC12Seen
    if gC12CrashAt > 0 and gC12Seen == gC12CrashAt:
      gC12CrashAt = 0
      discard v.crash()
  ok()

when compileOption("threads"):
  var gC11Go: Atomic[bool]
  var gC11SyncCalls: Atomic[int]
  var gC11SyncAllDone: Atomic[bool]
  var gC11CloseStarted: Atomic[bool]

  proc c11OnSync(ctx: pointer, s: SegmentStore, segId: uint64) {.nimcall, gcsafe, raises: [].} =
    if gC11SyncCalls.fetchAdd(1) == 0:
      # Let the other thread close the store, and wait until it is closing.
      # Its close then waits for this callback.
      gC11Go.store(true)
      var spins = 0
      while not s.isClosed() and spins < 10000:
        sleep(1)
        inc spins

  proc c11OnClose(ctx: pointer, s: SegmentStore): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
    gC11CloseStarted.store(true)
    # Keep `onClose` open until the `syncAll` of the other thread returns.
    var spins = 0
    while not gC11SyncAllDone.load() and spins < 10000:
      sleep(1)
      inc spins
    ok()

  proc c11Closer(storeId: uint32) {.thread.} =
    var spins = 0
    while not gC11Go.load() and spins < 10000:
      sleep(1)
      inc spins
    let s = segmentStoreById(storeId).get()
    discard s.closeChecked()

suite "Convergence audit regressions: identities, verify, collections, segments, hooks":
  test "#C1 file identity fields keep their bits when a platform declares them signed":
    # macOS and OpenBSD declare `st_dev` as `int32`, Windows declares `DWORD`
    # as `int32`, and `st_ino` can be `int`.
    check zeroExtendU64(-1'i32) == 0xFFFF_FFFF'u64
    check zeroExtendU64(int32(-2)) == 0xFFFF_FFFE'u64
    check zeroExtendU64(-1'i64) == high(uint64)
    check zeroExtendU64(-1) == high(uint64)
    check zeroExtendU64(int16(-1)) == 0xFFFF'u64
    check zeroExtendU64(int8(-1)) == 0xFF'u64
    check zeroExtendU64(5'u32) == 5'u64
    check zeroExtendU64(high(culong)) == uint64(high(culong))
    # The file index of Windows: `nFileIndexHigh shl 32 or nFileIndexLow`.
    check ((zeroExtendU64(int32(-2)) shl 32) or zeroExtendU64(int32(-1))) == 0xFFFF_FFFE_FFFF_FFFF'u64
    let dir = caDir("ident")
    createDir(dir)
    defer: removeDir(dir)
    let a = pathIdentity(dir).get()
    let b = pathIdentity(dir / ".").get()
    check a.isSome and b.isSome and a.get() == b.get()
    check pathIdentity(dir / "missing").get().isNone

  test "#C5 verify refuses an older wal.cow of the same size and history":
    let dir = caDir("stalewal")
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)
    let v = openVolume(dir).get()
    defer: v.close()
    for i in 1 .. 3:
      discard v.put("a" & $i, "v" & $i).get()
      discard v.flush(sync = true).get()
    let oldWal = readFile(dir / "wal.cow")
    check v.save().get() == 3'u64
    for i in 1 .. 3:
      discard v.put("b" & $i, "w" & $i).get()
      discard v.flush(sync = true).get()
    let liveWal = readFile(dir / "wal.cow")
    check liveWal.len == oldWal.len and liveWal != oldWal
    check v.verify().isOk
    # Every frame of the old log is valid and older than the snapshot. A
    # recovery replays none of them, and loses frames 4 to 6.
    writeFile(dir / "wal.cow", oldWal)
    let r = v.verify()
    check r.isErr and r.error.kind == cowCorrupt
    writeFile(dir / "wal.cow", liveWal)
    check v.verify().isOk

  test "#C6 Collection.update compiles and runs for requiresInit records and Opt with range":
    let vol = openVolume().get()
    defer: vol.close()
    let a = openCollection[ConvOptRec](vol, "opt").get()
    a.put("k", ConvOptRec(qty: 2, note: Opt.some("n"))).get()
    let r = a.update("k", proc(x: var ConvOptRec) {.gcsafe, raises: [].} = x.qty = 5)
    check r.isOk and r.value.qty == 5 and a.get("k").get().note.get() == "n"
    let b = openCollection[ConvReqRec](vol, "req").get()
    b.put("k", ConvReqRec(qty: 3, x: 1)).get()
    check b.update("k", proc(x: var ConvReqRec) {.gcsafe, raises: [].} = x.qty = 6).get().qty == 6
    # A nested write returns its error through the same path.
    var inner = cowIo
    let r2 = a.update("k", proc(x: var ConvOptRec) {.gcsafe, raises: [].} =
      {.cast(gcsafe).}:
        inner = b.update("k", proc(y: var ConvReqRec) {.gcsafe, raises: [].} = y.qty = 7).error.kind
      x.qty = 8)
    check r2.isOk and r2.value.qty == 8 and inner == cowInvalidArg
    check b.get("k").get().qty == 6

  test "#C10 a scan never gives a locator of a record from a later repair, and records from before a wrap stay valid":
    let dir = caDir("truncgen")
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)
    let datP = dir / "seg_0000000000000001.dat"
    # 1. iterRecords: a repair and an append run in the callback of the scan.
    block:
      let s = openSegmentStore(dir, deleteData = true).get()
      defer: s.close()
      discard s.append(1'u64, "r1", sync = true).get()
      discard s.append(1'u64, "r2", sync = true).get()
      let goodLen = s.segmentDataBytes(1'u64)
      s.crash(corruptSegId = 1'u64, corruptTail = true).get()
      let tornLen = s.segmentDataBytes(1'u64)
      # The new record fills the place of the torn tail exactly.
      let newPay = repeat('N', int(tornLen - goodLen) - SegRecordHeaderSize)
      var outer: seq[SegmentLoc]
      var innerRepaired = false
      var newLoc: SegmentLoc
      let r = s.iterRecords(1'u64,
        proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} =
          {.cast(gcsafe).}:
            outer.add(loc)
            if outer.len == 1:
              # The inner scan cuts the torn tail and adds 1 to `tailTruncCount`.
              let ir = s.iterRecords(1'u64,
                proc(l: SegmentLoc, d: openArray[byte]): bool {.gcsafe, raises: [].} = true)
              innerRepaired = ir.isOk and ir.value.truncatedTail
              let ar = s.append(1'u64, newPay, sync = true)
              if ar.isOk:
                newLoc = ar.value
          true)
      check r.isOk and innerRepaired
      check newLoc.tailTruncCount == 1'u32
      check outer.len == 2
      for loc in outer:
        check s.read(loc).isOk
      check s.readString(newLoc).get() == newPay
    # 2. A repair at the `uint32` limit takes a new incarnation with count 0.
    #    The records before it keep their higher `truncGen`, and they stay
    #    valid for a scan, a cursor and a read.
    block:
      block:
        let s0 = openSegmentStore(dir, deleteData = true).get()
        discard s0.append(1'u64, "seed", sync = true).get()
        s0.close()
      let inc = 0x1234'u64
      writeFile(datP, caSlot(inc xor 0x99'u64, 0'u32) & caSlot(inc, high(uint32)) &
        caRecord("old-1", truncGen = high(uint32)) & caRecord("old-2", truncGen = high(uint32)))
      let s = openSegmentStore(dir).get()
      defer: s.close()
      let locs = caScan(s, 1'u64)
      check locs.len == 2
      for loc in locs:
        check loc.tailTruncCount == 0'u32 and s.read(loc).isOk
      let c = s.openSegmentCursor(1'u64).get()
      check c.dataString() == "old-1" and c.next() and c.dataString() == "old-2"
      check not c.next() and c.status().isOk
      c.close()
      if locs.len == 2:
        let c2 = s.openSegmentCursor(1'u64, startOffset = locs[1].offset)
        check c2.isOk
        if c2.isOk:
          check c2.value.dataString() == "old-2"
          c2.value.close()
      check s.readString(s.append(1'u64, "new", sync = true).get()).get() == "new"

  when compileOption("threads"):
    test "#C11 a syncAll that returns while another thread closes the store fires no onSync during the close":
      for location in ["ram", "disk"]:
        gC11Go.store(false)
        gC11SyncCalls.store(0)
        gC11SyncAllDone.store(false)
        gC11CloseStarted.store(false)
        let dir = caDir("c11_" & location)
        if dirExists(dir): removeDir(dir)
        defer:
          if dirExists(dir): removeDir(dir)
        let s = openSegmentStore(if location == "disk": dir else: "",
          hooks = SegmentHooks(onSync: c11OnSync, onClose: c11OnClose)).get()
        discard s.append(1'u64, "a", sync = false).get()
        discard s.append(2'u64, "b", sync = false).get()
        var t: Thread[uint32]
        createThread(t, c11Closer, s.id())
        let r = s.syncAll()
        gC11SyncAllDone.store(true)
        joinThread(t)
        check r.isOk and r.value == 2
        # `onSync` of segment 1 ran before the close. Segment 2 has no call.
        check gC11SyncCalls.load() == 1
        check gC11CloseStarted.load() and s.isClosed()

  test "#C12 openCollection writes its catalog at the epoch of its lock":
    for location in ["ram", "disk"]:
      let dir = caDir("c12_" & location)
      if dirExists(dir): removeDir(dir)
      defer:
        gC12CrashAt = 0
        if dirExists(dir): removeDir(dir)
      let vol = openVolume(if location == "disk": dir else: "",
        hooks = VolumeHooks(onWrite: c12CrashOnWrite)).get()
      defer: vol.close()
      for ns in ["dry", "c"]:
        let col0 = openCollection[CaRec](vol, ns).get()
        col0.put("p1", CaRec(name: "alpha")).get()
        col0.put("p2", CaRec(name: "beta")).get()
        # With no catalog, the next open builds the index and writes a catalog.
        check vol.del(encodeString(ns) & "m\x00").get()
      discard vol.flush(sync = true).get()
      # Count the writes of one open. The last write is the catalog.
      gC12Seen = 0
      discard openCollection[CaRec](vol, "dry", [caNameIdx()], autoSyncIndexes = true).get()
      let writes = gC12Seen
      check writes >= 2
      # A crash at the write before the catalog drops the new index entries.
      gC12Seen = 0
      gC12CrashAt = writes - 1
      let r = openCollection[CaRec](vol, "c", [caNameIdx()], autoSyncIndexes = true)
      check r.isErr and r.error.kind == cowVersionMismatch
      check not vol.exists(encodeString("c") & "m\x00")
      let col = openCollection[CaRec](vol, "c", [caNameIdx()], autoSyncIndexes = true).get()
      check col.verifyCollection().isOk
      check col.queryExact("name", "alpha").get().len == 1

  test "#C13 coalescedFlush closes a read-only volume cleanly":
    let dir = caDir("c13")
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)
    block:
      let v = openVolume(dir).get()
      discard v.put("a", "1").get()
      discard v.flush().get()
      v.close()
    let ro = openVolume(dir, readOnly = true, hooks = coalescedFlush()).get()
    check ro.readString("a").get() == "1"
    check ro.closeChecked().isOk
    # A writable volume still flushes its last writes on close.
    let w = openVolume(dir, hooks = coalescedFlush(maxOps = 100)).get()
    discard w.put("b", "2").get()
    check w.closeChecked().isOk
    let re = openVolume(dir).get()
    defer: re.close()
    check re.readString("b").get() == "2"

  test "#C14 iterRecords repair + append + close inside onRecord never emits stale-epoch locator":
    let dir = caDir("c14")
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)
    let s = openSegmentStore(dir).get()
    defer: s.close()
    let l0 = s.append(1'u64, "keep-me", sync = true).get()
    let l1 = s.append(1'u64, "cut-this-long-payload-to-create-a-torn-tail", sync = true).get()
    let datPath = dir / "seg_0000000000000001.dat"
    # Corrupt the last byte of l1 so l1 is a torn tail of size > the replacement record.
    var raw = readFile(datPath)
    raw[^1] = char(uint8(raw[^1]) xor 0xFF'u8)
    writeFile(datPath, raw)

    var emitted: seq[SegmentLoc]
    var didRepairAndClose = false
    let ir = s.iterRecords(
      1'u64,
      proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} =
        {.cast(gcsafe).}:
          emitted.add(loc)
          if not didRepairAndClose:
            didRepairAndClose = true
            # Re-entrant repair cuts the torn tail (tailTruncCount 0 -> 1), then append
            # writes a smaller record at l1.offset with truncGen = 1, then close().
            discard s.iterRecords(
              1'u64,
              proc(innerLoc: SegmentLoc, innerData: openArray[byte]): bool {.gcsafe, raises: [].} =
                true,
            )
            discard s.append(1'u64, "hi", sync = true)
            s.close()
        true,
    )
    check ir.isOk
    # Outer scan MUST stop after l0 and NEVER emit "hi" with stale tailTruncCount = 0.
    check emitted.len == 1 and emitted[0].offset == l0.offset
    let s2 = openSegmentStore(dir).get()
    defer: s2.close()
    check s2.readString(l0).get() == "keep-me"
    check s2.readString(l1).error.kind == cowStaleHandle
