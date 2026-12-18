## Pressure tests for `cow/keyenc`, `BTreeCursor`, `VolumeCursor`, `cow/index`
## (`Collection` + ZigZag intersection), and `cow/zonemap` (Zone Maps + Bloom filters).

import std/[algorithm, os, sequtils, sets, strutils, tables, unittest]
import ../cow

type Prng = object
  state: uint64

func nextU64(r: var Prng): uint64 =
  r.state += 0x9E3779B97F4A7C15'u64
  var z = r.state
  z = (z xor (z shr 30)) * 0xBF58476D1CE4E5B9'u64
  z = (z xor (z shr 27)) * 0x94D049BB133111EB'u64
  z xor (z shr 31)

func nextInt(r: var Prng, n: int): int =
  int(r.nextU64() mod uint64(n))

# --- Test record codec for Collection pressure tests -------------------------

type PeerRec = object
  region: string
  status: string
  score: int64
  lastSeen: int64
  shard: string # empty -> sparse index omits it
  tags: seq[string]

proc encodePeer(p: PeerRec): seq[byte] {.gcsafe, raises: [].} =
  var e = newKeyEncoder(64)
  e.addString(p.region)
  e.addString(p.status)
  e.addI64(p.score)
  e.addI64(p.lastSeen)
  e.addString(p.shard)
  e.addU32(uint32(p.tags.len))
  for t in p.tags:
    e.addString(t)
  cowBytes(e.toKey())

proc decodePeer(data: openArray[byte]): Result[PeerRec, CowError] {.gcsafe, raises: [].} =
  var d = newKeyDecoder(cowString(data))
  let region = d.readString().valueOr: return err(error)
  let status = d.readString().valueOr: return err(error)
  let score = d.readI64().valueOr: return err(error)
  let lastSeen = d.readI64().valueOr: return err(error)
  let shard = d.readString().valueOr: return err(error)
  let tagLen = d.readU32().valueOr: return err(error)
  var tags = newSeqOfCap[string](int(tagLen))
  for _ in 0'u32 ..< tagLen:
    let t = d.readString().valueOr: return err(error)
    tags.add(t)
  ok(PeerRec(
    region: region, status: status, score: score,
    lastSeen: lastSeen, shard: shard, tags: tags,
  ))

proc makePeerIndexes(): seq[IndexDef[PeerRec]] =
  @[
    indexDef[PeerRec](
      "by_region",
      proc(p: PeerRec): seq[string] {.gcsafe, raises: [].} =
        @[p.region],
    ),
    indexDef[PeerRec](
      "by_status",
      proc(p: PeerRec): seq[string] {.gcsafe, raises: [].} =
        @[p.status],
    ),
    indexDef[PeerRec](
      "by_seen",
      proc(p: PeerRec): seq[string] {.gcsafe, raises: [].} =
        @[encodeI64(p.lastSeen)],
    ),
    indexDef[PeerRec](
      "by_region_score_desc",
      proc(p: PeerRec): seq[string] {.gcsafe, raises: [].} =
        var e = newKeyEncoder(24)
        e.addString(p.region)
        e.addDescI64(p.score)
        @[e.toKey()],
    ),
    indexDef[PeerRec](
      "by_shard_sparse",
      proc(p: PeerRec): seq[string] {.gcsafe, raises: [].} =
        if p.shard.len == 0: @[] else: @[p.shard],
    ),
    indexDef[PeerRec](
      "by_tag",
      proc(p: PeerRec): seq[string] {.gcsafe, raises: [].} =
        p.tags,
    ),
  ]

type CatalogFault = object
  armed: bool
  previous: BlockRef

proc failAfterCatalogWrite(
    ctx: pointer, vol: Volume, ev: VolumeWriteEvent
): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
  let fault = cast[ptr CatalogFault](ctx)
  if fault.armed:
    let h = vol.lookup(encodeString("catalog-test") & "m\x00")
    if h.isOk and h.value != fault.previous:
      fault.armed = false
      return err(cowErr(cowIo, "hook failed after catalog write"))
  ok()

suite "nim-cow query stack (keyenc, cursors, secondary indexes, ZigZag, zone maps)":

  test "cleanup after a write hook error keeps newly published indexes":
    for operation in ["rebuild", "all", "migrate", "missing"]:
      var fault: CatalogFault
      let vol = openVolume(hooks = VolumeHooks(
        ctx: addr fault, onWrite: failAfterCatalogWrite
      )).get()
      defer: vol.close()
      var idx = makePeerIndexes()[0]
      let col = openCollection[PeerRec](vol, "catalog-test", [idx]).get()
      col.put("peer", PeerRec(region: "eu")).get()
      let catalog = encodeString("catalog-test") & "m\x00"
      if operation == "missing":
        discard vol.del(catalog).get()
      else:
        fault.previous = vol.lookup(catalog).get()
      discard vol.flush().get()
      fault.armed = true
      case operation
      of "rebuild":
        let r = col.rebuildIndex(idx.name, flushNow = true)
        check r.isErr and r.error.kind == cowIo
      of "all":
        let r = col.rebuildAllIndexes()
        check r.isErr and r.error.kind == cowIo
      else:
        inc idx.version
        let r = openCollection[PeerRec](vol, "catalog-test", [idx], autoSyncIndexes = true)
        check r.isErr and r.error.kind == cowIo
      check not fault.armed
      for recover in [false, true]:
        if recover:
          discard vol.flush().get()
          discard vol.crash().get()
        let active = openCollection[PeerRec](vol, "catalog-test", [idx]).get()
        check active.count().get() == 1
        check active.queryExact(idx.name, "eu").get().mapIt(it.pk) == @["peer"]

  test "1) cow/keyenc strict order isomorphism & round-trip across adversarial binary inputs":
    # Signed int64 / int32 ascending and descending order
    let i64Vals = @[low(int64), low(int64) + 1, -1_000_000'i64, -1'i64, 0'i64, 1'i64, 1_000_000'i64, high(int64) - 1, high(int64)]
    for i in 0 ..< i64Vals.len - 1:
      check encodeI64(i64Vals[i]) < encodeI64(i64Vals[i + 1])
      check encodeDescI64(i64Vals[i]) > encodeDescI64(i64Vals[i + 1])

    let i32Vals = @[low(int32), -42'i32, -1'i32, 0'i32, 1'i32, 42'i32, high(int32)]
    for i in 0 ..< i32Vals.len - 1:
      check encodeI32(i32Vals[i]) < encodeI32(i32Vals[i + 1])

    # IEEE-754 float64 order + -0.0 canonicalization
    let f64Vals = @[-Inf, -1e100, -1.5, -1e-300, 0.0, 1e-300, 1.5, 1e100, Inf]
    for i in 0 ..< f64Vals.len - 1:
      check encodeF64(f64Vals[i]) < encodeF64(f64Vals[i + 1])
    check encodeF64(-0.0) == encodeF64(0.0)

    # Adversarial strings containing NULs, 0x01, 0xFF followed by arbitrary trailing bytes!
    let strs = @[
      "", "\x00", "\x00\x00", "\x00\x01", "\x00\xFF", "\x01", "a",
      "a\x00", "a\x00\x00", "a\x00\x01", "a\x00b", "a\x01", "ab", "\xFF", "\xFF\x00", "\xFF\xFF",
    ]
    let tails = @[0x00'u8, 0x01'u8, 0x7F'u8, 0xFE'u8, 0xFF'u8]
    for a in strs:
      for b in strs:
        for ta in tails:
          for tb in tails:
            var ea = newKeyEncoder()
            ea.addString(a)
            ea.addU8(ta)
            var eb = newKeyEncoder()
            eb.addString(b)
            eb.addU8(tb)
            let expectedLt = (a < b) or (a == b and ta < tb)
            check (ea.toKey() < eb.toKey()) == expectedLt

            # Descending string order check
            var da = newKeyEncoder()
            da.addDescString(a)
            da.addU8(ta)
            var db = newKeyEncoder()
            db.addDescString(b)
            db.addU8(tb)
            let expectedDescLt = (a > b) or (a == b and ta < tb)
            check (da.toKey() < db.toKey()) == expectedDescLt

    # Full composite tuple round-trip decode
    var enc = newKeyEncoder()
    enc.addRaw("ns:")
    enc.addBool(true)
    enc.addU8(0xAB'u8)
    enc.addU16(0x1234'u16)
    enc.addU32(0xDEAD_BEEF'u32)
    enc.addU64(0x0102_0304_0506_0708'u64)
    enc.addDescU64(999'u64)
    enc.addI32(-12345'i32)
    enc.addI64(-9876543210'i64)
    enc.addDescI64(-77'i64)
    enc.addF64(-3.14159265)
    enc.addDescF64(42.5)
    enc.addString("hello\x00world\x00")
    enc.addDescString("rev\x00str")
    enc.addFixed([1'u8, 2'u8, 3'u8, 4'u8])
    let rawKey = enc.toKey()

    var dec = newKeyDecoder(rawKey)
    check dec.skipRaw("ns:").isOk
    check dec.readBool().get() == true
    check dec.readU8().get() == 0xAB'u8
    check dec.readU16().get() == 0x1234'u16
    check dec.readU32().get() == 0xDEAD_BEEF'u32
    check dec.readU64().get() == 0x0102_0304_0506_0708'u64
    check dec.readDescU64().get() == 999'u64
    check dec.readI32().get() == -12345'i32
    check dec.readI64().get() == -9876543210'i64
    check dec.readDescI64().get() == -77'i64
    check dec.readF64().get() == -3.14159265
    check dec.readDescF64().get() == 42.5
    check dec.readString().get() == "hello\x00world\x00"
    check dec.readDescString().get() == "rev\x00str"
    check dec.readFixed(4).get() == @[1'u8, 2'u8, 3'u8, 4'u8]
    check dec.atEnd()

    # Reject corrupted escape sequences cleanly
    var bad = newKeyDecoder("abc\x00\x02")
    check bad.readString().isErr
    var bad2 = newKeyDecoder("abc")
    check bad2.readString().isErr

  test "2) BTreeCursor & VolumeCursor randomized differential test + MVCC pin lifecycle":
    var bt = initBTree[string, int]()
    var oracle = initTable[string, int]()
    var rng = Prng(state: 0xC077_BEEF'u64)

    for step in 0 ..< 2500:
      let k = "k" & align($(rng.nextInt(1500)), 4, '0')
      if rng.nextInt(10) < 3:
        var dummy: int
        discard bt.del(k, dummy)
        oracle.del(k)
      else:
        bt[k] = step
        oracle[k] = step

    var expected: seq[(string, int)]
    for k, v in oracle.pairs:
      expected.add((k, v))
    expected.sort(proc(a, b: (string, int)): int = cmp(a[0], b[0]))

    # Forward full walk
    var cur = bt.initCursor()
    var fwd: seq[(string, int)]
    if cur.seekFirst():
      while cur.valid:
        fwd.add((cur.key(), cur.val()))
        discard cur.next()
    check fwd == expected

    # Reverse full walk
    var rev: seq[(string, int)]
    if cur.seekLast():
      while cur.valid:
        rev.add((cur.key(), cur.val()))
        discard cur.prev()
    rev.reverse()
    check rev == expected

    # 300 random seek & seekLt probes (hits, gaps, before-first, after-last)
    for _ in 0 ..< 300:
      let probe = "k" & align($(rng.nextInt(1600) - 50), 4, '0')
      let okSeek = cur.seek(probe)
      var expIdx = -1
      for idx, item in expected:
        if item[0] >= probe:
          expIdx = idx
          break
      check okSeek == (expIdx >= 0)
      if okSeek:
        check cur.key() == expected[expIdx][0]
        check cur.val() == expected[expIdx][1]

      let okLt = cur.seekLt(probe)
      var expLt = -1
      for idx in countdown(expected.len - 1, 0):
        if expected[idx][0] < probe:
          expLt = idx
          break
      check okLt == (expLt >= 0)
      if okLt:
        check cur.key() == expected[expLt][0]
        check cur.val() == expected[expLt][1]

    # VolumeCursor MVCC isolation + deferred snapshot release + close-while-open safety
    let vol = openVolume(dir = "").get()
    defer: vol.close()
    for i in 0 ..< 40:
      discard vol.put("item/" & align($i, 3, '0'), cowBytes("v" & $i)).get()

    let snap = vol.snapshot().get()
    let cAt = vol.openCursorAt(
      snap,
      startKey = "item/010",
      stopKey = "item/025",
      reverse = false,
    ).get()
    let cRev = vol.openPrefixCursor("item/", reverse = true).get()

    # Wipe live volume AND release user snap handle while both cursors are still open!
    discard vol.delPrefix("item/").get()
    check vol.countPrefix("item/").get() == 0
    check vol.releaseSnapshot(snap).isOk
    # Snapshot stays pinned because cAt is still open!
    check vol.stats().liveSnapshots == 2

    # cAt reads its full frozen range cleanly
    var seenKeys: seq[string]
    while cAt.valid():
      let payload = vol.readString(cAt.handle()).get()
      check payload == "v" & $parseInt(cAt.key()[5 .. ^1])
      seenKeys.add(cAt.key())
      discard cAt.next()
    check seenKeys.len == 15
    check seenKeys[0] == "item/010"
    check seenKeys[^1] == "item/024"

    # Bounded seek clamping on cAt
    check cAt.seek("item/000") # clamps to startKey "item/010"
    check cAt.key() == "item/010"
    check not cAt.seek("item/025") # outside exclusive stopKey

    # Reverse cursor seek + walk
    check cRev.seek("item/005")
    check cRev.key() == "item/005"
    check cRev.next()
    check cRev.key() == "item/004"

    # Closing both cursors reclaims all pinned snapshots and old CoW blocks!
    cAt.close()
    cRev.close()
    check vol.stats().liveSnapshots == 0
    check vol.stats().liveBlocks == 0

    # Safety: closing volume while a cursor is open must never UAF!
    let vol2 = openVolume(dir = "").get()
    discard vol2.put("a", cowBytes("1")).get()
    let cDangle = vol2.openCursor().get()
    vol2.close()
    check cDangle.valid() # frozen BTree still safe in RAM
    check vol2.readBytes(cDangle.handle()).isErr # volume is closed
    cDangle.close()

  test "3) Collection atomic secondary indexes: 500-op oracle differential + torn-tail crash + rebuildIndex":
    let dir = getTempDir() / ("cow_test_idx_" & $getCurrentProcessId())
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)

    let vol = openVolume(dir = dir, createDir = true).get()
    defer: vol.close()

    let col = openCollection[PeerRec](
      vol, "peers", encodePeer, decodePeer, makePeerIndexes()
    ).get()
    var oracle = initTable[string, PeerRec]()
    var rng = Prng(state: 0x1D3_5EED'u64)

    let regions = @["us", "eu", "ap", "sa"]
    let statuses = @["online", "offline", "degraded"]
    let shards = @["", "", "s0", "s1", "s2"]
    let tagPool = @["relay", "store", "filter", "lightpush", "mix"]

    for step in 0 ..< 500:
      let pk = "p" & align($(rng.nextInt(120)), 3, '0')
      if rng.nextInt(10) < 2:
        let deleted = col.del(pk, flushNow = (step mod 7 == 0), sync = false).get()
        check deleted == (pk in oracle)
        oracle.del(pk)
      else:
        var tags: seq[string]
        let nTags = rng.nextInt(4)
        for _ in 0 ..< nTags:
          # Intentionally allow duplicate tags to verify dedup!
          tags.add(tagPool[rng.nextInt(tagPool.len)])
        let rec = PeerRec(
          region: regions[rng.nextInt(regions.len)],
          status: statuses[rng.nextInt(statuses.len)],
          score: int64(rng.nextInt(200)) - 100'i64,
          lastSeen: int64(rng.nextInt(10_000)) - 5_000'i64,
          shard: shards[rng.nextInt(shards.len)],
          tags: tags,
        )
        col.put(pk, rec, flushNow = (step mod 7 == 0), sync = false).get()
        oracle[pk] = rec

    discard vol.flush(sync = true).get()

    proc verifyAgainstOracle(c: Collection[PeerRec], expected: Table[string, PeerRec]) =
      check c.count().get() == expected.len
      # 1) Exact region query
      for reg in regions:
        let got = c.queryExact("by_region", reg).get()
        var expPks: seq[string]
        for pk, r in expected.pairs:
          if r.region == reg: expPks.add(pk)
        expPks.sort()
        check got.mapIt(it.pk) == expPks

      # 2) Signed int64 range query on `by_seen` in [-2000, 1500)
      let gotSeen = c.queryRange(
        "by_seen",
        encodeI64(-2000'i64),
        encodeI64(1500'i64),
      ).get()
      var expSeen: seq[(int64, string)]
      for pk, r in expected.pairs:
        if r.lastSeen >= -2000'i64 and r.lastSeen < 1500'i64:
          expSeen.add((r.lastSeen, pk))
      expSeen.sort()
      check gotSeen.mapIt(it.pk) == expSeen.mapIt(it[1])

      # 3) Composite prefix query: region == "eu" ordered by score DESC!
      let gotEuDesc = c.queryPrefix("by_region_score_desc", encodeString("eu")).get()
      var expEu: seq[(int64, string)]
      for pk, r in expected.pairs:
        if r.region == "eu":
          expEu.add((-r.score, pk))
      expEu.sort()
      check gotEuDesc.mapIt(it.pk) == expEu.mapIt(it[1])

      # 4) Sparse index check: empty shard must NOT be indexed
      let gotSparse = c.queryRange("by_shard_sparse").get()
      var expSparseCount = 0
      for _, r in expected.pairs:
        if r.shard.len > 0: inc expSparseCount
      check gotSparse.len == expSparseCount

      # 5) Multi-value tag index check
      for tg in tagPool:
        let gotTag = c.queryExact("by_tag", tg).get()
        var expTag: seq[string]
        for pk, r in expected.pairs:
          if tg in r.tags: expTag.add(pk)
        expTag.sort()
        check gotTag.mapIt(it.pk) == expTag

    verifyAgainstOracle(col, oracle)

    # Buffer an UNFLUSHED mutation, then simulate hard power loss with torn WAL tail!
    col.put("p_unflushed", PeerRec(region: "eu", status: "online", score: 999, tags: @["relay"])).get()
    let cr = vol.crash(corruptTail = true).get()
    check cr.truncatedTail

    # Reopen Collection after crash: primary + EVERY secondary index matches fsynced oracle!
    let colAfter = openCollection[PeerRec](
      vol, "peers", encodePeer, decodePeer, makePeerIndexes()
    ).get()
    check not colAfter.exists("p_unflushed")
    verifyAgainstOracle(colAfter, oracle)

    # Schema upgrade: add a brand-new index `by_score` and call `rebuildIndex`!
    var upgradedIndexes = makePeerIndexes()
    upgradedIndexes.add(
      indexDef[PeerRec](
        "by_score",
        proc(p: PeerRec): seq[string] {.gcsafe, raises: [].} =
          @[encodeI64(p.score)],
      )
    )
    # Default open rejects schema mismatch loudly until autoSyncIndexes = true!
    let mismatchRes = openCollection[PeerRec](
      vol, "peers", encodePeer, decodePeer, upgradedIndexes
    )
    check mismatchRes.isErr and mismatchRes.error.kind == cowSchemaMismatch

    let colUpgraded = openCollection[PeerRec](
      vol, "peers", encodePeer, decodePeer, upgradedIndexes, autoSyncIndexes = true
    ).get()
    check colUpgraded.queryRange("by_score").get().len == oracle.len
    let rebuilt = colUpgraded.rebuildIndex("by_score", flushNow = true).get()
    check rebuilt == oracle.len
    let top5 = colUpgraded.queryRange("by_score", reverse = true, limit = 5).get()
    var expScores: seq[int64]
    for _, r in oracle.pairs: expScores.add(r.score)
    expScores.sort(SortOrder.Descending)
    check top5.mapIt(it.val.score) == expScores[0 ..< min(5, expScores.len)]

  test "4) ZigZag / leapfrog multi-index intersection proves sub-linear skipping over 5,000 records":
    let vol = openVolume(dir = "").get()
    defer: vol.close()

    let col = openCollection[PeerRec](
      vol, "peers", encodePeer, decodePeer, makePeerIndexes()
    ).get()

    var expectedPks: seq[string]
    const Total = 5000
    for i in 0 ..< Total:
      let pk = "peer_" & align($i, 5, '0')
      let isSpecial = (i mod 417 == 13) # 12 special peers spread across all 5,000 PKs!
      let reg = if isSpecial or (i mod 2 == 0): "eu" else: "us"
      let st = if isSpecial or (i mod 2 == 1): "online" else: "offline"
      var tags: seq[string]
      if isSpecial or (i mod 3 == 0):
        tags.add("relay")
      if isSpecial:
        tags.add("store")
        expectedPks.add(pk)
      col.put(
        pk,
        PeerRec(region: reg, status: st, score: int64(i), lastSeen: int64(i * 10), tags: tags),
      ).get()
    expectedPks.sort()
    check expectedPks.len == 12

    # Intersect 4 indexes simultaneously:
    #   by_region("eu")      -> ~2506 entries
    #   by_status("online")  -> ~2506 entries
    #   by_tag("relay")      -> ~1674 entries
    #   by_tag("store")      -> 12 entries
    let res = col.intersect(
      @[
        eqTerm("by_region", "eu"),
        eqTerm("by_status", "online"),
        eqTerm("by_tag", "relay"),
        eqTerm("by_tag", "store"),
      ]
    ).get()
    check:
      res.items.mapIt(it.pk) == expectedPks
      res.stats.matches == 12
      res.stats.returned == 12
      # Sub-linear leapfrog proof: must skip thousands of rows in < 150 total seeks+steps!
      res.stats.seeks > 0
      res.stats.seeks + res.stats.steps < 150

    # With Nim filter + limit
    let filtered = col.intersect(
      @[eqTerm("by_region", "eu"), eqTerm("by_tag", "store")],
      filter = proc(pk: string, r: PeerRec): bool {.gcsafe, raises: [].} =
        r.score >= 2000,
      limit = 3,
    ).get()
    check:
      filtered.items.len == 3
      filtered.items.allIt(it.val.score >= 2000)

    # Disjoint intersection terminates immediately
    let emptyRes = col.intersect(
      @[eqTerm("by_region", "us"), eqTerm("by_tag", "store")]
    ).get()
    check:
      emptyRes.items.len == 0
      emptyRes.stats.seeks + emptyRes.stats.steps < 60

  test "store-aware pruning scans segments added since the last zone map save":
    let dir = getTempDir() / ("nim_cow_unmapped_" & $getCurrentProcessId())
    defer:
      if dirExists(dir): removeDir(dir)
    for location in ["", dir]:
      let store = openSegmentStore(location).get()
      defer: store.close()
      var zm = initZoneMap(1)
      zm.observeLoc(store.append(1, "low").get())
      zm.observeInt(1)
      store.saveZoneMaps([zm]).get()
      discard store.append(2, "high").get()
      store.sealIndex(2, []).get()
      discard store.append(0, "high").get()
      let loaded = store.loadZoneMaps().get()
      let q = ZoneQuery(hasMinInt: true, minInt: 10)
      check:
        pruneSegments(loaded, q).len == 0
        store.pruneSegments(loaded, q) == @[0'u64, 2]
        store.pruneSegments([], q) == @[0'u64, 1, 2]
      store.dropSegment(0).get()
      store.dropSegment(1).get()
      check store.pruneSegments(loaded, q) == @[2'u64]

  test "observing a later record cannot hide gaps in a zone map":
    let dir = getTempDir() / ("nim_cow_zone_gaps_" & $getCurrentProcessId())
    defer:
      if dirExists(dir): removeDir(dir)
    let q = ZoneQuery(hasMinInt: true, minInt: 10)
    for location in ["", dir]:
      let store = openSegmentStore(location).get()
      defer: store.close()
      var original = initZoneMap(1)
      original.observeLoc(store.append(1, "1").get())
      original.observeInt(1)
      store.saveZoneMaps([original]).get()
      check store.pruneSegments([original], q).len == 0

      discard store.append(1, "10").get()
      let loaded = store.loadZoneMaps().get()[0]
      check loaded.stale
      let last = store.append(1, "2").get()
      for start in [original, loaded, initZoneMap(1)]:
        var zm = start
        zm.observeLoc(last)
        zm.observeInt(2)
        check zm.stale
        check store.pruneSegments([zm], q) == @[1'u64]
        check pruneSegments(decodeZoneMaps(encodeZoneMaps([zm])).get(), q) == @[1'u64]
        store.saveZoneMaps([zm]).get()
        let saved = store.loadZoneMaps().get()
        check saved[0].stale
        check pruneSegments(saved, q) == @[1'u64]
        check store.pruneSegments(saved, q) == @[1'u64]

  test "adjacent locations must belong to the same segment incarnation":
    let store = openSegmentStore().get()
    defer: store.close()
    let q = ZoneQuery(hasMinInt: true, minInt: 10)
    var zm = initZoneMap(0)
    zm.observeLoc(store.append(0, "01").get())
    zm.observeInt(1)
    store.saveZoneMaps([zm]).get()
    var contiguous = store.loadZoneMaps().get()[0]
    contiguous.observeLoc(store.append(0, "").get())
    contiguous.observeInt(2)
    check not contiguous.stale
    check store.pruneSegments([contiguous], q).len == 0

    store.dropSegment(0).get()
    discard store.append(0, "10").get()
    let next = store.append(0, "02").get()
    check uint64(next.offset) == zm.segByteLen
    zm.observeLoc(next)
    zm.observeInt(2)
    check zm.stale
    check store.pruneSegments([zm], q) == @[0'u64]
    store.saveZoneMaps([zm]).get()
    check store.pruneSegments(store.loadZoneMaps().get(), q) == @[0'u64]

  test "5) cow/zonemap per-segment zone maps + Bloom filters: zero false negatives & >90% pruning":
    let dir = getTempDir() / ("cow_test_zm_" & $getCurrentProcessId())
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)

    let store = openSegmentStore(dir = dir, createDir = true).get()
    type ColdEvent = object
      segId: uint64
      ts: int64
      topic: string
      sender: string

    var allEvents: seq[ColdEvent]
    var maps: seq[SegmentZoneMap]
    const NumSegs = 100
    const RecsPerSeg = 50

    for s in 1 .. NumSegs:
      let segId = uint64(s)
      var zm = initZoneMap(
        segId,
        @[
          (field: "topic", expectedItems: RecsPerSeg, fpRate: 0.01),
          (field: "sender", expectedItems: RecsPerSeg, fpRate: 0.01),
        ],
      )
      for j in 0 ..< RecsPerSeg:
        let ts = int64((s - 1) * 1000 + j * 10)
        # Localized topics per segment-band so selective queries prune heavily
        let topic = "topic_" & $(s * 3 + (j mod 3))
        let sender = "sender_" & $((s * 7 + j) mod 500)
        let payload = cowBytes($ts & "|" & topic & "|" & sender)
        discard store.append(segId, payload).get()
        zm.observeRecord()
        zm.observeInt(ts)
        zm.observeKey(encodeI64(ts))
        zm.observeField("topic", topic)
        zm.observeField("sender", sender)
        allEvents.add(ColdEvent(segId: segId, ts: ts, topic: topic, sender: sender))
      maps.add(zm)

    # Persist atomically via SegmentStore.saveZoneMaps -> close -> reopen -> reload!
    store.saveZoneMaps(maps, sync = true).get()
    store.close()

    let store2 = openSegmentStore(dir = dir, createDir = false).get()
    defer: store2.close()
    let loaded = store2.loadZoneMaps().get()
    check loaded.len == NumSegs

    # Run 100 selective ad-hoc queries: verify 0 false negatives + high pruning ratio
    var totalCandidateSegs = 0
    for qIdx in 0 ..< 100:
      let targetSeg = (qIdx mod NumSegs) + 1
      let loTs = int64(max(0, (targetSeg - 3) * 1000))
      let hiTs = int64((targetSeg + 2) * 1000)
      let targetTopic = "topic_" & $(targetSeg * 3 + 1)

      var q = ZoneQuery(
        hasMinInt: true, minInt: loTs,
        hasMaxInt: true, maxInt: hiTs,
      )
      q.addFieldEq("topic", targetTopic)
      let candidates = pruneSegments(loaded, q)
      totalCandidateSegs += candidates.len
      let candSet = candidates.toHashSet()

      # Ground-truth check: ZERO false negatives allowed!
      for ev in allEvents:
        if ev.ts >= loTs and ev.ts <= hiTs and ev.topic == targetTopic:
          check ev.segId in candSet

    # Average candidates should be ~1-2 out of 100 segments (>95% pruned!)
    check totalCandidateSegs < 400 # out of 10,000 total segment checks (>96% pruned!)

    # Multi-value `IN` clause check
    var qIn = ZoneQuery()
    qIn.addFieldIn("topic", @["topic_30", "topic_150"])
    let inCands = pruneSegments(loaded, qIn)
    check 10'u64 in inCands
    check 50'u64 in inCands
    check inCands.len < 15

    # Bloom merge + corrupt payload rejection
    var bfA = initBloom(512, 4)
    var bfB = initBloom(512, 4)
    bfA.add("alpha")
    bfB.add("beta")
    check bfA.merge(bfB).isOk
    check bfA.mightContain("alpha")
    check bfA.mightContain("beta")
    check decodeZoneMaps(@[byte(1), byte(2), byte(3)]).isErr
    var badEncoded = encodeZoneMaps(loaded)
    badEncoded.setLen(badEncoded.len - 5)
    check decodeZoneMaps(badEncoded).isErr

  test "6) cow/codec default binary serializer (nested structs/enums/seqs/arrays) & bounded Volume.scanRange":
    type
      Role {.pure.} = enum
        Edge
        Relay
        Store

      NestedMeta = object
        role: Role
        roles: set[Role]
        flags: set[char]
        hash: array[4, byte]
        weight: float64
        blob: seq[byte]

      RichRec = object
        id: int
        active: bool
        name: string
        tags: seq[string]
        meta: NestedMeta

    let sample = RichRec(
      id: -42,
      active: true,
      name: "node\x00alpha",
      tags: @["eu", "quic"],
      meta: NestedMeta(
        role: Role.Store,
        roles: {Role.Edge, Role.Store},
        flags: {'a', 'z'},
        hash: [0xDE'u8, 0xAD'u8, 0xBE'u8, 0xEF'u8],
        weight: -12.75,
        blob: @[1'u8, 2'u8, 3'u8],
      ),
    )
    let enc = cowEncode(sample)
    check cowDecode[RichRec](enc).get() == sample

    # Corrupt/truncated/trailing-garbage rejection
    check cowDecode[RichRec](enc[0 .. ^2]).isErr
    var trailing = enc
    trailing.add(0xFF'u8)
    check cowDecode[RichRec](trailing).isErr

    # Zero-boilerplate Collection using default cow/codec + bounded scanRange!
    let vol = openVolume(dir = "").get()
    defer: vol.close()
    let col = openCollection[RichRec](
      vol,
      "rich",
      indexes = @[
        indexDef[RichRec](
          "by_role",
          proc(r: RichRec): seq[string] {.gcsafe, raises: [].} =
            @[encodeU8(uint8(ord(r.meta.role)))],
        )
      ],
    ).get()
    col.put("r1", sample).get()
    check col.get("r1").get() == sample
    check col.queryExact("by_role", encodeU8(uint8(ord(Role.Store)))).get().len == 1

    # Bounded scanRange / countRange / openCursor
    for k in ["a", "b", "c", "d", "e"]:
      discard vol.put("rng/" & k, cowBytes(k)).get()
    let between = vol.scanRange("rng/b", "rng/e").get()
    check between.mapIt(it.key) == @["rng/b", "rng/c", "rng/d"]
    check vol.countRange("rng/b", "rng/e").get() == 3
    let bc = vol.openCursor("rng/b", "rng/d").get()
    var bKeys: seq[string]
    while bc.valid():
      bKeys.add(bc.key())
      discard bc.next()
    bc.close()
    check bKeys == @["rng/b", "rng/c"]

  test "Collection.dropIndex with flushNow=true rolls back RAM atomically when WAL flush fails":
    # Regression (M2): dropIndex previously called delPrefix (mutating RAM) before
    # calling flush(), leaving index entries deleted in RAM when flush failed.
    let dir = getTempDir() / ("nim_cow_dropidx_m2_" & $getCurrentProcessId())
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)
    type Item = object
      tag: string
    let vol = openVolume(dir = dir, deleteData = true, verifyExternalChanges = true).get()
    defer: vol.close()
    let col = openCollection[Item](vol, "items", indexes = @[]).get()
    let orphanKey = encodeString("items") & "i\x00" & encodeString("retired_idx") & "k1"
    discard vol.put(orphanKey, cowBytes("x")).get()
    discard vol.flush(sync = true).get()
    # Remove wal.cow so the next WAL append fails and poisons WAL.
    removeFile(dir / "wal.cow")
    let dropRes = col.dropIndex("retired_idx", flushNow = true, sync = true)
    check dropRes.isErr
    # WAL-before-RAM: orphanKey must STILL exist in RAM and pendingOps must stay 0!
    check:
      vol.exists(orphanKey)
      vol.stats().pendingOps == 0

  test "self-evolving cow/codec schema evolution, H1 empty-table budget, M3 bool subrange, cowInspectObject, and verifyCollection":
    # 1. Self-evolving named-field object encoding: add, reorder, and remove fields
    #    without manual migrations, while rejecting missing non-default range/holey-enum fields.
    type
      PlotV1 = object
        valley: string
        crop: string
        legacyNote: string

      PlotV2 = object
        crop: string           # reordered
        valley: string         # reordered
        distanceKm: uint32     # added (defaults to 0)
        tags: seq[string]      # added (defaults to @[])
        extra: Opt[int]        # added (defaults to Opt.none)
        # legacyNote removed -> skipped cleanly in O(1)!

      PlotNeedsPos = object
        valley: string
        qty: range[1..100]     # non-zero range: no valid zero default -> MUST reject if missing!

    let v1Bytes = cowEncode(PlotV1(valley: "north", crop: "apples", legacyNote: "old"))
    let v2 = cowDecode[PlotV2](v1Bytes).get()
    check:
      v2.valley == "north"
      v2.crop == "apples"
      v2.distanceKm == 0'u32
      v2.tags.len == 0
      v2.extra.isNone

    # Reverse compatibility: V2 encoded bytes decode into V1 (skipping new V2 fields, defaulting legacyNote)
    let v2Bytes = cowEncode(PlotV2(crop: "oats", valley: "south", distanceKm: 7, tags: @["bio"], extra: Opt.some(42)))
    let backV1 = cowDecode[PlotV1](v2Bytes).get()
    check:
      backV1.valley == "south"
      backV1.crop == "oats"
      backV1.legacyNote == ""

    # Regression (decodeFrom into reused struct): decoding an evolved V1 payload
    # into a pre-populated V2 variable MUST reset omitted defaultable fields
    # instead of leaking stale values from the previous record!
    var reusedV2 = PlotV2(
      crop: "stale-crop",
      valley: "stale-valley",
      distanceKm: 999'u32,
      tags: @["stale"],
      extra: Opt.some(777),
    )
    var posReused = 0
    decodeFrom(v1Bytes, posReused, reusedV2).get()
    check:
      posReused == v1Bytes.len
      reusedV2.valley == "north"
      reusedV2.crop == "apples"
      reusedV2.distanceKm == 0'u32
      reusedV2.tags.len == 0
      reusedV2.extra.isNone

    # Missing required non-zero range field must fail loudly (never silently invent low(T))
    let missingReq = cowDecode[PlotNeedsPos](v1Bytes)
    check missingReq.isErr and missingReq.error.kind == cowCodec

    # Regression (range spanning zero): omitted schema-evolution range fields that
    # include 0 / 0.0 must default to 0 / 0.0, NEVER low(T)!
    type PlotWithSignedRange = object
      valley: string
      delta: range[-5 .. 5]
      ratio: range[-1.0 .. 1.0]
    let evolvedZero = cowDecode[PlotWithSignedRange](v1Bytes).get()
    check:
      evolvedZero.valley == "north"
      evolvedZero.delta == 0
      evolvedZero.ratio == 0.0

    # Regression (codec budget on >32 unknown long field names & cowInspectObject wireCount):
    var bigUnknown = @[0xC0'u8, 0x01'u8, 40'u8, 0'u8]
    for i in 0 ..< 40:
      let nm = "u" & $i & "_" & repeat('x', 500)
      let nLen = uint16(nm.len)
      bigUnknown.add(byte(nLen and 0xFF'u16))
      bigUnknown.add(byte((nLen shr 8) and 0xFF'u16))
      for ch in nm: bigUnknown.add(byte(ch))
      bigUnknown.add(uint8(ord(cwtString)))
      bigUnknown.add(@[0'u8, 0'u8, 0'u8, 0'u8])
    check cowDecode[PlotV1](bigUnknown, maxBytes = 8_000).error.kind == cowCodec
    # Isolate upfront wireCount budget in cowInspectObject: 40 tiny 2-byte fields
    # with 0-byte values have per-field name sum 40*18=720 < 1000, so only the
    # upfront fieldsOut + seen HashSet charge rejects it under maxBytes=1000.
    var manyTiny = @[0xC0'u8, 0x01'u8, 40'u8, 0'u8]
    for i in 0 ..< 40:
      let nm = align($i, 2, '0')
      manyTiny.add(@[2'u8, 0'u8, byte(nm[0]), byte(nm[1]), uint8(ord(cwtString)), 0'u8, 0'u8, 0'u8, 0'u8])
    check cowInspectObject(manyTiny, maxBytes = 1_000).error.kind == cowCodec

    # Schema-free inspection works without the Nim struct definition
    let inspected = cowInspectObject(v1Bytes).get()
    check:
      inspected.len == 3
      inspected[0].name == "valley"
      inspected[1].name == "crop"
      inspected[2].name == "legacyNote"
      cowDecode[string](inspected[0].raw).get() == "north"

    # Reject duplicate wire field names
    var dupObj = @[0xC0'u8, 0x01'u8, 2'u8, 0'u8]
    for _ in 0 ..< 2:
      dupObj.add(@[1'u8, 0'u8, byte('a'), uint8(ord(cwtBool)), 1'u8, 0'u8, 0'u8, 0'u8, 1'u8])
    check cowInspectObject(dupObj).error.kind == cowCodec
    check cowDecode[PlotV1](dupObj).error.kind == cowCodec

    # 2. Regression: bool decoding validates exact 0/1 byte values.
    check cowDecode[bool](cowEncode(true)).get() == true
    check cowDecode[bool](cowEncode(false)).get() == false
    let badBool = cowDecode[bool](@[2'u8])
    check badBool.isErr and badBool.error.kind == cowCodec

    # 3. Regression (H1): empty Table/OrderedTable/HashSet/OrderedSet allocate 0 heap
    #    buckets via `default(...)` (preventing 4-slot OOM amplification on 100k empty tables),
    #    and small n > 0 matches Nim's `slotsNeeded(n) = nextPow2(n + n div 2 + 4)` budget.
    type BigSlot = array[4096, byte]
    var manyEmpty = newSeq[byte](4 + 20_000 * 4)
    let cnt = 20_000'u32
    manyEmpty[0] = byte(cnt and 0xFF'u32)
    manyEmpty[1] = byte((cnt shr 8) and 0xFF'u32)
    manyEmpty[2] = byte((cnt shr 16) and 0xFF'u32)
    manyEmpty[3] = byte((cnt shr 24) and 0xFF'u32)
    let decEmptyTbls = cowDecode[seq[Table[int, BigSlot]]](manyEmpty).get()
    check decEmptyTbls.len == 20_000 and decEmptyTbls[0].len == 0
    # Verify decoded empty table is still usable on insert (lazy init in Nim 2.x)
    var tMut = decEmptyTbls[0]
    tMut[1] = default(BigSlot)
    check tMut.len == 1
    # n = 5 allocates 16 slots (16 * (8+4096+16) = 65,920 bytes > 40,000 budget!) -> rejected!
    var fiveTbl = initTable[int, BigSlot]()
    for i in 0 ..< 5:
      fiveTbl[i] = default(BigSlot)
    let fiveBytes = cowEncode(fiveTbl)
    let tightRes = cowDecode[Table[int, BigSlot]](fiveBytes, maxBytes = 40_000)
    check tightRes.isErr and tightRes.error.kind == cowCodec

    # 4. End-to-end Collection schema evolution + verifyCollection drift detection
    let dir = getTempDir() / ("nim_cow_evolve_verify_" & $getCurrentProcessId())
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)
    block:
      let vol = openVolume(dir = dir, deleteData = true).get()
      defer: vol.close()
      let c1 = openCollection[PlotV1](
        vol, "plots",
        indexes = @[indexDef[PlotV1]("by_valley", func(p: PlotV1): seq[string] = @[p.valley])],
      ).get()
      c1.put("p1", PlotV1(valley: "north", crop: "apples", legacyNote: "v1")).get()
      c1.put("p2", PlotV1(valley: "south", crop: "oats", legacyNote: "v1")).get()
      check c1.verifyCollection().get() == 2
      discard vol.flush(sync = true).get()
    block:
      let vol = openVolume(dir = dir).get()
      defer: vol.close()
      let c2 = openCollection[PlotV2](
        vol, "plots",
        indexes = @[
          indexDef[PlotV2]("by_valley", func(p: PlotV2): seq[string] = @[p.valley]),
          indexDef[PlotV2]("by_crop", func(p: PlotV2): seq[string] = @[p.crop]),
        ],
        autoSyncIndexes = true,
      ).get()
      check c2.verifyCollection().get() == 2
      let p1 = c2.get("p1").get()
      check p1.valley == "north" and p1.crop == "apples" and p1.distanceKm == 0'u32
      check c2.queryExact("by_crop", "apples").get().len == 1
      # Plant an orphan secondary index entry -> verifyCollection detects cowCorrupt!
      let idxKeys = vol.scanPrefix(encodeString("plots") & "i\x00").get()
      check idxKeys.len > 0
      let samplePrefix = idxKeys[0].key[0 ..< idxKeys[0].key.len - 2]
      let orphanIdx = samplePrefix & "ghost_pk"
      discard vol.put(orphanIdx, cowBytes("")).get()
      let badOrphan = c2.verifyCollection()
      check badOrphan.isErr and badOrphan.error.kind == cowCorrupt
      discard vol.del(orphanIdx).get()
      check c2.verifyCollection().get() == 2
      # Delete a legitimate secondary index entry -> verifyCollection detects missing index entry!
      discard vol.del(idxKeys[0].key).get()
      let badMissing = c2.verifyCollection()
      check badMissing.isErr and badMissing.error.kind == cowCorrupt

    # Regression (verifyCollection extra catalog index): handle declaring a strict
    # subset of live catalog indexes must fail verifyCollection with cowSchemaMismatch!
    block:
      let vol = openVolume(dir = dir, deleteData = true).get()
      defer: vol.close()
      let cFull = openCollection[PlotV2](
        vol, "plots_sub",
        indexes = @[
          indexDef[PlotV2]("by_valley", func(p: PlotV2): seq[string] = @[p.valley]),
          indexDef[PlotV2]("by_crop", func(p: PlotV2): seq[string] = @[p.crop]),
        ],
      ).get()
      cFull.put("p1", PlotV2(valley: "north", crop: "apples")).get()
      let cSubset = openCollection[PlotV2](
        vol, "plots_sub",
        indexes = @[
          indexDef[PlotV2]("by_valley", func(p: PlotV2): seq[string] = @[p.valley]),
        ],
        autoSyncIndexes = false,
      )
      # Opening a strict subset is rejected upfront, and an existing handle whose
      # catalog grew via another handle with autoSyncIndexes=true fails verifyCollection!
      check cSubset.isErr and cSubset.error.kind == cowSchemaMismatch
      let cOld = openCollection[PlotV1](
        vol, "plots_grow",
        indexes = @[indexDef[PlotV1]("by_valley", func(p: PlotV1): seq[string] = @[p.valley])],
      ).get()
      cOld.put("p1", PlotV1(valley: "north", crop: "apples")).get()
      discard openCollection[PlotV2](
        vol, "plots_grow",
        indexes = @[
          indexDef[PlotV2]("by_valley", func(p: PlotV2): seq[string] = @[p.valley]),
          indexDef[PlotV2]("by_crop", func(p: PlotV2): seq[string] = @[p.crop]),
        ],
        autoSyncIndexes = true,
      ).get()
      check cOld.verifyCollection().error.kind == cowSchemaMismatch

    # Regression (Slice 2): ABA-free IndexCatalog cache stays coherent across two
    # Collection handles on rebuildIndex, schema growth (autoSyncIndexes), dropIndex,
    # and pinned snapshot queries across generations.
    block:
      let vol = openVolume().get()
      defer: vol.close()
      let idxValley = @[indexDef[PlotV2]("by_valley", func(p: PlotV2): seq[string] = @[p.valley])]
      let idxBoth = @[
        indexDef[PlotV2]("by_valley", func(p: PlotV2): seq[string] = @[p.valley]),
        indexDef[PlotV2]("by_crop", func(p: PlotV2): seq[string] = @[p.crop]),
      ]
      let c1 = openCollection[PlotV2](vol, "cache_coh", indexes = idxValley).get()
      let c2 = openCollection[PlotV2](vol, "cache_coh", indexes = idxValley).get()

      c1.put("p1", PlotV2(valley: "north", crop: "apples")).get()
      # Populate c1's catalog cache on query + write.
      check c1.queryExact("by_valley", "north").get().len == 1
      let snapGen1 = vol.snapshot().get()
      defer: discard vol.releaseSnapshot(snapGen1)

      # c2 rebuilds "by_valley" -> new catalog generation (same key, same size, new version/gen!).
      discard c2.rebuildIndex("by_valley").get()

      # c1 MUST detect the catalog version/block change, invalidate cache, and write/query gen 2!
      c1.put("p2", PlotV2(valley: "north", crop: "pears")).get()
      let liveNorth = c1.queryExact("by_valley", "north").get()
      check liveNorth.len == 2
      check c1.queryPrefix("by_valley", "nor").get().len == 2
      check c1.verifyCollection().get() == 2

      # Even after c1's cache moved to gen 2, snapGen1 still sees only p1!
      check c1.getAt(snapGen1, "p1").get().crop == "apples"
      check c1.getAt(snapGen1, "p2").error.kind == cowNotFound

      # c3 grows schema via autoSyncIndexes = true -> c1 MUST reject writes with cowSchemaMismatch,
      # while read queries on the unchanged "by_valley" index continue to see valid data.
      discard openCollection[PlotV2](
        vol, "cache_coh", indexes = idxBoth, autoSyncIndexes = true
      ).get()
      check c1.put("p3", PlotV2(valley: "south", crop: "oats")).error.kind == cowSchemaMismatch
      check c1.queryExact("by_valley", "north").get().len == 2

      # Reopening with idxValley + autoSyncIndexes=true removes "by_crop" -> c1 writes succeed again!
      let c3Back = openCollection[PlotV2](
        vol, "cache_coh", indexes = idxValley, autoSyncIndexes = true
      ).get()
      discard c3Back.dropIndex("by_crop").get()
      c1.put("p3", PlotV2(valley: "south", crop: "oats")).get()
      check c1.queryExact("by_valley", "south").get().len == 1
      check c1.verifyCollection().get() == 3

      # c4 bumps "by_valley" to version = 2 -> even read-only query on c1 MUST fail with cowSchemaMismatch!
      let c4 = openCollection[PlotV2](
        vol,
        "cache_coh",
        indexes = @[indexDef[PlotV2]("by_valley", func(p: PlotV2): seq[string] = @[p.valley], version = 2'u32)],
        autoSyncIndexes = true,
      ).get()
      check c1.queryExact("by_valley", "south").error.kind == cowSchemaMismatch
      check c4.queryExact("by_valley", "south").get().len == 1
      check c4.verifyCollection().get() == 3

  test "Collection.putBatch and delBatch: atomic index diffs, duplicate PKs, budget & WAL rollback":
    let dir = getTempDir() / ("nim_cow_col_batch_" & $getCurrentProcessId())
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)

    type Doc = object
      region: string
      tags: seq[string]
      body: string

    let idxs = [
      indexDef[Doc]("by_region", func(d: Doc): seq[string] = @[d.region]),
      indexDef[Doc]("by_tag", func(d: Doc): seq[string] = d.tags),
    ]

    let vol = openVolume(dir = dir, deleteData = true, verifyExternalChanges = true).get()
    defer: vol.close()
    let col = openCollection[Doc](vol, "docs", indexes = idxs, maxRecordBytes = 256).get()

    # 1. Empty batch succeeds cleanly (and honors flushNow).
    col.putBatch(newSeq[(string, Doc)]()).get()
    check col.delBatch(newSeq[string]()).get() == 0

    # 2. Initial putBatch with duplicate PK ("d2" appears twice -> last-write-wins!)
    col.putBatch([
      ("d1", Doc(region: "us", tags: @["nim", "cow"], body: "one")),
      ("d2", Doc(region: "eu", tags: @["old"], body: "v1")),
      ("d3", Doc(region: "us", tags: @["zig"], body: "three")),
      ("d2", Doc(region: "ap", tags: @["new", "cow"], body: "v2")),
    ], flushNow = true, sync = true).get()
    check:
      col.count().get() == 3
      col.get("d2").get().region == "ap"
      col.get("d2").get().body == "v2"
      col.queryExact("by_region", "eu").get().len == 0
      col.queryExact("by_region", "ap").get().len == 1
      col.queryExact("by_tag", "old").get().len == 0
      col.queryExact("by_tag", "cow").get().len == 2
      col.verifyCollection().get() == 3
      vol.stats().pendingOps == 0
      vol.stats().durableFrameSeq == 1'u64

    # 3. Updating existing records + inserting new in ONE batch diffs indexes cleanly.
    col.putBatch([
      ("d1", Doc(region: "eu", tags: @["rust"], body: "one-updated")),
      ("d4", Doc(region: "eu", tags: @["cow"], body: "four")),
    ]).get()
    check:
      col.count().get() == 4
      col.queryExact("by_region", "us").get().len == 1 # only d3 left
      col.queryExact("by_region", "eu").get().len == 2 # d1, d4
      col.queryExact("by_tag", "nim").get().len == 0
      col.queryExact("by_tag", "rust").get().len == 1
      col.queryExact("by_tag", "cow").get().len == 2 # d2, d4
      col.verifyCollection().get() == 4

    # 4. maxRecordBytes violation on an earlier shadowed duplicate PK rejects ENTIRE batch!
    let huge = repeat('x', 512)
    let badRes = col.putBatch([
      ("d5", Doc(region: "sa", tags: @["ok"], body: "small")),
      ("d5", Doc(region: "sa", tags: @["big"], body: huge)),
      ("d5", Doc(region: "sa", tags: @["ok2"], body: "small2")),
    ])
    check badRes.isErr and badRes.error.kind == cowCodec
    check not col.exists("d5")
    check col.verifyCollection().get() == 4

    # 5. delBatch handles duplicate PKs + missing PKs cleanly and returns exact deleted count.
    let delCount = col.delBatch(["d1", "missing", "d1", "d3"], flushNow = true, sync = true).get()
    check:
      delCount == 2
      col.count().get() == 2
      not col.exists("d1")
      not col.exists("d3")
      col.queryExact("by_region", "us").get().len == 0
      col.queryExact("by_tag", "rust").get().len == 0
      col.verifyCollection().get() == 2

    # 6. WAL-before-RAM rollback on putBatch(flushNow=true) and delBatch(flushNow=true)
    #    when wal.cow fails: RAM and indexes MUST remain completely unchanged!
    removeFile(dir / "wal.cow")
    let putFail = col.putBatch([("d9", Doc(region: "sa", tags: @["x"], body: "9"))], flushNow = true, sync = true)
    check putFail.isErr
    check not col.exists("d9")
    let delFail = col.delBatch(["d2"], flushNow = true, sync = true)
    check delFail.isErr
    check col.exists("d2")
    check col.verifyCollection().get() == 2

# --- Milestone 2: Collection day-1 completeness -------------------------------

type M2Peer = object
  region: string
  score: int64
  tags: seq[string]

var m2DecodeCalls = 0

proc m2EncPeer(p: M2Peer): seq[byte] {.gcsafe, raises: [].} =
  cowEncode(p)

proc m2DecPeer(data: openArray[byte]): Result[M2Peer, CowError] {.gcsafe, raises: [].} =
  {.cast(gcsafe).}:
    inc m2DecodeCalls
  cowDecode[M2Peer](data)

proc m2PeerIndexes(): seq[IndexDef[M2Peer]] =
  @[
    indexDef[M2Peer]("by_region", proc(p: M2Peer): seq[string] {.gcsafe, raises: [].} = @[p.region]),
    indexDef[M2Peer]("by_tag", proc(p: M2Peer): seq[string] {.gcsafe, raises: [].} = p.tags),
  ]

proc m2Pk(i: int): string =
  "p" & align($i, 3, '0')

proc m2Peer(i: int): M2Peer =
  M2Peer(
    region: if i mod 2 == 0: "eu" else: "us",
    score: int64(i),
    tags: if i mod 3 == 0: @["fast", "store"] elif i mod 3 == 1: @["fast"] else: @[],
  )

proc m2Fill(n: int): tuple[v: Volume, col: Collection[M2Peer]] =
  let v = openVolume().get()
  let col = openCollection[M2Peer](v, "peers", m2EncPeer, m2DecPeer, m2PeerIndexes()).get()
  for i in 0 ..< n:
    col.put(m2Pk(i), m2Peer(i)).get()
  (v, col)

proc m2Pks(items: seq[tuple[pk: string, val: M2Peer]]): seq[string] =
  for it in items:
    result.add(it.pk)

suite "Milestone 2 Collection: cursors, conditional writes, counts, snapshot queries, pagination, and read-only handles":
  test "CollectionCursor streams stripped primary keys and decoded records, with next, prev, seek, reverse, prefix and snapshot cursors":
    let (v, col) = m2Fill(10)
    defer: v.close()
    let other = openCollection[M2Peer](v, "other", m2EncPeer, m2DecPeer, m2PeerIndexes()).get()
    other.put("p000", m2Peer(99)).get()
    let cur = col.openPrimaryCursor().get()
    check cur.valid() and cur.key() == "p000" and cur.read().get() == m2Peer(0)
    check v.readString(cur.handle()).isOk
    var keys: seq[string]
    while cur.valid():
      keys.add(cur.key())
      discard cur.next()
    check keys.len == 10 and keys[^1] == "p009"
    check cur.seek("p005") and cur.key() == "p005"
    check cur.prev() and cur.key() == "p004"
    check cur.seek("p0055") and cur.key() == "p006"
    check not cur.seek("p999")
    check cur.read().error.kind == cowInvalidArg
    cur.close()
    cur.close()
    check not cur.valid()
    let rev = col.openPrimaryCursor(reverse = true).get()
    check rev.key() == "p009" and rev.seek("p0055") and rev.key() == "p005"
    check rev.next() and rev.key() == "p004" and rev.prev() and rev.key() == "p005"
    rev.close()
    let pre = col.openPrimaryPrefixCursor("p00").get()
    var n = 0
    while pre.valid():
      inc n
      discard pre.next()
    check n == 10
    pre.close()
    let snap = v.snapshot().get()
    col.put("p000", M2Peer(region: "ap", score: -1)).get()
    let sc = col.openPrimaryCursorAt(snap).get()
    check sc.key() == "p000" and sc.read().get() == m2Peer(0)
    sc.close()
    check v.releaseSnapshot(snap).isOk
    check col.openPrimaryCursorAt(snap).error.kind == cowStaleHandle

  test "stat, update, putIfAbsent and putIfVersion are atomic under the namespace lock and keep indexes exact":
    let (v, col) = m2Fill(6)
    defer: v.close()
    let st0 = col.stat("p001").get()
    check st0.version == 1'u64 and st0.size > 0'u32
    check col.stat("nope").error.kind == cowNotFound
    check col.countExact("by_region", "us").get() == 3
    let upd = col.update("p001", proc(p: var M2Peer) {.gcsafe, raises: [].} =
      p.region = "eu"
      p.tags.add("store")
    ).get()
    check upd.region == "eu" and upd.tags == @["fast", "store"]
    check col.get("p001").get() == upd
    check col.stat("p001").get().version == 2'u64
    check col.countExact("by_region", "us").get() == 2
    check col.countExact("by_tag", "store").get() == 3
    check col.update("nope", proc(p: var M2Peer) {.gcsafe, raises: [].} = discard).error.kind == cowNotFound
    check col.putIfAbsent("new", M2Peer(region: "ap")).get()
    check not col.putIfAbsent("new", M2Peer(region: "zz")).get()
    check col.get("new").get().region == "ap"
    check col.countExact("by_region", "ap").get() == 1
    let ver = col.stat("new").get().version
    col.putIfVersion("new", ver, M2Peer(region: "sa")).get()
    check col.get("new").get().region == "sa"
    check col.countExact("by_region", "ap").get() == 0 and col.countExact("by_region", "sa").get() == 1
    check col.putIfVersion("new", ver, M2Peer(region: "xx")).error.kind == cowVersionMismatch
    check col.putIfVersion("ghost", 1'u64, M2Peer()).error.kind == cowNotFound
    check col.get("new").get().region == "sa"
    check col.verifyCollection().get() == 7

  test "clear wipes records and every index generation but keeps the catalog; dropCollection wipes the namespace":
    let (v, col) = m2Fill(12)
    defer: v.close()
    let other = openCollection[M2Peer](v, "other", m2EncPeer, m2DecPeer, m2PeerIndexes()).get()
    other.put("x", m2Peer(1)).get()
    check col.clear().get() == 12
    check col.count().get() == 0
    check col.countExact("by_region", "eu").get() == 0
    check col.countPrefix("by_tag", "").get() == 0
    check col.verifyCollection().get() == 0
    col.put("again", m2Peer(2)).get()
    check col.queryExact("by_region", "eu").get().len == 1
    check other.count().get() == 1
    col.dropCollection().get()
    check v.countPrefix(encodeString("peers")).get() == 0
    check col.put("x", m2Peer(1)).error.kind == cowSchemaMismatch
    check other.get("x").get() == m2Peer(1)
    let reopened = openCollection[M2Peer](v, "peers", m2EncPeer, m2DecPeer, m2PeerIndexes()).get()
    check reopened.count().get() == 0
    reopened.put("fresh", m2Peer(4)).get()
    check reopened.countExact("by_region", "eu").get() == 1

  test "countExact, countPrefix and countRange read no record (zero decode) and their At variants see the snapshot":
    let (v, col) = m2Fill(30)
    defer: v.close()
    m2DecodeCalls = 0
    check col.countExact("by_region", "eu").get() == 15
    check col.countExact("by_tag", "fast").get() == 20
    check col.countExact("by_tag", "none").get() == 0
    check col.countPrefix("by_tag", "st").get() == 10
    check col.countPrefix("by_region", "").get() == 30
    check col.countRange("by_region", "a", "f").get() == 15
    check col.countRange("by_tag", "fast", "store").get() == 20
    check m2DecodeCalls == 0
    check col.countExact("missing_index", "x").error.kind == cowNotFound
    let snap = v.snapshot().get()
    for i in 0 ..< 10:
      check col.del(m2Pk(i)).get()
    check col.countExact("by_region", "eu").get() == 10
    check col.countExactAt(snap, "by_region", "eu").get() == 15
    check col.countPrefixAt(snap, "by_tag", "st").get() == 10
    check col.countRangeAt(snap, "by_region", "a", "f").get() == 15
    check col.countAt(snap).get() == 30 and col.count().get() == 20
    check v.releaseSnapshot(snap).isOk
    check col.countExactAt(snap, "by_region", "eu").error.kind == cowStaleHandle

  test "snapshot-pinned At queries return exactly what the live queries returned at snapshot time":
    let (v, col) = m2Fill(24)
    defer: v.close()
    let snap = v.snapshot().get()
    let liveKeys = col.keys().get()
    let liveScan = col.scanPrimary(Opt.some("p005"), Opt.some("p015")).get()
    let liveExact = col.queryExact("by_region", "eu").get()
    let livePrefix = col.queryPrefix("by_tag", "st").get()
    let liveRange = col.queryRange("by_region", "a", "f").get()
    let liveInter = col.intersect(@[eqTerm("by_region", "eu"), eqTerm("by_tag", "fast")]).get()
    for i in 0 ..< 24:
      if i mod 4 == 0:
        check col.del(m2Pk(i)).get()
      else:
        col.put(m2Pk(i), M2Peer(region: "zz", score: -1)).get()
    col.put("late", m2Peer(0)).get()
    check col.existsAt(snap, "p000").get() and not col.exists("p000")
    check not col.existsAt(snap, "late").get()
    check col.countAt(snap).get() == 24
    check col.keysAt(snap).get() == liveKeys
    check col.scanPrimaryAt(snap, Opt.some("p005"), Opt.some("p015")).get() == liveScan
    check col.scanPrimaryAt(snap, "p005", "p015").get() == liveScan
    check col.queryExactAt(snap, "by_region", "eu").get() == liveExact
    check col.queryPrefixAt(snap, "by_tag", "st").get() == livePrefix
    check col.queryRangeAt(snap, "by_region", "a", "f").get() == liveRange
    let inter = col.intersectAt(snap, @[eqTerm("by_region", "eu"), eqTerm("by_tag", "fast")]).get()
    check inter.items == liveInter.items
    var visited = 0
    discard col.eachPrimaryAt(snap, proc(pk: string, val: M2Peer): bool {.gcsafe, raises: [].} =
      {.cast(gcsafe).}:
        inc visited
      true).get()
    check visited == 24
    var byIdx = 0
    discard col.eachByIndexAt(snap, "by_region", proc(pk: string, val: M2Peer): bool {.gcsafe, raises: [].} =
      {.cast(gcsafe).}:
        inc byIdx
      val.region == "eu"
    , startVal = Opt.some("eu"), stopVal = Opt.some("ev")).get()
    check byIdx == 12
    check m2Pks(col.queryExact("by_region", "eu").get()) == @["late"]
    check v.releaseSnapshot(snap).isOk
    check col.queryExactAt(snap, "by_region", "eu").error.kind == cowStaleHandle

  test "keyset pagination with afterPk on queryExact(At) and intersect(At), forward and reverse":
    let (v, col) = m2Fill(60)
    defer: v.close()
    let all = m2Pks(col.queryExact("by_region", "eu").get())
    check all.len == 30
    var paged: seq[string]
    var after = ""
    while true:
      let page = col.queryExact("by_region", "eu", limit = 7, afterPk = after).get()
      if page.len == 0: break
      paged.add(m2Pks(page))
      after = page[^1].pk
    check paged == all
    var revPaged: seq[string]
    after = ""
    while true:
      let page = col.queryExact("by_region", "eu", limit = 4, reverse = true, afterPk = after).get()
      if page.len == 0: break
      revPaged.add(m2Pks(page))
      after = page[^1].pk
    check revPaged == reversed(all)
    # An afterPk that is not in the index starts at the next key.
    check col.queryExact("by_region", "eu", limit = 1, afterPk = "p0011").get()[0].pk == "p002"
    check col.queryExact("by_region", "eu", limit = 1, afterPk = "p011").get()[0].pk == "p012"
    let snap = v.snapshot().get()
    check m2Pks(col.queryExactAt(snap, "by_region", "eu", limit = 3, afterPk = "p010").get()) == @["p012", "p014", "p016"]
    let terms = @[eqTerm("by_region", "eu"), eqTerm("by_tag", "store")]
    let allInter = m2Pks(col.intersect(terms).get().items)
    check allInter.len == 10
    var interPaged: seq[string]
    after = ""
    while true:
      let page = col.intersect(terms, limit = 3, afterPk = after).get().items
      if page.len == 0: break
      interPaged.add(m2Pks(page))
      after = page[^1].pk
    check interPaged == allInter
    check m2Pks(col.intersectAt(snap, terms, limit = 2, afterPk = allInter[4]).get().items) == allInter[5 .. 6]
    check v.releaseSnapshot(snap).isOk

  test "CollectionIndexCursor walks (value, pk) entries with bounds, reverse, seek, prev, afterValue/afterPk pages, and releases its snapshot":
    let (v, col) = m2Fill(9)
    defer: v.close()
    check v.stats().liveSnapshots == 0
    let ic = col.openIndexCursor("by_tag").get()
    check v.stats().liveSnapshots == 1
    var entries: seq[(string, string)]
    while ic.valid():
      entries.add((ic.indexValue(), ic.pk()))
      discard ic.next()
    check ic.status().isOk
    check entries.len == 9
    check entries[0] == ("fast", "p000") and entries[5] == ("fast", "p007")
    check entries[6] == ("store", "p000") and entries[^1] == ("store", "p006")
    check ic.seek("fast", "p004") and ic.pk() == "p004"
    check ic.read().get() == m2Peer(4)
    check ic.prev() and ic.pk() == "p003"
    check ic.seek("store") and ic.indexValue() == "store" and ic.pk() == "p000"
    ic.close()
    ic.close()
    check v.stats().liveSnapshots == 0 and not ic.valid()
    let bounded = col.openIndexCursor("by_tag", lo = "g", hi = "t").get()
    check bounded.indexValue() == "store" and bounded.pk() == "p000"
    var bcount = 0
    while bounded.valid():
      inc bcount
      discard bounded.next()
    check bcount == 3
    bounded.close()
    let rev = col.openIndexCursor("by_tag", reverse = true).get()
    check rev.indexValue() == "store" and rev.pk() == "p006"
    rev.close()
    # Pages: start strictly after the last (value, pk) of the previous page.
    var pagedEntries: seq[(string, string)]
    var lastValue = ""
    var lastPk = ""
    while true:
      let page = col.openIndexCursor("by_tag", afterValue = lastValue, afterPk = lastPk).get()
      var got = 0
      while page.valid() and got < 4:
        pagedEntries.add((page.indexValue(), page.pk()))
        lastValue = page.indexValue()
        lastPk = page.pk()
        inc got
        discard page.next()
      page.close()
      if got == 0: break
    check pagedEntries == entries
    # A snapshot cursor reads the records of its snapshot.
    let snap = v.snapshot().get()
    col.put("p000", M2Peer(region: "ap", score: 7)).get()
    let sc = col.openIndexCursorAt(snap, "by_region", lo = "eu", hi = "ev").get()
    check sc.pk() == "p000" and sc.read().get() == m2Peer(0)
    sc.close()
    check v.releaseSnapshot(snap).isOk
    check col.openIndexCursor("no_such_index").error.kind == cowNotFound
    # Destruction without close() releases the snapshot too.
    block:
      let leaked = col.openIndexCursor("by_region").get()
      check leaked.valid()
    check v.stats().liveSnapshots == 0

  test "read-only collections never write, on a read-only Volume and as a writable follower handle":
    let dir = getTempDir() / ("cow_m2_rocol_" & $getCurrentProcessId())
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)
    block:
      let v = openVolume(dir, deleteData = true).get()
      let col = openCollection[M2Peer](v, "peers", indexes = m2PeerIndexes()).get()
      for i in 0 ..< 6:
        col.put(m2Pk(i), m2Peer(i)).get()
      v.closeChecked(flushFirst = true).get()
    block:
      let v = openVolume(dir, readOnly = true).get()
      defer: v.close()
      let col = openCollection[M2Peer](v, "peers", indexes = m2PeerIndexes()).get()
      check col.isReadOnly()
      check col.get("p001").get() == m2Peer(1)
      check col.queryExact("by_region", "eu").get().len == 3
      check col.countExact("by_tag", "fast").get() == 4
      check col.verifyCollection().get() == 6
      check col.put("x", m2Peer(1)).error.kind == cowReadOnly
      check col.putBatch([("x", m2Peer(1))]).error.kind == cowReadOnly
      check col.update("p001", proc(p: var M2Peer) {.gcsafe, raises: [].} = discard).error.kind == cowReadOnly
      check col.putIfAbsent("x", m2Peer(1)).error.kind == cowReadOnly
      check col.putIfVersion("p001", 1'u64, m2Peer(1)).error.kind == cowReadOnly
      check col.del("p001").error.kind == cowReadOnly
      check col.delBatch(["p001"]).error.kind == cowReadOnly
      check col.forceDelete("p001").error.kind == cowReadOnly
      check col.clear().error.kind == cowReadOnly
      check col.dropCollection().error.kind == cowReadOnly
      check col.dropIndex("old").error.kind == cowReadOnly
      check col.rebuildIndex("by_region").error.kind == cowReadOnly
      check col.rebuildAllIndexes().error.kind == cowReadOnly
      check col.cleanupOrphanGenerations().error.kind == cowReadOnly
      check openCollection[M2Peer](v, "absent", indexes = m2PeerIndexes()).error.kind == cowNotFound
      let fewer = @[m2PeerIndexes()[0]]
      check openCollection[M2Peer](v, "peers", indexes = fewer).error.kind == cowSchemaMismatch
      check openCollection[M2Peer](v, "peers", indexes = fewer, autoSyncIndexes = true).error.kind == cowReadOnly
    block:
      let v = openVolume(dir).get()
      defer: v.close()
      let st0 = v.stats()
      let col = openCollection[M2Peer](v, "peers", indexes = m2PeerIndexes(), readOnly = true).get()
      check col.isReadOnly() and not v.isReadOnly()
      check col.put("x", m2Peer(1)).error.kind == cowReadOnly
      check openCollection[M2Peer](v, "absent", indexes = m2PeerIndexes(), readOnly = true).error.kind == cowNotFound
      let st1 = v.stats()
      check st1.pendingOps == st0.pendingOps and st1.writtenFrameSeq == st0.writtenFrameSeq
      check st1.liveKeys == st0.liveKeys

  test "a plain openCollection of a matching catalog never writes; orphan cleanup runs only on request":
    let (v, col) = m2Fill(5)
    defer: v.close()
    discard v.flush().get()
    # An orphan index generation, as an interrupted rebuild leaves it.
    let orphan = encodeString("peers") & "i\x00" & encodeString("by_region") & encodeU64(999'u64) &
      encodeString("eu") & "p000"
    discard v.put(orphan, "").get()
    discard v.flush().get()
    let st0 = v.stats()
    let plain = openCollection[M2Peer](v, "peers", m2EncPeer, m2DecPeer, m2PeerIndexes()).get()
    let st1 = v.stats()
    check st1.pendingOps == st0.pendingOps and st1.writtenFrameSeq == st0.writtenFrameSeq
    check v.exists(orphan)
    check plain.cleanupOrphanGenerations().get() == 1
    check not v.exists(orphan)
    check plain.cleanupOrphanGenerations().get() == 0
    discard v.put(orphan, "").get()
    discard openCollection[M2Peer](v, "peers", m2EncPeer, m2DecPeer, m2PeerIndexes(), autoSyncIndexes = true).get()
    check not v.exists(orphan)
    check col.verifyCollection().get() == 5

  test "ZoneMap binary field overloads match the string forms, and one-shot key decoders round-trip and refuse extra bytes":
    var zm = initZoneMap(1'u64, @[(field: "hash", expectedItems: 64, fpRate: 0.0001)])
    let h1 = @[0x00'u8, 0xFF, 0x10, 0x20]
    let h2 = @[0x01'u8, 0x02, 0x03]
    zm.observeField("hash", h1)
    zm.observeKey("k")
    check zm.mightHaveField("hash", h1)
    check zm.mightHaveField("hash", cowString(h1))
    check zm.mightHaveField("unregistered", h2)
    var q1: ZoneQuery
    q1.addFieldEq("hash", h1)
    check zm.matches(q1)
    var q2: ZoneQuery
    q2.addFieldIn("hash", @[h2, h1])
    check zm.matches(q2)
    var q3: ZoneQuery
    q3.addFieldEq("hash", cowString(h1))
    check q3.clauses == q1.clauses
    check decodeBool(encodeBool(true)).get()
    check decodeU8(encodeU8(200'u8)).get() == 200'u8
    check decodeDescU8(encodeDescU8(7'u8)).get() == 7'u8
    check decodeU16(encodeU16(60000'u16)).get() == 60000'u16
    check decodeDescU16(encodeDescU16(3'u16)).get() == 3'u16
    check decodeU32(encodeU32(4_000_000_000'u32)).get() == 4_000_000_000'u32
    check decodeDescU32(encodeDescU32(9'u32)).get() == 9'u32
    check decodeU64(encodeU64(high(uint64))).get() == high(uint64)
    check decodeDescU64(encodeDescU64(11'u64)).get() == 11'u64
    check decodeI8(encodeI8(-100'i8)).get() == -100'i8
    check decodeDescI8(encodeDescI8(-1'i8)).get() == -1'i8
    check decodeI16(encodeI16(-30000'i16)).get() == -30000'i16
    check decodeDescI16(encodeDescI16(5'i16)).get() == 5'i16
    check decodeI32(encodeI32(low(int32))).get() == low(int32)
    check decodeDescI32(encodeDescI32(-77'i32)).get() == -77'i32
    check decodeI64(encodeI64(low(int64))).get() == low(int64)
    check decodeDescI64(encodeDescI64(123'i64)).get() == 123'i64
    check decodeF32(encodeF32(-1.5'f32)).get() == -1.5'f32
    check decodeDescF32(encodeDescF32(2.25'f32)).get() == 2.25'f32
    check decodeF64(encodeF64(3.14)).get() == 3.14
    check decodeDescF64(encodeDescF64(-0.5)).get() == -0.5
    check decodeString(encodeString("a\x00b")).get() == "a\x00b"
    check decodeDescString(encodeDescString("zz\x00")).get() == "zz\x00"
    check decodeBytes(encodeBytes(@[0'u8, 1, 255])).get() == @[0'u8, 1, 255]
    check decodeDescBytes(encodeDescBytes(@[9'u8, 0])).get() == @[9'u8, 0]
    check decodeU64(encodeU64(1'u64) & "x").error.kind == cowCodec
    check decodeU64(encodeU64(1'u64)[0 ..< 7]).error.kind == cowCodec
    check decodeString(encodeString("a") & encodeString("b")).error.kind == cowCodec
    check decodeString("unterminated").error.kind == cowCodec
    check decodeBool("\x02").error.kind == cowCodec
    check decodeI32("").error.kind == cowCodec
