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

  test "6) cow/codec default binary serializer (nested structs/enums/seqs/arrays) & Volume.scanBetween":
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

    # Zero-boilerplate Collection using default cow/codec + bounded scanBetween!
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

    # Bounded scanBetween / countBetween / openBetweenCursor
    for k in ["a", "b", "c", "d", "e"]:
      discard vol.put("rng/" & k, cowBytes(k)).get()
    let between = vol.scanBetween("rng/b", "rng/e").get()
    check between.mapIt(it.key) == @["rng/b", "rng/c", "rng/d"]
    check vol.countBetween("rng/b", "rng/e").get() == 3
    let bc = vol.openBetweenCursor("rng/b", "rng/d").get()
    var bKeys: seq[string]
    while bc.valid():
      bKeys.add(bc.key())
      discard bc.next()
    bc.close()
    check bKeys == @["rng/b", "rng/c"]
