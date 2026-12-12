import std/[algorithm, os, random, tables, unittest]
import ../cow
import ../cow/btree

suite "nim-cow BTree and Volume Tier 2 ordered KV ops":
  test "BTree unsigned byte ordering and prefixStop edge cases":
    var t = initBTree[string, int]()
    let keys = @[
      "\xFF\xFF",
      "\x80",
      "\x7F",
      "\x00\x00",
      "\x00",
      "",
      "\x01\x00\xFF",
      "\x01\x01",
    ]
    for i, k in keys:
      check not t.put(k, i)
    check t.len == keys.len

    var gotKeys: seq[string]
    for k in t.keys:
      gotKeys.add(k)
    check gotKeys == @[
      "",
      "\x00",
      "\x00\x00",
      "\x01\x00\xFF",
      "\x01\x01",
      "\x7F",
      "\x80",
      "\xFF\xFF",
    ]

    let p0 = prefixStop("")
    check not p0.hasStop
    let p1 = prefixStop("\xFF\xFF")
    check not p1.hasStop
    let p2 = prefixStop("\x01\xFF")
    check p2.hasStop and p2.stop == "\x02"
    let p3 = prefixStop("abc")
    check p3.hasStop and p3.stop == "abd"

  test "BTree 5000-op randomized differential fuzz against sorted reference map":
    proc runFuzz() =
      var rng = initRand(0xC0FFEE42'i64)
      var bt = initBTree[string, int]()
      var refMap = initTable[string, int]()

      proc randKey(): string =
        let n = rng.rand(1 .. 5)
        result = newString(n)
        for i in 0 ..< n:
          result[i] = char(rng.rand(0 .. 31))

      for step in 0 ..< 5000:
        let op = rng.rand(0 .. 9)
        if op <= 5:
          let k = randKey()
          let v = step
          let had = k in refMap
          check bt.put(k, v) == had
          refMap[k] = v
        elif op <= 7:
          let k =
            if refMap.len > 0 and rng.rand(1) == 0:
              var ks: seq[string]
              for rk in refMap.keys:
                ks.add(rk)
              ks[rng.rand(0 ..< ks.len)]
            else:
              randKey()
          var removed = -1
          let had = k in refMap
          let refVal = if had: refMap[k] else: -1
          let didDel = bt.del(k, removed)
          check didDel == had
          if had:
            check removed == refVal
            refMap.del(k)
        else:
          let a = randKey()
          let b = randKey()
          let (lo, hi) = if a <= b: (a, b) else: (b, a)
          var expected: seq[(string, int)]
          for k, v in refMap.pairs:
            if k >= lo and k < hi:
              expected.add((k, v))
          expected.sort(proc(x, y: (string, int)): int = cmp(x[0], y[0]))

          let fwd = bt.scanRange(hasStart = true, startKey = lo, hasStop = true, stopKey = hi, reverse = false)
          check fwd == expected
          let rev = bt.scanRange(hasStart = true, startKey = lo, hasStop = true, stopKey = hi, reverse = true)
          var expRev = expected
          expRev.reverse()
          check rev == expRev
          check bt.countRange(hasStart = true, startKey = lo, hasStop = true, stopKey = hi) == expected.len

          var streamed: seq[(string, int)]
          bt.forEachRange(
            proc(k: string, v: int): bool {.gcsafe, raises: [].} =
              streamed.add((k, v))
              streamed.len < 3,
            hasStart = true,
            startKey = lo,
            hasStop = true,
            stopKey = hi,
            reverse = true,
          )
          let wantLim = min(3, expRev.len)
          check streamed == expRev[0 ..< wantLim]

        check bt.len == refMap.len

      var allKeys: seq[string]
      for k in refMap.keys:
        allKeys.add(k)
      rng.shuffle(allKeys)
      for k in allKeys:
        check bt.del(k)
      check bt.len == 0
      var mk: string
      var mv: int
      check not bt.minEntry(mk, mv)
      check not bt.maxEntry(mk, mv)
    runFuzz()

  test "Volume scanPrefix, scanRange, WriteBatch delPrefix ordering, putEx, and autoCompactWalBytes":
    let dir = getTempDir() / ("nim_cow_tier2_test_" & $getCurrentProcessId())
    if dirExists(dir):
      removeDir(dir)
    defer:
      if dirExists(dir):
        removeDir(dir)

    let v = openVolume(dir = dir, autoCompactWalBytes = 256, autoCompactWalRatio = 0).get()
    defer:
      v.close()

    let p1 = v.putEx("sds/ch1/001", cowBytes("m1")).get()
    check not p1.replaced
    let p2 = v.putEx("sds/ch1/001", cowBytes("m1-v2")).get()
    check p2.replaced
    discard v.put("sds/ch1/002", "m2").get()
    discard v.put("sds/ch1/003", "m3").get()
    discard v.put("sds/ch2/001", "c2-1").get()
    discard v.put("rln/id", "nonce-1").get()
    discard v.flush(sync = true).get()

    let ch1Asc = v.scanPrefix("sds/ch1/").get()
    check ch1Asc.len == 3
    check ch1Asc[0].key == "sds/ch1/001"
    check ch1Asc[2].key == "sds/ch1/003"
    check v.readString(ch1Asc[0].handle).get() == "m1-v2"

    let ch1Desc = v.scanPrefix("sds/ch1/", reverse = true, limit = 2).get()
    check ch1Desc.len == 2
    check ch1Desc[0].key == "sds/ch1/003"
    check ch1Desc[1].key == "sds/ch1/002"
    check v.countPrefix("sds/ch1/").get() == 3

    # Atomic WriteBatch: delPrefix followed by put in same prefix preserves exact order!
    var batch: WriteBatch
    batch.delPrefix("sds/ch1/")
    batch.put("sds/ch1/fresh", "after-clear")
    v.commit(batch, flushNow = true).get()

    check v.countPrefix("sds/ch1/").get() == 1
    check v.readString(v.lookup("sds/ch1/fresh").get()).get() == "after-clear"
    check v.exists("sds/ch2/001")

    # Auto-compaction keeps WAL bounded on disk!
    for i in 0 ..< 40:
      discard v.put("spam/" & $i, "payload-data-0123456789").get()
      discard v.flush(sync = false).get()
    check v.stats().walBytes < 256
    check v.stats().snapshotBytes > 0

    # Reopen from disk and confirm DelRange + auto-compacted state survived cleanly!
    v.close()
    let v2 = openVolume(dir = dir, autoCompactWalBytes = 256).get()
    defer:
      v2.close()
    check v2.countPrefix("sds/ch1/").get() == 1
    check v2.readString(v2.lookup("sds/ch1/fresh").get()).get() == "after-clear"
    check v2.countPrefix("spam/").get() == 40

    # Verify DelRange WAL replay after crash() (with torn tail) in RAM mode!
    let vr = openVolume(dir = "").get()
    defer:
      vr.close()
    discard vr.put("k/1", "a").get()
    discard vr.put("k/2", "b").get()
    discard vr.put("keep", "z").get()
    discard vr.flush().get()
    check vr.delPrefix("k/").get() == 2
    discard vr.flush().get()
    discard vr.put("unflushed", "drop-me").get()
    let cr = vr.crash(corruptTail = true).get()
    check cr.truncatedTail
    check not vr.exists("k/1")
    check not vr.exists("k/2")
    check not vr.exists("unflushed")
    check vr.readString(vr.lookup("keep").get()).get() == "z"

  test "Persistent CoW BTree snapshot isolation, exact refcount conservation, and cursor safety after clear":
    proc runCowBTreeTest() =
      type RefTracker = object
        refs: Table[int, int]
        liveTotal: int

      proc onRetain(ctx: pointer, v: int) {.gcsafe, raises: [].} =
        let tr = cast[ptr RefTracker](ctx)
        tr.refs[v] = tr.refs.getOrDefault(v) + 1
        inc tr.liveTotal

      proc onRelease(ctx: pointer, v: int) {.gcsafe, raises: [].} =
        let tr = cast[ptr RefTracker](ctx)
        let cur = tr.refs.getOrDefault(v)
        doAssert cur > 0, "over-released value " & $v
        if cur == 1:
          tr.refs.del(v)
        else:
          tr.refs[v] = cur - 1
        dec tr.liveTotal

      var tracker = RefTracker(refs: initTable[int, int](), liveTotal: 0)
      let ctx = addr tracker
      var rng = initRand(0x51A9_C011'i64)
      var live = initBTree[string, int]()
      var liveOracle = initTable[string, int]()
      var snaps: seq[tuple[tree: BTree[string, int], oracle: Table[string, int]]]
      var nextVal = 1

      # Pre-seed 3,500 keys so the B-tree reaches height >= 3 (root -> internal -> leaf),
      # ensuring subsequent CoW splits/merges exercise multi-level internal-node path copying!
      for i in 0 ..< 3500:
        let k = "k" & $i
        let v = nextVal
        inc nextVal
        onRetain(ctx, v)
        var oldV = 0
        check not live.putCow(k, v, oldV, ctx, onRetain, onRelease)
        liveOracle[k] = v
      check live.len == 3500
      snaps.add((live.cloneShallow(), liveOracle))

      for step in 0 ..< 6000:
        let k = "k" & $(rng.rand(0 .. 4499))
        let op = rng.rand(0 .. 11)
        if op <= 4:
          let v = nextVal
          inc nextVal
          onRetain(ctx, v)
          var oldV = 0
          let replaced = live.putCow(k, v, oldV, ctx, onRetain, onRelease)
          check replaced == (k in liveOracle)
          if replaced:
            check oldV == liveOracle[k]
            onRelease(ctx, oldV)
          liveOracle[k] = v
        elif op <= 7:
          var removed = 0
          let didDel = live.delCow(k, removed, ctx, onRetain, onRelease)
          check didDel == (k in liveOracle)
          if didDel:
            check removed == liveOracle[k]
            onRelease(ctx, removed)
            liveOracle.del(k)
        elif op == 8:
          let existed = live.ensurePathUniqueCow(k, ctx, onRetain, onRelease)
          check existed == (k in liveOracle)
        elif op == 9:
          if snaps.len < 5:
            snaps.add((live.cloneShallow(), liveOracle))
        else:
          if snaps.len > 0:
            let idx = rng.rand(0 ..< snaps.len)
            # Verify snapshot contents match its exact frozen oracle!
            check snaps[idx].tree.len == snaps[idx].oracle.len
            for okKey, okVal in snaps[idx].oracle.pairs:
              var got = 0
              check snaps[idx].tree.tryGet(okKey, got)
              check got == okVal
            snaps[idx].tree.clearCow(ctx, onRelease)
            snaps.del(idx)

      # Release all remaining snapshots and live tree -> refcounts must hit exact 0!
      for i in 0 ..< snaps.len:
        check snaps[i].tree.len == snaps[i].oracle.len
        snaps[i].tree.clearCow(ctx, onRelease)
      snaps.setLen(0)
      live.clearCow(ctx, onRelease)
      check tracker.liveTotal == 0
      check tracker.refs.len == 0

      # Cursor safety after t.clear(), t.del() merges, and t leaving scope!
      var orphanCur: BTreeCursor[string, int]
      block:
        var tmp = initBTree[string, int]()
        for i in 0 ..< 500:
          discard tmp.put("item-" & $i, i)
        orphanCur = initCursor(tmp)
        check orphanCur.seekFirst()
        # Mutate & clear `tmp` while `orphanCur` is live!
        for i in 0 ..< 250:
          discard tmp.del("item-" & $i)
        tmp.clear()
        check tmp.len == 0
      var seen = 0
      while orphanCur.valid:
        inc seen
        discard orphanCur.next()
      check seen == 500
      orphanCur.close()
      check not orphanCur.valid
    runCowBTreeTest()
