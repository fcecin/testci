import std/[os, unittest]
import ../cow

# Verify top-level withVolume works outside any proc!
var topLevelRead = ""
withVolume(topVol):
  topVol["eggs"] = "6"
  topLevelRead = topVol["eggs"]
doAssert topLevelRead == "6"

proc failingCloseHook(ctx: pointer, v: Volume): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
  err(cowErr(cowIo, "simulated close flush failure"))

proc failingSegCloseHook(ctx: pointer, s: SegmentStore): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
  err(cowErr(cowIo, "simulated segment close failure"))

suite "nim-cow ergonomic sugar layer (cow/sugar)":
  test "withVolume, map operators, sync, compact, and persistence across restarts":
    let dir = getTempDir() / ("nim_cow_sugar_1_" & $getCurrentProcessId())
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)

    withVolume(vol, dir):
      vol["eggs"] = "6"
      vol["hens"] = "12"
      vol[42'u64] = "forty-two"
      vol["raw"] = cowBytes("bin")
      check:
        vol["eggs"] == "6"
        vol[42'u64] == "forty-two"
        vol["raw"] == "bin"
        "eggs" in vol
        42'u64 in vol
        "milk" notin vol
        vol.len == 4
        vol.getOrDefault("eggs", "0") == "6"
        vol.getOrDefault("milk", "0") == "0"
      vol.sync()
      vol["milk"] = "2" # unflushed!

    # Reopen: flushed keys survive, unflushed "milk" vanished
    withVolume(vol, dir):
      check:
        "eggs" in vol
        vol["eggs"] == "6"
        vol[42'u64] == "forty-two"
        "milk" notin vol
        vol.len == 4
      vol.delete("hens")
      vol.delete(42'u64)
      vol.delete("nonexistent")
      check vol.len == 2
      vol.compact()

    withVolume(vol, dir):
      check:
        vol.len == 2
        "hens" notin vol
        42'u64 notin vol
        vol["eggs"] == "6"

  test "withVolume exception safety, lock release, and closeChecked error propagation":
    let dir = getTempDir() / ("nim_cow_sugar_2_" & $getCurrentProcessId())
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)

    # 1. Body exception is never masked and still releases the directory lock
    var caughtCustom = false
    try:
      withVolume(vol, dir):
        vol["k"] = "v"
        raise newException(ValueError, "boom inside body")
    except ValueError as e:
      caughtCustom = (e.msg == "boom inside body")
    check caughtCustom

    # Reopening immediately proves lock was released and unflushed write was dropped
    withVolume(vol, dir):
      check "k" notin vol

    # 2. Normal exit propagates onClose error as CowException
    var caughtCloseErr = false
    try:
      withVolume(vol, dir, hooks = VolumeHooks(onClose: failingCloseHook)):
        vol["x"] = "1"
    except CowException as e:
      caughtCloseErr = (e.err.kind == cowIo)
    check caughtCloseErr

    # 3. Missing key raises CowException(cowNotFound); bit-rot raises CowException(cowBitRot) even in getOrDefault
    withVolume(vol):
      var notFound = false
      try:
        discard vol["absent"]
      except CowException as e:
        notFound = (e.err.kind == cowNotFound)
      check notFound

      vol["fragile"] = "ok"
      let h = vol.lookup("fragile").get()
      check vol.injectBitRot(h).isOk
      var bitRot = false
      try:
        discard vol.getOrDefault("fragile", "fallback")
      except CowException as e:
        bitRot = (e.err.kind == cowBitRot)
      check bitRot

  test "withSnapshot, withCursor, withPrefixCursor, and MVCC iterators (including break)":
    withVolume(vol):
      vol["plot:01"] = "apples"
      vol["plot:02"] = "pears"
      vol["plot:03"] = "oats"
      vol["other:9"] = "barn"

      vol.withSnapshot(snap):
        vol["plot:01"] = "cider"
        check:
          vol[snap, "plot:01"] == "apples"
          vol["plot:01"] == "cider"
          vol.stats().liveSnapshots == 1
      check vol.stats().liveSnapshots == 0

      # Snapshot still released if body raises
      try:
        vol.withSnapshot(snap):
          check vol.stats().liveSnapshots == 1
          raise newException(ValueError, "abort snap")
      except ValueError:
        discard
      check vol.stats().liveSnapshots == 0

      # pairs iterator: mutating mid-loop never disturbs pinned snapshot; break releases cursor!
      var seenAll: seq[string]
      for k, v in vol:
        seenAll.add(k & "=" & v)
        if k == "plot:01":
          vol["plot:04"] = "added-mid-loop"
      check seenAll == @["other:9=barn", "plot:01=cider", "plot:02=pears", "plot:03=oats"]
      check vol.stats().liveSnapshots == 0

      var early: seq[string]
      for k, v in vol.prefix("plot:"):
        early.add(k)
        if early.len == 2:
          break
      check early == @["plot:01", "plot:02"]
      check vol.stats().liveSnapshots == 0

      var revKeys: seq[string]
      vol.withPrefixCursor("plot:", cur, reverse = true):
        while cur.valid():
          revKeys.add(cur.key())
          discard cur.next()
      check revKeys == @["plot:04", "plot:03", "plot:02", "plot:01"]
      check vol.stats().liveSnapshots == 0

  test "withBatch commits atomically and rolls back on exception":
    let dir = getTempDir() / ("nim_cow_sugar_3_" & $getCurrentProcessId())
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)

    withVolume(vol, dir):
      vol.withBatch(b, flushNow = true):
        b.put("barn:eggs", "0")
        b.put("market:eggs", "6")
      check:
        vol["barn:eggs"] == "0"
        vol["market:eggs"] == "6"
        vol.stats().durableFrameSeq == 1'u64

      try:
        vol.withBatch(b, flushNow = true):
          b.put("barn:eggs", "999")
          raise newException(ValueError, "cancel batch")
      except ValueError:
        discard
      check:
        vol["barn:eggs"] == "0"
        vol.stats().durableFrameSeq == 1'u64

      block cancelBatch:
        vol.withBatch(b, flushNow = true):
          b.put("barn:eggs", "777")
          break cancelBatch
      check:
        vol["barn:eggs"] == "0"
        vol.stats().durableFrameSeq == 1'u64

  test "Collection[T] sugar operators and withSegmentStore":
    type Plot = object
      valley: string
      crop: string

    let segDir = getTempDir() / ("nim_cow_sugar_seg_" & $getCurrentProcessId())
    if dirExists(segDir): removeDir(segDir)
    defer:
      if dirExists(segDir): removeDir(segDir)

    withVolume(vol):
      let plots = openCollection[Plot](vol, "plots").get()
      plots["p1"] = Plot(valley: "north", crop: "apples")
      check:
        "p1" in plots
        plots["p1"].crop == "apples"
      plots.delete("p1")
      check "p1" notin plots
      var missing = false
      try:
        discard plots["p1"]
      except CowException as e:
        missing = (e.err.kind == cowNotFound)
      check missing

    var savedLoc: SegmentLoc
    withSegmentStore(segs, segDir, hooks = syncOnRotate(syncOnClose = true)):
      savedLoc = segs.append(1'u64, "2026-12-12 | rain 4mm").get()

    withSegmentStore(segs, segDir):
      check:
        segs[savedLoc] == "2026-12-12 | rain 4mm"
        segs.readString(savedLoc).get() == "2026-12-12 | rain 4mm"

    withVolume(vol):
      vol["eggs"] = "06"
      let v1 = vol.stat("eggs").get().version
      discard vol.patch("eggs", 1, "9").get()
      check vol["eggs"] == "09"
      let v2 = vol.stat("eggs").get().version
      check vol.putIfVersion("eggs", v1, "99").isErr
      discard vol.putIfVersion("eggs", v2, "11").get()
      check vol["eggs"] == "11"

    withEphemeralVolume(eph, maxBytes = 1024'u64 * 1024'u64):
      for i in 1 .. 250:
        eph["tick"] = $i
      check:
        not eph.tracksWal()
        eph["tick"] == "250"
        eph.stats().pendingOps == 0
      var syncRejected = false
      try:
        eph.sync()
      except CowException as e:
        syncRejected = (e.err.kind == cowInvalidArg)
      check syncRejected

    # SegmentStore close error propagates on normal exit
    var caughtSegClose = false
    try:
      withSegmentStore(segs, segDir, hooks = SegmentHooks(onClose: failingSegCloseHook)):
        discard segs.listSegments()
    except CowException as e:
      caughtSegClose = (e.err.kind == cowIo)
    check caughtSegClose

  test "H2/H3 regressions: strict {.raises: [CowException].}, loop break propagation, withTx, and Collection sugar parity":
    # Regression (H2): withVolume / withEphemeralVolume / withSegmentStore must
    # compile inside strict `{.raises: [CowException].}` procs (no CatchableError/Defect widen).
    proc strictRaisesCheck(dir: string): string {.raises: [CowException].} =
      withVolume(v, dir):
        v["strict"] = "ok"
        v.sync()
        result = v["strict"]
      withEphemeralVolume(e):
        e["tmp"] = "yes"
        doAssert e["tmp"] == "yes"
      withSegmentStore(s):
        discard s.listSegments()

    let dir = getTempDir() / ("nim_cow_sugar_h2h3_" & $getCurrentProcessId())
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)
    check strictRaisesCheck(dir) == "ok"

    # Regression (H3): unlabeled `break` inside withVolume / withSnapshot / withCursor /
    # withPrefixCursor / withBatch breaks the enclosing loop instead of being swallowed.
    var iters = 0
    for i in 0 ..< 5:
      inc iters
      withVolume(v):
        v["k"] = $i
        if i == 1:
          break
    check iters == 2

    withVolume(v):
      v["p/1"] = "a"
      v["p/2"] = "b"
      var snapIters = 0
      for i in 0 ..< 5:
        inc snapIters
        v.withSnapshot(s):
          discard v[s, "p/1"]
          if i == 1:
            break
      check snapIters == 2
      check v.stats().liveSnapshots == 0

      var curIters = 0
      for i in 0 ..< 5:
        inc curIters
        v.withPrefixCursor("p/", c):
          discard c.valid()
          if i == 0:
            break
      check curIters == 1
      check v.stats().liveSnapshots == 0

      var batchIters = 0
      for i in 0 ..< 5:
        inc batchIters
        v.withBatch(b):
          b.put("never", "committed")
          break
      check batchIters == 1
      check "never" notin v

      # withTx: optimistic retry on conflict + abort on exception/break
      v["a"] = "10"
      v["b"] = "20"
      var txRuns = 0
      v.withTx(tx, maxRetries = 4, flushNow = true):
        inc txRuns
        let av = tx["a"]
        let bv = tx["b"]
        if txRuns == 1:
          v["a"] = "15" # force conflict on attempt 1
        tx["a"] = av & "+1"
        tx["b"] = bv & "+1"
      check txRuns == 2
      check v["a"] == "15+1" and v["b"] == "20+1"
      check v.stats().liveSnapshots == 0

      # Collection sugar parity: len, getOrDefault, pairs
      type Note = object
        title: string
      let notes = openCollection[Note](v, "notes").get()
      notes["n1"] = Note(title: "first")
      notes["n2"] = Note(title: "second")
      check:
        notes.len == 2
        notes.getOrDefault("n1", Note(title: "d")).title == "first"
        notes.getOrDefault("missing", Note(title: "d")).title == "d"
      var seen: seq[string]
      for k, rec in notes:
        seen.add(k & ":" & rec.title)
      check seen == @["n1:first", "n2:second"]
      # Lazy Collection.pairs releases MVCC cursor cleanly on early break
      var firstOnly = ""
      for k, rec in notes:
        firstOnly = k & ":" & rec.title
        break
      check firstOnly == "n1:first"
      check v.stats().liveSnapshots == 0

    # Regression: withVolume / withSegmentStore inside an enclosing `except` handler
    # must STILL run closeChecked() on normal block exit, while NEVER masking a
    # bare `raise` (re-raised outer exception) inside the body!
    var caughtCloseInExcept = false
    try:
      raise newException(ValueError, "outer error")
    except ValueError:
      try:
        withSegmentStore(s, hooks = SegmentHooks(onClose: failingSegCloseHook)):
          discard s.listSegments()
      except CowException as e:
        caughtCloseInExcept = (e.err.kind == cowIo)
    check caughtCloseInExcept

    var reraisedUnmasked = false
    try:
      try:
        raise newException(ValueError, "must not be masked")
      except ValueError:
        withSegmentStore(s, hooks = SegmentHooks(onClose: failingSegCloseHook)):
          raise
    except ValueError as e:
      reraisedUnmasked = (e.msg == "must not be masked")
    check reraisedUnmasked

    # Regression: bare `continue` inside `withTx` aborts the tx once (does NOT loop 17x)
    withVolume(v):
      var runs = 0
      for i in 0 ..< 1:
        withTx(v, tx, maxRetries = 16):
          inc runs
          tx["k"] = "never"
          continue
      check runs == 1
      check "k" notin v
      check v.stats().liveSnapshots == 0

    # Regression: lazy `Collection[T].pairs` compiles & works for `Opt` + non-zero `range` (`requiresInit`)
    type ReqInitOrder = object
      qty*: Positive
      note*: Opt[string]
    withVolume(v):
      let orders = openCollection[ReqInitOrder](v, "orders").get()
      orders["o1"] = ReqInitOrder(qty: 3, note: Opt.some("ok"))
      orders["o2"] = ReqInitOrder(qty: 7, note: Opt.none(string))
      var tot = 0
      for pk, ord in orders:
        tot += ord.qty
        if pk == "o1":
          check ord.note.get() == "ok"
      check tot == 10
      check v.stats().liveSnapshots == 0

type M2SugarRec = object
  name: string
  n: int

suite "Milestone 2 sugar: WriteBatch operators, reverse iterators, snapshot cursors, collection prefix and snapshot reads, segment records":
  test "WriteBatch map operators and delete commit through withBatch":
    withVolume(v):
      v["gone"] = "x"
      v[3'u64] = "x"
      v[-3'i64] = "x"
      withBatch(v, b):
        b["k"] = "v"
        b[42'u64] = "u"
        b[-42'i64] = "i"
        b["bytes"] = cowBytes("raw")
        b[7'u64] = cowBytes("u7")
        b[-7'i64] = cowBytes("i7")
        b.delete("gone")
        b.delete(3'u64)
        b.delete(-3'i64)
        check b.len == 9 and not b.isEmpty
      check v["k"] == "v" and v[42'u64] == "u" and v[-42'i64] == "i"
      check v["bytes"] == "raw" and v[7'u64] == "u7" and v[-7'i64] == "i7"
      check "gone" notin v and 3'u64 notin v and -3'i64 notin v

  test "pairs and prefix iterate in reverse, and withCursorAt / withPrefixCursorAt read a snapshot":
    withVolume(v):
      for k in ["a1", "a2", "b1", "b2", "c1"]:
        v[k] = "v-" & k
      var fwd, rev, prevRev: seq[string]
      for k, _ in v.pairs():
        fwd.add(k)
      for k, _ in v.pairs(reverse = true):
        rev.add(k)
      check rev.len == 5 and rev == @["c1", "b2", "b1", "a2", "a1"] and fwd[0] == "a1"
      for k, val in v.prefix("b", reverse = true):
        prevRev.add(k & "=" & val)
      check prevRev == @["b2=v-b2", "b1=v-b1"]
      withSnapshot(v, snap):
        v["a1"] = "changed"
        v.delete("b1")
        var atKeys: seq[string]
        withCursorAt(v, snap, cur):
          while cur.valid():
            atKeys.add(cur.key())
            discard cur.next()
        check atKeys == @["a1", "a2", "b1", "b2", "c1"]
        var bVals: seq[string]
        withPrefixCursorAt(v, snap, "b", cur, reverse = true):
          while cur.valid():
            bVals.add(v.readString(cur.handle()).get())
            discard cur.next()
        check bVals == @["v-b2", "v-b1"]
        check v[snap, "a1"] == "v-a1"

  test "collection snapshot reads and the prefix iterator":
    withVolume(v):
      let col = openCollection[M2SugarRec](v, "recs").get()
      for i in 0 ..< 6:
        col["user:" & $i] = M2SugarRec(name: "u" & $i, n: i)
      col["admin:0"] = M2SugarRec(name: "root", n: 100)
      withSnapshot(v, snap):
        col["user:1"] = M2SugarRec(name: "changed", n: -1)
        check col[snap, "user:1"].name == "u1"
        check col["user:1"].name == "changed"
        var raised = false
        try:
          discard col[snap, "missing"]
        except CowException as e:
          raised = e.err.kind == cowNotFound
        check raised
      var users: seq[string]
      for pk, rec in col.prefix("user:"):
        users.add(pk)
        check rec.name.len > 0
      check users.len == 6 and users[0] == "user:0"
      var revUsers: seq[string]
      for pk, _ in col.prefix("user:", reverse = true):
        revUsers.add(pk)
      check revUsers[0] == "user:5"
      var admins = 0
      for pk, rec in col.prefix("admin:"):
        inc admins
        check rec.n == 100
      check admins == 1

  test "segment records iterator streams verified records and raises on damage":
    let dir = getTempDir() / ("nim_cow_sugar_m2_seg_" & $getCurrentProcessId())
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)
    withSegmentStore(segs, dir):
      var locs: seq[SegmentLoc]
      for i in 0 ..< 5:
        locs.add(segs.append(1'u64, "rec-" & $i).get())
      var got: seq[string]
      for loc, data in segs.records(1'u64):
        check loc == locs[got.len]
        got.add(cowString(data))
      check got == @["rec-0", "rec-1", "rec-2", "rec-3", "rec-4"]
      var fromTwo = 0
      for loc, data in segs.records(1'u64, startOffset = locs[2].offset):
        inc fromTwo
      check fromTwo == 3
      segs.sealSegment(1'u64).get()
      # Damage a middle record of the sealed segment behind the store's back.
      let p = dir / "seg_0000000000000001.dat"
      var raw = readFile(p)
      let pos = int(locs[2].offset) + SegRecordHeaderSize + 1
      raw[pos] = char(uint8(raw[pos]) xor 0x55'u8)
      writeFile(p, raw)
      var raised = false
      try:
        for loc, data in segs.records(1'u64):
          discard
      except CowException as e:
        raised = e.err.kind == cowBitRot
      check raised
      raw[pos] = char(uint8(raw[pos]) xor 0x55'u8)
      writeFile(p, raw)

  test "withVolume and withSegmentStore forward readOnly = true":
    let dir = getTempDir() / ("nim_cow_sugar_m2_ro_" & $getCurrentProcessId())
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)
    withVolume(v, dir):
      v["k"] = "v"
      v.sync()
    withVolume(v, dir, readOnly = true):
      check v.isReadOnly() and v["k"] == "v"
      var raised = false
      try:
        v["k"] = "w"
      except CowException as e:
        raised = e.err.kind == cowReadOnly
      check raised
    let sdir = dir / "segs"
    withSegmentStore(segs, sdir):
      discard segs.append(1'u64, "x", sync = true).get()
    withSegmentStore(segs, sdir, readOnly = true):
      check segs.isReadOnly() and segs.listSegments() == @[1'u64]
