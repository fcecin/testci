## Multi-threaded concurrency pressure test for `VolumeCursor`, `Collection`,
## and ZigZag `intersect`: concurrent reader threads scanning & intersecting
## on frozen MVCC snapshots (including sharing one `SnapId` across threads!)
## while a writer thread continuously mutates and flushes the `Collection`.

import std/unittest
when compileOption("threads"):
  import std/[atomics, os, strutils]
  import ../cow

when compileOption("threads"):
  type Item = object
    bucket: string
    parity: string
    seqNo: int64

  proc encItem(x: Item): seq[byte] {.gcsafe, raises: [].} =
    var e = newKeyEncoder(32)
    e.addString(x.bucket)
    e.addString(x.parity)
    e.addI64(x.seqNo)
    cowBytes(e.toKey())

  proc decItem(data: openArray[byte]): Result[Item, CowError] {.gcsafe, raises: [].} =
    var d = newKeyDecoder(cowString(data))
    let b = d.readString().valueOr: return err(error)
    let p = d.readString().valueOr: return err(error)
    let s = d.readI64().valueOr: return err(error)
    ok(Item(bucket: b, parity: p, seqNo: s))

  type
    SharedArgs = object
      vol: Volume
      sharedSnap: SnapId
      readyCount: ptr Atomic[int]
      stopFlag: ptr Atomic[bool]
      failures: ptr Atomic[int]
      readsDone: ptr Atomic[int]

  proc makeItemIndexes(): seq[IndexDef[Item]] =
    @[
      indexDef[Item](
        "by_bucket",
        proc(x: Item): seq[string] {.gcsafe, raises: [].} = @[x.bucket],
      ),
      indexDef[Item](
        "by_parity",
        proc(x: Item): seq[string] {.gcsafe, raises: [].} = @[x.parity],
      ),
    ]

  proc readerWorker(args: SharedArgs) {.thread.} =
    var signaled = false
    defer:
      if not signaled:
        signaled = true
        discard args.readyCount[].fetchAdd(1, moRelease)

    let colRes = openCollection[Item](
      args.vol, "items", encItem, decItem, makeItemIndexes()
    )
    if colRes.isErr:
      discard args.failures[].fetchAdd(1, moRelaxed)
      return
    let col = colRes.value

    while not args.stopFlag[].load(moAcquire) or not signaled:
      # 1) Shared-SnapId concurrent lock-free cursor traversal across threads!
      let cRes = args.vol.openPrefixCursorAt(args.sharedSnap, encodeString("items") & "d\x00")
      if cRes.isErr:
        discard args.failures[].fetchAdd(1, moRelaxed)
        return
      let cur = cRes.value
      var cnt = 0
      while cur.valid():
        let r = args.vol.readBytes(cur.handle())
        if r.isErr:
          discard args.failures[].fetchAdd(1, moRelaxed)
          cur.close()
          return
        inc cnt
        discard cur.next()
      cur.close()
      if cnt != 200:
        discard args.failures[].fetchAdd(1, moRelaxed)
        return

      # 2) Live MVCC ZigZag intersect concurrent with ongoing writes!
      let iRes = col.intersect(@[eqTerm("by_bucket", "b1"), eqTerm("by_parity", "even")])
      if iRes.isErr:
        discard args.failures[].fetchAdd(1, moRelaxed)
        return
      # Every returned record MUST satisfy both terms atomically (zero torn index views!).
      for pair in iRes.value.items:
        if pair.val.bucket != "b1" or pair.val.parity != "even":
          discard args.failures[].fetchAdd(1, moRelaxed)
          return
      discard args.readsDone[].fetchAdd(1, moRelaxed)
      if not signaled:
        signaled = true
        discard args.readyCount[].fetchAdd(1, moRelease)

  suite "nim-cow query multi-threaded MVCC cursor & ZigZag concurrency":
    test "4 reader threads share a SnapId cursor + run live ZigZag intersects during concurrent writes":
      let vol = openVolume(dir = "").get()
      defer: vol.close()

      let col = openCollection[Item](
        vol, "items", encItem, decItem, makeItemIndexes()
      ).get()

      for i in 0 ..< 200:
        let pk = "k" & align($i, 4, '0')
        col.put(
          pk,
          Item(
            bucket: "b" & $(i mod 4),
            parity: if (i mod 2) == 0: "even" else: "odd",
            seqNo: int64(i),
          ),
        ).get()

      let sharedSnap = vol.snapshot().get()
      var readyCount: Atomic[int]
      var stopFlag: Atomic[bool]
      var failures: Atomic[int]
      var readsDone: Atomic[int]
      readyCount.store(0, moRelaxed)
      stopFlag.store(false, moRelaxed)
      failures.store(0, moRelaxed)
      readsDone.store(0, moRelaxed)

      var threads: array[4, Thread[SharedArgs]]
      let args = SharedArgs(
        vol: vol,
        sharedSnap: sharedSnap,
        readyCount: addr readyCount,
        stopFlag: addr stopFlag,
        failures: addr failures,
        readsDone: addr readsDone,
      )
      for t in 0 ..< threads.len:
        createThread(threads[t], readerWorker, args)

      while readyCount.load(moAcquire) < threads.len:
        sleep(1)

      # Writer mutates buckets/parities continuously while readers run!
      for round in 0 ..< 120:
        let i = round mod 200
        let pk = "k" & align($i, 4, '0')
        col.put(
          pk,
          Item(
            bucket: "b" & $((i + round) mod 4),
            parity: if ((i + round) mod 2) == 0: "even" else: "odd",
            seqNo: int64(1000 + round),
          ),
        ).get()

      stopFlag.store(true, moRelease)
      joinThreads(threads)

      check:
        failures.load(moAcquire) == 0
        readsDone.load(moAcquire) > 0
        vol.releaseSnapshot(sharedSnap).isOk
        vol.stats().liveSnapshots == 0
else:
  suite "nim-cow query multi-threaded MVCC cursor & ZigZag concurrency":
    test "skipped when compiled with --threads:off":
      check true

when compileOption("threads"):
  type
    Counter = object
      n: int64
      parity: string

    UpdArgs = object
      volId: uint32
      rounds: int
      failures: ptr Atomic[int]

  proc counterIndexes(): seq[IndexDef[Counter]] =
    @[indexDef[Counter]("by_parity", proc(c: Counter): seq[string] {.gcsafe, raises: [].} = @[c.parity])]

  proc updateWorker(args: UpdArgs) {.thread.} =
    let v = volumeById(args.volId).get()
    # One Collection handle per thread on the shared Volume.
    let col = openCollection[Counter](v, "ctr", indexes = counterIndexes()).get()
    for _ in 0 ..< args.rounds:
      let r = col.update(
        "c",
        proc(c: var Counter) {.gcsafe, raises: [].} =
          inc c.n
          c.parity = if c.n mod 2 == 0: "even" else: "odd",
      )
      if r.isErr:
        discard args.failures[].fetchAdd(1, moRelaxed)
      let a = col.putIfAbsent("first-" & $(getThreadId() mod 2), Counter(n: 1, parity: "odd"))
      if a.isErr:
        discard args.failures[].fetchAdd(1, moRelaxed)

  suite "nim-cow Collection.update multi-threaded read-modify-write":
    test "8 threads x 200 update() calls on one record lose no increment and keep the index exact":
      let v = openVolume().get()
      defer: v.close()
      let col = openCollection[Counter](v, "ctr", indexes = counterIndexes()).get()
      col.put("c", Counter(n: 0, parity: "even")).get()
      var failures: Atomic[int]
      failures.store(0, moRelaxed)
      var threads: array[8, Thread[UpdArgs]]
      for t in 0 ..< threads.len:
        createThread(threads[t], updateWorker, UpdArgs(volId: v.id, rounds: 200, failures: addr failures))
      joinThreads(threads)
      check failures.load(moAcquire) == 0
      let final = col.get("c").get()
      check final.n == 1600'i64 and final.parity == "even"
      check col.stat("c").get().version == 1601'u64
      check col.countExact("by_parity", "even").get() == 1
      check col.verifyCollection().get() >= 2
