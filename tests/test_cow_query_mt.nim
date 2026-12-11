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
