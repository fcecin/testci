## Reproducible micro- and macro-benchmark suite for `nim-cow`.
##
## Run via:
##   nimble bench
## or:
##   nim c -r -d:release --threads:on --path:. benchmarks/bench_cow.nim

import std/[atomics, monotimes, os, strformat, strutils, times, typedthreads]
import cow

type
  BenchPod = object
    id: uint64
    ts: int64
    score: int32
    flags: uint32

  BenchPeer = object
    region: string
    tier: string
    score: uint32
    note: string

func elapsedNs(t0, t1: MonoTime): float64 {.inline.} =
  float64(inNanoseconds(t1 - t0))

proc report(name: string, ops: int, ns: float64, totalBytes: uint64 = 0'u64) =
  let secs = max(ns / 1e9, 1e-9)
  let opsSec = int64(float64(ops) / secs)
  let nsOp = int64(ns / float64(max(ops, 1)))
  if totalBytes > 0'u64:
    let mbSec = (float64(totalBytes) / (1024.0 * 1024.0)) / secs
    echo &"{name:<46} {opsSec:>11} ops/s  {nsOp:>8} ns/op  {mbSec:>7.1f} MiB/s"
  else:
    echo &"{name:<46} {opsSec:>11} ops/s  {nsOp:>8} ns/op"

type
  ConcReaderArg = object
    volId: uint32
    stop: ptr Atomic[bool]
    reads: ptr Atomic[uint64]

  GroupWriterArg = object
    volId: uint32
    tid: int
    iters: int
    okCount: ptr Atomic[uint64]

proc concReaderWorker(a: ConcReaderArg) {.thread, gcsafe.} =
  let vr = volumeById(a.volId)
  if vr.isErr:
    return
  let v = vr.value
  var n = 0'u64
  while not a.stop[].load(moAcquire):
    let k = "k" & $(n and 1023'u64)
    if v.readString(k).isOk:
      inc n
  discard a.reads[].fetchAdd(n, moRelaxed)

proc groupWriterWorker(a: GroupWriterArg) {.thread, gcsafe.} =
  let vr = volumeById(a.volId)
  if vr.isErr:
    return
  let v = vr.value
  var ok = 0'u64
  for i in 0 ..< a.iters:
    if v.put("gw" & $a.tid & ":" & $i, "durable-val").isOk:
      inc ok
  discard a.okCount[].fetchAdd(ok, moRelaxed)

type
  SegReaderArg = object
    store: SegmentStore
    locsPtr: ptr UncheckedArray[SegmentLoc]
    locsLen: int
    iters: int
    tid: int
    okCount: ptr Atomic[uint64]

  SegConcReaderArg = object
    storeId: uint32
    locsPtr: ptr UncheckedArray[SegmentLoc]
    locsLen: int
    tid: int
    stop: ptr Atomic[bool]
    reads: ptr Atomic[uint64]

proc segReaderWorker(a: SegReaderArg) {.thread, gcsafe.} =
  var ok = 0'u64
  var idx = a.tid * 997
  for _ in 0 ..< a.iters:
    let loc = a.locsPtr[idx mod a.locsLen]
    let r = a.store.read(loc)
    if r.isOk:
      inc ok
    idx += 7
  discard a.okCount[].fetchAdd(ok, moRelaxed)

proc segConcReaderWorker(a: SegConcReaderArg) {.thread, gcsafe.} =
  let sr = segmentStoreById(a.storeId)
  if sr.isErr:
    return
  let s = sr.value
  var n = 0'u64
  var idx = a.tid * 997
  while not a.stop[].load(moAcquire):
    let loc = a.locsPtr[idx mod a.locsLen]
    if s.read(loc).isOk:
      inc n
    idx += 7
  discard a.reads[].fetchAdd(n, moRelaxed)

proc benchVolumeRam() =
  echo "\n--- 1. Volume RAM & Codec Hot Paths ---"
  let v = openVolume(dir = "", trackWal = false).get()
  defer: v.close()

  let val64 = repeat('a', 64)
  let val4k = repeat('b', 4096)

  # put 64B
  block:
    let n = 100_000
    let t0 = getMonoTime()
    for i in 0 ..< n:
      discard v.put(uint64(i and 4095), val64).get()
    let t1 = getMonoTime()
    report("Volume.put (64B, RAM ephemeral)", n, elapsedNs(t0, t1), uint64(n) * 64'u64)

  # put 4 KiB (exposes arena allocation cost)
  block:
    let n = 30_000
    let t0 = getMonoTime()
    for i in 0 ..< n:
      discard v.put(uint64(10_000 + (i and 1023)), val4k).get()
    let t1 = getMonoTime()
    report("Volume.put (4 KiB, RAM ephemeral)", n, elapsedNs(t0, t1), uint64(n) * 4096'u64)

  # readString vs readView (4 KiB)
  let h4k = v.lookup(10_000'u64).get()
  block:
    let n = 100_000
    var acc = 0
    let t0 = getMonoTime()
    for _ in 0 ..< n:
      acc += v.readString(h4k).get().len
    let t1 = getMonoTime()
    doAssert acc > 0
    report("Volume.readString (4 KiB, CRC32)", n, elapsedNs(t0, t1), uint64(n) * 4096'u64)

  block:
    let n = 100_000
    var acc = 0
    let t0 = getMonoTime()
    for _ in 0 ..< n:
      v.readView(h4k, proc(d: openArray[byte]) {.gcsafe, raises: [].} =
        acc += d.len
      ).get()
    let t1 = getMonoTime()
    doAssert acc > 0
    report("Volume.readView (4 KiB, zero-copy CRC32)", n, elapsedNs(t0, t1), uint64(n) * 4096'u64)

  # patch in-place (unshared) vs genuine CoW (distinct pinned keys under snapshot)
  block:
    let delta = cowBytes("PATCHED!")
    let n = 50_000
    let beforeInPlace = v.stats().inPlacePatches
    let t0 = getMonoTime()
    for _ in 0 ..< n:
      discard v.patch(10_000'u64, 16, delta).get()
    let t1 = getMonoTime()
    doAssert v.stats().inPlacePatches - beforeInPlace == uint64(n)
    report("Volume.patch in-place (4 KiB unshared)", n, elapsedNs(t0, t1))

    let nCow = 4_000
    let baseKey = 200_000'u64
    for i in 0 ..< nCow:
      discard v.put(baseKey + uint64(i), val4k).get()
    let snap = v.snapshot().get()
    let beforeCow = v.stats().cowCopies
    let t2 = getMonoTime()
    for i in 0 ..< nCow:
      discard v.patch(baseKey + uint64(i), 16, delta).get()
    let t3 = getMonoTime()
    let actualCow = v.stats().cowCopies - beforeCow
    v.releaseSnapshot(snap).get()
    doAssert actualCow == uint64(nCow)
    report("Volume.patch CoW (4 KiB pinned snap)", nCow, elapsedNs(t2, t3))

  # snapshot + lookupAt + releaseSnapshot
  block:
    let n = 100_000
    let t0 = getMonoTime()
    for _ in 0 ..< n:
      let s = v.snapshot().get()
      discard v.lookupAt(s, 10_000'u64).get()
      v.releaseSnapshot(s).get()
    let t1 = getMonoTime()
    report("Volume.snapshot + lookupAt + release", n, elapsedNs(t0, t1))

  # POD putVal/readVal vs cowEncode/cowDecode
  block:
    let pod = BenchPod(id: 7'u64, ts: 123456'i64, score: 99'i32, flags: 3'u32)
    let n = 50_000
    let t0 = getMonoTime()
    for _ in 0 ..< n:
      discard v.putVal("pod", pod).get()
      let got = readVal[BenchPod](v, "pod").get()
      doAssert got.id == 7'u64
    let t1 = getMonoTime()
    report("Volume.putVal + readVal (24B POD)", n, elapsedNs(t0, t1))

    let peer = BenchPeer(region: "eu-west", tier: "gold", score: 420'u32, note: "active-relay")
    let t2 = getMonoTime()
    for _ in 0 ..< n:
      let enc = cowEncode(peer)
      let dec = cowDecode[BenchPeer](enc).get()
      doAssert dec.score == 420'u32
    let t3 = getMonoTime()
    report("cowEncode + cowDecode (4-field object)", n, elapsedNs(t2, t3))

  # OCC VolumeTx 2-key transfer
  block:
    discard v.putVal("acct:a", 100_000'i64).get()
    discard v.putVal("acct:b", 0'i64).get()
    let n = 20_000
    let t0 = getMonoTime()
    for _ in 0 ..< n:
      v.transact(proc(tx: VolumeTx): Result[void, CowError] {.gcsafe.} =
        let a = ?readVal[int64](tx, "acct:a")
        let b = ?readVal[int64](tx, "acct:b")
        tx.putVal("acct:a", a - 1)
        tx.putVal("acct:b", b + 1)
        ok()
      ).get()
    let t1 = getMonoTime()
    report("Volume.transact (2-key OCC transfer)", n, elapsedNs(t0, t1))

  # scanRange (1,000 keys)
  block:
    let sv = openVolume(dir = "", trackWal = false).get()
    defer: sv.close()
    for i in 0 ..< 1000:
      discard sv.put("item:" & align($i, 4, '0'), "v").get()
    let n = 2_000
    let t0 = getMonoTime()
    for _ in 0 ..< n:
      let rows = sv.scanRange("item:0000", "item:1000").get()
      doAssert rows.len == 1000
    let t1 = getMonoTime()
    report("Volume.scanRange (1,000 keys)", n, elapsedNs(t0, t1))

proc benchVolumeDisk(baseDir: string) =
  echo "\n--- 2. Volume Disk Durability, Streaming save() & Concurrent Readers ---"
  let d1 = baseDir / "vol_flush"
  block:
    let v = openVolume(d1, deleteData = true).get()
    defer: v.close()
    discard v.put("seed", "x").get()
    discard v.save().get()

    let n = 3_000
    let t0 = getMonoTime()
    for i in 0 ..< n:
      discard v.put("k" & $(i and 255), "payload-64-bytes-0123456789abcdef0123456789abcdef0123456789ab").get()
      discard v.flush(sync = false).get()
    let t1 = getMonoTime()
    report("Volume.put + flush(sync=false) on disk", n, elapsedNs(t0, t1))

    let nSync = 40
    let t2 = getMonoTime()
    for i in 0 ..< nSync:
      discard v.put("s" & $i, "durable-val").get()
      discard v.flush(sync = true).get()
    let t3 = getMonoTime()
    report("Volume.put + flush(sync=true) on disk", nSync, elapsedNs(t2, t3))

  # 8-thread multi-writer group commit under syncOnWrite = true
  let dGc = baseDir / "vol_gc"
  block:
    let v = openVolume(dGc, deleteData = true, syncOnWrite = true).get()
    defer: v.close()
    const
      GcThreads = 8
      GcPerThread = 40
    var okCount: Atomic[uint64]
    okCount.store(0'u64, moRelease)
    var thrs: array[GcThreads, Thread[GroupWriterArg]]
    let t0 = getMonoTime()
    for i in 0 ..< GcThreads:
      createThread(thrs[i], groupWriterWorker, GroupWriterArg(
        volId: v.id, tid: i, iters: GcPerThread, okCount: addr okCount
      ))
    for i in 0 ..< GcThreads:
      joinThread(thrs[i])
    let t1 = getMonoTime()
    doAssert okCount.load(moAcquire) == uint64(GcThreads * GcPerThread)
    report("Volume 8-thr syncOnWrite group commit", GcThreads * GcPerThread, elapsedNs(t0, t1))

  # Streaming save() throughput (~10 MiB live dataset)
  let d2 = baseDir / "vol_save"
  block:
    let v = openVolume(d2, deleteData = true).get()
    defer: v.close()
    let blk = repeat('z', 1024)
    for i in 0 ..< 10_000:
      discard v.put("k" & align($i, 5, '0'), blk).get()
    discard v.flush(sync = false).get()
    let t0 = getMonoTime()
    discard v.save().get()
    let t1 = getMonoTime()
    report("Volume.save() streaming (10k x 1 KiB)", 1, elapsedNs(t0, t1), 10_000'u64 * 1024'u64)

  # 4 concurrent OS readers during active writer flush(sync = true)
  let d3 = baseDir / "vol_conc"
  block:
    let v = openVolume(d3, deleteData = true).get()
    defer: v.close()
    for i in 0 ..< 1024:
      discard v.put("k" & $i, "value-" & $i).get()
    discard v.flush(sync = true).get()

    var stop: Atomic[bool]
    var reads: Atomic[uint64]
    stop.store(false, moRelease)
    reads.store(0'u64, moRelease)
    var thr: array[4, Thread[ConcReaderArg]]
    for i in 0 ..< 4:
      createThread(thr[i], concReaderWorker, ConcReaderArg(
        volId: v.id, stop: addr stop, reads: addr reads
      ))
    let t0 = getMonoTime()
    for i in 0 ..< 30:
      discard v.put("w" & $i, "syncing-val").get()
      discard v.flush(sync = true).get()
    let t1 = getMonoTime()
    stop.store(true, moRelease)
    for i in 0 ..< 4:
      joinThread(thr[i])
    let totalReads = int(reads.load(moAcquire))
    report("4 readers during 30 writer fsyncs", totalReads, elapsedNs(t0, t1))

proc benchCollections() =
  echo "\n--- 3. Collection[T] Secondary Indexes & ZigZag ---"
  let v = openVolume(dir = "", trackWal = false).get()
  defer: v.close()
  let idxs = @[
    indexDef[BenchPeer]("by_region", func(p: BenchPeer): seq[string] = @[p.region]),
    indexDef[BenchPeer]("by_tier", func(p: BenchPeer): seq[string] = @[p.tier]),
  ]
  let col = openCollection[BenchPeer](v, "peers", indexes = idxs).get()
  let regions = ["us", "eu", "ap", "sa"]
  let tiers = ["free", "pro", "gold"]

  let n = 5_000
  let t0 = getMonoTime()
  for i in 0 ..< n:
    col.put(
      "p" & align($i, 5, '0'),
      BenchPeer(region: regions[i mod 4], tier: tiers[i mod 3], score: uint32(i), note: "peer"),
    ).get()
  let t1 = getMonoTime()
  report("Collection.put (2 secondary indexes)", n, elapsedNs(t0, t1))

  block:
    let bv = openVolume(trackWal = false).get()
    defer: bv.close()
    let bcol = openCollection[BenchPeer](bv, "peers_batch", indexes = idxs).get()
    let batchSize = 100
    let batches = n div batchSize
    var batchItems = newSeq[(string, BenchPeer)](batchSize)
    let tb0 = getMonoTime()
    for b in 0 ..< batches:
      for j in 0 ..< batchSize:
        let idx = b * batchSize + j
        batchItems[j] = (
          "p" & align($idx, 5, '0'),
          BenchPeer(region: regions[idx mod 4], tier: tiers[idx mod 3], score: uint32(idx), note: "peer"),
        )
      bcol.putBatch(batchItems).get()
    let tb1 = getMonoTime()
    report("Collection.putBatch (100 rows x 2 idx)", n, elapsedNs(tb0, tb1))

  block:
    let qn = 1_000
    let t2 = getMonoTime()
    for _ in 0 ..< qn:
      let res = col.queryExact("by_region", "eu", limit = 20).get()
      doAssert res.len == 20
    let t3 = getMonoTime()
    report("Collection.queryExact (limit=20)", qn, elapsedNs(t2, t3))

    let t4 = getMonoTime()
    for _ in 0 ..< qn:
      let res = col.intersect([
        eqTerm("by_region", "eu"),
        eqTerm("by_tier", "gold"),
      ], limit = 20).get()
      doAssert res.items.len == 20
    let t5 = getMonoTime()
    report("Collection.intersect (2-term ZigZag, lim=20)", qn, elapsedNs(t4, t5))

proc benchSegmentStore(baseDir: string) =
  echo "\n--- 4. SegmentStore Cold Archive (Disk) ---"
  let d = baseDir / "segs"
  let s = openSegmentStore(d, deleteData = true).get()
  defer: s.close()

  let payload = repeat('x', 256)
  let nApp = 20_000
  var locs = newSeqOfCap[SegmentLoc](nApp)
  let t0 = getMonoTime()
  for i in 0 ..< nApp:
    let segId = uint64((i div 1250) + 1) # 16 segments
    locs.add(s.append(segId, payload, sync = false).get())
  let t1 = getMonoTime()
  report("SegmentStore.append (256B, sync=false)", nApp, elapsedNs(t0, t1), uint64(nApp) * 256'u64)

  for segId in 1'u64 .. 16'u64:
    s.syncSegment(segId).get()

  # Single-thread random pread across 16 segments
  block:
    let nRd = 20_000
    var ok = 0
    let t2 = getMonoTime()
    for i in 0 ..< nRd:
      let loc = locs[(i * 7919) mod locs.len]
      if s.read(loc).isOk:
        inc ok
    let t3 = getMonoTime()
    doAssert ok == nRd
    report("SegmentStore.read (256B, 1 thread pread)", nRd, elapsedNs(t2, t3), uint64(nRd) * 256'u64)

  # 4-thread concurrent unlocked pread across 16 segments
  block:
    let perThr = 10_000
    var okCount: Atomic[uint64]
    okCount.store(0'u64, moRelease)
    var thrs: array[4, Thread[SegReaderArg]]
    let t4 = getMonoTime()
    for i in 0 ..< 4:
      createThread(thrs[i], segReaderWorker, SegReaderArg(
        store: s,
        locsPtr: cast[ptr UncheckedArray[SegmentLoc]](addr locs[0]),
        locsLen: locs.len,
        iters: perThr,
        tid: i,
        okCount: addr okCount,
      ))
    for i in 0 ..< 4:
      joinThread(thrs[i])
    let t5 = getMonoTime()
    doAssert okCount.load(moAcquire) == uint64(4 * perThr)
    report("SegmentStore.read (256B, 4 threads pread)", 4 * perThr, elapsedNs(t4, t5), uint64(4 * perThr) * 256'u64)

  # 4 concurrent OS readers during 30 active SegmentStore.append + syncSegment fsyncs
  block:
    var stop: Atomic[bool]
    var reads: Atomic[uint64]
    stop.store(false, moRelease)
    reads.store(0'u64, moRelease)
    var thrs: array[4, Thread[SegConcReaderArg]]
    for i in 0 ..< 4:
      createThread(thrs[i], segConcReaderWorker, SegConcReaderArg(
        storeId: s.id,
        locsPtr: cast[ptr UncheckedArray[SegmentLoc]](addr locs[0]),
        locsLen: locs.len,
        tid: i,
        stop: addr stop,
        reads: addr reads,
      ))
    let t6 = getMonoTime()
    for i in 0 ..< 30:
      discard s.append(17'u64, payload, sync = false).get()
      s.syncSegment(17'u64).get()
    let t7 = getMonoTime()
    stop.store(true, moRelease)
    for i in 0 ..< 4:
      joinThread(thrs[i])
    let totalReads = int(reads.load(moAcquire))
    report("SegmentStore 4 readers during 30 fsyncs", totalReads, elapsedNs(t6, t7), uint64(totalReads) * 256'u64)

proc main() =
  let baseDir = getTempDir() / ("nim_cow_bench_" & $getCurrentProcessId())
  if dirExists(baseDir): removeDir(baseDir)
  createDir(baseDir)
  defer:
    if dirExists(baseDir): removeDir(baseDir)

  echo "=== nim-cow Benchmark Suite (-d:release --threads:on) ==="
  benchVolumeRam()
  benchVolumeDisk(baseDir)
  benchCollections()
  benchSegmentStore(baseDir)

main()
