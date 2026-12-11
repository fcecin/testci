## Example: Zero-SQL Indexed Peer Store + Pruned Cold Segment Archive.
##
## Demonstrates all four `nim-cow` query primitives working together in a
## realistic P2P node:
## 1. `cow/keyenc` composite sortable keys (`(region ASC, latency ASC)`).
## 2. `cow/index` atomic secondary-indexed `Collection` (single, sparse,
##    multi-value tags, crash-atomic `rebuildIndex`, `autoSyncIndexes` +
##    `IndexDef.version` schema evolution, `forceDelete`, and ZigZag `intersect`).
## 3. `VolumeCursor` lock-free MVCC snapshot streaming (`openCursor`).
## 4. `cow/zonemap` per-segment min/max range + Bloom filter pruning on cold
##    `SegmentStore` archives with `observeLoc` and store-aware `pruneSegments`.
##
## Run: `nim c -r --outdir:build examples/peer_and_archive_query.nim`

import std/[os, strformat]
import cow

# --- 1. Hot mutable peer directory with atomic secondary indexes -------------

type PeerInfo = object
  region: string
  latencyMs: int64
  online: bool
  protocols: seq[string]

proc makePeerIndexes(regionIdxVersion: uint32 = 1'u32): seq[IndexDef[PeerInfo]] =
  @[
    indexDef[PeerInfo](
      "by_region_latency",
      proc(p: PeerInfo): seq[string] {.gcsafe, raises: [].} =
        var e = newKeyEncoder(24)
        e.addString(p.region)
        e.addI64(p.latencyMs)
        @[e.toKey()],
      version = regionIdxVersion,
    ),
    indexDef[PeerInfo](
      "by_online",
      proc(p: PeerInfo): seq[string] {.gcsafe, raises: [].} =
        # Sparse index: only index currently online peers!
        if p.online: @["1"] else: @[],
    ),
    indexDef[PeerInfo](
      "by_protocol",
      proc(p: PeerInfo): seq[string] {.gcsafe, raises: [].} =
        # Multi-value inverted index over supported protocols
        p.protocols,
    ),
  ]

proc main() =
  let baseDir = getTempDir() / ("cow_example_" & $getCurrentProcessId())
  if dirExists(baseDir): removeDir(baseDir)
  defer:
    if dirExists(baseDir): removeDir(baseDir)

  # Open persistent Volume for hot state
  let vol = openVolume(dir = baseDir / "peers", createDir = true).get()
  defer: vol.close()

  # Zero manual encode/decode procs: openCollection uses cow/codec automatically!
  let peers = openCollection[PeerInfo](
    vol,
    namespace = "peers",
    indexes = makePeerIndexes(regionIdxVersion = 1'u32),
  ).get()

  # Populate peers atomically (primary + all 3 secondary indexes commit together!)
  for i in 0 ..< 300:
    let pk = fmt"peer-{i:04d}"
    let reg = if (i mod 3) == 0: "eu" elif (i mod 3) == 1: "us" else: "ap"
    let online = (i mod 2) == 0
    var protos = @["/mesh/relay/2"]
    if i mod 5 == 0: protos.add("/mesh/store/3")
    if i mod 15 == 0: protos.add("/mesh/filter/2")
    peers.put(
      pk,
      PeerInfo(region: reg, latencyMs: int64(15 + (i * 7) mod 250), online: online, protocols: protos),
    ).get()
  discard vol.flush(sync = true).get()

  # Query A: Top 3 lowest-latency EU peers via composite prefix scan!
  let fastestEu = peers.queryPrefix("by_region_latency", encodeString("eu"), limit = 3).get()
  doAssert fastestEu.len == 3
  echo fmt"[Composite index] Fastest EU peer: {fastestEu[0].pk} ({fastestEu[0].val.latencyMs}ms)"

  # Query B: ZigZag intersection — online peers supporting BOTH store AND filter, < 120ms!
  let match = peers.intersect(
    @[
      eqTerm("by_online", "1"),
      eqTerm("by_protocol", "/mesh/store/3"),
      eqTerm("by_protocol", "/mesh/filter/2"),
    ],
    filter = proc(_: string, p: PeerInfo): bool {.gcsafe, raises: [].} =
      p.latencyMs < 120,
  ).get()
  doAssert match.items.len > 0
  echo fmt"[ZigZag intersect] matched={match.items.len} (seeks={match.stats.seeks}, steps={match.stats.steps})"

  # Query C: Lock-free MVCC VolumeCursor streaming over the primary namespace!
  let cur = vol.openPrefixCursor(encodeString("peers") & "d\x00").get()
  var streamedCount = 0
  while cur.valid():
    inc streamedCount
    discard cur.next()
  cur.close()
  doAssert streamedCount == 300
  echo fmt"[MVCC VolumeCursor] streamed {streamedCount} primary records lock-free"

  # Maintenance: crash-atomic online rebuildIndex + versioned autoSyncIndexes + forceDelete!
  let rebuilt = peers.rebuildIndex("by_online", flushNow = true).get()
  doAssert rebuilt == 150
  let migrated = openCollection[PeerInfo](
    vol,
    namespace = "peers",
    indexes = makePeerIndexes(regionIdxVersion = 2'u32),
    autoSyncIndexes = true,
  ).get()
  doAssert migrated.queryExact("by_online", "1").get().len == 150
  doAssert migrated.forceDelete("peer-0299", flushNow = true).get()
  echo fmt"[Index maintenance] rebuilt={rebuilt}, migrated v1->v2, remaining={migrated.count().get()}"

  # --- 2. Cold immutable segment archive with Zone Maps + Bloom pruning ------
  let segs = openSegmentStore(dir = baseDir / "archive", createDir = true).get()
  defer: segs.close()

  var maps: seq[SegmentZoneMap]
  for segId in 1'u64 .. 40'u64:
    var zm = initZoneMap(segId, @[(field: "topic", expectedItems: 25, fpRate: 0.01)])
    for j in 0 ..< 25:
      let ts = int64(segId) * 1000 + int64(j) * 10
      let topic = fmt"/app/1/room-{segId}/proto"
      let loc = segs.append(segId, cowBytes(fmt"{ts}|{topic}|hello")).get()
      zm.observeRecord()
      zm.observeLoc(loc)
      zm.observeInt(ts)
      zm.observeField("topic", topic)
    maps.add(zm)

  segs.saveZoneMaps(maps, sync = true).get()
  let reloaded = segs.loadZoneMaps().get()

  var q = ZoneQuery(hasMinInt: true, minInt: 20_000, hasMaxInt: true, maxInt: 30_000)
  q.addFieldEq("topic", "/app/1/room-25/proto")
  let candidates = pruneSegments(segs, reloaded, q)
  doAssert 25'u64 in candidates
  doAssert candidates.len <= 2
  echo fmt"[ZoneMap pruning] scanned {candidates.len}/{reloaded.len} cold segments ({candidates})"

main()
