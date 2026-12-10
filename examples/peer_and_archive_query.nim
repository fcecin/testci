## Example: Zero-SQL Indexed Peer Store + Pruned Cold Segment Archive.
##
## Demonstrates all four `nim-cow` query primitives working together in a
## realistic P2P node:
## 1. `cow/keyenc` composite sortable keys (`(region ASC, latency ASC)`).
## 2. `cow/index` atomic secondary-indexed `Collection` (single, sparse,
##    multi-value tags, online `rebuildIndex`, and ZigZag multi-index `intersect`).
## 3. `VolumeCursor` lock-free MVCC snapshot streaming.
## 4. `cow/zonemap` per-segment min/max range + Bloom filter pruning on cold
##    `SegmentStore` archives.
##
## Run: `nim c -r examples/peer_and_archive_query.nim`

import std/[os, strformat]
import cow

# --- 1. Hot mutable peer directory with atomic secondary indexes -------------

type PeerInfo = object
  region: string
  latencyMs: int64
  online: bool
  protocols: seq[string]

proc encodePeer(p: PeerInfo): seq[byte] {.gcsafe, raises: [].} =
  var e = newKeyEncoder(48)
  e.addString(p.region)
  e.addI64(p.latencyMs)
  e.addBool(p.online)
  e.addU32(uint32(p.protocols.len))
  for pr in p.protocols:
    e.addString(pr)
  toBytes(e.toKey())

proc decodePeer(data: openArray[byte]): Result[PeerInfo, string] {.gcsafe, raises: [].} =
  var d = newKeyDecoder(fromBytes(data))
  let region = d.readString().valueOr: return err(error)
  let latencyMs = d.readI64().valueOr: return err(error)
  let online = d.readBool().valueOr: return err(error)
  let n = d.readU32().valueOr: return err(error)
  var protos = newSeqOfCap[string](int(n))
  for _ in 0'u32 ..< n:
    let pr = d.readString().valueOr: return err(error)
    protos.add(pr)
  ok(PeerInfo(region: region, latencyMs: latencyMs, online: online, protocols: protos))

proc main() =
  let baseDir = getTempDir() / ("cow_example_" & $getCurrentProcessId())
  if dirExists(baseDir): removeDir(baseDir)
  defer:
    if dirExists(baseDir): removeDir(baseDir)

  # Open persistent Volume for hot state
  let vol = openVolume(dir = baseDir / "peers", createDir = true).get()
  defer: vol.close()

  let peers = openCollection[PeerInfo](
    vol,
    namespace = "peers",
    encode = encodePeer,
    decode = decodePeer,
    indexes = @[
      indexDef[PeerInfo](
        "by_region_latency",
        proc(p: PeerInfo): seq[string] {.gcsafe, raises: [].} =
          var e = newKeyEncoder(24)
          e.addString(p.region)
          e.addI64(p.latencyMs)
          @[e.toKey()],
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
    ],
  ).get()

  # Populate peers atomically (primary + all 3 secondary indexes commit together!)
  for i in 0 ..< 300:
    let pk = fmt"peer-{i:04d}"
    let reg = if (i mod 3) == 0: "eu" elif (i mod 3) == 1: "us" else: "ap"
    let online = (i mod 2) == 0
    var protos = @["/waku/relay/2"]
    if i mod 5 == 0: protos.add("/waku/store/3")
    if i mod 15 == 0: protos.add("/waku/filter/2")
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
      eqTerm("by_protocol", "/waku/store/3"),
      eqTerm("by_protocol", "/waku/filter/2"),
    ],
    filter = proc(_: string, p: PeerInfo): bool {.gcsafe, raises: [].} =
      p.latencyMs < 120,
  ).get()
  doAssert match.items.len > 0
  echo fmt"[ZigZag intersect] matched={match.items.len} (seeks={match.stats.seeks}, steps={match.stats.steps})"

  # --- 2. Cold immutable segment archive with Zone Maps + Bloom pruning ------
  let segs = openSegmentStore(dir = baseDir / "archive", createDir = true).get()
  defer: segs.close()

  var maps: seq[SegmentZoneMap]
  for segId in 1'u64 .. 40'u64:
    var zm = initZoneMap(segId, @[(field: "topic", expectedItems: 25, fpRate: 0.01)])
    for j in 0 ..< 25:
      let ts = int64(segId) * 1000 + int64(j) * 10
      let topic = fmt"/app/1/room-{segId}/proto"
      discard segs.append(segId, toBytes(fmt"{ts}|{topic}|hello")).get()
      zm.observeRecord()
      zm.observeInt(ts)
      zm.observeField("topic", topic)
    maps.add(zm)

  segs.saveZoneMaps(maps, sync = true).get()
  let reloaded = segs.loadZoneMaps().get()

  var q = ZoneQuery(hasMinInt: true, minInt: 20_000, hasMaxInt: true, maxInt: 30_000)
  q.addFieldEq("topic", "/app/1/room-25/proto")
  let candidates = pruneSegments(reloaded, q)
  doAssert 25'u64 in candidates
  doAssert candidates.len <= 2
  echo fmt"[ZoneMap pruning] scanned {candidates.len}/{reloaded.len} cold segments ({candidates})"

main()
