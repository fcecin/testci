## Example: Zero-SQL Indexed Peer Store + Pruned Cold Segment Archive.
##
## Demonstrates all four `nim-cow` query primitives working together in a
## realistic P2P node:
## 1. `cow/keyenc` composite sortable keys (`(region ASC, latency ASC)`).
## 2. `cow/index` atomic secondary-indexed `Collection` (single, sparse,
##    multi-value tags, crash-atomic `rebuildIndex`, `autoSyncIndexes` +
##    `IndexDef.version` schema evolution, `forceDelete`, and ZigZag `intersect`).
## 3. `CollectionCursor` / `CollectionIndexCursor` lock-free MVCC snapshot
##    streaming (`openPrimaryCursor`, `openIndexCursor` keyset pages) and
##    zero-decode index counts (`countExact`).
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

proc onCompactError(ctx: pointer, v: Volume, err: CowError) {.nimcall, gcsafe, raises: [].} =
  # Production services should log/alert here (onFlush returns void, so
  # VolumeMux.onError does not observe walCompactor save() failures).
  discard

proc main() =
  let baseDir = getTempDir() / ("cow_example_" & $getCurrentProcessId())
  if dirExists(baseDir): removeDir(baseDir)
  defer:
    if dirExists(baseDir): removeDir(baseDir)

  # Open persistent Volume with coalesced WAL durability + automatic compaction
  let volMux = newVolumeMux()
  discard volMux.add(coalescedFlush(maxOps = 64, maxBytes = 64 * 1024), name = "flusher", priority = 0).get()
  discard volMux.add(
    walCompactor(maxWalBytes = 256 * 1024, onError = onCompactError),
    name = "compactor",
    priority = 10,
  ).get()
  let vol = openVolume(dir = baseDir / "peers", createDir = true, hooks = volMux.toHooks()).get()
  var volClosed = false
  defer:
    if not volClosed: vol.close()

  # Default openCollection uses self-describing named-field cow/codec (adding
  # defaultable fields, removing fields, and reordering fields evolve cleanly;
  # changing field types or renaming fields still requires a custom versioned codec).
  var rebuilt = 0
  block v1Collection:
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

    # Query C: Lock-free MVCC CollectionCursor over the primary records: `key`
    # is the primary key and `read` decodes the record from the pinned block.
    let cur = peers.openPrimaryCursor().get()
    var streamedCount = 0
    var onlineCount = 0
    var firstPk = ""
    while cur.valid():
      if streamedCount == 0:
        firstPk = cur.key()
      if cur.read().get().online:
        inc onlineCount
      inc streamedCount
      discard cur.next()
    cur.close()
    doAssert streamedCount == 300 and onlineCount == 150 and firstPk == "peer-0000"
    echo fmt"[MVCC CollectionCursor] streamed {streamedCount} records lock-free ({onlineCount} online)"

    # Query D: zero-decode index count and a keyset-paginated index cursor.
    doAssert peers.countExact("by_online", "1").get() == 150
    let page = peers.openIndexCursor("by_protocol", lo = "/mesh/store/3", hi = "/mesh/store/4").get()
    var storePeers = 0
    var lastPk = ""
    while page.valid() and storePeers < 10:
      lastPk = page.pk()
      inc storePeers
      discard page.next()
    page.close()
    let rest = peers.queryExact("by_protocol", "/mesh/store/3", afterPk = lastPk).get()
    doAssert storePeers + rest.len == 60
    echo fmt"[Index cursor] first page {storePeers} store peers, {rest.len} more after `{lastPk}`"

    # Maintenance: crash-atomic online rebuildIndex before closing v1 handle
    rebuilt = peers.rebuildIndex("by_online", flushNow = true).get()
    doAssert rebuilt == 150

  # Migrate v1 -> v2 after the v1 Collection handle is out of scope!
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
  let segs = openSegmentStore(
    dir = baseDir / "archive",
    createDir = true,
    hooks = syncOnRotate(syncOnClose = true),
  ).get()
  var segsClosed = false
  defer:
    if not segsClosed: segs.close()

  var maps: seq[SegmentZoneMap]
  var emptyIdx: array[0, byte]
  for segId in 1'u64 .. 40'u64:
    var zm = initZoneMap(segId, @[(field: "topic", expectedItems: 25, fpRate: 0.01)])
    for j in 0 ..< 25:
      let ts = int64(segId) * 1000 + int64(j) * 10
      let topic = fmt"/app/1/room-{segId}/proto"
      let loc = segs.append(segId, cowBytes(fmt"{ts}|{topic}|hello")).get()
      zm.observeLoc(loc)
      zm.observeInt(ts)
      zm.observeField("topic", topic)
    maps.add(zm)
    # Seal rotated segments once closed (even with an empty index body when
    # querying via ZoneMaps) so openSegmentStore() never CRC-scans cold history!
    if segId < 40'u64:
      segs.sealIndex(segId, emptyIdx).get()

  # Sync final active segment BEFORE persisting ZoneMap metadata!
  segs.syncSegment(40'u64).get()
  segs.saveZoneMaps(maps, sync = true).get()
  let reloaded = segs.loadZoneMaps().get()

  var q = ZoneQuery(hasMinInt: true, minInt: 20_000, hasMaxInt: true, maxInt: 30_000)
  q.addFieldEq("topic", "/app/1/room-25/proto")
  let candidates = pruneSegments(segs, reloaded, q)
  doAssert 25'u64 in candidates
  doAssert candidates.len <= 2
  echo fmt"[ZoneMap pruning] scanned {candidates.len}/{reloaded.len} cold segments ({candidates})"

  # Graceful checked shutdown so any trailing flush/sync errors surface explicitly
  segs.closeChecked().get()
  segsClosed = true
  vol.closeChecked().get()
  volClosed = true

main()
