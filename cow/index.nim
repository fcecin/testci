## Atomic secondary-index `Collection[T]` & ZigZag multi-index intersection (`cow/index.nim`).
##
## Thin, zero-SQL layer on top of `cow.Volume` + `WriteBatch` + O(1) `SnapId` +
## `VolumeCursor` + `cow/keyenc`:
## * Primary records and all derived secondary index entries commit in ONE
##   atomic `WriteBatch`, serialized by a per-`(Volume, namespace)` shared lock
##   so multiple `Collection` handles across threads never corrupt indexes.
## * Persists a versioned, generation-tracked index catalog (`<ns>m\0`) recording
##   each index's `(name, version, gen)`. On open, mismatches return
##   `cowSchemaMismatch` unless `autoSyncIndexes = true` is passed.
## * `rebuildIndex` and `autoSyncIndexes` build new index entries into a shadow
##   generation prefix in bounded `RebuildBatchSize = 4096` chunks and swap the
##   catalog + drop the previous generation atomically in the final `WriteBatch`.
##   A mid-rebuild error, `cowFull`, or abrupt power loss leaves the prior active
##   index 100% intact with zero partial visibility to concurrent readers.
## * All reads (`get`, `scanPrimary`, `queryExact`, `queryRange`, `queryPrefix`,
##   `eachByIndex`, `intersect`, `eachIntersect`) run over consistent O(1) MVCC
##   snapshots (lock-free `VolumeCursor` B-tree traversal with brief atomic
##   block pins; `get` uses `Volume.readKeyBytes` so concurrent overwrites never
##   surface `cowStaleHandle`).
## * Re-entrancy contract: user `extract`, `encode`, and `decode` callbacks run
##   while the namespace write lock is held during `put`/`del`/`rebuildIndex`
##   and MUST NOT invoke mutating methods on the same `(Volume, namespace)`.

{.push raises: [].}

import std/[algorithm, locks, sets, tables]
import results
import ./[btree, codec, keyenc, types, volume]

export results

const
  RebuildBatchSize = 4096
    ## Number of primary records processed per atomic batch during `rebuildIndex`
    ## to keep RAM bounded and well below the 4 GiB WAL frame limit.
  CatalogFormatVersion = 1'u32

type
  EncodeProc*[T] = proc(val: T): seq[byte] {.gcsafe, raises: [].}
  DecodeProc*[T] = proc(data: openArray[byte]): Result[T, CowError] {.gcsafe, raises: [].}
  IndexExtractProc*[T] = proc(val: T): seq[string] {.gcsafe, raises: [].}
  RecordFilterProc*[T] = proc(pk: string, val: T): bool {.gcsafe, raises: [].}
  RecordVisitProc*[T] = proc(pk: string, val: T): bool {.gcsafe, raises: [].}

  IndexDef*[T] = object
    ## Secondary index declaration. Bump `version` whenever `extract` logic
    ## changes so `openCollection` detects the schema change automatically.
    name*: string
    extract*: IndexExtractProc[T]
    version*: uint32

  IndexTerm* = object
    ## Equality constraint `index == value` for ZigZag `intersect` queries.
    index*: string
    value*: string

  IntersectStats* = object
    seeks*: int    ## Number of O(log N) leapfrog `seek` jumps performed.
    steps*: int    ## Number of cursor `next` steps performed.
    matches*: int  ## Total primary keys matching every index term (before `filter`).
    returned*: int ## Records emitted after `filter` and `limit`.

  CatalogEntry = object
    name: string
    version: uint32
    gen: uint64

  IndexCatalog = object
    formatVer: uint32
    nextGen: uint64
    entries: seq[CatalogEntry]

  CollectionObj[T] = object
    vol: Volume
    namespace: string
    dataPrefix: string
    idxBasePrefix: string
    catalogKey: string
    useDefaultCodec: bool
    maxRecordBytes: int
    encode: EncodeProc[T]
    decode: DecodeProc[T]
    indexes: seq[IndexDef[T]]
    writeLock: ptr Lock ## Owned by `VolumeState.nsLocks` (shared across handles & threads!).
    catCacheValid: bool
    catCacheVer: uint64
    catCacheSlot: uint32
    catCacheGen: uint64
    catCachePrefs: seq[string]

  Collection*[T] = ref CollectionObj[T]
    ## Typed secondary-indexed collection stored under a namespace in a `Volume`.
    ## Each `Collection[T]` ref is a thread-local handle (open one per worker
    ## thread on the shared `Volume`); multiple handles on the same
    ## `(Volume, namespace)` serialize writes safely via `VolumeState.nsLocks`.

func indexDef*[T](
    name: string, extract: IndexExtractProc[T], version: uint32 = 1'u32
): IndexDef[T] =
  ## Declares a secondary index on a `Collection[T]`.
  ## `extract` returns 0 keys (sparse), 1 key (standard), or N keys (multi-value/tags).
  ## Bump `version` whenever `extract` semantics change so `openCollection`
  ## detects the schema drift (`cowSchemaMismatch` or `autoSyncIndexes` rebuild).
  IndexDef[T](name: name, extract: extract, version: version)

func eqTerm*(index, value: string): IndexTerm {.inline.} =
  ## Constructs an exact-match term (`index == value`) for `intersect`.
  IndexTerm(index: index, value: value)

func primaryKey[T](col: Collection[T], pk: string): string {.inline.} =
  col.dataPrefix & pk

func findIndex[T](col: Collection[T], idxName: string): int =
  for i, d in col.indexes:
    if d.name == idxName:
      return i
  -1

func indexGenPrefix(idxBasePrefix, idxName: string, gen: uint64): string {.inline.} =
  idxBasePrefix & encodeString(idxName) & encodeU64(gen)

func buildIndexKey(idxPrefix, val, pk: string): string {.inline.} =
  idxPrefix & encodeString(val) & pk

func extractPkFromIndexKey(idxPrefix, fullKey: string): Result[string, CowError] =
  var dec = newKeyDecoder(fullKey, offset = idxPrefix.len)
  let vr = dec.readString()
  if vr.isErr:
    return err(vr.error)
  ok(dec.readRemaining())

func findCatEntry(cat: IndexCatalog, name: string): int =
  for i, e in cat.entries:
    if e.name == name:
      return i
  -1

proc sortCatalogEntries(entries: var seq[CatalogEntry]) =
  entries.sort(proc(a, b: CatalogEntry): int = cmp(a.name, b.name))

proc decodeCatalogBytes(raw: openArray[byte]): Result[IndexCatalog, CowError] =
  let res = cowDecode[IndexCatalog](raw)
  if res.isErr:
    return err(cowErr(cowCorrupt, "corrupted collection index catalog: " & $res.error))
  let cat = res.value
  if cat.formatVer != CatalogFormatVersion:
    return err(cowErr(cowCorrupt, "unsupported collection index catalog version: " & $cat.formatVer))
  ok(cat)

proc readLiveCatalog[T](col: Collection[T]): Result[IndexCatalog, CowError] =
  let rawRes = col.vol.readKeyBytes(col.catalogKey)
  if rawRes.isErr:
    return err(rawRes.error)
  decodeCatalogBytes(rawRes.value)

proc readCatalogAt[T](col: Collection[T], snap: SnapId): Result[IndexCatalog, CowError] =
  let hRes = col.vol.lookupAt(snap, col.catalogKey)
  if hRes.isErr:
    if hRes.error.kind == cowNotFound:
      return err(cowErr(cowSchemaMismatch, "collection index catalog missing in snapshot"))
    return err(hRes.error)
  let rawRes = col.vol.readBytes(hRes.value)
  if rawRes.isErr:
    return err(rawRes.error)
  decodeCatalogBytes(rawRes.value)

proc resolveActivePrefixesLocked[T](
    col: Collection[T]
): Result[seq[string], CowError] =
  ## Reads the live catalog under `col.writeLock[]` (using an ABA-free
  ## `(version, slot, gen)` cache via O(log N) `vol.stat` on steady-state writes),
  ## verifies every declared index matches its stored `(name, version)`, and
  ## returns their active generation-scoped key prefixes.
  let stRes = col.vol.stat(col.catalogKey)
  if stRes.isErr:
    col.catCacheValid = false
    if stRes.error.kind == cowNotFound:
      return err(cowErr(cowSchemaMismatch, "collection index catalog missing"))
    return err(stRes.error)
  let meta = stRes.value
  if col.catCacheValid and
      meta.version == col.catCacheVer and
      meta.handle.slot == col.catCacheSlot and
      meta.handle.gen == col.catCacheGen:
    return ok(col.catCachePrefs)
  let catRes = col.readLiveCatalog()
  if catRes.isErr:
    col.catCacheValid = false
    if catRes.error.kind == cowNotFound:
      return err(cowErr(cowSchemaMismatch, "collection index catalog missing"))
    return err(catRes.error)
  let cat = catRes.value
  if cat.entries.len != col.indexes.len:
    col.catCacheValid = false
    return err(
      cowErr(
        cowSchemaMismatch,
        "collection `" & col.namespace & "` schema changed externally; reopen collection",
      )
    )
  var prefs = newSeqOfCap[string](col.indexes.len)
  for d in col.indexes:
    let pos = findCatEntry(cat, d.name)
    if pos < 0 or cat.entries[pos].version != d.version:
      col.catCacheValid = false
      return err(
        cowErr(
          cowSchemaMismatch,
          "collection `" & col.namespace & "` index `" & d.name & "` schema changed externally; reopen collection",
        )
      )
    prefs.add(indexGenPrefix(col.idxBasePrefix, d.name, cat.entries[pos].gen))
  let stAfter = col.vol.stat(col.catalogKey)
  if stAfter.isOk and
      stAfter.value.version == meta.version and
      stAfter.value.handle.slot == meta.handle.slot and
      stAfter.value.handle.gen == meta.handle.gen:
    col.catCacheValid = true
    col.catCacheVer = meta.version
    col.catCacheSlot = meta.handle.slot
    col.catCacheGen = meta.handle.gen
    col.catCachePrefs = prefs
  else:
    col.catCacheValid = false
  ok(prefs)

proc resolveIndexPrefixAt[T](
    col: Collection[T], snap: SnapId, idxPos: int
): Result[string, CowError] =
  ## Resolves the active generation prefix for `col.indexes[idxPos]` inside
  ## frozen MVCC snapshot `snap` so queries remain atomic across concurrent
  ## shadow-generation `rebuildIndex` swaps and detect external drops/migrations.
  let hRes = col.vol.lookupAt(snap, col.catalogKey)
  if hRes.isErr:
    if hRes.error.kind == cowNotFound:
      return err(cowErr(cowSchemaMismatch, "collection index catalog missing in snapshot"))
    return err(hRes.error)
  let h = hRes.value
  if col.catCacheValid and
      h.slot == col.catCacheSlot and
      h.gen == col.catCacheGen and
      idxPos < col.catCachePrefs.len:
    return ok(col.catCachePrefs[idxPos])
  let def = col.indexes[idxPos]
  let rawRes = col.vol.readBytes(h)
  if rawRes.isErr:
    return err(rawRes.error)
  let catRes = decodeCatalogBytes(rawRes.value)
  if catRes.isErr:
    return err(catRes.error)
  let cat = catRes.value
  let pos = findCatEntry(cat, def.name)
  if pos < 0 or cat.entries[pos].version != def.version:
    return err(
      cowErr(
        cowSchemaMismatch,
        "index `" & def.name & "` was dropped or migrated by another handle; reopen collection",
      )
    )
  if cat.entries.len == col.indexes.len:
    var allMatch = true
    var prefs = newSeqOfCap[string](col.indexes.len)
    for d in col.indexes:
      let p = findCatEntry(cat, d.name)
      if p < 0 or cat.entries[p].version != d.version:
        allMatch = false
        break
      prefs.add(indexGenPrefix(col.idxBasePrefix, d.name, cat.entries[p].gen))
    if allMatch:
      let stLive = col.vol.stat(col.catalogKey)
      if stLive.isOk and stLive.value.handle.slot == h.slot and stLive.value.handle.gen == h.gen:
        col.catCacheValid = true
        col.catCacheVer = stLive.value.version
        col.catCacheSlot = h.slot
        col.catCacheGen = h.gen
        col.catCachePrefs = prefs
  ok(indexGenPrefix(col.idxBasePrefix, def.name, cat.entries[pos].gen))

proc collectIndexKeys[T](
    col: Collection[T], prefixes: openArray[string], pk: string, val: T
): HashSet[string] =
  result = sets.initHashSet[string]()
  for i, d in col.indexes:
    let pref = prefixes[i]
    for rawVal in d.extract(val):
      sets.incl(result, buildIndexKey(pref, rawVal, pk))

proc idxErrResult[T](e: CowError): Result[T, CowError] {.inline, gcsafe, raises: [].} =
  cowErrResult[T](e)

proc encodeRecord[T](col: Collection[T], val: T): Result[seq[byte], CowError] {.inline.} =
  if col.useDefaultCodec:
    cowEncodeResult(val, maxBytes = col.maxRecordBytes)
  else:
    ok(col.encode(val))

proc decodeRecord[T](col: Collection[T], raw: openArray[byte]): Result[T, CowError] {.inline.} =
  if col.useDefaultCodec:
    cowDecode[T](raw, maxBytes = col.maxRecordBytes)
  else:
    col.decode(raw)

proc decodeFromHandle[T](col: Collection[T], h: BlockRef): Result[T, CowError] =
  let rawRes = col.vol.readBytes(h)
  if rawRes.isErr:
    return idxErrResult[T](rawRes.error)
  col.decodeRecord(rawRes.value)

proc mapRecordReadErr(pk: string, e: CowError): CowError {.inline.} =
  ## Preserves codec, bit-rot, stale-snapshot, closed, and I/O errors; maps only
  ## missing primary rows (`cowNotFound`) to `cowCorrupt` dangling index entry.
  if e.kind == cowNotFound:
    cowErr(cowCorrupt, "dangling index entry for `" & pk & "`: " & $e)
  else:
    e

proc maxExistingIndexGenLocked[T](col: Collection[T]): uint64 =
  ## Scans index prefixes under `col.idxBasePrefix` in O(K log N) (skipping
  ## each `(name, gen)` subtree via `prefixStop`) and returns the highest
  ## observed generation number, or `0` if none exist.
  let cRes = col.vol.openPrefixCursor(col.idxBasePrefix)
  if cRes.isErr:
    return 0'u64
  let cur = cRes.value
  defer:
    cur.close()
  var maxGen = 0'u64
  while cur.valid():
    let k = cur.key()
    var dec = newKeyDecoder(k, offset = col.idxBasePrefix.len)
    let nameRes = dec.readString()
    if nameRes.isOk:
      let genRes = dec.readU64()
      if genRes.isOk:
        if genRes.value > maxGen:
          maxGen = genRes.value
        let pref = indexGenPrefix(col.idxBasePrefix, nameRes.value, genRes.value)
        let (hasStop, stopKey) = prefixStop(pref)
        if hasStop:
          if not cur.seek(stopKey):
            break
          continue
        else:
          break
    discard cur.next()
  maxGen

proc deletePrefixesBestEffortLocked[T](
    col: Collection[T],
    prefs: openArray[string],
    flushNow: bool,
    sync: bool,
) =
  ## Best-effort cleanup of partially written shadow-generation prefixes on
  ## rebuild/migration failure. Falls back to RAM-only delete if `flushNow`
  ## fails (e.g. disk full) so memory/quota is still reclaimed immediately.
  if prefs.len == 0:
    return
  # A failing onWrite hook can report an error after the catalog swap has
  # committed. Never scrub a generation the live catalog now points to.
  let catalog = col.readLiveCatalog()
  var active = initHashSet[string]()
  if catalog.isOk:
    for e in catalog.value.entries:
      active.incl(indexGenPrefix(col.idxBasePrefix, e.name, e.gen))
  elif catalog.error.kind != cowNotFound:
    return
  var batch: WriteBatch
  for p in prefs:
    if p.len > 0 and p notin active:
      batch.delPrefix(p)
  if batch.ops.len > 0:
    let cr = col.vol.commit(batch, flushNow = flushNow, sync = sync)
    if cr.isErr and flushNow:
      discard col.vol.commit(batch, flushNow = false, sync = false)

proc buildShadowIndexLocked[T](
    col: Collection[T],
    idxPos: int,
    newGen: uint64,
    flushNow: bool,
    sync: bool,
): Result[int, CowError] =
  ## Streams all primary records into a fresh shadow generation `newGen` in
  ## bounded `RebuildBatchSize` chunks WITHOUT modifying `catalogKey` or any
  ## active index generation. On error, scrubs partial shadow keys so no orphan
  ## entries or quota usage remain behind; on power loss, existing indexes stay intact.
  if flushNow and not col.vol.tracksWal():
    return err(cowErr(cowInvalidArg, "WAL tracking is disabled on this RAM volume"))

  let def = col.indexes[idxPos]
  let shadowPref = indexGenPrefix(col.idxBasePrefix, def.name, newGen)

  # Scrub any orphan keys left at `shadowPref` from a previously crashed build
  # (never touches any active generation prefix!).
  var scrubBatch: WriteBatch
  scrubBatch.delPrefix(shadowPref)
  let sr0 = col.vol.commit(scrubBatch, flushNow = false, sync = sync)
  if sr0.isErr:
    return err(sr0.error)

  var countWritten = 0
  let cRes = col.vol.openPrefixCursor(col.dataPrefix)
  if cRes.isErr:
    return err(cRes.error)
  let cur = cRes.value
  var curClosed = false
  defer:
    if not curClosed:
      cur.close()

  var batch: WriteBatch
  var pendingRecs = 0
  while cur.valid():
    let pk = cur.key()[col.dataPrefix.len .. ^1]
    let recRes = col.decodeFromHandle(cur.handle())
    if recRes.isErr:
      let e = recRes.unsafeError
      cur.close()
      curClosed = true
      col.deletePrefixesBestEffortLocked([shadowPref], flushNow = flushNow, sync = sync)
      return err(
        cowErr(
          e.kind,
          "rebuildIndex failed decoding `" & pk & "`: " & $e,
        )
      )
    var seen = sets.initHashSet[string]()
    for rawVal in def.extract(recRes.value):
      let ik = buildIndexKey(shadowPref, rawVal, pk)
      if not sets.contains(seen, ik):
        sets.incl(seen, ik)
        batch.put(ik, newSeq[byte]())
        inc countWritten
    inc pendingRecs
    if pendingRecs >= RebuildBatchSize:
      let cr = col.vol.commit(batch, flushNow = flushNow, sync = sync)
      if cr.isErr:
        cur.close()
        curClosed = true
        col.deletePrefixesBestEffortLocked([shadowPref], flushNow = flushNow, sync = sync)
        return err(cr.error)
      batch.ops.setLen(0)
      pendingRecs = 0
    discard cur.next()

  if batch.ops.len > 0:
    let cr = col.vol.commit(batch, flushNow = flushNow, sync = sync)
    if cr.isErr:
      cur.close()
      curClosed = true
      col.deletePrefixesBestEffortLocked([shadowPref], flushNow = flushNow, sync = sync)
      return err(cr.error)
  ok(countWritten)

proc shadowBuildAndSwapIndexLocked[T](
    col: Collection[T],
    idxPos: int,
    cat: var IndexCatalog,
    flushNow: bool,
    sync: bool,
): Result[int, CowError] =
  ## Crash-atomic shadow-generation rebuild for one index while holding `col.writeLock[]`:
  ## builds `newGen` completely before swapping `catalogKey` and deleting `oldGen`
  ## in one final atomic `WriteBatch`.
  if flushNow and not col.vol.tracksWal():
    return err(cowErr(cowInvalidArg, "WAL tracking is disabled on this RAM volume"))

  let def = col.indexes[idxPos]
  let existingPos = findCatEntry(cat, def.name)
  let hasOld = existingPos >= 0
  let oldGen = if hasOld: cat.entries[existingPos].gen else: 0'u64

  var maxUsedGen = cat.nextGen
  if oldGen > maxUsedGen:
    maxUsedGen = oldGen
  let newGen = maxUsedGen + 1'u64

  let builtRes = col.buildShadowIndexLocked(idxPos, newGen, flushNow = flushNow, sync = sync)
  if builtRes.isErr:
    return err(builtRes.error)

  var nextCat = cat
  nextCat.formatVer = CatalogFormatVersion
  nextCat.nextGen = newGen
  if hasOld:
    nextCat.entries[existingPos].version = def.version
    nextCat.entries[existingPos].gen = newGen
  else:
    nextCat.entries.add(CatalogEntry(name: def.name, version: def.version, gen: newGen))
    sortCatalogEntries(nextCat.entries)

  var swapBatch: WriteBatch
  swapBatch.put(col.catalogKey, cowEncode(nextCat))
  if hasOld and oldGen != newGen:
    swapBatch.delPrefix(indexGenPrefix(col.idxBasePrefix, def.name, oldGen))
  let finRes = col.vol.commit(swapBatch, flushNow = flushNow, sync = sync)
  if finRes.isErr:
    col.deletePrefixesBestEffortLocked(
      [indexGenPrefix(col.idxBasePrefix, def.name, newGen)],
      flushNow = flushNow,
      sync = sync,
    )
    return err(finRes.error)
  cat = nextCat
  ok(builtRes.value)

proc cleanupOrphanGenerationsLocked[T](
    col: Collection[T], cat: IndexCatalog, flushNow = false, sync = false
) =
  ## O(K log N) best-effort removal of stale shadow-generation subtrees and stray
  ## keys under `col.idxBasePrefix` that do not match the active generations in `cat`.
  var activePrefs = newSeqOfCap[string](cat.entries.len)
  for e in cat.entries:
    activePrefs.add(indexGenPrefix(col.idxBasePrefix, e.name, e.gen))
  let cRes = col.vol.openPrefixCursor(col.idxBasePrefix)
  if cRes.isErr:
    return
  let cur = cRes.value
  defer:
    cur.close()
  var orphanPrefixes = sets.initHashSet[string]()
  var orphanKeys: seq[string]
  while cur.valid():
    let k = cur.key()
    var matchedPref = ""
    for p in activePrefs:
      if k.len >= p.len and k[0 ..< p.len] == p:
        matchedPref = p
        break
    if matchedPref.len > 0:
      let (hasStop, stopKey) = prefixStop(matchedPref)
      if hasStop:
        if not cur.seek(stopKey):
          break
        continue
      else:
        break
    var dec = newKeyDecoder(k, offset = col.idxBasePrefix.len)
    let nameRes = dec.readString()
    if nameRes.isOk:
      let genRes = dec.readU64()
      if genRes.isOk:
        let pref = indexGenPrefix(col.idxBasePrefix, nameRes.value, genRes.value)
        sets.incl(orphanPrefixes, pref)
        let (hasStop, stopKey) = prefixStop(pref)
        if hasStop:
          if not cur.seek(stopKey):
            break
          continue
        else:
          break
    orphanKeys.add(k)
    discard cur.next()
  if orphanPrefixes.len > 0 or orphanKeys.len > 0:
    var batch: WriteBatch
    for p in sets.items(orphanPrefixes):
      batch.delPrefix(p)
    for k in orphanKeys:
      batch.del(k)
    let cr = col.vol.commit(batch, flushNow = flushNow, sync = sync)
    if cr.isErr and flushNow:
      discard col.vol.commit(batch, flushNow = false, sync = false)

proc openCollectionInternal[T](
    vol: Volume,
    namespace: string,
    useDefaultCodec: bool,
    maxRecordBytes: int,
    encode: EncodeProc[T],
    decode: DecodeProc[T],
    indexes: openArray[IndexDef[T]],
    autoSyncIndexes: bool,
): Result[Collection[T], CowError] =
  if vol.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  if namespace.len == 0:
    return err(cowErr(cowInvalidArg, "collection namespace must not be empty"))
  if not useDefaultCodec and (encode.isNil or decode.isNil):
    return err(cowErr(cowInvalidArg, "collection requires non-nil encode and decode procs"))

  var seen = sets.initHashSet[string]()
  let nsEnc = encodeString(namespace)
  let dataPrefix = nsEnc & "d\x00"
  let idxBase = nsEnc & "i\x00"
  let catalogKey = nsEnc & "m\x00"

  var defs = newSeqOfCap[IndexDef[T]](indexes.len)
  var wantMap = initTable[string, uint32]()
  for d in indexes:
    if d.name.len == 0:
      return err(cowErr(cowInvalidArg, "index name must not be empty"))
    if d.extract.isNil:
      return err(cowErr(cowInvalidArg, "index `" & d.name & "` extractor is nil"))
    if sets.contains(seen, d.name):
      return err(cowErr(cowInvalidArg, "duplicate index name: `" & d.name & "`"))
    sets.incl(seen, d.name)
    defs.add(d)
    wantMap[d.name] = d.version

  let lkRes = vol.getOrCreateNsLock(namespace)
  if lkRes.isErr:
    return err(lkRes.error)

  let col = Collection[T](
    vol: vol,
    namespace: namespace,
    dataPrefix: dataPrefix,
    idxBasePrefix: idxBase,
    catalogKey: catalogKey,
    useDefaultCodec: useDefaultCodec,
    maxRecordBytes: max(0, maxRecordBytes),
    encode: encode,
    decode: decode,
    indexes: defs,
    writeLock: lkRes.value,
  )

  withLock col.writeLock[]:
    let rawCatRes = vol.readKeyBytes(catalogKey)
    if rawCatRes.isErr:
      if rawCatRes.error.kind != cowNotFound:
        return err(rawCatRes.error)
      let recCountRes = vol.countPrefix(dataPrefix)
      if recCountRes.isErr:
        return err(recCountRes.error)
      if recCountRes.value > 0 and defs.len > 0 and not autoSyncIndexes:
        return err(
          cowErr(
            cowSchemaMismatch,
            "collection `" & namespace & "` has existing records without an index catalog; " &
            "pass autoSyncIndexes = true to build declared indexes",
          )
        )
      var cat = IndexCatalog(
        formatVer: CatalogFormatVersion,
        nextGen: col.maxExistingIndexGenLocked(),
      )
      if recCountRes.value == 0:
        for d in defs:
          inc cat.nextGen
          cat.entries.add(CatalogEntry(name: d.name, version: d.version, gen: cat.nextGen))
        sortCatalogEntries(cat.entries)
        let pr = vol.put(catalogKey, cowEncode(cat))
        if pr.isErr:
          return err(pr.error)
      else:
        # Build all shadow generations FIRST; only write catalog once ALL succeed!
        var createdShadowPrefs: seq[string]
        for i, d in col.indexes:
          inc cat.nextGen
          let newGen = cat.nextGen
          let rr = col.buildShadowIndexLocked(i, newGen, flushNow = false, sync = true)
          if rr.isErr:
            col.deletePrefixesBestEffortLocked(createdShadowPrefs, flushNow = false, sync = false)
            return err(rr.error)
          createdShadowPrefs.add(indexGenPrefix(idxBase, d.name, newGen))
          cat.entries.add(CatalogEntry(name: d.name, version: d.version, gen: newGen))
        sortCatalogEntries(cat.entries)
        let pr = vol.put(catalogKey, cowEncode(cat))
        if pr.isErr:
          col.deletePrefixesBestEffortLocked(createdShadowPrefs, flushNow = false, sync = false)
          return err(pr.error)
      col.cleanupOrphanGenerationsLocked(cat)
    else:
      let catRes = decodeCatalogBytes(rawCatRes.value)
      var cat: IndexCatalog
      var needsFullRebuild = false
      if catRes.isErr:
        if not autoSyncIndexes:
          return err(catRes.error)
        needsFullRebuild = true
        cat = IndexCatalog(
          formatVer: CatalogFormatVersion,
          nextGen: col.maxExistingIndexGenLocked(),
        )
      else:
        cat = catRes.value

      # Check whether stored catalog matches declared `(name, version)` pairs.
      var matches = not needsFullRebuild and cat.entries.len == defs.len
      if matches:
        for e in cat.entries:
          if e.name notin wantMap or wantMap.getOrDefault(e.name) != e.version:
            matches = false
            break
      if not matches:
        if not autoSyncIndexes:
          return err(
            cowErr(
              cowSchemaMismatch,
              "collection `" & namespace & "` declared indexes/versions do not match stored catalog " &
              "(pass autoSyncIndexes = true to migrate)",
            )
          )
        # All-or-nothing migration:
        # 1. Build ALL added / version-bumped / repaired indexes into fresh shadow
        #    generations FIRST without touching `catalogKey` or deleting ANY old index!
        var nextGen = max(cat.nextGen, col.maxExistingIndexGenLocked())
        var finalCat = IndexCatalog(formatVer: CatalogFormatVersion, nextGen: nextGen)
        var oldPrefixesToDrop: seq[string]
        var createdShadowPrefs: seq[string]
        for i, d in col.indexes:
          let pos = if needsFullRebuild: -1 else: findCatEntry(cat, d.name)
          if pos >= 0 and cat.entries[pos].version == d.version:
            finalCat.entries.add(cat.entries[pos])
          else:
            inc nextGen
            let rr = col.buildShadowIndexLocked(i, nextGen, flushNow = false, sync = true)
            if rr.isErr:
              # Catalog and all old indexes remain 100% untouched; scrub prior shadow builds too!
              col.deletePrefixesBestEffortLocked(createdShadowPrefs, flushNow = false, sync = false)
              return err(rr.error)
            createdShadowPrefs.add(indexGenPrefix(idxBase, d.name, nextGen))
            finalCat.entries.add(CatalogEntry(name: d.name, version: d.version, gen: nextGen))
            if pos >= 0:
              oldPrefixesToDrop.add(indexGenPrefix(idxBase, d.name, cat.entries[pos].gen))
        finalCat.nextGen = nextGen
        sortCatalogEntries(finalCat.entries)

        # 2. Atomically publish `finalCat` AND drop all removed/replaced indexes in ONE WriteBatch!
        var swapBatch: WriteBatch
        swapBatch.put(catalogKey, cowEncode(finalCat))
        for e in cat.entries:
          if e.name notin wantMap:
            swapBatch.delPrefix(idxBase & encodeString(e.name))
        for p in oldPrefixesToDrop:
          swapBatch.delPrefix(p)
        let dr = vol.commit(swapBatch, flushNow = false, sync = true)
        if dr.isErr:
          col.deletePrefixesBestEffortLocked(createdShadowPrefs, flushNow = false, sync = false)
          return err(dr.error)
        cat = finalCat
      col.cleanupOrphanGenerationsLocked(cat)
  ok(col)

proc openCollection*[T](
    vol: Volume,
    namespace: string,
    encode: EncodeProc[T],
    decode: DecodeProc[T],
    indexes: openArray[IndexDef[T]] = [],
    autoSyncIndexes = false,
): Result[Collection[T], CowError] =
  ## Opens a typed secondary-indexed collection stored under `namespace` in `vol`
  ## using caller-supplied `encode` and `decode` procs.
  ## Validates declared `(name, version)` pairs against the persisted catalog:
  ## * If the namespace is empty, initializes the catalog automatically.
  ## * If declared indexes or versions differ from the stored catalog and
  ##   `autoSyncIndexes` is `false` (default), returns `cowSchemaMismatch`.
  ## * If `autoSyncIndexes = true`, builds all added/version-bumped indexes into
  ##   shadow generations in bounded batches first, then atomically publishes the
  ##   new catalog and drops all removed/replaced indexes in one final `WriteBatch`
  ##   (all-or-nothing, recovering safely from corrupt catalogs as well).
  openCollectionInternal[T](
    vol,
    namespace,
    useDefaultCodec = false,
    maxRecordBytes = DefaultMaxCodecBytes,
    encode = encode,
    decode = decode,
    indexes = indexes,
    autoSyncIndexes = autoSyncIndexes,
  )

proc openCollection*[T](
    vol: Volume,
    namespace: string,
    indexes: openArray[IndexDef[T]] = [],
    autoSyncIndexes = false,
    maxRecordBytes = DefaultMaxCodecBytes,
): Result[Collection[T], CowError] =
  ## Opens a typed secondary-indexed collection using `cow/codec`'s automatic
  ## portable binary serializer with symmetric `maxRecordBytes` encode & decode
  ## budget enforcement (so `put` never writes a record that `get` refuses to decode).
  openCollectionInternal[T](
    vol,
    namespace,
    useDefaultCodec = true,
    maxRecordBytes = maxRecordBytes,
    encode = nil,
    decode = nil,
    indexes = indexes,
    autoSyncIndexes = autoSyncIndexes,
  )

# --- Primary CRUD & Atomic Secondary-Index Maintenance -----------------------

proc exists*[T](col: Collection[T], pk: string): bool =
  ## Returns `true` if primary key `pk` exists in `col`.
  not col.isNil and col.vol.exists(col.primaryKey(pk))

proc get*[T](col: Collection[T], pk: string): Result[T, CowError] =
  ## Atomically looks up, pins, verifies CRC32, and decodes primary key `pk`
  ## in one lock acquisition (never returns `cowStaleHandle` under concurrent overwrites).
  if col.isNil:
    return idxErrResult[T](cowErr(cowInvalidArg, "collection is nil"))
  let rawRes = col.vol.readKeyBytes(col.primaryKey(pk))
  if rawRes.isErr:
    return idxErrResult[T](rawRes.error)
  col.decodeRecord(rawRes.value)

proc getAt*[T](col: Collection[T], snap: SnapId, pk: string): Result[T, CowError] =
  ## Reads and decodes primary key `pk` from frozen MVCC snapshot `snap`.
  if col.isNil:
    return idxErrResult[T](cowErr(cowInvalidArg, "collection is nil"))
  let hRes = col.vol.lookupAt(snap, col.primaryKey(pk))
  if hRes.isErr:
    return idxErrResult[T](hRes.error)
  col.decodeFromHandle(hRes.value)

proc count*[T](col: Collection[T]): Result[int, CowError] =
  ## Counts total live primary records in `col`.
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  col.vol.countPrefix(col.dataPrefix)

proc openPrimaryCursor*[T](
    col: Collection[T], reverse = false
): Result[VolumeCursor, CowError] =
  ## Opens a lock-free O(1) MVCC `VolumeCursor` over all primary records in `col`.
  ## Note: `VolumeCursor` is a thread-local Nim `ref` handle; close it on the
  ## opening thread via `cur.close()`.
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  col.vol.openPrefixCursor(col.dataPrefix, reverse = reverse)

proc openPrimaryCursorAt*[T](
    col: Collection[T], snap: SnapId, reverse = false
): Result[VolumeCursor, CowError] =
  ## Opens a lock-free `VolumeCursor` over all primary records in `col` pinned
  ## to existing snapshot `snap`.
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  col.vol.openPrefixCursorAt(snap, col.dataPrefix, reverse = reverse)

proc keys*[T](col: Collection[T]): Result[seq[string], CowError] =
  ## Lists all live primary keys in `col` in sorted binary order over an O(1) snapshot.
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  let cRes = col.vol.openPrefixCursor(col.dataPrefix)
  if cRes.isErr:
    return err(cRes.error)
  let cur = cRes.value
  defer:
    cur.close()
  var outKeys: seq[string]
  while cur.valid():
    outKeys.add(cur.key()[col.dataPrefix.len .. ^1])
    discard cur.next()
  ok(outKeys)

proc readPrimaryCursorEntry*[T](
    col: Collection[T], cur: VolumeCursor
): Result[tuple[pk: string, val: T], CowError] {.gcsafe.} =
  ## Internal helper used by `cow/sugar.pairs` to stream and decode the current
  ## `openPrimaryCursor()` entry lazily without materializing `scanPrimary()`.
  if col.isNil or cur.isNil or not cur.valid():
    return idxErrResult[tuple[pk: string, val: T]](cowErr(cowInvalidArg, "invalid collection cursor"))
  let fullKey = cur.key()
  if fullKey.len < col.dataPrefix.len:
    return idxErrResult[tuple[pk: string, val: T]](
      cowErr(cowCorrupt, "collection primary key shorter than namespace prefix")
    )
  let pk = fullKey[col.dataPrefix.len .. ^1]
  let recRes = col.decodeFromHandle(cur.handle())
  if recRes.isErr:
    return idxErrResult[tuple[pk: string, val: T]](recRes.unsafeError)
  ok((pk, recRes.value))

proc eachPrimary*[T](
    col: Collection[T],
    visitor: RecordVisitProc[T],
    startPk = Opt.none(string),
    stopPk = Opt.none(string),
    reverse = false,
): Result[int, CowError] =
  ## Streams primary `(pk, val)` records in `[startPk, stopPk)` over an O(1)
  ## MVCC snapshot cursor. Return `false` from `visitor` to stop early.
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  let (prefHasStop, prefStopKey) = prefixStop(col.dataPrefix)
  let effStart = if startPk.isSome: col.dataPrefix & startPk.get() else: col.dataPrefix
  let effStop =
    if stopPk.isSome: Opt.some(col.dataPrefix & stopPk.get())
    elif prefHasStop: Opt.some(prefStopKey)
    else: Opt.none(string)
  let cRes = col.vol.openCursor(startKey = Opt.some(effStart), stopKey = effStop, reverse = reverse)
  if cRes.isErr:
    return err(cRes.error)
  let cur = cRes.value
  defer:
    cur.close()
  var visited = 0
  while cur.valid():
    let pk = cur.key()[col.dataPrefix.len .. ^1]
    let recRes = col.decodeFromHandle(cur.handle())
    if recRes.isErr:
      return err(recRes.unsafeError)
    inc visited
    if not visitor(pk, recRes.value):
      break
    discard cur.next()
  ok(visited)

proc scanPrimary*[T](
    col: Collection[T],
    startPk = Opt.none(string),
    stopPk = Opt.none(string),
    filter: RecordFilterProc[T] = nil,
    limit = 0,
    reverse = false,
): Result[seq[tuple[pk: string, val: T]], CowError] =
  ## Scans primary `(pk, val)` records in `[startPk, stopPk)` with optional
  ## `filter` predicate and `limit`.
  if limit < 0:
    return err(cowErr(cowInvalidArg, "negative scan limit"))
  var outItems: seq[tuple[pk: string, val: T]]
  let r = col.eachPrimary(
    visitor = proc(pk: string, val: T): bool {.gcsafe, raises: [].} =
      if filter.isNil or filter(pk, val):
        outItems.add((pk, val))
        if limit > 0 and outItems.len >= limit:
          return false
      true
    ,
    startPk = startPk,
    stopPk = stopPk,
    reverse = reverse,
  )
  if r.isErr:
    return err(r.error)
  ok(outItems)

proc scanPrimary*[T](
    col: Collection[T],
    startPk, stopPk: string,
    filter: RecordFilterProc[T] = nil,
    limit = 0,
    reverse = false,
): Result[seq[tuple[pk: string, val: T]], CowError] =
  ## Scans primary `(pk, val)` records in bounded `[startPk, stopPk)`.
  col.scanPrimary(
    startPk = Opt.some(startPk),
    stopPk = Opt.some(stopPk),
    filter = filter,
    limit = limit,
    reverse = reverse,
  )

proc put*[T](
    col: Collection[T],
    pk: string,
    val: T,
    flushNow = false,
    sync = true,
): Result[void, CowError] =
  ## Atomically stores `pk -> val` and diffs all derived secondary index keys
  ## inside a single `WriteBatch`, serialized by the shared namespace lock.
  ## Note: `extract` / `decode` callbacks MUST NOT re-enter mutating operations
  ## on the same `(Volume, namespace)`.
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  let encRes = col.encodeRecord(val)
  if encRes.isErr:
    return err(encRes.error)
  let encoded = encRes.value
  let pKey = col.primaryKey(pk)

  withLock col.writeLock[]:
    let prefRes = col.resolveActivePrefixesLocked()
    if prefRes.isErr:
      return err(prefRes.error)
    let activePrefs = prefRes.value
    let newIdxKeys = col.collectIndexKeys(activePrefs, pk, val)

    var oldIdxKeys = initHashSet[string]()
    let existing = col.vol.readKeyBytes(pKey)
    if existing.isOk:
      let oldRec = col.decodeRecord(existing.value)
      if oldRec.isErr:
        let e = oldRec.unsafeError
        return err(
          cowErr(
            e.kind,
            "failed to decode previous record for index diff: " & $e,
          )
        )
      oldIdxKeys = col.collectIndexKeys(activePrefs, pk, oldRec.value)
    elif existing.error.kind != cowNotFound:
      return err(existing.error)

    var batch: WriteBatch
    batch.put(pKey, encoded)
    for k in sets.items(oldIdxKeys):
      if not sets.contains(newIdxKeys, k):
        batch.del(k)
    for k in sets.items(newIdxKeys):
      if not sets.contains(oldIdxKeys, k):
        batch.put(k, newSeq[byte]())
    return col.vol.commit(batch, flushNow = flushNow, sync = sync)

proc putBatch*[T](
    col: Collection[T],
    items: openArray[(string, T)],
    flushNow = false,
    sync = true,
): Result[void, CowError] =
  ## Atomically stores all `(pk, val)` pairs in `items` and diffs every derived
  ## secondary index key inside ONE atomic `WriteBatch` (and one WAL frame /
  ## `fsync` when `flushNow = true` or `syncOnWrite = true`).
  ##
  ## Duplicate primary keys in `items` use last-write-wins semantics while still
  ## validating every item's encoding (`maxRecordBytes`). If any item fails
  ## encoding, prior-record decoding, catalog validation, quota, or WAL write,
  ## nothing is committed to RAM.
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  if items.len == 0:
    withLock col.writeLock[]:
      let prefRes = col.resolveActivePrefixesLocked()
      if prefRes.isErr:
        return err(prefRes.error)
      if flushNow:
        var empty: WriteBatch
        return col.vol.commit(empty, flushNow = true, sync = sync)
    return ok()

  var pkOrder = newSeqOfCap[string](items.len)
  var staged = initTable[string, tuple[valIdx: int, encoded: seq[byte]]](items.len)
  for i in 0 ..< items.len:
    let encRes = col.encodeRecord(items[i][1])
    if encRes.isErr:
      return err(encRes.error)
    let pk = items[i][0]
    if pk notin staged:
      pkOrder.add(pk)
    staged[pk] = (i, encRes.value)

  withLock col.writeLock[]:
    let prefRes = col.resolveActivePrefixesLocked()
    if prefRes.isErr:
      return err(prefRes.error)
    let activePrefs = prefRes.value

    var batch: WriteBatch
    for pk in pkOrder:
      let entry = staged.getOrDefault(pk)
      let pKey = col.primaryKey(pk)
      let newIdxKeys = col.collectIndexKeys(activePrefs, pk, items[entry.valIdx][1])
      var oldIdxKeys = initHashSet[string]()
      let existing = col.vol.readKeyBytes(pKey)
      if existing.isOk:
        let oldRec = col.decodeRecord(existing.value)
        if oldRec.isErr:
          let e = oldRec.unsafeError
          return err(
            cowErr(
              e.kind,
              "failed to decode previous record for index diff: " & $e,
            )
          )
        oldIdxKeys = col.collectIndexKeys(activePrefs, pk, oldRec.value)
      elif existing.error.kind != cowNotFound:
        return err(existing.error)

      batch.put(pKey, entry.encoded)
      for k in sets.items(oldIdxKeys):
        if not sets.contains(newIdxKeys, k):
          batch.del(k)
      for k in sets.items(newIdxKeys):
        if not sets.contains(oldIdxKeys, k):
          batch.put(k, newSeq[byte]())

    return col.vol.commit(batch, flushNow = flushNow, sync = sync)

proc del*[T](
    col: Collection[T],
    pk: string,
    flushNow = false,
    sync = true,
): Result[bool, CowError] =
  ## Atomically deletes `pk` and all its secondary index entries in one `WriteBatch`.
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  let pKey = col.primaryKey(pk)
  withLock col.writeLock[]:
    let prefRes = col.resolveActivePrefixesLocked()
    if prefRes.isErr:
      return err(prefRes.error)
    let activePrefs = prefRes.value

    let existing = col.vol.readKeyBytes(pKey)
    if existing.isErr:
      if existing.error.kind == cowNotFound:
        if flushNow:
          var emptyBatch: WriteBatch
          let cr = col.vol.commit(emptyBatch, flushNow = true, sync = sync)
          if cr.isErr:
            return err(cr.error)
        return ok(false)
      return err(existing.error)
    let oldRec = col.decodeRecord(existing.value)
    if oldRec.isErr:
      let e = oldRec.unsafeError
      return err(
        cowErr(
          e.kind,
          "failed to decode record for index cleanup: " & $e,
        )
      )
    let oldIdxKeys = col.collectIndexKeys(activePrefs, pk, oldRec.value)
    var batch: WriteBatch
    batch.del(pKey)
    for k in sets.items(oldIdxKeys):
      batch.del(k)
    let cr = col.vol.commit(batch, flushNow = flushNow, sync = sync)
    if cr.isErr:
      return err(cr.error)
    return ok(true)

proc delBatch*[T](
    col: Collection[T],
    pks: openArray[string],
    flushNow = false,
    sync = true,
): Result[int, CowError] =
  ## Atomically deletes all existing primary keys in `pks` and their secondary
  ## index entries in ONE `WriteBatch`, returning the count of existing records
  ## removed (duplicate or missing PKs are handled cleanly without double-counting).
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  var seen = sets.initHashSet[string]()
  var uniquePks = newSeqOfCap[string](pks.len)
  for pk in pks:
    if not sets.contains(seen, pk):
      sets.incl(seen, pk)
      uniquePks.add(pk)

  withLock col.writeLock[]:
    let prefRes = col.resolveActivePrefixesLocked()
    if prefRes.isErr:
      return err(prefRes.error)
    let activePrefs = prefRes.value

    var batch: WriteBatch
    var deleted = 0
    for pk in uniquePks:
      let pKey = col.primaryKey(pk)
      let existing = col.vol.readKeyBytes(pKey)
      if existing.isErr:
        if existing.error.kind == cowNotFound:
          continue
        return err(existing.error)
      let oldRec = col.decodeRecord(existing.value)
      if oldRec.isErr:
        let e = oldRec.unsafeError
        return err(
          cowErr(
            e.kind,
            "failed to decode record for index cleanup: " & $e,
          )
        )
      let oldIdxKeys = col.collectIndexKeys(activePrefs, pk, oldRec.value)
      batch.del(pKey)
      for k in sets.items(oldIdxKeys):
        batch.del(k)
      inc deleted

    if deleted == 0 and not flushNow:
      return ok(0)
    let cr = col.vol.commit(batch, flushNow = flushNow, sync = sync)
    if cr.isErr:
      return err(cr.error)
    return ok(deleted)

proc forceDelete*[T](
    col: Collection[T],
    pk: string,
    flushNow = false,
    sync = true,
): Result[bool, CowError] =
  ## Force-deletes `pk` AND removes every secondary index entry pointing to `pk`
  ## across all declared indexes (and any active generation) — works even when
  ## the stored primary record is undecodable (e.g. after an incompatible schema change).
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  let pKey = col.primaryKey(pk)
  withLock col.writeLock[]:
    let hadPrimary = col.vol.exists(pKey)
    var batch: WriteBatch
    if hadPrimary:
      batch.del(pKey)
    # Scan all index entries under this collection's idxBasePrefix to remove
    # every entry pointing to `pk` (even if catalog generation changed).
    let cRes = col.vol.openPrefixCursor(col.idxBasePrefix)
    if cRes.isErr:
      return err(cRes.error)
    let cur = cRes.value
    defer: cur.close()
    while cur.valid():
      let fullKey = cur.key()
      var dec = newKeyDecoder(fullKey, offset = col.idxBasePrefix.len)
      let nameRes = dec.readString()
      if nameRes.isOk:
        let genRes = dec.readU64()
        if genRes.isOk:
          let valRes = dec.readString()
          if valRes.isOk and dec.readRemaining() == pk:
            batch.del(fullKey)
      discard cur.next()
    if batch.ops.len == 0 and not flushNow:
      return ok(false)
    let cr = col.vol.commit(batch, flushNow = flushNow, sync = sync)
    if cr.isErr:
      return err(cr.error)
    return ok(hadPrimary)

proc dropIndex*[T](
    col: Collection[T],
    idxName: string,
    flushNow = false,
    sync = true,
): Result[int, CowError] =
  ## Deletes all stored index entries (across all generations) for an undeclared /
  ## orphaned index name under this collection's namespace, returning how many
  ## entries were removed.
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  if idxName.len == 0:
    return err(cowErr(cowInvalidArg, "index name must not be empty"))
  if col.findIndex(idxName) >= 0:
    return err(
      cowErr(
        cowInvalidArg,
        "cannot drop active declared index `" & idxName & "`; reopen without it first",
      )
    )
  if flushNow and not col.vol.tracksWal():
    return err(cowErr(cowInvalidArg, "WAL tracking is disabled on this RAM volume"))
  let pref = col.idxBasePrefix & encodeString(idxName)
  withLock col.writeLock[]:
    let catRes = col.readLiveCatalog()
    if catRes.isOk:
      if findCatEntry(catRes.value, idxName) >= 0:
        return err(
          cowErr(
            cowSchemaMismatch,
            "cannot drop active index `" & idxName & "` listed in live catalog; reopen without it first",
          )
        )
    elif catRes.error.kind != cowNotFound:
      return err(catRes.error)
    let cntRes = col.vol.countPrefix(pref)
    if cntRes.isErr:
      return err(cntRes.error)
    var batch: WriteBatch
    if cntRes.value > 0:
      batch.delPrefix(pref)
    let cr = col.vol.commit(batch, flushNow = flushNow, sync = sync)
    if cr.isErr:
      return err(cr.error)
    return ok(cntRes.value)

proc rebuildIndex*[T](
    col: Collection[T],
    idxName: string,
    flushNow = false,
    sync = true,
): Result[int, CowError] =
  ## Crash-atomically rebuilds index `idxName` into a fresh shadow generation
  ## in bounded `RebuildBatchSize` chunks, swapping the catalog and removing
  ## the previous generation in the final atomic `WriteBatch`.
  ## Failures before publication preserve the old index. If an onWrite hook
  ## fails after publication, the new index remains active.
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  let idxPos = col.findIndex(idxName)
  if idxPos < 0:
    return err(cowErr(cowNotFound, "unknown index: `" & idxName & "`"))
  withLock col.writeLock[]:
    let prefRes = col.resolveActivePrefixesLocked()
    if prefRes.isErr:
      return err(prefRes.error)
    let catRes = col.readLiveCatalog()
    if catRes.isErr:
      return err(catRes.error)
    var cat = catRes.value
    return col.shadowBuildAndSwapIndexLocked(idxPos, cat, flushNow = flushNow, sync = sync)

proc rebuildAllIndexes*[T](
    col: Collection[T],
    flushNow = false,
    sync = true,
): Result[int, CowError] =
  ## Crash-atomically rebuilds every declared secondary index via shadow generations,
  ## swapping the catalog and removing all old generations in ONE final `WriteBatch`.
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  if flushNow and not col.vol.tracksWal():
    return err(cowErr(cowInvalidArg, "WAL tracking is disabled on this RAM volume"))
  var total = 0
  withLock col.writeLock[]:
    let prefRes = col.resolveActivePrefixesLocked()
    if prefRes.isErr:
      return err(prefRes.error)
    let catRes = col.readLiveCatalog()
    if catRes.isErr:
      return err(catRes.error)
    let oldCat = catRes.value
    var nextGen = max(oldCat.nextGen, col.maxExistingIndexGenLocked())
    var nextCat = IndexCatalog(formatVer: CatalogFormatVersion, nextGen: nextGen)
    var oldPrefs: seq[string]
    var createdShadowPrefs: seq[string]
    for i, d in col.indexes:
      inc nextGen
      let r = col.buildShadowIndexLocked(i, nextGen, flushNow = flushNow, sync = sync)
      if r.isErr:
        col.deletePrefixesBestEffortLocked(createdShadowPrefs, flushNow = flushNow, sync = sync)
        return err(r.error)
      createdShadowPrefs.add(indexGenPrefix(col.idxBasePrefix, d.name, nextGen))
      total += r.value
      nextCat.entries.add(CatalogEntry(name: d.name, version: d.version, gen: nextGen))
      let pos = findCatEntry(oldCat, d.name)
      if pos >= 0:
        oldPrefs.add(indexGenPrefix(col.idxBasePrefix, d.name, oldCat.entries[pos].gen))
    nextCat.nextGen = nextGen
    sortCatalogEntries(nextCat.entries)
    var swapBatch: WriteBatch
    swapBatch.put(col.catalogKey, cowEncode(nextCat))
    for p in oldPrefs:
      swapBatch.delPrefix(p)
    let sr = col.vol.commit(swapBatch, flushNow = flushNow, sync = sync)
    if sr.isErr:
      col.deletePrefixesBestEffortLocked(createdShadowPrefs, flushNow = flushNow, sync = sync)
      return err(sr.error)
    col.cleanupOrphanGenerationsLocked(nextCat, flushNow = flushNow, sync = sync)
  ok(total)

# --- Snapshot-Consistent Secondary Index Queries -----------------------------

proc eachByIndex*[T](
    col: Collection[T],
    idxName: string,
    visitor: RecordVisitProc[T],
    startVal = Opt.none(string),
    stopVal = Opt.none(string),
    reverse = false,
    dedup = false,
): Result[int, CowError] =
  ## Streams records matching index `idxName` in `[startVal, stopVal)` over an
  ## O(1) consistent MVCC snapshot cursor. Omitted bounds are open-ended.
  ## Return `false` from `visitor` to stop early.
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  let idxPos = col.findIndex(idxName)
  if idxPos < 0:
    return err(cowErr(cowNotFound, "unknown index: `" & idxName & "`"))

  let snapRes = col.vol.snapshot()
  if snapRes.isErr:
    return err(snapRes.error)
  let snap = snapRes.value
  defer:
    discard col.vol.releaseSnapshot(snap)

  let prefRes = col.resolveIndexPrefixAt(snap, idxPos)
  if prefRes.isErr:
    return err(prefRes.error)
  let pref = prefRes.value

  let (prefHasStop, prefStopKey) = prefixStop(pref)
  let effStart = if startVal.isSome: pref & encodeString(startVal.get()) else: pref
  let effStopOpt =
    if stopVal.isSome: Opt.some(pref & encodeString(stopVal.get()))
    elif prefHasStop: Opt.some(prefStopKey)
    else: Opt.none(string)

  let cRes = col.vol.openCursorAt(
    snap,
    startKey = Opt.some(effStart),
    stopKey = effStopOpt,
    reverse = reverse,
  )
  if cRes.isErr:
    return err(cRes.error)
  let cur = cRes.value
  defer:
    cur.close()

  var seenPks = initHashSet[string]()
  var visited = 0
  while cur.valid():
    let pkRes = extractPkFromIndexKey(pref, cur.key())
    if pkRes.isErr:
      return err(cowErr(cowCorrupt, "corrupt index key: " & $pkRes.error))
    let pk = pkRes.value
    if not dedup or not sets.contains(seenPks, pk):
      if dedup:
        sets.incl(seenPks, pk)
      let recRes = col.getAt(snap, pk)
      if recRes.isErr:
        return err(mapRecordReadErr(pk, recRes.unsafeError))
      inc visited
      if not visitor(pk, recRes.value):
        break
    discard cur.next()
  ok(visited)

proc eachByIndex*[T](
    col: Collection[T],
    idxName: string,
    startVal, stopVal: string,
    visitor: RecordVisitProc[T],
    reverse = false,
    dedup = false,
): Result[int, CowError] =
  ## Streams records matching index `idxName` in bounded `[startVal, stopVal)`.
  col.eachByIndex(
    idxName = idxName,
    visitor = visitor,
    startVal = Opt.some(startVal),
    stopVal = Opt.some(stopVal),
    reverse = reverse,
    dedup = dedup,
  )

proc queryRange*[T](
    col: Collection[T],
    idxName: string,
    startVal = Opt.none(string),
    stopVal = Opt.none(string),
    filter: RecordFilterProc[T] = nil,
    limit = 0,
    reverse = false,
    dedup = false,
): Result[seq[tuple[pk: string, val: T]], CowError] =
  ## Queries index `idxName` over `[startVal, stopVal)` with optional streaming
  ## Nim `filter` predicate and early `limit` stop.
  if limit < 0:
    return err(cowErr(cowInvalidArg, "negative query limit"))
  var outItems: seq[tuple[pk: string, val: T]]
  let r = col.eachByIndex(
    idxName = idxName,
    visitor = proc(pk: string, val: T): bool {.gcsafe, raises: [].} =
      if filter.isNil or filter(pk, val):
        outItems.add((pk, val))
        if limit > 0 and outItems.len >= limit:
          return false
      true
    ,
    startVal = startVal,
    stopVal = stopVal,
    reverse = reverse,
    dedup = dedup,
  )
  if r.isErr:
    return err(r.error)
  ok(outItems)

proc queryRange*[T](
    col: Collection[T],
    idxName: string,
    startVal, stopVal: string,
    filter: RecordFilterProc[T] = nil,
    limit = 0,
    reverse = false,
    dedup = false,
): Result[seq[tuple[pk: string, val: T]], CowError] =
  ## Queries index `idxName` over bounded `[startVal, stopVal)`.
  col.queryRange(
    idxName = idxName,
    startVal = Opt.some(startVal),
    stopVal = Opt.some(stopVal),
    filter = filter,
    limit = limit,
    reverse = reverse,
    dedup = dedup,
  )

proc queryExact*[T](
    col: Collection[T],
    idxName: string,
    val: string,
    filter: RecordFilterProc[T] = nil,
    limit = 0,
    reverse = false,
): Result[seq[tuple[pk: string, val: T]], CowError] =
  ## Queries all records where index `idxName == val`, sorted by `pk`.
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  if limit < 0:
    return err(cowErr(cowInvalidArg, "negative query limit"))
  let idxPos = col.findIndex(idxName)
  if idxPos < 0:
    return err(cowErr(cowNotFound, "unknown index: `" & idxName & "`"))

  let snapRes = col.vol.snapshot()
  if snapRes.isErr:
    return err(snapRes.error)
  let snap = snapRes.value
  defer:
    discard col.vol.releaseSnapshot(snap)

  let prefRes = col.resolveIndexPrefixAt(snap, idxPos)
  if prefRes.isErr:
    return err(prefRes.error)
  let exactPrefix = prefRes.value & encodeString(val)

  let cRes = col.vol.openPrefixCursorAt(snap, exactPrefix, reverse = reverse)
  if cRes.isErr:
    return err(cRes.error)
  let cur = cRes.value
  defer:
    cur.close()

  var outItems: seq[tuple[pk: string, val: T]]
  while cur.valid():
    let pk = cur.key()[exactPrefix.len .. ^1]
    let recRes = col.getAt(snap, pk)
    if recRes.isErr:
      return err(mapRecordReadErr(pk, recRes.unsafeError))
    if filter.isNil or filter(pk, recRes.value):
      outItems.add((pk, recRes.value))
      if limit > 0 and outItems.len >= limit:
        break
    discard cur.next()
  ok(outItems)

proc queryPrefix*[T](
    col: Collection[T],
    idxName: string,
    valPrefix: string,
    filter: RecordFilterProc[T] = nil,
    limit = 0,
    reverse = false,
    dedup = false,
): Result[seq[tuple[pk: string, val: T]], CowError] =
  ## Queries index `idxName` for all indexed values starting with binary `valPrefix`
  ## (ideal for leading-column prefix scans on `KeyEncoder` composite tuples!).
  let (hasStop, stopVal) = prefixStop(valPrefix)
  col.queryRange(
    idxName = idxName,
    startVal = if valPrefix.len > 0: Opt.some(valPrefix) else: Opt.none(string),
    stopVal = if hasStop: Opt.some(stopVal) else: Opt.none(string),
    filter = filter,
    limit = limit,
    reverse = reverse,
    dedup = dedup,
  )

# --- ZigZag / Leapfrog Multi-Index Cursor Intersection -----------------------

proc eachIntersect*[T](
    col: Collection[T],
    terms: openArray[IndexTerm],
    visitor: RecordVisitProc[T],
): Result[IntersectStats, CowError] =
  ## Intersects `terms` (`index_1 == val_1 AND index_2 == val_2 AND ...`) under
  ## one O(1) MVCC snapshot using ZigZag / leapfrog `seek(prefix & maxPk)` cursor
  ## advancement. Return `false` from `visitor` to stop early.
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  if terms.len == 0:
    return err(cowErr(cowInvalidArg, "intersect requires at least one IndexTerm"))

  var idxPositions = newSeqOfCap[int](terms.len)
  for t in terms:
    let pos = col.findIndex(t.index)
    if pos < 0:
      return err(cowErr(cowNotFound, "unknown index: `" & t.index & "`"))
    idxPositions.add(pos)

  let snapRes = col.vol.snapshot()
  if snapRes.isErr:
    return err(snapRes.error)
  let snap = snapRes.value
  defer:
    discard col.vol.releaseSnapshot(snap)

  var prefixes = newSeqOfCap[string](terms.len)
  for i, t in terms:
    let prefRes = col.resolveIndexPrefixAt(snap, idxPositions[i])
    if prefRes.isErr:
      return err(prefRes.error)
    prefixes.add(prefRes.value & encodeString(t.value))

  var cursors = newSeqOfCap[VolumeCursor](terms.len)
  defer:
    for c in cursors:
      c.close()

  for pref in prefixes:
    let cRes = col.vol.openPrefixCursorAt(snap, pref, reverse = false)
    if cRes.isErr:
      return err(cRes.error)
    cursors.add(cRes.value)

  var stats = IntersectStats()
  while true:
    var maxPk = ""
    var allEqual = true
    for i in 0 ..< cursors.len:
      if not cursors[i].valid():
        return ok(stats)
      let pk = cursors[i].key()[prefixes[i].len .. ^1]
      if i == 0:
        maxPk = pk
      elif pk != maxPk:
        allEqual = false
        if pk > maxPk:
          maxPk = pk

    if allEqual:
      inc stats.matches
      let recRes = col.getAt(snap, maxPk)
      if recRes.isErr:
        return err(mapRecordReadErr(maxPk, recRes.unsafeError))
      inc stats.returned
      if not visitor(maxPk, recRes.value):
        return ok(stats)
      for i in 0 ..< cursors.len:
        inc stats.steps
        if not cursors[i].next():
          return ok(stats)
    else:
      for i in 0 ..< cursors.len:
        let pk = cursors[i].key()[prefixes[i].len .. ^1]
        if pk < maxPk:
          inc stats.seeks
          if not cursors[i].seek(prefixes[i] & maxPk):
            return ok(stats)

proc intersect*[T](
    col: Collection[T],
    terms: openArray[IndexTerm],
    filter: RecordFilterProc[T] = nil,
    limit = 0,
): Result[tuple[items: seq[tuple[pk: string, val: T]], stats: IntersectStats], CowError] =
  ## Intersects `terms` via ZigZag leapfrog cursor seeking, returning matching
  ## `(pk, val)` pairs and `IntersectStats` (seeks, steps, matches, returned).
  if limit < 0:
    return err(cowErr(cowInvalidArg, "negative intersect limit"))
  var outItems: seq[tuple[pk: string, val: T]]
  let stRes = col.eachIntersect(
    terms,
    proc(pk: string, val: T): bool {.gcsafe, raises: [].} =
      if filter.isNil or filter(pk, val):
        outItems.add((pk, val))
        if limit > 0 and outItems.len >= limit:
          return false
      true
    ,
  )
  if stRes.isErr:
    return err(stRes.error)
  var st = stRes.value
  st.returned = outItems.len
  ok((outItems, st))

proc verifyCollection*[T](col: Collection[T]): Result[int, CowError] =
  ## Snapshot-isolated MVCC integrity check over a consistent snapshot of `col`.
  ## Verifies that:
  ## 1. The live index catalog decodes cleanly and matches `col`'s declared indexes.
  ## 2. Every primary record under `col`'s namespace decodes cleanly.
  ## 3. Every active secondary index contains the exact set of entries implied by
  ##    the primary records (zero missing entries and zero orphan/stale entries).
  ## Returns the verified primary record count on success, or `cowCorrupt`/`cowCodec`
  ## on any drift or corruption.
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  let snapRes = col.vol.snapshot()
  if snapRes.isErr:
    return err(snapRes.error)
  let snap = snapRes.value
  defer:
    discard col.vol.releaseSnapshot(snap)

  let catRes = col.readCatalogAt(snap)
  if catRes.isErr:
    return err(catRes.error)
  let cat = catRes.value
  if cat.entries.len != col.indexes.len:
    return err(
      cowErr(
        cowSchemaMismatch,
        "index catalog count mismatch during verifyCollection (catalog=" &
          $cat.entries.len & ", declared=" & $col.indexes.len & ")",
      )
    )
  var activePrefixes: seq[(string, string, IndexExtractProc[T])]
  for d in col.indexes:
    let ci = findCatEntry(cat, d.name)
    if ci < 0 or cat.entries[ci].version != d.version:
      return err(
        cowErr(cowSchemaMismatch, "index `" & d.name & "` catalog mismatch during verifyCollection")
      )
    activePrefixes.add((d.name, indexGenPrefix(col.idxBasePrefix, d.name, cat.entries[ci].gen), d.extract))

  var expectedKeys = default(HashSet[string])
  var primaryCount = 0
  let pCurRes = col.vol.openPrefixCursorAt(snap, col.dataPrefix)
  if pCurRes.isErr:
    return err(pCurRes.error)
  let pCur = pCurRes.value
  defer:
    pCur.close()
  while pCur.valid():
    let fullKey = pCur.key()
    let pk = fullKey[col.dataPrefix.len .. ^1]
    let rawRes = col.vol.readBytes(pCur.handle())
    if rawRes.isErr:
      return err(rawRes.error)
    let decRes = col.decodeRecord(rawRes.value)
    if decRes.isErr:
      return err(mapRecordReadErr(pk, decRes.unsafeError))
    inc primaryCount
    for item in activePrefixes:
      var seenVals = default(HashSet[string])
      for iv in item[2](decRes.value):
        if iv notin seenVals:
          seenVals.incl(iv)
          expectedKeys.incl(buildIndexKey(item[1], iv, pk))
    discard pCur.next()

  for item in activePrefixes:
    let iCurRes = col.vol.openPrefixCursorAt(snap, item[1])
    if iCurRes.isErr:
      return err(iCurRes.error)
    let iCur = iCurRes.value
    defer:
      iCur.close()
    while iCur.valid():
      let ik = iCur.key()
      if ik notin expectedKeys:
        return err(
          cowErr(cowCorrupt, "orphan or stale secondary index entry in `" & item[0] & "`")
        )
      expectedKeys.excl(ik)
      discard iCur.next()

  if expectedKeys.len > 0:
    return err(
      cowErr(
        cowCorrupt,
        "missing " & $expectedKeys.len & " secondary index entries (index drift detected)",
      )
    )
  ok(primaryCount)
