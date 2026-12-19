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
  RecordEncodeProc[T] = proc(col: Collection[T], val: T): Result[seq[byte], CowError] {.nimcall, gcsafe, raises: [].}
    ## The record encoder of a collection. Only the `openCollection` overload
    ## with the default codec sets one that calls `cowEncode[T]`, so a custom
    ## codec type never needs the default codec. A plain `nimcall` proc has no
    ## closure environment, so a handle on a worker thread starts no cycle
    ## collector state.
  RecordDecodeProc[T] = proc(col: Collection[T], data: openArray[byte]): Result[T, CowError] {.nimcall, gcsafe, raises: [].}
    ## The record decoder of a collection (see `RecordEncodeProc`).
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
    encodeRec: RecordEncodeProc[T]
    decodeRec: RecordDecodeProc[T]
    userEncode: EncodeProc[T] ## Custom codec only.
    userDecode: DecodeProc[T] ## Custom codec only.
    maxRecordBytes: int       ## Default codec only.
    indexes: seq[IndexDef[T]]
    writeLock: ptr Lock ## Owned by `VolumeState.nsLocks` (shared across handles & threads!).
    lockEpoch: uint64 ## `replaceEpoch` of the volume when this handle took `writeLock`.
    readOnly: bool ## Opened read-only (or on a read-only `Volume`): every write returns `cowReadOnly`.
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

var gColWriteDepth {.threadvar.}: int
  ## Collection write locks that this thread holds.

func nestedColWriteErr(): CowError =
  cowErr(
    cowInvalidArg,
    "cannot perform nested Collection writes inside Collection.update (or inside any hook of a Collection write)",
  )

template withColWriteLock(col: untyped, body: untyped) =
  ## Holds the namespace write lock of `col` for `body`, and records the
  ## `replaceEpoch` of the volume for `commitLocked`. A thread that already
  ## holds a Collection write lock (in the `modifier` of `update`, or in a
  ## volume hook of a Collection write) gets `cowInvalidArg` at once. A wait
  ## there deadlocks on the same namespace, and can deadlock (AB-BA) with
  ## another thread on two namespaces.
  if gColWriteDepth > 0:
    # Set only the error field, as `cowErrResult` does. `typeof(result).err`
    # does not compile if the value type of `result` needs initialization
    # (`{.requiresInit.}`, or `Opt` with a `range` that excludes 0).
    result.eResultPrivate = nestedColWriteErr()
    return
  locks.acquire(col.writeLock[])
  inc gColWriteDepth
  try:
    col.lockEpoch = col.vol.replaceEpoch()
    body
  finally:
    dec gColWriteDepth
    locks.release(col.writeLock[])

proc commitLocked[T](
    col: Collection[T], batch: WriteBatch, flushNow = false, sync = true
): Result[void, CowError] {.inline.} =
  ## Commits `batch` only if no `crash` or snapshot install replaced the volume
  ## state after this handle took `writeLock` (else `cowVersionMismatch`).
  ## Every batch of a Collection write comes from values read under the lock,
  ## so a batch for a replaced state would damage the secondary indexes.
  col.vol.commitAtEpoch(batch, col.lockEpoch, flushNow = flushNow, sync = sync)

func colReadOnlyErr(ns: string): CowError {.inline.} =
  cowErr(cowReadOnly, "collection `" & ns & "` is open read-only")

template rejectReadOnly(col: untyped) =
  if col.readOnly:
    return err(colReadOnlyErr(col.namespace))

proc encodeRecord[T](col: Collection[T], val: T): Result[seq[byte], CowError] {.inline.} =
  col.encodeRec(col, val)

proc decodeRecord[T](col: Collection[T], raw: openArray[byte]): Result[T, CowError] {.inline.} =
  col.decodeRec(col, raw)

proc customEncodeRec[T](col: Collection[T], val: T): Result[seq[byte], CowError] {.nimcall, gcsafe, raises: [].} =
  ok(col.userEncode(val))

proc customDecodeRec[T](col: Collection[T], data: openArray[byte]): Result[T, CowError] {.nimcall, gcsafe, raises: [].} =
  col.userDecode(data)

proc defaultEncodeRec[T](col: Collection[T], val: T): Result[seq[byte], CowError] {.nimcall, gcsafe, raises: [].} =
  cowEncodeResult(val, maxBytes = col.maxRecordBytes)

proc defaultDecodeRec[T](col: Collection[T], data: openArray[byte]): Result[T, CowError] {.nimcall, gcsafe, raises: [].} =
  cowDecode[T](data, maxBytes = col.maxRecordBytes)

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
    let cr = col.commitLocked(batch, flushNow = flushNow, sync = sync)
    if cr.isErr and flushNow:
      discard col.commitLocked(batch, flushNow = false, sync = false)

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
  let sr0 = col.commitLocked(scrubBatch, flushNow = false, sync = sync)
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
      let cr = col.commitLocked(batch, flushNow = flushNow, sync = sync)
      if cr.isErr:
        cur.close()
        curClosed = true
        col.deletePrefixesBestEffortLocked([shadowPref], flushNow = flushNow, sync = sync)
        return err(cr.error)
      batch.ops.setLen(0)
      pendingRecs = 0
    discard cur.next()

  if batch.ops.len > 0:
    let cr = col.commitLocked(batch, flushNow = flushNow, sync = sync)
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
  let finRes = col.commitLocked(swapBatch, flushNow = flushNow, sync = sync)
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
): Result[int, CowError] =
  ## O(K log N) removal of stale shadow-generation subtrees and stray keys
  ## under `col.idxBasePrefix` that do not match the active generations in
  ## `cat`. Returns the number of index entries removed. With `flushNow`, a
  ## failed durable commit falls back to a RAM-only commit (and reports the
  ## durable error).
  var activePrefs = newSeqOfCap[string](cat.entries.len)
  for e in cat.entries:
    activePrefs.add(indexGenPrefix(col.idxBasePrefix, e.name, e.gen))
  let cRes = col.vol.openPrefixCursor(col.idxBasePrefix)
  if cRes.isErr:
    return err(cRes.error)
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
  if orphanPrefixes.len == 0 and orphanKeys.len == 0:
    return ok(0)
  var removed = orphanKeys.len
  for p in sets.items(orphanPrefixes):
    let c = col.vol.countPrefix(p)
    if c.isOk:
      removed += c.value
  var batch: WriteBatch
  for p in sets.items(orphanPrefixes):
    batch.delPrefix(p)
  for k in orphanKeys:
    batch.del(k)
  let cr = col.commitLocked(batch, flushNow = flushNow, sync = sync)
  if cr.isErr:
    if flushNow:
      discard col.commitLocked(batch, flushNow = false, sync = false)
    return err(cr.error)
  ok(removed)

proc openCollectionInternal[T](
    vol: Volume,
    namespace: string,
    encodeRec: RecordEncodeProc[T],
    decodeRec: RecordDecodeProc[T],
    userEncode: EncodeProc[T],
    userDecode: DecodeProc[T],
    maxRecordBytes: int,
    indexes: openArray[IndexDef[T]],
    autoSyncIndexes: bool,
    readOnly: bool,
): Result[Collection[T], CowError] =
  ## Shared open path. It uses only `encodeRec` and `decodeRec` for records,
  ## so it never instantiates the default codec for `T`.
  if vol.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  if namespace.len == 0:
    return err(cowErr(cowInvalidArg, "collection namespace must not be empty"))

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
    encodeRec: encodeRec,
    decodeRec: decodeRec,
    userEncode: userEncode,
    userDecode: userDecode,
    maxRecordBytes: max(0, maxRecordBytes),
    indexes: defs,
    writeLock: lkRes.value,
    readOnly: readOnly or vol.isReadOnly(),
  )

  if col.readOnly:
    # Never write: no catalog creation, no migration, no orphan cleanup.
    let rawCatRes = vol.readKeyBytes(catalogKey)
    if rawCatRes.isErr:
      if rawCatRes.error.kind == cowNotFound:
        return err(
          cowErr(
            cowNotFound,
            "collection `" & namespace & "` has no index catalog (open it read-write once to create it)",
          )
        )
      return err(rawCatRes.error)
    let catRes = decodeCatalogBytes(rawCatRes.value)
    if catRes.isErr:
      return err(catRes.error)
    var matches = catRes.value.entries.len == defs.len
    if matches:
      for e in catRes.value.entries:
        if e.name notin wantMap or wantMap.getOrDefault(e.name) != e.version:
          matches = false
          break
    if not matches:
      if autoSyncIndexes:
        return err(
          cowErr(
            cowReadOnly,
            "collection `" & namespace & "` declared indexes do not match the stored catalog; " &
            "a read-only collection cannot migrate them",
          )
        )
      return err(
        cowErr(
          cowSchemaMismatch,
          "collection `" & namespace & "` declared indexes/versions do not match stored catalog",
        )
      )
    return ok(col)

  withColWriteLock(col):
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
        # Commit at the epoch of the lock, as every other catalog write does.
        # A `crash` or a snapshot install after the read above then returns
        # `cowVersionMismatch`, and the catalog never lands on a new state.
        var catBatch: WriteBatch
        catBatch.put(catalogKey, cowEncode(cat))
        let pr = col.commitLocked(catBatch, flushNow = false, sync = true)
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
        var catBatch: WriteBatch
        catBatch.put(catalogKey, cowEncode(cat))
        let pr = col.commitLocked(catBatch, flushNow = false, sync = true)
        if pr.isErr:
          col.deletePrefixesBestEffortLocked(createdShadowPrefs, flushNow = false, sync = false)
          return err(pr.error)
      # This open created the catalog, so it already wrote: remove index
      # generations that a lost catalog left behind.
      discard col.cleanupOrphanGenerationsLocked(cat)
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
        let dr = col.commitLocked(swapBatch, flushNow = false, sync = true)
        if dr.isErr:
          col.deletePrefixesBestEffortLocked(createdShadowPrefs, flushNow = false, sync = false)
          return err(dr.error)
        cat = finalCat
      # A plain open of a matching catalog never writes (a standby follower
      # must not grow its WAL). Cleanup runs on an explicit opt-in or after a
      # migration.
      if autoSyncIndexes or not matches:
        discard col.cleanupOrphanGenerationsLocked(cat)
  ok(col)

proc openCollection*[T](
    vol: Volume,
    namespace: string,
    encode: EncodeProc[T],
    decode: DecodeProc[T],
    indexes: openArray[IndexDef[T]] = [],
    autoSyncIndexes = false,
    readOnly = false,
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
  ## * An open with a matching catalog never writes. Orphan index generations
  ##   (from an interrupted rebuild) are removed only with
  ##   `autoSyncIndexes = true`, after a migration, by `rebuildAllIndexes`, or
  ##   by `cleanupOrphanGenerations`.
  ## * `readOnly = true` (implied by a read-only `vol`): the open never writes.
  ##   A missing catalog gives `cowNotFound`. A catalog that does not match
  ##   gives `cowSchemaMismatch` (`cowReadOnly` with `autoSyncIndexes = true`).
  ##   Every write of the handle returns `cowReadOnly`. Use it for a standby
  ##   follower that receives `applyFrames`.
  ##
  ## This overload never instantiates `cowEncode[T]` or `cowDecode[T]`, so
  ## `T` can be a type that the default codec does not support (for example a
  ## `ref object`).
  if encode.isNil or decode.isNil:
    return err(cowErr(cowInvalidArg, "collection requires non-nil encode and decode procs"))
  openCollectionInternal[T](
    vol,
    namespace,
    encodeRec = customEncodeRec[T],
    decodeRec = customDecodeRec[T],
    userEncode = encode,
    userDecode = decode,
    maxRecordBytes = 0,
    indexes = indexes,
    autoSyncIndexes = autoSyncIndexes,
    readOnly = readOnly,
  )

proc openCollection*[T](
    vol: Volume,
    namespace: string,
    indexes: openArray[IndexDef[T]] = [],
    autoSyncIndexes = false,
    maxRecordBytes = DefaultMaxCodecBytes,
    readOnly = false,
): Result[Collection[T], CowError] =
  ## Opens a typed secondary-indexed collection using `cow/codec`'s automatic
  ## portable binary serializer with symmetric `maxRecordBytes` encode & decode
  ## budget enforcement (so `put` never writes a record that `get` refuses to
  ## decode). The catalog rules and `readOnly` behave as in the `encode` /
  ## `decode` overload.
  openCollectionInternal[T](
    vol,
    namespace,
    encodeRec = defaultEncodeRec[T],
    decodeRec = defaultDecodeRec[T],
    userEncode = nil,
    userDecode = nil,
    maxRecordBytes = maxRecordBytes,
    indexes = indexes,
    autoSyncIndexes = autoSyncIndexes,
    readOnly = readOnly,
  )

func isReadOnly*[T](col: Collection[T]): bool {.inline.} =
  ## Returns `true` if every write of `col` returns `cowReadOnly`.
  not col.isNil and col.readOnly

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

proc decodeFromHandleView[T](col: Collection[T], h: BlockRef): Result[T, CowError] =
  ## Decodes the record at `h` directly from the pinned block (CRC32 checked),
  ## without an intermediate `seq[byte]` copy.
  var res = idxErrResult[T](cowErr(cowCodec, "codec: record was not decoded"))
  let r = col.vol.readView(
    h,
    proc(bytes: openArray[byte]) {.gcsafe, raises: [].} =
      res = col.decodeRecord(bytes),
  )
  if r.isErr:
    return idxErrResult[T](r.error)
  res

type
  CollectionCursor*[T] = ref object
    ## Lock-free MVCC cursor over the primary records of a `Collection[T]`.
    ## `key` returns the primary key without the namespace prefix, and `read`
    ## decodes the record with the collection codec. It is a thread-local Nim
    ## `ref`. Close it on the thread that opened it (destruction also closes it).
    cur: VolumeCursor
    col: Collection[T]

proc close*[T](c: CollectionCursor[T]) =
  ## Releases the cursor's snapshot pin. Idempotent.
  if not c.isNil and not c.cur.isNil:
    c.cur.close()

proc valid*[T](c: CollectionCursor[T]): bool {.inline.} =
  ## Returns `true` if `c` is open and positioned at a primary record.
  not c.isNil and c.cur.valid()

proc key*[T](c: CollectionCursor[T]): string =
  ## Primary key `pk` of the current record (requires `c.valid()`).
  if not c.valid():
    raise newException(IndexDefect, "CollectionCursor is closed or not positioned at a valid record")
  c.cur.key()[c.col.dataPrefix.len .. ^1]

proc handle*[T](c: CollectionCursor[T]): BlockRef =
  ## `BlockRef` of the current encoded record (requires `c.valid()`).
  if not c.valid():
    raise newException(IndexDefect, "CollectionCursor is closed or not positioned at a valid record")
  c.cur.handle()

proc read*[T](c: CollectionCursor[T]): Result[T, CowError] =
  ## Decodes the current record with the collection codec (and its
  ## `maxRecordBytes` budget) directly from the pinned block.
  if not c.valid():
    return idxErrResult[T](cowErr(cowInvalidArg, "collection cursor is not positioned at a record"))
  c.col.decodeFromHandleView(c.cur.handle())

proc next*[T](c: CollectionCursor[T]): bool =
  ## Moves to the next record in the cursor direction.
  not c.isNil and c.cur.next()

proc prev*[T](c: CollectionCursor[T]): bool =
  ## Moves one record against the cursor direction.
  not c.isNil and c.cur.prev()

proc seek*[T](c: CollectionCursor[T], pk: string): bool =
  ## Seeks to primary key `pk`: the first `>= pk` for a forward cursor, the
  ## last `<= pk` for a reverse cursor.
  not c.isNil and c.cur.seek(c.col.dataPrefix & pk)

proc openPrimaryCursor*[T](
    col: Collection[T], reverse = false
): Result[CollectionCursor[T], CowError] =
  ## Opens a lock-free O(1) MVCC cursor over all primary records in `col`.
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  let r = col.vol.openPrefixCursor(col.dataPrefix, reverse = reverse)
  if r.isErr:
    return err(r.error)
  ok(CollectionCursor[T](cur: r.value, col: col))

proc openPrimaryCursorAt*[T](
    col: Collection[T], snap: SnapId, reverse = false
): Result[CollectionCursor[T], CowError] =
  ## Opens a lock-free cursor over all primary records in `col` pinned to
  ## existing snapshot `snap`.
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  let r = col.vol.openPrefixCursorAt(snap, col.dataPrefix, reverse = reverse)
  if r.isErr:
    return err(r.error)
  ok(CollectionCursor[T](cur: r.value, col: col))

proc openPrimaryPrefixCursor*[T](
    col: Collection[T], pkPrefix: string, reverse = false
): Result[CollectionCursor[T], CowError] =
  ## Opens a lock-free O(1) MVCC cursor over the primary records of `col`
  ## whose primary key starts with `pkPrefix`.
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  let r = col.vol.openPrefixCursor(col.dataPrefix & pkPrefix, reverse = reverse)
  if r.isErr:
    return err(r.error)
  ok(CollectionCursor[T](cur: r.value, col: col))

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

proc eachPrimaryImpl[T](
    col: Collection[T],
    hasSnap: bool,
    snap: SnapId,
    visitor: RecordVisitProc[T],
    startPk: Opt[string],
    stopPk: Opt[string],
    reverse: bool,
): Result[int, CowError] =
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  let (prefHasStop, prefStopKey) = prefixStop(col.dataPrefix)
  let effStart = if startPk.isSome: col.dataPrefix & startPk.get() else: col.dataPrefix
  let effStop =
    if stopPk.isSome: Opt.some(col.dataPrefix & stopPk.get())
    elif prefHasStop: Opt.some(prefStopKey)
    else: Opt.none(string)
  let cRes =
    if hasSnap:
      col.vol.openCursorAt(snap, startKey = Opt.some(effStart), stopKey = effStop, reverse = reverse)
    else:
      col.vol.openCursor(startKey = Opt.some(effStart), stopKey = effStop, reverse = reverse)
  if cRes.isErr:
    return err(cRes.error)
  let cur = cRes.value
  defer:
    cur.close()
  var visited = 0
  while cur.valid():
    let pk = cur.key()[col.dataPrefix.len .. ^1]
    let recRes = col.decodeFromHandleView(cur.handle())
    if recRes.isErr:
      return err(recRes.unsafeError)
    inc visited
    if not visitor(pk, recRes.value):
      break
    discard cur.next()
  ok(visited)

proc eachPrimary*[T](
    col: Collection[T],
    visitor: RecordVisitProc[T],
    startPk = Opt.none(string),
    stopPk = Opt.none(string),
    reverse = false,
): Result[int, CowError] =
  ## Streams primary `(pk, val)` records in `[startPk, stopPk)` over an O(1)
  ## MVCC snapshot cursor. Return `false` from `visitor` to stop early.
  col.eachPrimaryImpl(false, SnapId(), visitor, startPk, stopPk, reverse)

proc eachPrimaryAt*[T](
    col: Collection[T],
    snap: SnapId,
    visitor: RecordVisitProc[T],
    startPk = Opt.none(string),
    stopPk = Opt.none(string),
    reverse = false,
): Result[int, CowError] =
  ## Streams primary `(pk, val)` records in `[startPk, stopPk)` as they were
  ## inside frozen MVCC snapshot `snap`.
  col.eachPrimaryImpl(true, snap, visitor, startPk, stopPk, reverse)

proc scanPrimaryImpl[T](
    col: Collection[T],
    hasSnap: bool,
    snap: SnapId,
    startPk: Opt[string],
    stopPk: Opt[string],
    filter: RecordFilterProc[T],
    limit: int,
    reverse: bool,
): Result[seq[tuple[pk: string, val: T]], CowError] =
  if limit < 0:
    return err(cowErr(cowInvalidArg, "negative scan limit"))
  var outItems: seq[tuple[pk: string, val: T]]
  let r = col.eachPrimaryImpl(
    hasSnap,
    snap,
    proc(pk: string, val: T): bool {.gcsafe, raises: [].} =
      if filter.isNil or filter(pk, val):
        outItems.add((pk, val))
        if limit > 0 and outItems.len >= limit:
          return false
      true
    ,
    startPk,
    stopPk,
    reverse,
  )
  if r.isErr:
    return err(r.error)
  ok(outItems)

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
  col.scanPrimaryImpl(false, SnapId(), startPk, stopPk, filter, limit, reverse)

proc scanPrimary*[T](
    col: Collection[T],
    startPk, stopPk: string,
    filter: RecordFilterProc[T] = nil,
    limit = 0,
    reverse = false,
): Result[seq[tuple[pk: string, val: T]], CowError] =
  ## Scans primary `(pk, val)` records in bounded `[startPk, stopPk)`.
  col.scanPrimaryImpl(false, SnapId(), Opt.some(startPk), Opt.some(stopPk), filter, limit, reverse)

proc scanPrimaryAt*[T](
    col: Collection[T],
    snap: SnapId,
    startPk = Opt.none(string),
    stopPk = Opt.none(string),
    filter: RecordFilterProc[T] = nil,
    limit = 0,
    reverse = false,
): Result[seq[tuple[pk: string, val: T]], CowError] =
  ## Scans primary `(pk, val)` records in `[startPk, stopPk)` as they were
  ## inside frozen MVCC snapshot `snap`.
  col.scanPrimaryImpl(true, snap, startPk, stopPk, filter, limit, reverse)

proc scanPrimaryAt*[T](
    col: Collection[T],
    snap: SnapId,
    startPk, stopPk: string,
    filter: RecordFilterProc[T] = nil,
    limit = 0,
    reverse = false,
): Result[seq[tuple[pk: string, val: T]], CowError] =
  ## Scans primary `(pk, val)` records in bounded `[startPk, stopPk)` inside `snap`.
  col.scanPrimaryImpl(true, snap, Opt.some(startPk), Opt.some(stopPk), filter, limit, reverse)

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
  rejectReadOnly(col)
  let encRes = col.encodeRecord(val)
  if encRes.isErr:
    return err(encRes.error)
  let encoded = encRes.value
  let pKey = col.primaryKey(pk)

  withColWriteLock(col):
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
    return col.commitLocked(batch, flushNow = flushNow, sync = sync)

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
  rejectReadOnly(col)
  if items.len == 0:
    withColWriteLock(col):
      let prefRes = col.resolveActivePrefixesLocked()
      if prefRes.isErr:
        return err(prefRes.error)
      if flushNow:
        var empty: WriteBatch
        return col.commitLocked(empty, flushNow = true, sync = sync)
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

  withColWriteLock(col):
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

    return col.commitLocked(batch, flushNow = flushNow, sync = sync)

proc del*[T](
    col: Collection[T],
    pk: string,
    flushNow = false,
    sync = true,
): Result[bool, CowError] =
  ## Atomically deletes `pk` and all its secondary index entries in one `WriteBatch`.
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  rejectReadOnly(col)
  let pKey = col.primaryKey(pk)
  withColWriteLock(col):
    let prefRes = col.resolveActivePrefixesLocked()
    if prefRes.isErr:
      return err(prefRes.error)
    let activePrefs = prefRes.value

    let existing = col.vol.readKeyBytes(pKey)
    if existing.isErr:
      if existing.error.kind == cowNotFound:
        if flushNow:
          var emptyBatch: WriteBatch
          let cr = col.commitLocked(emptyBatch, flushNow = true, sync = sync)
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
    let cr = col.commitLocked(batch, flushNow = flushNow, sync = sync)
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
  rejectReadOnly(col)
  var seen = sets.initHashSet[string]()
  var uniquePks = newSeqOfCap[string](pks.len)
  for pk in pks:
    if not sets.contains(seen, pk):
      sets.incl(seen, pk)
      uniquePks.add(pk)

  withColWriteLock(col):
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
    let cr = col.commitLocked(batch, flushNow = flushNow, sync = sync)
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
  ## the stored primary record is undecodable (e.g. after an incompatible
  ## change of the record codec). Like every write, it needs a live catalog
  ## that matches the declared indexes of `col` (else `cowSchemaMismatch`, for
  ## example through a handle after `dropCollection`).
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  rejectReadOnly(col)
  let pKey = col.primaryKey(pk)
  withColWriteLock(col):
    let prefRes = col.resolveActivePrefixesLocked()
    if prefRes.isErr:
      return err(prefRes.error)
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
    let cr = col.commitLocked(batch, flushNow = flushNow, sync = sync)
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
  ## entries were removed. It is an explicit cleanup tool for orphan index
  ## prefixes. It needs no live catalog (a namespace without a catalog can
  ## still hold old index entries), but it refuses a name that `col` declares
  ## or that the live catalog lists.
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  rejectReadOnly(col)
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
  withColWriteLock(col):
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
    let cr = col.commitLocked(batch, flushNow = flushNow, sync = sync)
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
  rejectReadOnly(col)
  let idxPos = col.findIndex(idxName)
  if idxPos < 0:
    return err(cowErr(cowNotFound, "unknown index: `" & idxName & "`"))
  withColWriteLock(col):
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
  rejectReadOnly(col)
  if flushNow and not col.vol.tracksWal():
    return err(cowErr(cowInvalidArg, "WAL tracking is disabled on this RAM volume"))
  var total = 0
  withColWriteLock(col):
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
    let sr = col.commitLocked(swapBatch, flushNow = flushNow, sync = sync)
    if sr.isErr:
      col.deletePrefixesBestEffortLocked(createdShadowPrefs, flushNow = flushNow, sync = sync)
      return err(sr.error)
    discard col.cleanupOrphanGenerationsLocked(nextCat, flushNow = flushNow, sync = sync)
  ok(total)

# --- Snapshot-Consistent Secondary Index Queries -----------------------------

template withQuerySnapshot(col: untyped, snapName: untyped, body: untyped) =
  ## Takes an O(1) snapshot for one query and releases it on every exit path.
  let snapRes = col.vol.snapshot()
  if snapRes.isErr:
    return err(snapRes.error)
  let snapName = snapRes.value
  defer:
    discard col.vol.releaseSnapshot(snapName)
  body

proc eachByIndexImpl[T](
    col: Collection[T],
    snap: SnapId,
    idxName: string,
    visitor: RecordVisitProc[T],
    startVal: Opt[string],
    stopVal: Opt[string],
    reverse: bool,
    dedup: bool,
): Result[int, CowError] =
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  let idxPos = col.findIndex(idxName)
  if idxPos < 0:
    return err(cowErr(cowNotFound, "unknown index: `" & idxName & "`"))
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
  withQuerySnapshot(col, snap):
    return col.eachByIndexImpl(snap, idxName, visitor, startVal, stopVal, reverse, dedup)

proc eachByIndexAt*[T](
    col: Collection[T],
    snap: SnapId,
    idxName: string,
    visitor: RecordVisitProc[T],
    startVal = Opt.none(string),
    stopVal = Opt.none(string),
    reverse = false,
    dedup = false,
): Result[int, CowError] =
  ## Streams records matching index `idxName` in `[startVal, stopVal)` inside
  ## frozen MVCC snapshot `snap`.
  col.eachByIndexImpl(snap, idxName, visitor, startVal, stopVal, reverse, dedup)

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

proc queryRangeImpl[T](
    col: Collection[T],
    snap: SnapId,
    idxName: string,
    startVal: Opt[string],
    stopVal: Opt[string],
    filter: RecordFilterProc[T],
    limit: int,
    reverse: bool,
    dedup: bool,
): Result[seq[tuple[pk: string, val: T]], CowError] =
  if limit < 0:
    return err(cowErr(cowInvalidArg, "negative query limit"))
  var outItems: seq[tuple[pk: string, val: T]]
  let r = col.eachByIndexImpl(
    snap,
    idxName,
    proc(pk: string, val: T): bool {.gcsafe, raises: [].} =
      if filter.isNil or filter(pk, val):
        outItems.add((pk, val))
        if limit > 0 and outItems.len >= limit:
          return false
      true
    ,
    startVal,
    stopVal,
    reverse,
    dedup,
  )
  if r.isErr:
    return err(r.error)
  ok(outItems)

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
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  withQuerySnapshot(col, snap):
    return col.queryRangeImpl(snap, idxName, startVal, stopVal, filter, limit, reverse, dedup)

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

proc queryRangeAt*[T](
    col: Collection[T],
    snap: SnapId,
    idxName: string,
    lo, hi: string,
    filter: RecordFilterProc[T] = nil,
    limit = 0,
    reverse = false,
    dedup = false,
): Result[seq[tuple[pk: string, val: T]], CowError] =
  ## Queries index `idxName` over bounded `[lo, hi)` inside frozen MVCC
  ## snapshot `snap`.
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  col.queryRangeImpl(snap, idxName, Opt.some(lo), Opt.some(hi), filter, limit, reverse, dedup)

func prefixValueBounds(valPrefix: string): tuple[startVal, stopVal: Opt[string]] =
  ## `[startVal, stopVal)` bounds of the index values that start with `valPrefix`.
  let (hasStop, stopVal) = prefixStop(valPrefix)
  result.startVal = if valPrefix.len > 0: Opt.some(valPrefix) else: Opt.none(string)
  result.stopVal = if hasStop: Opt.some(stopVal) else: Opt.none(string)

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
  let b = prefixValueBounds(valPrefix)
  col.queryRange(
    idxName = idxName,
    startVal = b.startVal,
    stopVal = b.stopVal,
    filter = filter,
    limit = limit,
    reverse = reverse,
    dedup = dedup,
  )

proc queryPrefixAt*[T](
    col: Collection[T],
    snap: SnapId,
    idxName: string,
    valPrefix: string,
    filter: RecordFilterProc[T] = nil,
    limit = 0,
    reverse = false,
    dedup = false,
): Result[seq[tuple[pk: string, val: T]], CowError] =
  ## Queries index `idxName` for all values starting with `valPrefix` inside
  ## frozen MVCC snapshot `snap`.
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  let b = prefixValueBounds(valPrefix)
  col.queryRangeImpl(snap, idxName, b.startVal, b.stopVal, filter, limit, reverse, dedup)

proc seekPastAfterPk(cur: VolumeCursor, exactPrefix, afterPk: string) =
  ## Keyset pagination: positions `cur` strictly past `afterPk` in its
  ## direction (`O(log N)`).
  let target = exactPrefix & afterPk
  if cur.seek(target) and cur.key() == target:
    discard cur.next()

proc queryExactImpl[T](
    col: Collection[T],
    snap: SnapId,
    idxName: string,
    val: string,
    filter: RecordFilterProc[T],
    limit: int,
    reverse: bool,
    afterPk: string,
    hasAfterPk: bool,
): Result[seq[tuple[pk: string, val: T]], CowError] =
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  if limit < 0:
    return err(cowErr(cowInvalidArg, "negative query limit"))
  let idxPos = col.findIndex(idxName)
  if idxPos < 0:
    return err(cowErr(cowNotFound, "unknown index: `" & idxName & "`"))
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
  if hasAfterPk or afterPk.len > 0:
    cur.seekPastAfterPk(exactPrefix, afterPk)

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

proc queryExact*[T](
    col: Collection[T],
    idxName: string,
    val: string,
    filter: RecordFilterProc[T] = nil,
    limit = 0,
    reverse = false,
    afterPk = "",
    hasAfterPk = false,
): Result[seq[tuple[pk: string, val: T]], CowError] =
  ## Queries all records where index `idxName == val`, sorted by `pk`.
  ## `afterPk` (keyset pagination) starts strictly after that primary key in
  ## the query direction, with one `O(log N)` seek. An empty `afterPk` means
  ## "no start key" unless `hasAfterPk = true`, which starts after the empty
  ## primary key `""` (to page past a record with `pk == ""`).
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  withQuerySnapshot(col, snap):
    return col.queryExactImpl(snap, idxName, val, filter, limit, reverse, afterPk, hasAfterPk)

proc queryExactAt*[T](
    col: Collection[T],
    snap: SnapId,
    idxName: string,
    val: string,
    filter: RecordFilterProc[T] = nil,
    limit = 0,
    reverse = false,
    afterPk = "",
    hasAfterPk = false,
): Result[seq[tuple[pk: string, val: T]], CowError] =
  ## Queries all records where index `idxName == val` inside frozen MVCC
  ## snapshot `snap`, with the same `afterPk` / `hasAfterPk` pagination as
  ## `queryExact`.
  col.queryExactImpl(snap, idxName, val, filter, limit, reverse, afterPk, hasAfterPk)

# --- ZigZag / Leapfrog Multi-Index Cursor Intersection -----------------------

proc eachIntersectImpl[T](
    col: Collection[T],
    snap: SnapId,
    terms: openArray[IndexTerm],
    visitor: RecordVisitProc[T],
    afterPk: string,
    hasAfterPk: bool,
): Result[IntersectStats, CowError] =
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
  if hasAfterPk or afterPk.len > 0:
    for i in 0 ..< cursors.len:
      cursors[i].seekPastAfterPk(prefixes[i], afterPk)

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

proc eachIntersect*[T](
    col: Collection[T],
    terms: openArray[IndexTerm],
    visitor: RecordVisitProc[T],
    afterPk = "",
    hasAfterPk = false,
): Result[IntersectStats, CowError] =
  ## Intersects `terms` (`index_1 == val_1 AND index_2 == val_2 AND ...`) under
  ## one O(1) MVCC snapshot using ZigZag / leapfrog `seek(prefix & maxPk)` cursor
  ## advancement. Return `false` from `visitor` to stop early. `afterPk`
  ## starts strictly after that primary key (keyset pagination). Set
  ## `hasAfterPk = true` to start after the empty primary key `""`.
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  withQuerySnapshot(col, snap):
    return col.eachIntersectImpl(snap, terms, visitor, afterPk, hasAfterPk)

proc eachIntersectAt*[T](
    col: Collection[T],
    snap: SnapId,
    terms: openArray[IndexTerm],
    visitor: RecordVisitProc[T],
    afterPk = "",
    hasAfterPk = false,
): Result[IntersectStats, CowError] =
  ## `eachIntersect` inside frozen MVCC snapshot `snap`.
  col.eachIntersectImpl(snap, terms, visitor, afterPk, hasAfterPk)

proc intersectImpl[T](
    col: Collection[T],
    snap: SnapId,
    terms: openArray[IndexTerm],
    filter: RecordFilterProc[T],
    limit: int,
    afterPk: string,
    hasAfterPk: bool,
): Result[tuple[items: seq[tuple[pk: string, val: T]], stats: IntersectStats], CowError] =
  if limit < 0:
    return err(cowErr(cowInvalidArg, "negative intersect limit"))
  var outItems: seq[tuple[pk: string, val: T]]
  let stRes = col.eachIntersectImpl(
    snap,
    terms,
    proc(pk: string, val: T): bool {.gcsafe, raises: [].} =
      if filter.isNil or filter(pk, val):
        outItems.add((pk, val))
        if limit > 0 and outItems.len >= limit:
          return false
      true
    ,
    afterPk,
    hasAfterPk,
  )
  if stRes.isErr:
    return err(stRes.error)
  var st = stRes.value
  st.returned = outItems.len
  ok((outItems, st))

proc intersect*[T](
    col: Collection[T],
    terms: openArray[IndexTerm],
    filter: RecordFilterProc[T] = nil,
    limit = 0,
    afterPk = "",
    hasAfterPk = false,
): Result[tuple[items: seq[tuple[pk: string, val: T]], stats: IntersectStats], CowError] =
  ## Intersects `terms` via ZigZag leapfrog cursor seeking, returning matching
  ## `(pk, val)` pairs and `IntersectStats` (seeks, steps, matches, returned).
  ## `afterPk` starts strictly after that primary key (keyset pagination).
  ## Set `hasAfterPk = true` to start after the empty primary key `""`.
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  withQuerySnapshot(col, snap):
    return col.intersectImpl(snap, terms, filter, limit, afterPk, hasAfterPk)

proc intersectAt*[T](
    col: Collection[T],
    snap: SnapId,
    terms: openArray[IndexTerm],
    filter: RecordFilterProc[T] = nil,
    limit = 0,
    afterPk = "",
    hasAfterPk = false,
): Result[tuple[items: seq[tuple[pk: string, val: T]], stats: IntersectStats], CowError] =
  ## `intersect` inside frozen MVCC snapshot `snap`.
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  col.intersectImpl(snap, terms, filter, limit, afterPk, hasAfterPk)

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

# --- Point reads, conditional writes and atomic read-modify-write ------------

proc stat*[T](col: Collection[T], pk: string): Result[EntryMeta, CowError] =
  ## Returns the `EntryMeta` (handle, version, size, CRC32) of primary key `pk`.
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  col.vol.stat(col.primaryKey(pk))

proc existsAt*[T](col: Collection[T], snap: SnapId, pk: string): Result[bool, CowError] =
  ## Returns whether `pk` existed inside frozen MVCC snapshot `snap` (a stale
  ## `snap` returns `cowStaleHandle`, never `ok(false)`).
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  col.vol.existsAt(snap, col.primaryKey(pk))

proc countAt*[T](col: Collection[T], snap: SnapId): Result[int, CowError] =
  ## Counts the primary records inside frozen MVCC snapshot `snap`.
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  col.vol.countPrefixAt(snap, col.dataPrefix)

proc keysAt*[T](col: Collection[T], snap: SnapId): Result[seq[string], CowError] =
  ## Lists the primary keys inside frozen MVCC snapshot `snap`, sorted.
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  let cRes = col.vol.openPrefixCursorAt(snap, col.dataPrefix)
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

proc diffIndexBatch[T](
    col: Collection[T], prefs: openArray[string], pk: string, hasOld: bool, oldVal, newVal: T,
    batch: var WriteBatch,
) =
  ## Adds the index deletes and puts that turn the entries of `oldVal` (if
  ## `hasOld`) into the entries of `newVal`.
  let newIdxKeys = col.collectIndexKeys(prefs, pk, newVal)
  var oldIdxKeys = initHashSet[string]()
  if hasOld:
    oldIdxKeys = col.collectIndexKeys(prefs, pk, oldVal)
  for k in sets.items(oldIdxKeys):
    if not sets.contains(newIdxKeys, k):
      batch.del(k)
  for k in sets.items(newIdxKeys):
    if not sets.contains(oldIdxKeys, k):
      batch.put(k, newSeq[byte]())

proc update*[T](
    col: Collection[T],
    pk: string,
    modifier: proc(v: var T) {.gcsafe, raises: [].},
    flushNow = false,
    sync = true,
): Result[T, CowError] =
  ## Atomic read-modify-write of one record: under the namespace write lock it
  ## reads and decodes `pk`, runs `modifier` on the value, encodes the result,
  ## and commits the record and the index diff in one `WriteBatch`. Returns
  ## the new value, or `cowNotFound` if `pk` is missing. Writers through any
  ## `Collection` handle of the namespace cannot interleave. `modifier` runs
  ## under that lock. A `Collection` write (to any namespace) inside
  ## `modifier` returns `cowInvalidArg` and does not wait, so nested writes
  ## can never deadlock. If a `crash` or a snapshot install replaces the
  ## volume state while `update` runs, the commit returns
  ## `cowVersionMismatch` and changes nothing.
  if col.isNil:
    return idxErrResult[T](cowErr(cowInvalidArg, "collection is nil"))
  if col.readOnly:
    return idxErrResult[T](colReadOnlyErr(col.namespace))
  let pKey = col.primaryKey(pk)
  withColWriteLock(col):
    let prefRes = col.resolveActivePrefixesLocked()
    if prefRes.isErr:
      return idxErrResult[T](prefRes.error)
    let existing = col.vol.readKeyBytes(pKey)
    if existing.isErr:
      return idxErrResult[T](existing.error)
    let oldRec = col.decodeRecord(existing.value)
    if oldRec.isErr:
      return oldRec
    var newVal = oldRec.value
    modifier(newVal)
    let encRes = col.encodeRecord(newVal)
    if encRes.isErr:
      return idxErrResult[T](encRes.error)
    var batch: WriteBatch
    batch.put(pKey, encRes.value)
    col.diffIndexBatch(prefRes.value, pk, true, oldRec.value, newVal, batch)
    let cr = col.commitLocked(batch, flushNow = flushNow, sync = sync)
    if cr.isErr:
      return idxErrResult[T](cr.error)
    return ok(newVal)

proc putIfAbsent*[T](
    col: Collection[T],
    pk: string,
    val: T,
    flushNow = false,
    sync = true,
): Result[bool, CowError] =
  ## Under the namespace write lock, inserts `pk -> val` with its index
  ## entries and returns `ok(true)`, or leaves an existing record untouched
  ## and returns `ok(false)`.
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  rejectReadOnly(col)
  let encRes = col.encodeRecord(val)
  if encRes.isErr:
    return err(encRes.error)
  let pKey = col.primaryKey(pk)
  withColWriteLock(col):
    let prefRes = col.resolveActivePrefixesLocked()
    if prefRes.isErr:
      return err(prefRes.error)
    if col.vol.exists(pKey):
      if flushNow:
        var empty: WriteBatch
        let cr = col.commitLocked(empty, flushNow = true, sync = sync)
        if cr.isErr:
          return err(cr.error)
      return ok(false)
    var batch: WriteBatch
    batch.put(pKey, encRes.value)
    col.diffIndexBatch(prefRes.value, pk, false, val, val, batch)
    let cr = col.commitLocked(batch, flushNow = flushNow, sync = sync)
    if cr.isErr:
      return err(cr.error)
    return ok(true)

proc putIfVersion*[T](
    col: Collection[T],
    pk: string,
    expectedVersion: uint64,
    val: T,
    flushNow = false,
    sync = true,
): Result[void, CowError] =
  ## Under the namespace write lock, writes `pk -> val` (with the index diff)
  ## only if the primary entry version (`stat(pk).version`) equals
  ## `expectedVersion`. Returns `cowVersionMismatch` on a mismatch and
  ## `cowNotFound` if `pk` is missing (use `putIfAbsent` to create).
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  rejectReadOnly(col)
  let encRes = col.encodeRecord(val)
  if encRes.isErr:
    return err(encRes.error)
  let pKey = col.primaryKey(pk)
  withColWriteLock(col):
    let prefRes = col.resolveActivePrefixesLocked()
    if prefRes.isErr:
      return err(prefRes.error)
    let st = col.vol.stat(pKey)
    if st.isErr:
      return err(st.error)
    if st.value.version != expectedVersion:
      return err(
        cowErr(
          cowVersionMismatch,
          "version conflict on `" & pk & "`: expected " & $expectedVersion & ", actual " & $st.value.version,
        )
      )
    let existing = col.vol.readKeyBytes(pKey)
    if existing.isErr:
      return err(existing.error)
    let oldRec = col.decodeRecord(existing.value)
    if oldRec.isErr:
      let e = oldRec.unsafeError
      return err(cowErr(e.kind, "failed to decode previous record for index diff: " & $e))
    var batch: WriteBatch
    batch.put(pKey, encRes.value)
    col.diffIndexBatch(prefRes.value, pk, true, oldRec.value, val, batch)
    return col.commitLocked(batch, flushNow = flushNow, sync = sync)

# --- Bulk wipe, namespace drop and orphan cleanup -----------------------------

proc clear*[T](col: Collection[T], flushNow = false, sync = true): Result[int, CowError] =
  ## Deletes every primary record and every index entry of `col` (all index
  ## generations, including orphans) in one atomic `WriteBatch` under the
  ## namespace write lock. The catalog stays, so the collection stays open
  ## and usable. Returns the number of primary records deleted.
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  rejectReadOnly(col)
  withColWriteLock(col):
    let prefRes = col.resolveActivePrefixesLocked()
    if prefRes.isErr:
      return err(prefRes.error)
    let cnt = col.vol.countPrefix(col.dataPrefix)
    if cnt.isErr:
      return err(cnt.error)
    var batch: WriteBatch
    batch.delPrefix(col.dataPrefix)
    batch.delPrefix(col.idxBasePrefix)
    let cr = col.commitLocked(batch, flushNow = flushNow, sync = sync)
    if cr.isErr:
      return err(cr.error)
    return ok(cnt.value)

proc dropCollection*[T](col: Collection[T], flushNow = false, sync = true): Result[void, CowError] =
  ## Deletes the whole namespace of `col` (records, index entries and the
  ## catalog) in one atomic `WriteBatch` under the namespace write lock.
  ## Afterwards every write through a handle of the namespace returns
  ## `cowSchemaMismatch` until `openCollection` creates the catalog again.
  ## That includes a second `dropCollection`: like every write, it needs a
  ## live catalog that matches the declared indexes of `col`.
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  rejectReadOnly(col)
  withColWriteLock(col):
    let prefRes = col.resolveActivePrefixesLocked()
    if prefRes.isErr:
      return err(prefRes.error)
    var batch: WriteBatch
    batch.delPrefix(encodeString(col.namespace))
    let cr = col.commitLocked(batch, flushNow = flushNow, sync = sync)
    col.catCacheValid = false
    col.catCachePrefs.setLen(0)
    if cr.isErr:
      return err(cr.error)
    return ok()

proc cleanupOrphanGenerations*[T](
    col: Collection[T], flushNow = false, sync = true
): Result[int, CowError] =
  ## Removes index generations and stray index keys that the live catalog
  ## does not name (for example from a rebuild that a crash interrupted), and
  ## returns the number of index entries removed. A plain `openCollection`
  ## never does this. Call it explicitly (or open with `autoSyncIndexes = true`).
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  rejectReadOnly(col)
  withColWriteLock(col):
    let prefRes = col.resolveActivePrefixesLocked()
    if prefRes.isErr:
      return err(prefRes.error)
    let catRes = col.readLiveCatalog()
    if catRes.isErr:
      return err(catRes.error)
    return col.cleanupOrphanGenerationsLocked(catRes.value, flushNow = flushNow, sync = sync)

# --- Zero-decode secondary index counts ---------------------------------------

proc countIndexRangeImpl[T](
    col: Collection[T], snap: SnapId, idxName: string, startVal, stopVal: Opt[string]
): Result[int, CowError] =
  ## Counts index entries in `[startVal, stopVal)` without reading or
  ## decoding any record.
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  let idxPos = col.findIndex(idxName)
  if idxPos < 0:
    return err(cowErr(cowNotFound, "unknown index: `" & idxName & "`"))
  let prefRes = col.resolveIndexPrefixAt(snap, idxPos)
  if prefRes.isErr:
    return err(prefRes.error)
  let pref = prefRes.value
  let (prefHasStop, prefStopKey) = prefixStop(pref)
  let effStart = if startVal.isSome: pref & encodeString(startVal.get()) else: pref
  let effStop =
    if stopVal.isSome: Opt.some(pref & encodeString(stopVal.get()))
    elif prefHasStop: Opt.some(prefStopKey)
    else: Opt.none(string)
  col.vol.countRangeAt(snap, Opt.some(effStart), effStop)

proc countExactAt*[T](
    col: Collection[T], snap: SnapId, idxName, value: string
): Result[int, CowError] =
  ## Counts the records whose index `idxName` holds `value` inside frozen MVCC
  ## snapshot `snap` (zero record reads, zero decoding).
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  let idxPos = col.findIndex(idxName)
  if idxPos < 0:
    return err(cowErr(cowNotFound, "unknown index: `" & idxName & "`"))
  let prefRes = col.resolveIndexPrefixAt(snap, idxPos)
  if prefRes.isErr:
    return err(prefRes.error)
  col.vol.countPrefixAt(snap, prefRes.value & encodeString(value))

proc countExact*[T](col: Collection[T], idxName, value: string): Result[int, CowError] =
  ## Counts the records whose index `idxName` holds `value` (zero record
  ## reads, zero decoding).
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  withQuerySnapshot(col, snap):
    return col.countExactAt(snap, idxName, value)

proc countPrefixAt*[T](
    col: Collection[T], snap: SnapId, idxName, prefix: string
): Result[int, CowError] =
  ## Counts the index entries of `idxName` whose value starts with `prefix`
  ## inside `snap`. A record with several matching values counts once per value.
  let b = prefixValueBounds(prefix)
  col.countIndexRangeImpl(snap, idxName, b.startVal, b.stopVal)

proc countPrefix*[T](col: Collection[T], idxName, prefix: string): Result[int, CowError] =
  ## Counts the index entries of `idxName` whose value starts with `prefix`
  ## (zero record reads, zero decoding).
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  withQuerySnapshot(col, snap):
    return col.countPrefixAt(snap, idxName, prefix)

proc countRangeAt*[T](
    col: Collection[T], snap: SnapId, idxName, lo, hi: string
): Result[int, CowError] =
  ## Counts the index entries of `idxName` with a value in `[lo, hi)` inside
  ## `snap`. A record with several values in the range counts once per value.
  col.countIndexRangeImpl(snap, idxName, Opt.some(lo), Opt.some(hi))

proc countRange*[T](col: Collection[T], idxName, lo, hi: string): Result[int, CowError] =
  ## Counts the index entries of `idxName` with a value in `[lo, hi)` (zero
  ## record reads, zero decoding).
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  withQuerySnapshot(col, snap):
    return col.countRangeAt(snap, idxName, lo, hi)

# --- Secondary-index cursor ---------------------------------------------------

type
  OwnedSnapshot = object
    ## Releases a snapshot that a cursor took for itself when it is destroyed.
    vol: Volume
    snap: SnapId
    active: bool

  CollectionIndexCursorObj[T] = object
    col: Collection[T]
    cur: VolumeCursor
    snap: SnapId
    owned: OwnedSnapshot
    pref: string
    curValue: string
    curPk: string
    closed: bool
    hasErr: bool
    errKind: CowErrorKind
    errMsg: string

  CollectionIndexCursor*[T] = ref CollectionIndexCursorObj[T]
    ## Lock-free MVCC cursor over the `(indexValue, pk)` entries of one
    ## secondary index, in value order then `pk` order. `read` decodes the
    ## primary record from the same snapshot. It is a thread-local Nim `ref`.
    ## Close it on the thread that opened it. Destruction also closes it and
    ## releases the snapshot that `openIndexCursor` took.

proc `=copy`(dest: var OwnedSnapshot, src: OwnedSnapshot) {.error.}
proc `=dup`(src: OwnedSnapshot): OwnedSnapshot {.error.}

proc `=destroy`(o: OwnedSnapshot) =
  if o.active and not o.snap.isNil and not o.vol.isNil:
    discard o.vol.releaseSnapshot(o.snap)
  `=destroy`(o.vol)

proc release(o: var OwnedSnapshot) =
  if o.active:
    o.active = false
    if not o.snap.isNil and not o.vol.isNil:
      discard o.vol.releaseSnapshot(o.snap)

proc close*[T](c: CollectionIndexCursor[T]) =
  ## Closes the cursor and releases the snapshot that `openIndexCursor` took.
  ## Idempotent.
  if c.isNil or c.closed:
    return
  c.closed = true
  c.cur.close()
  c.owned.release()
  c.snap = SnapId()

proc loadIndexEntry[T](c: CollectionIndexCursor[T]): bool =
  ## Parses the current index key into `value` and `pk`.
  if c.closed or not c.cur.valid():
    return false
  var dec = newKeyDecoder(c.cur.key(), offset = c.pref.len)
  let vr = dec.readString()
  if vr.isErr:
    c.hasErr = true
    c.errKind = cowCorrupt
    c.errMsg = "corrupt index key: " & $vr.error
    c.cur.close()
    return false
  c.curValue = vr.value
  c.curPk = dec.readRemaining()
  true

proc valid*[T](c: CollectionIndexCursor[T]): bool {.inline.} =
  ## Returns `true` if `c` is open and positioned at an index entry.
  not c.isNil and not c.closed and not c.hasErr and c.cur.valid()

proc indexValue*[T](c: CollectionIndexCursor[T]): string =
  ## Indexed value of the current entry (requires `c.valid()`).
  if not c.valid():
    raise newException(IndexDefect, "CollectionIndexCursor is closed or not positioned at a valid entry")
  c.curValue

proc pk*[T](c: CollectionIndexCursor[T]): string =
  ## Primary key of the current entry (requires `c.valid()`).
  if not c.valid():
    raise newException(IndexDefect, "CollectionIndexCursor is closed or not positioned at a valid entry")
  c.curPk

proc status*[T](c: CollectionIndexCursor[T]): Result[void, CowError] =
  ## Returns `ok()` while the cursor has no error. Otherwise it returns the
  ## error that stopped the cursor.
  if c.isNil:
    return err(cowErr(cowInvalidArg, "index cursor is nil"))
  if c.hasErr:
    return err(cowErr(c.errKind, c.errMsg))
  ok()

proc read*[T](c: CollectionIndexCursor[T]): Result[T, CowError] =
  ## Reads and decodes the primary record of the current entry from the
  ## cursor snapshot. A missing record (index drift) returns `cowCorrupt`.
  if not c.valid():
    return idxErrResult[T](cowErr(cowInvalidArg, "index cursor is not positioned at an entry"))
  let r = c.col.getAt(c.snap, c.curPk)
  if r.isErr:
    return idxErrResult[T](mapRecordReadErr(c.curPk, r.unsafeError))
  r

proc next*[T](c: CollectionIndexCursor[T]): bool =
  ## Moves to the next entry in the cursor direction.
  if c.isNil or c.closed or c.hasErr:
    return false
  discard c.cur.next()
  c.loadIndexEntry()

proc prev*[T](c: CollectionIndexCursor[T]): bool =
  ## Moves one entry against the cursor direction.
  if c.isNil or c.closed or c.hasErr:
    return false
  discard c.cur.prev()
  c.loadIndexEntry()

proc seek*[T](c: CollectionIndexCursor[T], value: string, pk = ""): bool =
  ## Seeks to entry `(value, pk)`: the first entry `>=` it for a forward
  ## cursor, the last entry `<=` it for a reverse cursor, within the bounds.
  if c.isNil or c.closed or c.hasErr:
    return false
  discard c.cur.seek(c.pref & encodeString(value) & pk)
  c.loadIndexEntry()

proc openIndexCursorImpl[T](
    col: Collection[T],
    snap: SnapId,
    ownsSnap: bool,
    idxName: string,
    lo, hi: string,
    reverse: bool,
    afterValue, afterPk: string,
    hasAfter: bool,
): Result[CollectionIndexCursor[T], CowError] =
  let idxPos = col.findIndex(idxName)
  if idxPos < 0:
    return err(cowErr(cowNotFound, "unknown index: `" & idxName & "`"))
  let prefRes = col.resolveIndexPrefixAt(snap, idxPos)
  if prefRes.isErr:
    return err(prefRes.error)
  let pref = prefRes.value
  let (prefHasStop, prefStopKey) = prefixStop(pref)
  let effStart = if lo.len > 0: pref & encodeString(lo) else: pref
  let effStop =
    if hi.len > 0: Opt.some(pref & encodeString(hi))
    elif prefHasStop: Opt.some(prefStopKey)
    else: Opt.none(string)
  let cRes = col.vol.openCursorAt(snap, Opt.some(effStart), effStop, reverse = reverse)
  if cRes.isErr:
    return err(cRes.error)
  let c = CollectionIndexCursor[T](
    col: col,
    cur: cRes.value,
    snap: snap,
    owned: OwnedSnapshot(vol: col.vol, snap: snap, active: ownsSnap),
    pref: pref,
  )
  if hasAfter or afterValue.len > 0 or afterPk.len > 0:
    let target = pref & encodeString(afterValue) & afterPk
    if c.cur.seek(target) and c.cur.key() == target:
      discard c.cur.next()
  discard c.loadIndexEntry()
  if c.hasErr:
    let e = cowErr(c.errKind, c.errMsg)
    c.owned.active = false # The caller still owns the snapshot on an error.
    c.close()
    return err(e)
  ok(c)

proc openIndexCursor*[T](
    col: Collection[T],
    idxName: string,
    lo = "",
    hi = "",
    reverse = false,
    afterValue = "",
    afterPk = "",
    hasAfter = false,
): Result[CollectionIndexCursor[T], CowError] =
  ## Opens a cursor over index `idxName` on a new O(1) snapshot (which
  ## `close` releases). The values lie in `[lo, hi)`. An empty `lo` or `hi`
  ## leaves that side open. With `afterValue` or `afterPk` set, or with
  ## `hasAfter = true`, the cursor starts strictly after entry
  ## `(afterValue, afterPk)` in its direction (keyset pagination: pass the
  ## last `indexValue` and `pk` of a page). Set `hasAfter = true` when both
  ## are empty, to start after the entry `("", "")`.
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  let snapRes = col.vol.snapshot()
  if snapRes.isErr:
    return err(snapRes.error)
  # If an error occurs before the cursor exists, this guard releases the
  # snapshot. After the cursor exists, its `OwnedSnapshot` releases it.
  var guard = OwnedSnapshot(vol: col.vol, snap: snapRes.value, active: true)
  let r = col.openIndexCursorImpl(
    snapRes.value, true, idxName, lo, hi, reverse, afterValue, afterPk, hasAfter
  )
  if r.isOk:
    guard.active = false
  r

proc openIndexCursorAt*[T](
    col: Collection[T],
    snap: SnapId,
    idxName: string,
    lo = "",
    hi = "",
    reverse = false,
    afterValue = "",
    afterPk = "",
    hasAfter = false,
): Result[CollectionIndexCursor[T], CowError] =
  ## `openIndexCursor` on existing snapshot `snap` (which the caller keeps
  ## and releases).
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  col.openIndexCursorImpl(snap, false, idxName, lo, hi, reverse, afterValue, afterPk, hasAfter)
