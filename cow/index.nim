## Atomic secondary-index `Collection[T]` & ZigZag multi-index intersection (`cow/index.nim`).
##
## Thin, zero-SQL layer on top of `cow.Volume` + `WriteBatch` + O(1) `SnapId` +
## `VolumeCursor` + `cow/keyenc`:
## * Primary records and all derived secondary index entries commit in ONE
##   atomic `WriteBatch`, serialized by a per-`(Volume, namespace)` shared lock
##   so multiple `Collection` handles across threads never corrupt indexes.
## * Persists and validates an index schema catalog (`<ns>m\0`) on open,
##   returning `cowSchemaMismatch` if declared indexes changed unless
##   `autoSyncIndexes = true` is passed (which drops removed indexes, chunked-
##   rebuilds added indexes, and updates the catalog).
## * All reads (`queryExact`, `queryRange`, `queryPrefix`, `eachByIndex`,
##   `intersect`, `eachIntersect`) run over an O(1) MVCC `SnapId` with zero
##   write-lock contention and O(log N) seeks.
## * Multi-column `AND` queries use ZigZag / leapfrog cursor intersection
##   (`seek(prefix & maxPk)`), skipping non-matching entries in O(min * log max).

{.push raises: [].}

import std/[algorithm, locks, sets]
import results
import ./[btree, codec, keyenc, types, volume]

export results

const
  RebuildBatchSize = 4096
    ## Number of primary records processed per atomic batch during `rebuildIndex`
    ## to keep RAM bounded and well below the 4 GiB WAL frame limit.

type
  EncodeProc*[T] = proc(val: T): seq[byte] {.gcsafe, raises: [].}
  DecodeProc*[T] = proc(data: openArray[byte]): Result[T, CowError] {.gcsafe, raises: [].}
  IndexExtractProc*[T] = proc(val: T): seq[string] {.gcsafe, raises: [].}
  RecordFilterProc*[T] = proc(pk: string, val: T): bool {.gcsafe, raises: [].}
  RecordVisitProc*[T] = proc(pk: string, val: T): bool {.gcsafe, raises: [].}

  IndexDef*[T] = object
    name*: string
    extract*: IndexExtractProc[T]

  IndexTerm* = object
    ## Equality constraint `index == value` for ZigZag `intersect` queries.
    index*: string
    value*: string

  IntersectStats* = object
    seeks*: int    ## Number of O(log N) leapfrog `seek` jumps performed.
    steps*: int    ## Number of cursor `next` steps performed.
    matches*: int  ## Total primary keys matching every index term (before `filter`).
    returned*: int ## Records emitted after `filter` and `limit`.

  CollectionObj[T] = object
    vol: Volume
    namespace: string
    dataPrefix: string
    idxBasePrefix: string
    catalogKey: string
    encode: EncodeProc[T]
    decode: DecodeProc[T]
    indexes: seq[IndexDef[T]]
    idxPrefixes: seq[string]
    writeLock: ptr Lock ## Owned by `VolumeState.nsLocks` (shared across handles & threads!).

  Collection*[T] = ref CollectionObj[T]
    ## Typed secondary-indexed collection stored under a namespace in a `Volume`.
    ## Thread-safe across multiple handles opened on the same `(Volume, namespace)`.

func indexDef*[T](name: string, extract: IndexExtractProc[T]): IndexDef[T] =
  ## Declares a secondary index on a `Collection[T]`.
  ## `extract` returns 0 keys (sparse), 1 key (standard), or N keys (multi-value/tags).
  IndexDef[T](name: name, extract: extract)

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

func buildIndexKey(idxPrefix, val, pk: string): string {.inline.} =
  idxPrefix & encodeString(val) & pk

func extractPkFromIndexKey(idxPrefix, fullKey: string): Result[string, CowError] =
  var dec = newKeyDecoder(fullKey, offset = idxPrefix.len)
  let vr = dec.readString()
  if vr.isErr:
    return err(vr.error)
  ok(dec.readRemaining())

proc collectIndexKeys[T](col: Collection[T], pk: string, val: T): HashSet[string] =
  result = sets.initHashSet[string]()
  for i, d in col.indexes:
    let pref = col.idxPrefixes[i]
    for rawVal in d.extract(val):
      sets.incl(result, buildIndexKey(pref, rawVal, pk))

proc decodeFromHandle[T](col: Collection[T], h: BlockRef): Result[T, CowError] =
  let rawRes = col.vol.readBytes(h)
  if rawRes.isErr:
    return err(rawRes.error)
  col.decode(rawRes.value)

proc rebuildIndexLocked[T](
    col: Collection[T],
    idxPos: int,
    flushNow: bool,
    sync: bool,
): Result[int, CowError] =
  ## Internal: rebuilds `col.indexes[idxPos]` in bounded `RebuildBatchSize`
  ## chunks while the caller holds `col.writeLock[]`.
  let def = col.indexes[idxPos]
  let pref = col.idxPrefixes[idxPos]

  # 1. Clear old entries for this index first.
  var clearBatch: WriteBatch
  clearBatch.delPrefix(pref)
  let cr0 = col.vol.commit(clearBatch, flushNow = false, sync = sync)
  if cr0.isErr:
    return err(cr0.error)

  # 2. Stream primary records over an O(1) MVCC snapshot and write in bounded chunks!
  var countWritten = 0
  let cRes = col.vol.openPrefixCursor(col.dataPrefix)
  if cRes.isErr:
    return err(cRes.error)
  let cur = cRes.value
  defer:
    cur.close()

  var batch: WriteBatch
  var pendingRecs = 0
  while cur.valid():
    let pk = cur.key()[col.dataPrefix.len .. ^1]
    let recRes = col.decodeFromHandle(cur.handle())
    if recRes.isErr:
      return err(
        cowErr(
          recRes.error.kind,
          "rebuildIndex failed decoding `" & pk & "`: " & $recRes.error,
        )
      )
    var seen = initHashSet[string]()
    for rawVal in def.extract(recRes.value):
      let ik = buildIndexKey(pref, rawVal, pk)
      if not sets.contains(seen, ik):
        sets.incl(seen, ik)
        batch.put(ik, newSeq[byte]())
        inc countWritten
    inc pendingRecs
    if pendingRecs >= RebuildBatchSize:
      let cr = col.vol.commit(batch, flushNow = flushNow, sync = sync)
      if cr.isErr:
        return err(cr.error)
      batch.ops.setLen(0)
      pendingRecs = 0
    discard cur.next()

  if batch.ops.len > 0:
    let cr = col.vol.commit(batch, flushNow = flushNow, sync = sync)
    if cr.isErr:
      return err(cr.error)
  elif flushNow:
    let fr = col.vol.flush(sync = sync)
    if fr.isErr:
      return err(fr.error)
  ok(countWritten)

proc declaredIndexNames[T](col: Collection[T]): seq[string] =
  result = newSeqOfCap[string](col.indexes.len)
  for d in col.indexes:
    result.add(d.name)
  result.sort()

proc openCollection*[T](
    vol: Volume,
    namespace: string,
    encode: EncodeProc[T],
    decode: DecodeProc[T],
    indexes: openArray[IndexDef[T]] = [],
    autoSyncIndexes = false,
): Result[Collection[T], CowError] =
  ## Opens a typed secondary-indexed collection stored under `namespace` in `vol`.
  ## Validates declared `indexes` against the persisted index catalog:
  ## * If the namespace is empty, initializes the catalog automatically.
  ## * If declared indexes differ from the stored catalog and `autoSyncIndexes`
  ##   is `false` (default), returns `cowSchemaMismatch`.
  ## * If `autoSyncIndexes = true`, drops removed indexes, rebuilds newly added
  ##   indexes in bounded batches, and updates the catalog atomically.
  if vol.isNil:
    return err(cowErr(cowInvalidArg, "volume is nil"))
  if namespace.len == 0:
    return err(cowErr(cowInvalidArg, "collection namespace must not be empty"))
  if encode.isNil or decode.isNil:
    return err(cowErr(cowInvalidArg, "collection requires non-nil encode and decode procs"))

  var seen = sets.initHashSet[string]()
  let nsEnc = encodeString(namespace)
  let dataPrefix = nsEnc & "d\x00"
  let idxBase = nsEnc & "i\x00"
  let catalogKey = nsEnc & "m\x00"

  var defs = newSeqOfCap[IndexDef[T]](indexes.len)
  var prefixes = newSeqOfCap[string](indexes.len)
  for d in indexes:
    if d.name.len == 0:
      return err(cowErr(cowInvalidArg, "index name must not be empty"))
    if d.extract.isNil:
      return err(cowErr(cowInvalidArg, "index `" & d.name & "` extractor is nil"))
    if sets.contains(seen, d.name):
      return err(cowErr(cowInvalidArg, "duplicate index name: `" & d.name & "`"))
    sets.incl(seen, d.name)
    defs.add(d)
    prefixes.add(idxBase & encodeString(d.name))

  let lkRes = vol.getOrCreateNsLock(namespace)
  if lkRes.isErr:
    return err(lkRes.error)

  let col = Collection[T](
    vol: vol,
    namespace: namespace,
    dataPrefix: dataPrefix,
    idxBasePrefix: idxBase,
    catalogKey: catalogKey,
    encode: encode,
    decode: decode,
    indexes: defs,
    idxPrefixes: prefixes,
    writeLock: lkRes.value,
  )

  let wantNames = col.declaredIndexNames()
  withLock col.writeLock[]:
    let catHandle = vol.open(catalogKey)
    if catHandle.isErr:
      if catHandle.error.kind != cowNotFound:
        return err(catHandle.error)
      let recCountRes = vol.countPrefix(dataPrefix)
      if recCountRes.isErr:
        return err(recCountRes.error)
      if recCountRes.value > 0 and wantNames.len > 0:
        if not autoSyncIndexes:
          return err(
            cowErr(
              cowSchemaMismatch,
              "collection `" & namespace & "` has existing records without an index catalog; " &
              "pass autoSyncIndexes = true to build declared indexes",
            )
          )
        for i in 0 ..< col.indexes.len:
          let rr = col.rebuildIndexLocked(i, flushNow = false, sync = true)
          if rr.isErr:
            return err(rr.error)
      let pr = vol.put(catalogKey, cowEncode(wantNames))
      if pr.isErr:
        return err(pr.error)
    else:
      let rawCat = vol.readBytes(catHandle.value)
      if rawCat.isErr:
        return err(rawCat.error)
      let storedNamesRes = cowDecode[seq[string]](rawCat.value)
      if storedNamesRes.isErr:
        return err(
          cowErr(cowCorrupt, "corrupted collection index catalog: " & $storedNamesRes.error)
        )
      let storedNames = storedNamesRes.value
      if storedNames != wantNames:
        if not autoSyncIndexes:
          return err(
            cowErr(
              cowSchemaMismatch,
              "collection `" & namespace & "` declared indexes " & $wantNames &
              " do not match stored catalog " & $storedNames &
              " (pass autoSyncIndexes = true to migrate)",
            )
          )
        var storedSet = initHashSet[string]()
        for n in storedNames:
          storedSet.incl(n)
        var wantSet = initHashSet[string]()
        for n in wantNames:
          wantSet.incl(n)
        # Drop indexes removed from schema
        var dropBatch: WriteBatch
        for oldName in storedNames:
          if oldName notin wantSet:
            dropBatch.delPrefix(idxBase & encodeString(oldName))
        if dropBatch.ops.len > 0:
          let dr = vol.commit(dropBatch, flushNow = false, sync = true)
          if dr.isErr:
            return err(dr.error)
        # Rebuild newly added indexes
        for i, d in col.indexes:
          if d.name notin storedSet:
            let rr = col.rebuildIndexLocked(i, flushNow = false, sync = true)
            if rr.isErr:
              return err(rr.error)
        let pr = vol.put(catalogKey, cowEncode(wantNames))
        if pr.isErr:
          return err(pr.error)
  ok(col)

proc openCollection*[T](
    vol: Volume,
    namespace: string,
    indexes: openArray[IndexDef[T]] = [],
    autoSyncIndexes = false,
): Result[Collection[T], CowError] =
  ## Opens a typed secondary-indexed collection using `cow/codec`'s automatic
  ## portable binary serializer (`cowEncode[T]` / `cowDecode[T]`).
  openCollection[T](
    vol, namespace, cowEncode[T], cowDecode[T], indexes, autoSyncIndexes = autoSyncIndexes
  )

# --- Primary CRUD & Atomic Secondary-Index Maintenance -----------------------

proc exists*[T](col: Collection[T], pk: string): bool =
  ## Returns `true` if primary key `pk` exists in `col`.
  not col.isNil and col.vol.exists(col.primaryKey(pk))

proc get*[T](col: Collection[T], pk: string): Result[T, CowError] =
  ## Reads and decodes the live record at primary key `pk`.
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  let hRes = col.vol.open(col.primaryKey(pk))
  if hRes.isErr:
    return err(hRes.error)
  col.decodeFromHandle(hRes.value)

proc getAt*[T](col: Collection[T], snap: SnapId, pk: string): Result[T, CowError] =
  ## Reads and decodes primary key `pk` from frozen MVCC snapshot `snap`.
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  let hRes = col.vol.openAt(snap, col.primaryKey(pk))
  if hRes.isErr:
    return err(hRes.error)
  col.decodeFromHandle(hRes.value)

proc count*[T](col: Collection[T]): Result[int, CowError] =
  ## Counts total live primary records in `col`.
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  col.vol.countPrefix(col.dataPrefix)

proc put*[T](
    col: Collection[T],
    pk: string,
    val: T,
    flushNow = false,
    sync = true,
): Result[void, CowError] =
  ## Atomically stores `pk -> val` and diffs all derived secondary index keys
  ## inside a single `WriteBatch`, serialized by the shared namespace lock.
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  let encoded = col.encode(val)
  let newIdxKeys = col.collectIndexKeys(pk, val)
  let pKey = col.primaryKey(pk)

  withLock col.writeLock[]:
    var oldIdxKeys = initHashSet[string]()
    let existing = col.vol.open(pKey)
    if existing.isOk:
      let oldRec = col.decodeFromHandle(existing.value)
      if oldRec.isErr:
        return err(
          cowErr(
            oldRec.error.kind,
            "failed to decode previous record for index diff: " & $oldRec.error,
          )
        )
      oldIdxKeys = col.collectIndexKeys(pk, oldRec.value)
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
    let existing = col.vol.open(pKey)
    if existing.isErr:
      if existing.error.kind == cowNotFound:
        return ok(false)
      return err(existing.error)
    let oldRec = col.decodeFromHandle(existing.value)
    if oldRec.isErr:
      return err(
        cowErr(
          oldRec.error.kind,
          "failed to decode record for index cleanup: " & $oldRec.error,
        )
      )
    let oldIdxKeys = col.collectIndexKeys(pk, oldRec.value)
    var batch: WriteBatch
    batch.del(pKey)
    for k in sets.items(oldIdxKeys):
      batch.del(k)
    let cr = col.vol.commit(batch, flushNow = flushNow, sync = sync)
    if cr.isErr:
      return err(cr.error)
    return ok(true)

proc forceDelete*[T](
    col: Collection[T],
    pk: string,
    flushNow = false,
    sync = true,
): Result[bool, CowError] =
  ## Force-deletes `pk` AND removes every secondary index entry pointing to `pk`
  ## by scanning index prefixes — works even when the stored primary record is
  ## undecodable (e.g. after an incompatible schema change).
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  let pKey = col.primaryKey(pk)
  withLock col.writeLock[]:
    let hadPrimary = col.vol.exists(pKey)
    var batch: WriteBatch
    if hadPrimary:
      batch.del(pKey)
    for pref in col.idxPrefixes:
      let cRes = col.vol.openPrefixCursor(pref)
      if cRes.isErr:
        return err(cRes.error)
      let cur = cRes.value
      defer: cur.close()
      while cur.valid():
        let pkRes = extractPkFromIndexKey(pref, cur.key())
        if pkRes.isOk and pkRes.value == pk:
          batch.del(cur.key())
        discard cur.next()
    if batch.ops.len == 0:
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
  ## Deletes all stored index entries for an undeclared/orphaned index name
  ## under this collection's namespace, returning how many entries were removed.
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
  let pref = col.idxBasePrefix & encodeString(idxName)
  withLock col.writeLock[]:
    let nRes = col.vol.delPrefix(pref)
    if nRes.isErr:
      return err(nRes.error)
    if flushNow:
      let fr = col.vol.flush(sync = sync)
      if fr.isErr:
        return err(fr.error)
    return ok(nRes.value)

proc rebuildIndex*[T](
    col: Collection[T],
    idxName: string,
    flushNow = false,
    sync = true,
): Result[int, CowError] =
  ## Rebuilds index `idxName` in bounded batches (`RebuildBatchSize` records
  ## per batch) from primary records. Returns number of index entries written.
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  let idxPos = col.findIndex(idxName)
  if idxPos < 0:
    return err(cowErr(cowNotFound, "unknown index: `" & idxName & "`"))
  withLock col.writeLock[]:
    return col.rebuildIndexLocked(idxPos, flushNow = flushNow, sync = sync)

proc rebuildAllIndexes*[T](
    col: Collection[T],
    flushNow = false,
    sync = true,
): Result[int, CowError] =
  ## Rebuilds every declared secondary index from primary records.
  if col.isNil:
    return err(cowErr(cowInvalidArg, "collection is nil"))
  var total = 0
  withLock col.writeLock[]:
    for i in 0 ..< col.indexes.len:
      let r = col.rebuildIndexLocked(i, flushNow = flushNow, sync = sync)
      if r.isErr:
        return err(r.error)
      total += r.value
    let pr = col.vol.put(col.catalogKey, cowEncode(col.declaredIndexNames()))
    if pr.isErr:
      return err(pr.error)
    if flushNow:
      let fr = col.vol.flush(sync = sync)
      if fr.isErr:
        return err(fr.error)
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
  let pref = col.idxPrefixes[idxPos]

  let snapRes = col.vol.snapshot()
  if snapRes.isErr:
    return err(snapRes.error)
  let snap = snapRes.value
  defer:
    discard col.vol.releaseSnapshot(snap)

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
        return err(
          cowErr(cowCorrupt, "dangling index entry for `" & pk & "`: " & $recRes.error)
        )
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
  let exactPrefix = col.idxPrefixes[idxPos] & encodeString(val)

  let snapRes = col.vol.snapshot()
  if snapRes.isErr:
    return err(snapRes.error)
  let snap = snapRes.value
  defer:
    discard col.vol.releaseSnapshot(snap)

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
      return err(
        cowErr(cowCorrupt, "dangling index entry for `" & pk & "`: " & $recRes.error)
      )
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

  var prefixes = newSeqOfCap[string](terms.len)
  for t in terms:
    let pos = col.findIndex(t.index)
    if pos < 0:
      return err(cowErr(cowNotFound, "unknown index: `" & t.index & "`"))
    prefixes.add(col.idxPrefixes[pos] & encodeString(t.value))

  let snapRes = col.vol.snapshot()
  if snapRes.isErr:
    return err(snapRes.error)
  let snap = snapRes.value
  defer:
    discard col.vol.releaseSnapshot(snap)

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
        return err(
          cowErr(cowCorrupt, "dangling index entry for `" & maxPk & "`: " & $recRes.error)
        )
      inc stats.returned
      if not visitor(maxPk, recRes.value):
        return ok(stats)
      for i in 0 ..< cursors.len:
        inc stats.steps
        discard cursors[i].next()
    else:
      for i in 0 ..< cursors.len:
        let pk = cursors[i].key()[prefixes[i].len .. ^1]
        if pk < maxPk:
          inc stats.seeks
          discard cursors[i].seek(prefixes[i] & maxPk)

proc intersect*[T](
    col: Collection[T],
    terms: openArray[IndexTerm],
    filter: RecordFilterProc[T] = nil,
    limit = 0,
): Result[tuple[items: seq[tuple[pk: string, val: T]], stats: IntersectStats], CowError] =
  ## Runs a multi-index ZigZag intersection (`AND` across all `terms`) with an
  ## optional Nim `filter` predicate and `limit`, returning matched records and
  ## leapfrog cursor statistics (`seeks`, `steps`, `matches`, `returned`).
  if limit < 0:
    return err(cowErr(cowInvalidArg, "negative intersect limit"))
  var outItems: seq[tuple[pk: string, val: T]]
  var emitted = 0
  let sRes = col.eachIntersect(
    terms,
    proc(pk: string, val: T): bool {.gcsafe, raises: [].} =
      if filter.isNil or filter(pk, val):
        outItems.add((pk, val))
        inc emitted
        if limit > 0 and emitted >= limit:
          return false
      true
    ,
  )
  if sRes.isErr:
    return err(sRes.error)
  var st = sRes.value
  st.returned = emitted
  ok((outItems, st))
