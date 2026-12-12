# nim-cow

```
       ^__^
       (oo)\_______
       (__)\       )\/\
           ||----w |
           ||     ||
```

**Intra-process off-GC Copy-on-Write persistent memory & cold segment archives for Nim.**

Instead of dragging an in-place 4 KB page-mutating SQL database into decentralized nodes, services, or multi-threaded object systems — or fighting thread-local GC heap ownership across OS threads — `nim-cow` pairs **two zero-in-place-write storage primitives** under one small, zero-async-runtime library inspired by ZFS/APFS and [logkv](https://github.com/fcecin/logkv):

- **Hot working / control state (`Volume` + `Collection[T]`):** peer tables, routing state, subscriptions, cursors, and configs stay in off-GC libc RAM behind a persistent Copy-on-Write B-tree — **zero read syscalls**, **O(1) snapshots**, **24-byte POD `BlockRef` / 16-byte `SnapId` handles**, and strictly sequential WAL + deduplicated atomic snapshots on disk.
- **Cold immutable archives (`SegmentStore` + `ZoneMap`):** multi-gigabyte message logs and blobs stay on disk in write-once `.dat` files + sealed `.idx` sidecars, read via `pread()` riding the **OS kernel page cache** (zero `mmap` hazards, zero cache-invalidating 4 KB page rewrites, `O(1)` `dropSegment` retention, and min/max + Bloom `ZoneMap` pruning).
- **Composable startup-config durability policies (`cow/hooks`):** declare your durability, compaction, and disk-budget contract in **one place at open** (`manualFlush()`, `writeThrough()`, `coalescedFlush()`, `walCompactor()`, `retentionBudget()`, `syncOnRotate()`), or compose replication, periodic flushers, and fault-isolated telemetry inside **`VolumeMux` / `SegmentMux`** — while keeping core storage strictly deterministic with zero hidden threads.

### Core Engineering Guarantees

- **Binary by construction:** keys are raw byte sequences (`string`, `openArray[byte]`, fixed `[N, byte]` hashes, or order-preserving big-endian `cowKey(uint64)` / `cowKey(int64)`). Handles are fixed-size copyable POD structs (`BlockRef` = 24 bytes with 64-bit monotonic `gen`, `SnapId` = 16 bytes — `supportsCopyMem == true`).
- **Zero-copy cross-thread sharing — zero Nim GC heap ownership in shared storage:** physical blocks, persistent B-tree nodes & byte keys, WAL/snapshot buffers, `SegmentStore` state, hook multiplexers, and locks allocate directly through libc `malloc`/`calloc`/`realloc`/`free`. Ephemeral OS writer threads can allocate, write, and exit safely **even without `-d:useMalloc`**, while unlocked `readView` pins blocks for concurrent memory-speed reads and stale/reclaimed handles fail cleanly with `cowStaleHandle`. *(Note: `Collection[T]` and `VolumeCursor` are thread-local Nim `ref` wrappers — open one `Collection[T]` per thread on the same shared `Volume`.)*
- **True O(1) Copy-on-Write snapshots & MVCC:**
  - `snapshot()` increments a persistent path-copying B-tree root refcount in **O(1)** using an O(1) free-list snapshot table.
  - `clone(src, dst)` is **O(1)** in RAM (`reflink`) and logs a compact O(1) `Clone` op in the WAL; `save()` deduplicates shared physical blocks on disk.
  - `patch(key, offset, delta)` mutates in place (zero allocation) when unshared — advancing `gen` so older `BlockRef` handles stay strictly immutable — or clones on write automatically when any snapshot, clone, or concurrent reader pins the block.
- **Crash-durable raw-FD persistence & replication:** checked OS-descriptor I/O (`open`/`write`/`pread`/`fsync`/`ftruncate` with `O_CLOEXEC`, `EINTR` retry loops, `_FILE_OFFSET_BITS=64` on 32-bit POSIX, and `F_FULLFSYNC` on macOS; `CreateFileW`/`WriteFile`/`FlushFileBuffers`/`SetEndOfFile`/`MoveFileExW` with sharing retries on Windows), atomic per-header-CRC + IEEE CRC32-framed WAL (`flush`) with automatic rollback and poison guards on `ENOSPC`/`EIO`, deduplicated atomic compacted snapshots (`save`), exclusive directory locking (`<dir>/.lock`), mid-WAL corruption refusal, and WAL-before-rename sequence-checked replication (`exportFrames` / `applyFrames` / `exportSnapshot` / `applySnapshot`).
- **Zero-SQL querying, indexing & cold segment pruning:**
  - `cow/keyenc`: order-preserving binary tuple encoding (`bool`, `int8..int64`, `uint8..uint64`, canonical `float32`/`float64` with canonical `NaN`, ascending/descending escaped byte strings & numeric types).
  - `VolumeCursor` & `BTreeCursor`: O(log N) seekable (`seek`, forward or `reverse = true`), lock-free-during-iteration MVCC snapshot cursors.
  - `cow/codec`: zero-dependency portable little-endian binary serializer (`cowEncode[T]` / `cowEncodeResult[T]` / `cowDecode[T]`) with integer & float range checks, recursion depth limits, holey enum checks, duplicate-key-checked portable `Table`/`HashSet`/`Option`/`Opt`, and symmetric encode/decode memory budgets.
  - `cow/index`: atomic secondary-indexed `Collection[T]` with per-namespace shared write locking, atomic `get`, `openPrimaryCursor`, versioned persisted index catalog (`IndexDef.version`), all-or-nothing crash-atomic shadow-generation `rebuildIndex` / `autoSyncIndexes`, `scanPrimary`/`keys`, `forceDelete`, and O(min * log max) ZigZag / leapfrog multi-index `intersect`.
  - `cow/segments` + `cow/zonemap`: libc-backed append-only `CREC` header-CRC + payload-CRC32 cold blob segments with O(1) drop, bounded read-FD LRU, sealed-segment immutability, `.idx` integrity checks, `meta_`-prefixed atomic `.meta` files, and content-fingerprinted per-segment min/max zone maps + Bloom filters (automatically skipping dropped segments).
- **Built-in deterministic fault simulation:** `crash(corruptTail = true)`, `injectBitRot(h)` caught by per-block IEEE CRC32 (`cowBitRot`), `maxBytes` (`cowFull` / `ENOSPC`) quotas, and exact `CowStats` leak accounting.

---

## Quickstart

```nim
import std/os
import cow

proc main() =
  let dir = getTempDir() / ("nim_cow_quickstart_" & $getCurrentProcessId())
  defer:
    if dirExists(dir): removeDir(dir)

  let volRes = openVolume(dir = dir, createDir = true)
  if volRes.isErr:
    quit("open failed: " & $volRes.error)
  let vol = volRes.value
  defer: vol.close()

  # Order-preserving 8-byte big-endian binary key
  let h1 = vol.put(42'u64, "hello persistent cow").get()
  discard vol.flush(sync = true).get() # Seals into an atomic CRC32 WAL frame

  # O(1) MVCC snapshot + CoW patch (h1 stays immutable; patch returns fresh BlockRef)
  let snap = vol.snapshot().get()
  let h2 = vol.patch(42'u64, 6, cowBytes("IMMUTABLE ")).get()

  echo vol.readString(vol.lookupAt(snap, 42'u64).get()).get() # "hello persistent cow"
  echo vol.readString(h2).get()                              # "hello IMMUTABLE  cow"

  vol.releaseSnapshot(snap).get()
  discard vol.save().get() # Compacts deduplicated snapshot + truncates WAL

main()
```

---

## Choose Your Durability Policy (Configured Once at Open)

Declare your durability, compaction, and disk-budget profile **once at startup** — all built-in policies are zero-thread, zero-extra-dependency, and compose inside `VolumeMux` / `SegmentMux`. Always pair WAL durability with `walCompactor(..., onError = ...)` (or `autoCompactWalBytes`) and use `closeChecked().get()` on graceful shutdown so drain errors are never silently discarded:

```nim
# 1. Explicit ACID / Deterministic (default) — commit(flushNow = true) & col.put(..., flushNow = true)
#    persist WAL BEFORE mutating RAM (true atomic rollback on ENOSPC; best for keys/certs/simulation)
let vol = openVolume(dir = "data/state", hooks = manualFlush()).get()

# 2. Write-Through Hook + Compaction — zero loss window once put() returns ok() (~200 ops/s SSD fsync)
#    (Note: onWrite runs after RAM commit; default ratio = 2 compacts at max(maxWalBytes, liveBytes * 2))
let vol = openVolume(
  dir = "data/config",
  hooks = chainVolumeHooks(
    writeThrough(),
    walCompactor(maxWalBytes = 4 * 1024 * 1024, onError = myCompactErr),
  ),
).get()

# 3. Count/Byte Coalesced + Compaction — RAM-speed writes, flush at cap, drain on closeChecked()
#    (Count/byte-bounded only, no wall-clock timer — see docs/POLICIES.md for timer flushers)
let vol = openVolume(
  dir = "data/peers",
  hooks = chainVolumeHooks(
    coalescedFlush(maxOps = 64, maxBytes = 64 * 1024),
    walCompactor(maxWalBytes = 4 * 1024 * 1024, onError = myCompactErr),
  ),
).get()

# 4. Cold Archive Budget — buffered rotation fsync (crash window: active unsynced segment)
#    + soft post-append disk budget (peak <= maxBytes + activeSegmentSize; O(1) oldest-segment drop)
#    (Always call `segs.sealIndex(prevSegId, ...)` on rotated segments so restarts don't CRC-scan old data!)
let segs = openSegmentStore(
  dir = "data/archive",
  hooks = chainSegmentHooks(
    syncOnRotate(),
    retentionBudget(maxBytes = 10'u64 * 1024'u64 * 1024'u64 * 1024'u64),
  ),
).get()
```

See the full **[Durability Policies, Middleware & Operational Guide](docs/POLICIES.md)** for the 4-profile comparison table, exact locking and RAM-vs-disk error semantics (`commit(flushNow = true)` vs `onWrite` hooks), `save()` ~2–3× transient RAM sizing guidance, measured release benchmarks, crash/EIO/bit-rot matrix, `VolumeMux` / `SegmentMux` pipelines, time-bounded background flusher / `exportFramesEx` replication patterns, and the **3 AM Operational Runbook**.

---

## Installation

Requires **Nim `>= 2.2.0`** (`--mm:orc`, `--mm:arc`, or `--mm:atomicArc`; `--mm:refc` is unsupported) and [`results >= 0.5.1`](https://github.com/arnetheduck/nim-results):

```bash
nimble install https://github.com/fcecin/nim-cow
```

Or add to your `.nimble` file:

```nimble
requires "nim >= 2.2.0"
requires "results >= 0.5.1"
requires "https://github.com/fcecin/nim-cow"
```

---

## Architecture & Modules

Importing `cow` re-exports all public user-facing modules while keeping internal storage plumbing under `cow/private/`:

| Module | Responsibility | Key symbols |
| --- | --- | --- |
| `cow/types` | Handles, typed errors, sortable binary keys, batch builder | `BlockRef`, `SnapId`, `CowError`, `CowErrorKind`, `CowStats`, `WriteBatch`, `cowKey`, `cowBytes`, `cowString` |
| `cow/volume` | Single-level CoW persistent shared memory & MVCC cursors | `Volume`, `openVolume`, `put`, `patch`, `clone`, `alloc`, `link`, `snapshot`, `openCursor`, `readView`, `flush`, `save`, `closeChecked`, `exportFramesEx`, `applyFrames`, `applySnapshot`, `crash` |
| `cow/btree` | Standalone libc-backed persistent path-copying CoW B-tree | `BTree`, `BTreeCursor`, `initBTree`, `initCursor`, `cloneShallow`, `scanRange`, `prefixStop` |
| `cow/keyenc` | Lexicographically sortable binary tuple key encoder/decoder | `KeyEncoder`, `KeyDecoder`, `encodeI64`, `encodeF64`, `encodeString`, `encodeDescU64` |
| `cow/codec` | Zero-dep portable binary serializer with safety budgets | `cowEncode`, `cowEncodeResult`, `cowDecode`, `encodeInto`, `decodeFrom`, `MaxCodecDepth`, `DefaultMaxCodecBytes` |
| `cow/index` | Atomic secondary-indexed collections & ZigZag intersection | `Collection`, `openCollection`, `indexDef`, `put`, `get`, `del`, `forceDelete`, `rebuildIndex`, `keys`, `scanPrimary`, `queryExact`, `queryRange`, `queryPrefix`, `intersect` |
| `cow/segments` | Append-only CRC32 cold blob segments, sidecar `.idx`, atomic `.meta` | `SegmentStore`, `SegmentLoc`, `openSegmentStore`, `append`, `read`, `sealIndex`, `preadIndexBody`, `iterRecords`, `dropSegment`, `writeMeta`, `readMeta` |
| `cow/zonemap` | Per-segment min/max range & Bloom pruning with staleness checks | `SegmentZoneMap`, `BloomFilter`, `ZoneQuery`, `initZoneMap`, `observeLoc`, `saveZoneMaps`, `loadZoneMaps`, `pruneSegments` |
| `cow/hooks` | Layer 1 off-GC hook multiplexers & built-in synchronous policies | `VolumeMux`, `SegmentMux`, `manualFlush`, `writeThrough`, `coalescedFlush`, `walCompactor`, `retentionBudget`, `syncOnRotate`, `chainVolumeHooks`, `chainSegmentHooks` |
| `cow/crc32` | Pure-Nim table-driven IEEE 802.3 CRC32 | `crc32`, `crc32Update` |

---

## Complexity & Thread-Safety Contract

| Operation | Complexity | Notes |
| --- | --- | --- |
| `snapshot()` / `openCursor()` | **O(1)** | Atomic refcount increment on persistent CoW B-tree root (~38 ns/pair on 100k keys in `-d:release`). |
| `releaseSnapshot()` / `cursor.close()` | **O(1)** uncontended / **O(M log N)** | Frees only nodes whose refcount reaches 0 (`M` = keys mutated while pinned). |
| `lookup()`, `lookupAt()`, `put()`, `del()`, `patch()` | **O(log N)** | Path-copies shared B-tree nodes only along the modified root-to-leaf path. |
| `clone(src, dst)` | **O(1)** | Zero-copy physical block sharing in RAM and O(1) `Clone` op in WAL; deduplicated in `save()`. |
| `link(h, key)` | **O(log N)** RAM / O(len) WAL | Zero-copy physical block promotion in RAM; queues block bytes for the next WAL `flush()`. |
| `readView(h, visitor)` | **O(1)** lock + **O(len)** unlocked | Acquires `vol.lock` briefly on entry/exit to pin/unpin `readerRefs` (waits behind active `flush`/`save`); CRC32 check and `visitor` run concurrently outside lock. `VolumeCursor` key iteration itself is completely lock-free. |
| `Collection.intersect(terms)` | **O(min * log max)** | Leapfrog `seek(prefix & maxPk)` over lock-free MVCC cursors. |

### Memory Model & Cross-Thread Safety

- Works identically under `--mm:orc`, `--mm:arc`, and `--mm:atomicArc` (with `--threads:on` or `--threads:off` for single-threaded builds).
- All internal shared state (`VolumeState`, `BlockArena`, `BTree` nodes/keys, pending WAL buffers, snapshot tables, `SegmentStoreState`, `VolumeMux`/`SegmentMux`, and per-namespace `Collection` locks) lives in **libc memory** (`malloc`/`calloc`/`realloc`/`free`), never on a thread-local Nim GC heap. Ephemeral worker threads may open handles via `volumeById(volId)` / `segmentStoreById(storeId)` or copied `Volume` / `SegmentStore` handles, mutate keys/segments, and exit without requiring `-d:useMalloc`. **`Collection[T]` and `VolumeCursor` are thread-local Nim GC `ref` handles** — open one `Collection[T]` per thread on the same shared `Volume`, and close each `VolumeCursor` on the thread that created it.
- **Note on Nim thread-local heap RSS:** While `nim-cow`'s shared memory is safely allocated and freed via libc even without `-d:useMalloc`, Nim's default thread-local allocator (`tlsf`/allocator pools) may retain per-thread heap pages when a process spawns and destroys thousands of short-lived OS threads that construct temporary Nim `string`/`seq` objects. Long-running servers that continuously spawn ephemeral threads (instead of using a thread pool) should compile with `-d:useMalloc` so the OS allocator reclaims those thread-local pages cleanly.
- `BlockRef` is strictly immutable: an in-place `patch` advances the slot's 64-bit `gen`, causing reads via any pre-patch `BlockRef` to return `cowStaleHandle` rather than silently observing mutated bytes.

---

## Durability, Explicit-Flush Semantics & Crash Model

1. **Explicit transactions (`flush` / `save` / `commit(flushNow = true)`):** `put`, `patch`, `clone`, `del`, `delRange`, and `link` mutate live RAM immediately and append to the pending WAL buffer. Changes become crash-durable only when you call `flush(sync = true)`, `commit(batch, flushNow = true)`, or `save()`.
2. **Graceful vs error-exit shutdown (`closeChecked()` vs `close()`):** `vol.close()` and `segs.close()` intentionally return `void` (defaulting to `flushFirst = false` when unhooked) so `defer: vol.close()` works cleanly on early error exits without committing partial manual work. On graceful shutdown — especially when using `coalescedFlush` or `syncOnRotate` — call non-discardable **`vol.closeChecked(flushFirst = ...)`** / **`segs.closeChecked()`** so any final durability or critical `onClose` error is checked explicitly.
3. **Directory lock & `deleteData`:** Directory-backed volumes and segment stores acquire an exclusive non-blocking lock on `<dir>/.lock` (`flock(LOCK_EX | LOCK_NB)` with `O_CLOEXEC` on POSIX; exclusive `CreateFileW` on Windows). Passing `deleteData = true` acquires the lock **first** and deletes only `nim-cow`'s own files, never bypassing a live lock or removing unrelated files.
4. **Crash & corruption policy:**
   - Checked raw-FD writes roll back (`ftruncate`) on any `ENOSPC`/`EIO`/sync error and poison the writer handle if rollback itself fails, so retries never append behind torn bytes or duplicate sequence numbers.
   - `save()` flushes pending WAL ops first (when the WAL is healthy), then writes `snapshot.cow.tmp` → `fsync` → atomic rename → `fsyncDir` before truncating `wal.cow`, so sequence numbers never skip or collide even if `fsyncDir` fails. `applySnapshot()` keeps existing WAL frames intact until after atomic rename for forward installs (`builtSeq >= durableFrameSeq`), and truncates `wal.cow` before rename only for explicit rollbacks (`allowRollback = true`) so a mid-install crash can never mix old WAL frames with a rolled-back snapshot.
   - On reopen, genuine torn tails at EOF are truncated in place via `ftruncate` + `fsync`. Every WAL frame and `SegmentStore` record carries an independent header CRC32 (`headerCrc`) in addition to its payload CRC32, so mid-file bit-flips (even on all-zero or multi-megabyte records) are deterministically distinguished from torn tails and **refused** with `cowCorrupt` unless `allowTruncateCorruptMidWal = true` is explicitly passed.
   - Sealed `SegmentStore` segments (those with an `.idx`) are immutable and never truncated on corruption; `.idx` checksums are verified on `openSegmentStore`. Unsealed `.dat` files are scanned linearly with full CRC32 verification on open — call `sealIndex(segId, ...)` on rotated cold segments so startup stays O(active segment).
5. **Bounding WAL & RAM growth:**
   - For disk volumes, configure **either** `walCompactor(..., onError = ...)` inside `VolumeMux`/`chainVolumeHooks` **or** `openVolume(autoCompactWalBytes = ...)` (not both; default `ratio = 2` compacts at `max(maxWalBytes, liveBytes * ratio)`). Mounting `walCompactor` at `priority = +10` runs compaction after lower-priority (`-10`) WAL shippers within the same `onFlush` dispatch; under concurrent flushes or explicit `vol.save()`, shippers using `exportFramesEx` (`O(newBytes)` via WAL offset index) still handle `cowSeqGap` via `exportSnapshot` / `applySnapshot`.
   - For pure-RAM shared-memory volumes that never need WAL replay or replication, pass `openVolume(dir = "", trackWal = false)` to disable `pendingOps` accumulation completely.
6. **Pluggable policies via Layer 0 hooks & Layer 1 multiplexers ([docs/POLICIES.md](docs/POLICIES.md)):**
   - Core `Volume` and `SegmentStore` ship **zero hidden threads or async runtimes** — deterministic simulation and `nim-programs` run with `hooks = default` (`manualFlush()`, zero overhead).
   - Applications wire durability, compaction, WAL shipping, segment retention, or observability policies once at open via `openVolume(..., hooks = ...)` / `openSegmentStore(..., hooks = ...)`, picking built-in zero-thread profiles (`writeThrough()`, `coalescedFlush()`, `walCompactor()`, `retentionBudget()`, `syncOnRotate()`) or mounting custom policies into `VolumeMux` / `SegmentMux` with priority ordering, step-by-step LIFO shutdown drain, `critical` fault isolation + central `onError`, runtime `add`/`detach`/`setEnabled`, `list()` introspection, and arbitrary nesting. All callbacks run **outside** internal locks with zero Nim GC heap ownership.

---

## Structured Errors (`CowErrorKind`)

Every fallible API returns `Result[T, CowError]` where `$err` formats the human-readable message and `err.kind` gives a stable machine-matchable category:

| `CowErrorKind` | Meaning |
| --- | --- |
| `cowInvalidArg` | Nil handle, negative offset/limit, invalid slice, unsafe metadata name |
| `cowClosed` | Volume or segment store was already closed |
| `cowNotFound` | Key, segment, index, metadata, or volume ID does not exist |
| `cowStaleHandle` | `BlockRef` or `SnapId` invalidated by delete, in-place patch, close, or crash |
| `cowVersionMismatch` | Optimistic CAS `putIfVersion` expected version mismatch |
| `cowAlreadyLocked` | Directory `<dir>/.lock` is held by another handle or process |
| `cowFull` | `maxBytes` quota, disk `ENOSPC`/`EDQUOT`, or 4 GiB wire/block limit exceeded |
| `cowBitRot` | Per-block or per-record IEEE CRC32 mismatch on read |
| `cowCorrupt` | Corrupted WAL, snapshot, segment, index, or zone map on disk |
| `cowSeqGap` | Replication sequence gap, duplicate/out-of-order frame, or snapshot catch-up required |
| `cowCodec` | `cow/keyenc` or `cow/codec` decode error (truncation, out-of-range, depth, memory budget) |
| `cowIo` | Underlying OS filesystem I/O error |
| `cowSchemaMismatch` | `Collection` declared indexes differ from persisted catalog (`autoSyncIndexes = true` to migrate) |

---

## Zero-SQL Querying & Cold Archives

See [examples/peer_and_archive_query.nim](examples/peer_and_archive_query.nim) for a complete runnable program (`nim c -r --outdir:build examples/peer_and_archive_query.nim`) demonstrating:

1. **Composite sortable keys (`cow/keyenc`)** — `(region ASC, latencyMs ASC)` prefix scans.
2. **Atomic secondary-indexed `Collection[T]` (`cow/index`)** — single, sparse, and multi-value tag indexes committed in one `WriteBatch`, versioned index catalog migration (`IndexDef.version` + `autoSyncIndexes`), crash-atomic shadow-generation `rebuildIndex`, `forceDelete`, `VolumeCursor` streaming, and ZigZag `intersect`.
3. **Cold `SegmentStore` + `ZoneMap` pruning (`cow/segments`, `cow/zonemap`)** — min/max range + per-field Bloom filter pruning that skips irrelevant cold segments while automatically forcing scans on stale, appended, or same-size rewritten segments and skipping dropped segments (`observeLoc` / `loadZoneMaps` / store-aware `pruneSegments(store, maps, q)`).

### `cow/codec` & `Collection` Contracts

- **Plain data objects & schema evolution (`cow/codec`):** `cow/codec` encodes positional fields with no wire schema header or field tags, supporting primitives, strings, sequences, arrays, tuples, enums, `Option`/`Opt`, `Table`/`HashSet` (rejecting `NaN` keys), and plain non-variant `object`s (rejecting `case` objects, `{.union.}`, bitfields, and stateful/sync stdlib types like `CountTable`/`Deque`/`HeapQueue`/`Atomic`/`Lock`/`RLock`/`Cond`—including through type aliases—at compile time). `Table` and `HashSet` entries serialize in hash-table iteration order (not canonical byte order). Use `cowEncodeResult[T]` when encoding untrusted or deeply nested values (`MaxCodecDepth = 64`, supporting up to 32 nested `object -> seq[object]` levels, with symmetric decode-equivalent byte budgets). For forward/backward schema evolution, supply a versioned custom `encode`/`decode` pair to `openCollection` or migrate records under a new namespace.
- **Index versions & callback re-entrancy (`cow/index`):** Bump `IndexDef.version` whenever you change an existing index's extractor logic so `openCollection` detects the change (`cowSchemaMismatch`) and migrates atomically under `autoSyncIndexes = true`. Index `extract`, `encode`, and `decode` callbacks must be pure and must not re-enter mutating operations on the same `(Volume, namespace)`.

---

## Limits & Non-Goals

- **Single-process exclusive ownership:** `<dir>/.lock` enforces one active `Volume` or `SegmentStore` handle per directory; `nim-cow` is not a multi-process shared-disk database.
- **4 GiB per-item ceiling:** Individual blocks, WAL frames, and single `.dat` segment files are bounded by 32-bit length fields (`< 4 GiB`). Rotate to a new `segId` for multi-terabyte cold archives, and keep batch sizes reasonable.
- **In-memory hot key tree:** `Volume` keeps live keys and physical block arenas in RAM (like Redis/Prevayler/`logkv` with WAL + compacted snapshots) and `save()` transiently allocates ~2–3× live size while holding `vol.lock`; keep `Volume` sized to compact working state (KB to tens of MB) and offload multi-gigabyte cold blobs to `SegmentStore`.
- **`preadIndexBody` integrity:** Targeted partial reads via `preadIndexBody` skip whole-file `.idx` CRC32 verification by design; use `readIndex` when full checksum verification is required.
- **`injectBitRot` concurrency:** `injectBitRot` is a deterministic testing hook and must not race with active unlocked readers on the same block.

---

## Running Tests

```bash
# Run all 11 test suites and the runnable example
nimble test

# True ARC run
nim c -r --mm:arc --outdir:build tests/test_cow_regressions.nim

# AddressSanitizer + LeakSanitizer (ORC or ARC; add -d:useMalloc to verify Nim-heap leaks too)
nim c -r --mm:orc -d:useMalloc --passC:-fsanitize=address --passL:-fsanitize=address --outdir:build tests/test_cow_query.nim

# ThreadSanitizer (Linux; disable ASLR if required by your kernel)
setarch x86_64 -R nim c -r --threads:on --mm:orc --passC:-fsanitize=thread --passL:-fsanitize=thread --outdir:build tests/test_cow_mt.nim

# Run the full peer + cold-archive example
nim c -r --outdir:build examples/peer_and_archive_query.nim
```

## License

Released into the public domain under the [Unlicense](LICENSE).
