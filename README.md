# nim-cow

```
       ^__^
       (oo)\_______
       (__)\       )\/\
           ||----w |
           ||     ||
```

**Single-level Copy-on-Write persistent shared memory for Nim.**

Instead of fighting move semantics or sharing raw mutable `ref` pointers across subsystems and OS threads, `nim-cow` provides one OS-style storage primitive — a **Copy-on-Write persistent `Volume`** inspired by ZFS/APFS, `/dev/shm`, and [logkv](https://github.com/fcecin/logkv):

- **Binary by construction:** keys are raw byte sequences (`string`, `openArray[byte]`, fixed `[N, byte]` hashes, or order-preserving big-endian `cowKey(uint64)` / `cowKey(int64)`). Handles are fixed-size copyable POD structs (`BlockRef` = 24 bytes with 64-bit monotonic `gen`, `SnapId` = 16 bytes — `supportsCopyMem == true`).
- **Zero-copy shared memory across subsystems & OS threads — zero GC heap ownership:** physical blocks, persistent B-tree nodes & byte keys, WAL/snapshot buffers, and locks allocate directly through libc `malloc`/`calloc`/`realloc`/`free`. Ephemeral OS writer threads can allocate, write, and exit safely **even without `-d:useMalloc`**, while unlocked `readView` pins blocks for concurrent memory-speed reads and stale/reclaimed handles fail cleanly with `cowStaleHandle`.
- **True O(1) Copy-on-Write snapshots & MVCC:**
  - `snapshot()` increments a persistent path-copying B-tree root refcount in **O(1)** (~61 ns on 100k keys in release builds).
  - `clone(src, dst)` is **O(1)** in RAM (`reflink`) and logs a compact O(1) `Clone` op in the WAL; `save()` deduplicates shared physical blocks on disk.
  - `patch(key, offset, delta)` mutates in place (zero allocation) when unshared — advancing `gen` so older `BlockRef` handles stay strictly immutable — or clones on write automatically when any snapshot, clone, or concurrent reader pins the block.
- **Crash-durable raw-FD persistence & replication:** checked OS-descriptor I/O (`open`/`write`/`pread`/`fsync`/`ftruncate` with `O_CLOEXEC` and `EINTR` loops on POSIX; `CreateFileW`/`WriteFile`/`FlushFileBuffers`/`SetEndOfFile`/`MoveFileExW` on Windows), atomic IEEE CRC32-framed WAL (`flush`) with automatic rollback on `ENOSPC`/`EIO`, deduplicated atomic compacted snapshots (`save`), exclusive directory locking (`<dir>/.lock`), mid-WAL corruption refusal, and sequence-checked replication (`exportFrames` / `applyFrames` / `exportSnapshot` / `applySnapshot`).
- **Zero-SQL querying, indexing & cold segment pruning:**
  - `cow/keyenc`: order-preserving binary tuple encoding (`bool`, `int8..int64`, `uint8..uint64`, canonical `float32`/`float64` with canonical `NaN`, ascending/descending escaped byte strings).
  - `VolumeCursor` & `BTreeCursor`: O(log N) seekable, bidirectional, lock-free-during-iteration MVCC snapshot cursors.
  - `cow/codec`: zero-dependency portable little-endian binary serializer (`cowEncode[T]` / `cowDecode[T]`) with range checks, recursion depth limits, holey enum checks, portable `Table`/`HashSet`/`Option`/`Opt`, and a decoded memory budget.
  - `cow/index`: atomic secondary-indexed `Collection[T]` with per-namespace shared write locking, persisted index schema catalog validation, chunked `rebuildIndex`, `forceDelete`, and O(min * log max) ZigZag / leapfrog multi-index `intersect`.
  - `cow/segments` + `cow/zonemap`: append-only CRC32 cold blob segments with O(1) drop, bounded read-FD LRU, sealed-segment immutability, atomic `.idx`/`.meta` files, and staleness-checked per-segment min/max zone maps + Bloom filters.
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

  echo vol.readString(vol.openAt(snap, 42'u64).get()).get() # "hello persistent cow"
  echo vol.readString(h2).get()                              # "hello IMMUTABLE  cow"

  vol.releaseSnapshot(snap).get()
  discard vol.save().get() # Compacts deduplicated snapshot + truncates WAL

main()
```

---

## Installation

Requires **Nim `>= 2.2.0`** (`--mm:orc`, `--mm:arc`, or `--mm:atomicArc`; `--mm:refc` is unsupported) and [`results >= 0.5.1`](https://github.com/status-im/nim-results):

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
| `cow/volume` | Single-level CoW persistent shared memory & MVCC cursors | `Volume`, `openVolume`, `put`, `patch`, `clone`, `alloc`, `link`, `snapshot`, `openCursor`, `readView`, `flush`, `save`, `exportFrames`, `applyFrames`, `applySnapshot`, `crash` |
| `cow/btree` | Standalone libc-backed persistent path-copying CoW B-tree | `BTree`, `BTreeCursor`, `initBTree`, `initCursor`, `cloneShallow`, `scanRange`, `prefixStop` |
| `cow/keyenc` | Lexicographically sortable binary tuple key encoder/decoder | `KeyEncoder`, `KeyDecoder`, `encodeI64`, `encodeF64`, `encodeString`, `encodeDescU64` |
| `cow/codec` | Zero-dep portable binary serializer with safety budgets | `cowEncode`, `cowDecode`, `encodeInto`, `decodeFrom`, `MaxCodecDepth`, `DefaultMaxCodecBytes` |
| `cow/index` | Atomic secondary-indexed collections & ZigZag intersection | `Collection`, `openCollection`, `indexDef`, `put`, `del`, `forceDelete`, `rebuildIndex`, `queryExact`, `queryRange`, `queryPrefix`, `intersect` |
| `cow/segments` | Append-only CRC32 cold blob segments, sidecar `.idx`, atomic `.meta` | `SegmentStore`, `SegmentLoc`, `openSegmentStore`, `append`, `read`, `sealIndex`, `preadIndexBody`, `iterRecords`, `dropSegment`, `writeMeta`, `readMeta` |
| `cow/zonemap` | Per-segment min/max range & Bloom pruning with staleness checks | `SegmentZoneMap`, `BloomFilter`, `ZoneQuery`, `initZoneMap`, `observeLoc`, `saveZoneMaps`, `loadZoneMaps`, `pruneSegments` |
| `cow/crc32` | Pure-Nim table-driven IEEE 802.3 CRC32 | `crc32`, `crc32Update` |

---

## Complexity & Thread-Safety Contract

| Operation | Complexity | Notes |
| --- | --- | --- |
| `snapshot()` / `openCursor()` | **O(1)** | Atomic refcount increment on persistent CoW B-tree root (~61 ns on 100k keys). |
| `releaseSnapshot()` / `cursor.close()` | **O(1)** uncontended / **O(M log N)** | Frees only nodes whose refcount reaches 0 (`M` = keys mutated while pinned). |
| `open()`, `openAt()`, `put()`, `del()`, `patch()` | **O(log N)** | Path-copies shared B-tree nodes only along the modified root-to-leaf path. |
| `clone(src, dst)` | **O(1)** | Zero-copy physical block sharing in RAM and O(1) `Clone` op in WAL; deduplicated in `save()`. |
| `link(h, key)` | **O(log N)** RAM / O(len) WAL | Zero-copy physical block promotion in RAM; queues block bytes for the next WAL `flush()`. |
| `readView(h, visitor)` | **O(1)** lock + **O(len)** unlocked | Pins `readerRefs` briefly under lock; CRC32 check and `visitor` run concurrently outside lock. |
| `Collection.intersect(terms)` | **O(min * log max)** | Leapfrog `seek(prefix & maxPk)` over lock-free MVCC cursors. |

### Memory Model & Cross-Thread Safety

- Works identically under `--mm:orc`, `--mm:arc`, and `--mm:atomicArc` (with `--threads:on` or `--threads:off` for single-threaded builds).
- All internal shared state (`VolumeState`, `BlockArena`, `BTree` nodes/keys, pending WAL buffers, snapshot tables, and per-namespace `Collection` locks) lives in **libc memory** (`malloc`/`calloc`/`realloc`/`free`), never on a thread-local Nim GC heap. Ephemeral worker threads may open handles via `volumeById(volId)` or copied `Volume` handles, mutate keys, and exit without requiring `-d:useMalloc`.
- `BlockRef` is strictly immutable: an in-place `patch` advances the slot's 64-bit `gen`, causing reads via any pre-patch `BlockRef` to return `cowStaleHandle` rather than silently observing mutated bytes.

---

## Durability, Explicit-Flush Semantics & Crash Model

1. **Explicit transactions (`flush` / `save` / `commit(flushNow = true)`):** `put`, `patch`, `clone`, `del`, `delRange`, and `link` mutate live RAM immediately and append to the pending WAL buffer. Changes become crash-durable only when you call `flush(sync = true)`, `commit(batch, flushNow = true)`, or `save()`.
2. **Why `close()` defaults to `flushFirst = false`:** `defer: vol.close()` intentionally drops unflushed pending writes unless you pass `close(flushFirst = true)`. This ensures an early error return inside a function never silently commits half-finished work to disk. When `flushFirst = true` is passed, any flush error is returned in `Result[void, CowError]` while still releasing the directory lock and memory.
3. **Directory lock & `deleteData`:** Directory-backed volumes and segment stores acquire an exclusive non-blocking lock on `<dir>/.lock` (`flock(LOCK_EX | LOCK_NB)` with `O_CLOEXEC` on POSIX; exclusive `CreateFileW` on Windows). Passing `deleteData = true` acquires the lock **first** and deletes only `nim-cow`'s own files, never bypassing a live lock or removing unrelated files.
4. **Crash & corruption policy:**
   - Checked raw-FD writes roll back (`ftruncate`) on any `ENOSPC`/`EIO`/sync error so retries never append behind torn bytes or duplicate sequence numbers.
   - `save()` writes `snapshot.cow.tmp` → `fsync` → atomic rename → `fsyncDir` **before** clearing `pendingOps`, advancing `durableFrameSeq`, or truncating `wal.cow`.
   - On reopen, genuine torn tails at EOF are truncated in place via `ftruncate` + `fsync`. Mid-WAL corruption followed by intact later frames is **refused** with `cowCorrupt` unless `allowTruncateCorruptMidWal = true` is explicitly passed.
   - Sealed `SegmentStore` segments (those with an `.idx`) are immutable and never truncated on corruption.
5. **Bounding WAL & RAM growth:**
   - For disk volumes, configure `autoCompactWalBytes` (and `autoCompactWalRatio`, default `2`) so `flush()` automatically compacts once `walBytes >= max(autoCompactWalBytes, liveBytes * autoCompactWalRatio)`.
   - For pure-RAM shared-memory volumes that never need WAL replay or replication, pass `openVolume(dir = "", trackWal = false)` to disable `pendingOps` accumulation completely.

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

See [examples/peer_and_archive_query.nim](examples/peer_and_archive_query.nim) for a complete runnable program (`nim c -r examples/peer_and_archive_query.nim`) demonstrating:

1. **Composite sortable keys (`cow/keyenc`)** — `(region ASC, latencyMs ASC)` prefix scans.
2. **Atomic secondary-indexed `Collection[T]` (`cow/index`)** — single, sparse, and multi-value tag indexes committed in one `WriteBatch`, persisted index catalog checking, chunked `rebuildIndex`, `forceDelete`, and ZigZag `intersect`.
3. **Cold `SegmentStore` + `ZoneMap` pruning (`cow/segments`, `cow/zonemap`)** — min/max range + per-field Bloom filter pruning that skips >95% of cold segments while automatically forcing scans on stale/appended segments (`observeLoc` / `loadZoneMaps` / store-aware `pruneSegments(store, maps, q)`).

### `cow/codec` Schema Evolution Note

`cow/codec` encodes positional fields with no wire schema header or field tags. It is ideal for zero-boilerplate prototyping, caches, and stable value structs. If you need forward/backward schema evolution (adding, removing, or reordering fields on persisted records), supply a versioned custom `encode`/`decode` pair to `openCollection` or migrate records under a new namespace.

---

## Limits & Non-Goals

- **Single-process exclusive ownership:** `<dir>/.lock` enforces one active `Volume` or `SegmentStore` handle per directory; `nim-cow` is not a multi-process shared-disk database.
- **4 GiB per-item ceiling:** Individual blocks, WAL frames, and single `.dat` segment files are bounded by 32-bit length fields (`< 4 GiB`). Rotate to a new `segId` for multi-terabyte cold archives, and keep batch sizes reasonable.
- **In-memory hot key tree:** `Volume` keeps live keys and physical block arenas in RAM (like Redis/Prevayler/`logkv` with WAL + compacted snapshots); offload multi-gigabyte cold blobs to `SegmentStore`.
- **`preadIndexBody` integrity:** Targeted partial reads via `preadIndexBody` skip whole-file `.idx` CRC32 verification by design; use `readIndex` when full checksum verification is required.
- **`injectBitRot` concurrency:** `injectBitRot` is a deterministic testing hook and must not race with active unlocked readers on the same block.

---

## Running Tests

```bash
# Run all 10 test suites and the runnable example
nimble test

# True ARC run
nim c -r --mm:arc tests/test_cow_regressions.nim

# AddressSanitizer + LeakSanitizer (ORC or ARC)
nim c -r --mm:orc --passC:-fsanitize=address --passL:-fsanitize=address tests/test_cow_query.nim

# ThreadSanitizer (Linux; disable ASLR if required by your kernel)
setarch x86_64 -R nim c -r --threads:on --mm:orc --passC:-fsanitize=thread --passL:-fsanitize=thread tests/test_cow_mt.nim

# Run the full peer + cold-archive example
nim c -r examples/peer_and_archive_query.nim
```

## License

Released into the public domain under the [Unlicense](LICENSE).
