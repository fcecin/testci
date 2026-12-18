# nim-cow

```
       ^__^
       (oo)\_______
       (__)\       )\/\
           ||----w |
           ||     ||
```

**Embedded Copy-on-Write persistent memory and append-only cold segment archives for Nim.**

`nim-cow` is a zero-async-runtime Nim storage library with two complementary primitives:

- **In-memory Copy-on-Write key-value store (`Volume` + `Collection[T]`):** working state lives in off-GC libc RAM behind a persistent path-copying B-tree with O(1) MVCC snapshots, 24-byte POD `BlockRef` / 16-byte `SnapId` handles, serializable multi-key optimistic transactions (`VolumeTx` / `transact` / `withTx`), sequential CRC32 WAL persistence, and streaming non-blocking CoW snapshot compaction (`save()`).
- **Append-only cold segment archive (`SegmentStore` + `SegmentZoneMap`):** larger history and blobs live on disk in sequential CRC32-framed `.dat` files + sealed `.idx` sidecars, read concurrently via unlocked `pread()` riding the OS page cache, pruned with min/max + Bloom `SegmentZoneMap` summaries, and reclaimed in O(1) via `dropSegment()`.
- **Composable zero-thread policies (`cow/hooks`):** configure durability, compaction, and cold retention once at open (`syncOnWrite = true`, `manualFlush()`, `writeThrough()`, `coalescedFlush()`, `walCompactor()`, `retentionBudget()`, `syncOnRotate()`), or compose custom replication and telemetry pipelines inside `VolumeMux` / `SegmentMux`.

Read the **[Guide (`docs/index.html`)](https://fcecin.github.io/nim-cow/)** or the **[Policies & Operational Guide](docs/POLICIES.md)**.

---

## Core Guarantees

- **Binary keys & POD handles:** keys are raw byte sequences (`string`, `openArray[byte]`, `[N, byte]`, or sortable `cowKey(uint64)` / `cowKey(int64)`). Every numeric-key API has a `uint64` and an `int64` overload: `42'u64` is the unsigned big-endian key everywhere, `42'i64` / `-5'i64` is the signed order-preserving key everywhere, and a bare `42` is a compile-time ambiguity error (on `vol.put(42, ...)` and on `cowKey(42)` alike), so the two encodings can never mix silently. `putVal` / `readVal` accept only POD types that pass the recursive compile-time `validatePodType[T]()` check (no pointers, `cstring`, procs, `ref`, `string`, `seq`, locks or atomics at any depth). Handles are fixed-size copyable POD structs (`BlockRef` = 24 bytes with 64-bit monotonic `gen`, `SnapId` = 16 bytes — `supportsCopyMem == true`).
- **Off-GC cross-thread storage:** `VolumeState`, `BlockArena`, `BTree` nodes and byte keys, WAL buffers, `SegmentStoreState`, hook multiplexers, and locks allocate directly in libc memory (`malloc`/`calloc`/`realloc`/`free`). Ephemeral OS worker threads can read, mutate, and exit safely even without `-d:useMalloc`, while unlocked `readView` pins blocks for concurrent reads and stale handles fail with `cowStaleHandle`. *(Note: `Collection[T]`, `VolumeCursor`, and `VolumeTx` are thread-local Nim `ref` handles — open one per thread on the same shared `Volume`.)*
- **O(1) snapshots, clones, CoW patches, and OCC transactions:**
  - `snapshot()` increments a persistent B-tree root refcount in O(1).
  - `clone(src, dst)` shares physical block storage in O(1) in RAM and logs a compact `Clone` WAL op; `save()` deduplicates shared blocks on disk.
  - `patch(key, offset, delta)` updates in place when unshared (advancing `gen` so pre-patch `BlockRef`s return `cowStaleHandle`) or copies on write automatically when shared.
  - `beginTx()` / `transact()` / `withTx` run serializable optimistic multi-key transactions over an O(1) MVCC snapshot, validating every read key's `(existed, version, slot, gen)` atomically under the volume lock (defeating delete-and-recreate ABA and write skew).
- **Checked raw-FD durability & crash recovery:**
  - Direct OS descriptors (`open`/`write`/`pread`/`fsync`/`ftruncate` with `O_CLOEXEC`, `EINTR` retry loops, `_FILE_OFFSET_BITS=64` on 32-bit Linux, and `F_FULLFSYNC` on macOS; `CreateFileW`/`WriteFile`/`FlushFileBuffers`/`SetEndOfFile`/`MoveFileExW` on Windows).
  - Strict WAL-before-RAM durability via `openVolume(dir = ..., syncOnWrite = true)`, `vol.commit(batch, flushNow = true)`, `tx.commit(flushNow = true)`, or `col.put(..., flushNow = true)`.
  - Streaming non-blocking CoW `save()` (64 KiB rolling-CRC buffer, 64-block batched reader pins, atomic `snapshot.cow.tmp -> fsync -> rename -> fsyncDir`, atomic WAL tail compaction when concurrent flushes land mid-save) and streaming `openVolume()` / `crash()` disk recovery.
  - Rollback on `ENOSPC`/`EIO`, fsync-error poisoning (preventing blind retry after a failed `fsync` from certifying lost writes), strict `fsyncDir` error propagation (never swallowing `EROFS` or `EBADF`), exclusive `<dir>/.lock`, per-frame `headerCrc` + IEEE CRC32 distinguishing torn EOF tails from mid-file bit-flips (ignoring obsolete WAL corruption strictly `<= snapshot.cow`'s sequence number when `snapshot.cow` is intact), and single-leader log shipping (`exportFramesEx` / `applyFrames` / `exportSnapshotEx` / `applySnapshot`).
  - Batch commits reserve every new value block before the WAL write, so an out-of-memory failure returns `cowFull` with zero RAM changes and zero WAL bytes. `applySnapshot(allowRollback = true)` (and any install from another history) uses a crash-atomic two-phase `rollback.cow` install, so a crash lands on the old state or the new state, never on an empty one.
  - Operations without a service stop: `openVolume(..., readOnly = true)` and `openSegmentStore(..., readOnly = true)` open an existing directory (also a read-only mount) without any change on disk, and refuse every write with `cowReadOnly`. `vol.backupTo(path)` streams a hot CRC32-verified snapshot file while readers and writers continue, and `vol.applySnapshotFromFile(path)` installs one through a 64 KiB buffer with the same crash-atomic protocol as `applySnapshot`. `vol.verify()` and `segs.verify()` scrub RAM blocks, `snapshot.cow`, `wal.cow`, `.dat`, `.idx` and `.meta` CRCs without a change.
  - On-disk format v1 (`CowVersion = "0.1.0"`): every `CWAL` frame and `CSNP` snapshot header carries `flags` and a random non-zero `lineageId` (one database history) under its header CRC. The frame CRC and the snapshot footer CRC cover the header fields and the body, but not the header CRC. Thus a valid header of another frame or snapshot fails the outer CRC. A reader checks the magic and the header CRC before the version, so a file or frame from a newer format gives `cowUnsupportedFormat` and is never truncated as a torn tail (the same rule holds for `CSEG`, `CIDX`, `CMET` and `CZM1`). A snapshot and a WAL from different histories refuse to open (`cowCorrupt`), and `applyFrames` returns `cowSeqGap` for frames of another history.
- **Typed collections, self-describing binary codec & cold archives:**
  - `cow/keyenc`: order-preserving binary tuple encoding (`bool`, `int8..int64`, `uint8..uint64`, canonical `float32`/`float64`, ascending/descending strings and numbers).
  - `cow/codec`: zero-dependency portable little-endian codec using self-describing `[u16 nameLen][name][u8 CowWireTag][u32 valLen][value]` fields for `object` types (trading modest per-field name/tag/length byte overhead for automatic schema evolution: adding defaultable fields, removing fields, reordering fields, or a Nim style-only rename such as `user_id` to `userId` decodes cleanly without rewriting existing data; a field whose stored `CowWireTag` differs from the target type, such as `int64` to `uint64`, `float64` or an `enum`, returns `cowCodec` instead of garbage; pass custom encoders to `openCollection` for dense fixed-layout records, or use host-native POD `putVal`/`readVal` for raw fixed-ABI structs). Includes `cowInspectObject` (name, tag and raw bytes per field) for schema-free offline field inspection, strict scalar/float range checks, holey enum checks, depth limits, and symmetric encode/decode byte budgets.
  - `cow/index`: atomic secondary-indexed `Collection[T]` with per-namespace write serialization, atomic `putBatch`/`delBatch`, atomic read-modify-write `update` and conditional `putIfAbsent` / `putIfVersion`, `clear` / `dropCollection`, versioned index catalog (`IndexDef.version`) with ABA-free per-handle prefix caching, crash-atomic shadow-generation `rebuildIndex` / `autoSyncIndexes`, `verifyCollection` integrity checking, O(min * log max) ZigZag `intersect`, zero-decode `countExact` / `countPrefix` / `countRange`, snapshot-pinned `*At` queries, `afterPk` keyset pagination, and typed `CollectionCursor` / `CollectionIndexCursor` cursors.
  - `cow/segments` + `cow/zonemap`: append-only cold segments with a 48-byte two-slot `CSEG` header and 20-byte `CREC` record headers (header CRC, payload CRC32 and the `truncGen` of the record) with single-syscall unlocked concurrent `pread()` via a configurable refcounted read-FD LRU (`maxOpenReadFds`, opt-in `verifyExternalChanges = true` for hostile directories), sealed `.idx` immutability, `.drop` crash markers, atomic `meta_*.meta` files, and content-fingerprinted min/max + Bloom `SegmentZoneMap` summaries.
- **Deterministic fault simulation, crash-model, OS `SIGKILL` & concurrency fuzzing:** `crash(corruptTail = true)`, `injectBitRot(h)`, `maxBytes` & `maxKeys` quotas, compile-time `-d:cowFaultHooks` syscall fault injection + POSIX crash-reordering verification (`tests/test_cow_crash_model.nim`), real multi-process OS `SIGKILL` (`TerminateProcess` on Windows) crash torture (`tests/test_cow_sigkill.nim`), and a zero-SSD-wear `/dev/shm` randomized concurrency & deadlock fuzzer with injected disk-delay jitter (`tests/test_cow_fuzz_mt.nim`).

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
  let h2 = vol.patch(42'u64, 6, "IMMUTABLE ").get()

  echo vol.readStringAt(snap, 42'u64).get() # "hello persistent cow"
  echo vol.readString(h2).get()             # "hello IMMUTABLE  cow"

  vol.releaseSnapshot(snap).get()
  discard vol.save().get() # Streaming non-blocking snapshot + WAL compaction
  vol.closeChecked().get()

main()
```

---

## Choosing a Durability Profile

Configure your durability and compaction contract once when opening a store. Pair WAL durability with `walCompactor(..., onError = ...)` (or `autoCompactWalBytes`), and call `closeChecked().get()` on graceful shutdown so final hook flush/close errors are checked explicitly (pass `closeChecked(flushFirst = true).get()` under `manualFlush()` if you want any remaining pending writes flushed on exit; with `flushFirst = false`, unsynced manual writes are discarded):

```nim
# 1. Explicit / Deterministic (default) — commit(flushNow = true), tx.commit(flushNow = true),
#    and col.put(..., flushNow = true) write & fsync WAL BEFORE mutating RAM.
let vol = openVolume(dir = "data/state", hooks = manualFlush()).get()

# 2. Strict WAL-before-RAM on every write — even single put/patch/del/clone/delRange
#    calls persist & fsync the WAL before updating live RAM (zero ghost writes on ENOSPC).
let vol = openVolume(
  dir = "data/config",
  syncOnWrite = true,
  hooks = walCompactor(maxWalBytes = 4 * 1024 * 1024, onError = myCompactErr),
).get()

# 3. Count/Byte Coalesced + Compaction — RAM-speed writes, automatic flush at cap,
#    drained on closeChecked(). (Count/byte-bounded only; see docs/POLICIES.md for timer flushers.)
let vol = openVolume(
  dir = "data/peers",
  hooks = chainVolumeHooks(
    coalescedFlush(maxOps = 64, maxBytes = 64 * 1024),
    walCompactor(maxWalBytes = 4 * 1024 * 1024, onError = myCompactErr),
  ),
).get()

# 4. Cold Archive Budget — buffered rotation fsync + soft post-append disk budget.
#    Call segs.sealSegment(prevSegId) / segs.sealIndex(...) on rotated segments so startup stays O(active segment + .idx sidecars).
let segs = openSegmentStore(
  dir = "data/archive",
  hooks = chainSegmentHooks(
    syncOnRotate(),
    retentionBudget(maxBytes = 10'u64 * 1024'u64 * 1024'u64 * 1024'u64),
  ),
).get()
```

See **[docs/POLICIES.md](docs/POLICIES.md)** for the full profile comparison, locking behavior, `VolumeMux` / `SegmentMux` composition, custom background flusher and single-leader log shipping patterns, and the operational runbook.

---

## Installation

Requires **Nim `>= 2.2.0`** (`--mm:orc`, `--mm:arc`, or `--mm:atomicArc`; `--mm:refc` is unsupported) and [`results >= 0.5.1 & < 0.6.0`](https://github.com/arnetheduck/nim-results):

```bash
nimble install https://github.com/fcecin/nim-cow
```

Or add to your `.nimble` file:

```nimble
requires "nim >= 2.2.0"
requires "results >= 0.5.1 & < 0.6.0"
requires "https://github.com/fcecin/nim-cow"
```

---

## Modules

Importing `cow` re-exports all public modules while keeping internal storage plumbing under `cow/private/`:

| Module | Responsibility | Key symbols |
| --- | --- | --- |
| `cow/types` | Handles, typed errors, sortable binary keys, batch builder | `CowVersion`, `BlockRef`, `SnapId`, `CowError`, `CowErrorKind`, `CowStats`, `WriteBatch`, `cowKey`, `cowBytes`, `cowString`, `validatePodType` |
| `cow/volume` | CoW persistent shared memory, MVCC cursors, OCC transactions | `Volume`, `VolumeTx`, `openVolume`, `put`, `putIfVersion`, `putIfHandle`, `putIfEntry`, `putEncoded`, `readEncoded`, `patch`, `clone`, `alloc`, `link`, `snapshot`, `existsAt`, `statAt`, `readStringAt`, `openCursor`, `readView`, `beginTx`, `transact`, `committed`, `flush`, `save`, `backupTo`, `verify`, `closeChecked`, `exportFramesEx`, `exportSnapshotEx`, `applyFrames`, `applySnapshot`, `applySnapshotFromFile`, `crash` |
| `cow/sugar` | Scoped RAII macros (`CowException`), map operators, MVCC iterators | `CowException`, `withVolume`, `withEphemeralVolume`, `withSegmentStore`, `withSnapshot`, `withCursor`, `withPrefixCursor`, `withCursorAt`, `withPrefixCursorAt`, `withBatch`, `withTx`, `sync`, `compact`, `pairs`, `prefix`, `records` |
| `cow/btree` | Standalone libc-backed persistent path-copying CoW B-tree | `BTree`, `BTreeCursor`, `initBTree`, `initCursor`, `cloneShallow`, `scanRange`, `prefixStop` |
| `cow/keyenc` | Lexicographically sortable binary tuple key encoder/decoder | `KeyEncoder`, `KeyDecoder`, `encodeI64`, `encodeF64`, `encodeString`, `encodeDescU64`, `decodeI64`, `decodeString`, `decodeDescU64` |
| `cow/codec` | Self-describing portable binary serializer & raw field inspector | `cowEncode`, `cowEncodeResult`, `cowDecode`, `cowInspectObject`, `CowFieldRaw`, `CowWireTag`, `cowWireTagOf`, `encodeInto`, `decodeFrom`, `MaxCodecDepth`, `DefaultMaxCodecBytes` |
| `cow/index` | Atomic secondary-indexed collections, verifier & ZigZag intersection | `Collection`, `openCollection`, `indexDef`, `put`, `putBatch`, `update`, `putIfAbsent`, `putIfVersion`, `get`, `del`, `delBatch`, `forceDelete`, `clear`, `dropCollection`, `rebuildIndex`, `cleanupOrphanGenerations`, `verifyCollection`, `keys`, `scanPrimary`, `queryExact`, `queryRange`, `queryPrefix`, `intersect`, `countExact`, `openPrimaryCursor`, `openIndexCursor` |
| `cow/segments` | Append-only CRC32 cold segments, unlocked `pread`, `.idx`, `.meta` | `SegmentStore`, `SegmentLoc`, `SegmentCursor`, `SegRecordHeaderSize`, `openSegmentStore`, `append`, `read`, `readView`, `sealIndex`, `sealSegment`, `preadIndexBody`, `iterRecords`, `openSegmentCursor`, `syncAll`, `dropSegment`, `writeMeta`, `readMeta`, `listMeta`, `deleteMeta`, `stats`, `verify` |
| `cow/zonemap` | Per-segment min/max range & Bloom pruning with staleness checks | `SegmentZoneMap`, `BloomFilter`, `ZoneQuery`, `initZoneMap`, `observeLoc`, `saveZoneMaps`, `loadZoneMaps`, `pruneSegments` |
| `cow/hooks` | Off-GC hook multiplexers & built-in zero-thread policies | `VolumeMux`, `SegmentMux`, `manualFlush`, `writeThrough`, `coalescedFlush`, `walCompactor`, `retentionBudget`, `syncOnRotate`, `chainVolumeHooks`, `chainSegmentHooks` |
| `cow/crc32` | Pure-Nim slicing-by-8 IEEE 802.3 CRC32 | `crc32`, `crc32Update` |

---

## Complexity & Thread-Safety Contract

| Operation | Complexity | Notes |
| --- | --- | --- |
| `snapshot()` / `openCursor()` / `beginTx()` | **O(1)** | Atomic refcount increment on persistent CoW B-tree root. |
| `releaseSnapshot()` / `cursor.close()` | **O(1)** uncontended / **O(M log N)** | Frees only nodes whose refcount reaches 0 (`M` = keys mutated while pinned). |
| `lookup()`, `lookupAt()`, `put()`, `del()`, `patch()` | **O(log N)** | Path-copies shared B-tree nodes only along the modified root-to-leaf path. |
| `clone(src, dst)` | **O(1)** | Physical block sharing in RAM and compact `Clone` WAL op; deduplicated in `save()`. |
| `readView(h, visitor)` / `keys()` / `scanRange()` / `countRange()` | **O(1)** lock + unlocked traversal/read | `readView` pins `readerRefs` briefly under `stateLock` (CRC32 + `visitor` run unlocked); `keys()`, `scanRange()`, `countRange()`, and `VolumeCursor` walk an O(1) pinned CoW B-tree root lock-free. Pure readers never block on writer `fsync()`, WAL compaction, `exportFramesEx()`, or `exportSnapshot()`. |
| `flush(sync = true)` / `syncOnWrite = true` | **O(bytes)** WAL append + `fsync` | Uses leader-follower multi-writer **group commit** on disk volumes (`put`, `del`, `commit(..., flushNow = true, sync = true)`, `VolumeTx.commit(..., flushNow = true, sync = true)`, `flush(sync = true)`) to coalesce concurrent waiting writers into one combined CRC32 WAL frame and one `fsync` (with per-request validation/OCC conflict isolation and zero ghost RAM writes on fsync failure), while serializing on `writeLock` and releasing `stateLock` across disk writes and `fsync` whenever `maxBytes == 0` or headroom covers worst-case allocation so concurrent readers keep reading at RAM speed. |
| `save()` (healthy disk volume) | **O(N)** unlocked streaming | Streams via 64 KiB rolling-CRC buffer over an internal CoW snapshot while readers, writers, and `flush()` continue; acquires `stateLock` briefly for 64-block pins and final metadata swap while atomic rename and WAL tail compaction run under `writeLock` with readers unblocked. |
| `SegmentStore.read(loc)` | **O(1)** lock + **O(len)** unlocked | Symmetric two-tier `writeLock -> stateLock` concurrency: mutating/syncing calls (`append`, `syncSegment`, `sealIndex`, `writeMeta`, `dropSegment` unlinks/`fsyncDir`, `iterRecords` recovery `pwrite`/`ftruncate`/`fsync`) serialize on `writeLock` with `stateLock` released across disk I/O/`fsync`, while `read()`, `readIndex()`, `preadIndexBody()`, `readMeta()`, and `hasMeta()` execute disk I/O and slicing-by-8 CRC32 completely unlocked via refcounted FD/read pinning (Windows `dropSegment` uses atomic NTFS tombstone rename so open iterators never deadlock or hit delete-pending reuse; pass `verifyExternalChanges = true` to `openSegmentStore` / `openVolume` to add per-op live external-tamper `stat`/header checks). |
| `Collection.intersect(terms)` | **O(min * log max)** | Leapfrog `seek(prefix & maxPk)` over lock-free MVCC cursors. |

### Memory Model Notes

- Works under `--mm:orc`, `--mm:arc`, and `--mm:atomicArc` (with `--threads:on` or `--threads:off`).
- Shared storage state (`VolumeState`, `BlockArena`, `BTree` nodes/keys, WAL buffers, `SegmentStoreState`, `VolumeMux`/`SegmentMux`, per-namespace `Collection` locks) lives in libc memory, so ephemeral worker threads do not leave dangling Nim thread-local heap ownership even without `-d:useMalloc`. Long-running servers that repeatedly spawn and join short-lived OS threads allocating temporary Nim `string`/`seq` objects should still consider `-d:useMalloc` so the OS allocator reclaims per-thread Nim heap pools.
- `Collection[T]`, `VolumeCursor`, and `VolumeTx` are thread-local Nim `ref` wrappers: open one per thread on the shared `Volume`, and close/abort each on the thread that created it.

---

## Structured Errors (`CowErrorKind`)

Every fallible core API returns `Result[T, CowError]` (`cow/sugar` wraps failures in `CowException` carrying `err: CowError`):

| `CowErrorKind` | Meaning |
| --- | --- |
| `cowInvalidArg` | Nil handle, negative offset/limit, invalid slice, unsafe metadata name |
| `cowClosed` | Volume, transaction, or segment store was already closed |
| `cowNotFound` | Key, segment, index, metadata, or volume ID does not exist |
| `cowStaleHandle` | `BlockRef` or `SnapId` invalidated by delete, in-place patch, close, or crash |
| `cowVersionMismatch` | Optimistic CAS `putIfVersion` or `VolumeTx` read-set conflict |
| `cowAlreadyLocked` | Directory `<dir>/.lock` is held by another handle or process |
| `cowFull` | `maxBytes` or `maxKeys` quota, disk `ENOSPC`/`EDQUOT`, or 4 GiB wire/block limit exceeded |
| `cowBitRot` | Per-block or per-record IEEE CRC32 mismatch on read |
| `cowCorrupt` | Corrupted WAL, snapshot, segment, index, or zone map on disk |
| `cowSeqGap` | Replication sequence gap, duplicate/out-of-order frame, or snapshot catch-up required |
| `cowCodec` | `cow/keyenc` or `cow/codec` decode error (truncation, range, missing required field, depth, budget) |
| `cowIo` | Underlying OS filesystem I/O error |
| `cowSchemaMismatch` | `Collection` declared indexes differ from persisted catalog (`autoSyncIndexes = true` to migrate) |
| `cowUnsupportedFormat` | A file or frame has a correct magic and header checksum but a newer version or unknown flags (or a size this platform cannot hold); nothing on disk is changed |
| `cowReadOnly` | The filesystem or store refuses writes (`EROFS`, Windows `ERROR_WRITE_PROTECT`) |

---

## Limits & Scope

- **Single-process exclusive ownership:** `<dir>/.lock` enforces one active writable `Volume` or `SegmentStore` handle per directory; `nim-cow` is not a multi-process shared-disk database. Handles opened with `readOnly = true` share the lock with each other (never with a writer), and never create `.lock`. If `.lock` does not exist, a read-only handle takes no lock, so a writer that opens the directory later is not blocked. Thus do not open a writer on such a directory (for example a copy of `snapshot.cow` alone) while a read-only handle reads it.
- **In-memory hot working set:** `Volume` holds its live key tree and block arena in RAM (streaming `save()` and `openVolume()` avoid multi-copy whole-file RAM spikes, while live keys still reside in memory). Set `maxBytes` to cap live payload bytes and `maxKeys` to cap total live keys (including 0-byte values and `Collection[T]` secondary-index entries), and store multi-gigabyte cold history in `SegmentStore`.
- **4 GiB per-item ceiling:** Individual blocks, single WAL frames, and single `.dat` segment files use 32-bit length fields (`< 4 GiB`). Rotate to ascending `segId`s for larger cold archives.
- **Replication model:** `exportFramesEx` / `applyFrames` / `exportSnapshotEx` / `applySnapshot` provide single-leader WAL/snapshot log shipping to standby followers, not multi-leader consensus or automatic failover. `exportFramesEx` ships only `fsync`ed frames by default (`stats().durableFrameSeq`; `flush(sync = false)` advances only `stats().writtenFrameSeq`), and accepts `maxBytes` for bounded batches. A follower appends each `applyFrames` batch with one write and one `fsync`, and runs its own `autoCompactWalBytes` / `walCompactor` compaction.
- **Segment identity after a tail repair:** when `openSegmentStore` or `iterRecords` (from offset `0`) cuts committed bytes from the tail of an unsealed segment, the segment keeps its incarnation, and the repair writes `tailTruncCount + 1` into one of the two 24-byte slots of its 48-byte `CSEG` header before the cut. The other slot keeps the old count, so a torn header write cannot destroy the header. Each `CREC` record holds the `tailTruncCount` of its segment when it was written (`truncGen`). The `SegmentLoc` of every surviving record stays valid. A `SegmentLoc` of a cut record never reads a later record at its offset: that record has a higher `truncGen`, so a read returns `cowStaleHandle`, also if the two payloads have the same CRC32. Zone maps of the segment become stale, also after regrowth to the same size. A scan or cursor that starts at `startOffset > 0` never changes the disk.
- **Transaction & CAS scope:** `VolumeTx` / `transact` / `withTx` provide ABA-free optimistic serializability over point reads (`exists`, `readBytes`, `readString`, `readVal`, `readEncoded`) on raw `Volume` keys; they do not provide range-predicate/phantom serializability or participate in `Collection[T]` secondary-index mutations (for single-record `Collection[T]` RMW, use `col.update` / `col.putIfAbsent` / `col.putIfVersion`). For single-key `Volume` CAS, `putIfVersion` compares the key's numeric version (which resets to `1` if the key is deleted and recreated). `putIfHandle` compares the live block (`slot`, `gen`), so it refuses a delete and a new `put`, but not a delete followed by a `clone` of the same block back to the key. `putIfEntry` (and the read set of `VolumeTx`) also compares `bindSeq`, which is new for each write of a key, so it refuses every write after the expected `EntryMeta`.
- **Native POD (`putVal`/`readVal`) vs. portable codec (`cow/codec`):** `putVal`/`readVal` reject pointers, `cstring`, OS handles and inheritable objects (which hold a hidden type information pointer) at compile time via `validatePodType[T]()`, and store raw host-endian fixed-ABI bytes; use `putEncoded`/`readEncoded` or `cowEncode`/`cowDecode` for cross-architecture or schema-evolving records.
- **Format stability & downgrade:** Format v1 (`CowVersion = "0.1.0"`) freezes header offsets and validates header CRCs before checking versions/flags. Opening files written by a future format version (or exceeding 32-bit platform limits) returns `cowUnsupportedFormat` non-destructively without truncating or modifying any bytes on disk.
- **Codec evolution scope:** `cow/codec` handles adding defaultable fields, removing fields, reordering fields, and Nim style-only renames automatically; changing an existing field's type (refused with `cowCodec` by the wire tag) or a real rename requires a custom versioned codec or namespace migration.
- **`preadIndexBody` & `injectBitRot`:** `preadIndexBody` skips whole-file `.idx` CRC verification by design (use `readIndex` for full verification); `injectBitRot` is a deterministic testing helper and must not race with unlocked readers on the same block.

---

## Running Tests, Fuzzers & Benchmarks

```bash
# Run all 16 test suites (including -d:cowFaultHooks crash-model, seeded VOPR
# power-loss oracle, /dev/shm concurrency fuzzer & real OS SIGKILL tests) + example
nimble test

# Run reproducible release benchmarks (Volume RAM/disk, Collection, SegmentStore)
nimble bench

# Coverage-guided LLVM libFuzzer + ASan + LSan + UBSan on all 5 parsers (runs in /dev/shm)
./tools/fuzz/run_fuzz.sh --seconds 30

# Intense multi-core RAM-only soak (sharded VOPR + extended MT chaos fuzzer + libFuzzer)
./tools/soak.sh --vopr-seeds 200 --vopr-ops 1500 --mt-ms 3000 --fuzz-seconds 60

# True ARC run
nim c -r --mm:arc --outdir:build tests/test_cow_regressions.nim

# AddressSanitizer + LeakSanitizer (ORC or ARC; add -d:useMalloc for full Nim-heap leak checks)
nim c -r --mm:orc -d:useMalloc --passC:-fsanitize=address --passL:-fsanitize=address --outdir:build tests/test_cow_query.nim

# ThreadSanitizer (Linux)
setarch x86_64 -R nim c -r --threads:on --mm:orc --passC:-fsanitize=thread --passL:-fsanitize=thread --outdir:build tests/test_cow_mt.nim

# Run the peer + cold-archive query example
nim c -r --outdir:build examples/peer_and_archive_query.nim
```

## License

Released into the public domain under the [Unlicense](LICENSE).
