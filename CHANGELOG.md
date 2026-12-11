# Changelog

All notable changes to `nim-cow` are documented in this file.

## Unreleased

Pre-release hardening and architecture pass preparing for `1.0.0`:

- **True O(1) persistent path-copying CoW B-tree (`cow/btree`, `cow/volume`):** `snapshot()`, `openCursor()`, and index queries share immutable refcounted B-tree roots (~61 ns/op at 100k keys), path-copying only mutated paths in O(log N). `BTreeCursor` retains an immutable root snapshot so `clear()` / deletes never cause use-after-free.
- **Libc-backed off-GC shared memory (`cow/private/cmem`, `cow/private/arena`, `cow/volume`):** All cross-thread storage state (`BlockArena`, `BTree` nodes and byte keys, `VolumeState` buffers, snapshots, and locks) allocates directly via libc `malloc`/`calloc`/`realloc`/`free` — zero Nim thread-local GC heap ownership, so ephemeral OS writer threads never SIGSEGV or leak even without `-d:useMalloc`.
- **Typed error model & safer APIs (`cow/types`, `cow/volume`, `cow/index`):**
  - Replaced bare `Result[T, string]` with structured `Result[T, CowError]` (`CowErrorKind`).
  - Upgraded `BlockRef.gen` to 64-bit (24-byte naturally aligned POD) and bumped `gen` on in-place `patch` so older `BlockRef` handles stay strictly immutable (`cowStaleHandle`).
  - Switched `cowKey(uint64)` / `cowKey(uint32)` / `cowKey(int64)` to order-preserving big-endian encodings.
  - Renamed `toBytes` / `fromBytes` to `cowBytes` / `cowString` to avoid clashing with `stew/byteutils`.
  - Replaced error-prone `hasStart`/`hasStop` boolean flags with `Opt[string]` bounds and bounded 2-arg `(startKey, stopKey)` overloads.
  - Moved internal modules (`cmem`, `arena`, `fsops`, `wal`) under `cow/private/` and narrowed `cow.nim` exports.
- **Crash-safe raw-FD durability & replication (`cow/private/fsops`, `cow/private/wal`, `cow/volume`, `cow/segments`):**
  - Replaced stdio `flushFile` with checked raw OS descriptor I/O (`open`/`write`/`pread`/`fsync`/`ftruncate` with `O_CLOEXEC` and `EINTR` retry loops on POSIX; `CreateFileW`/`WriteFile`/`ReadFile`/`FlushFileBuffers`/`SetEndOfFile`/`MoveFileExW` on Windows).
  - Automatic WAL & segment rollback (`ftruncate`) on write/sync failure (`ENOSPC`/`EIO`), `save()` durability-before-clear ordering, lock-first `deleteData = true` preserving sibling files, O(1) WAL `Clone` op, deduplicated snapshot block table, O(N) mid-WAL bit-flip detection, hostile-count OOM bounds, strict sequence-continuity replication (`cowSeqGap` + `applySnapshot`), sealed-segment immutability, active-segment recovery on open, unlocked `iterRecords` callbacks, and path-traversal rejection in `writeMeta`/`readMeta`.
- **Hardened query stack (`cow/keyenc`, `cow/codec`, `cow/zonemap`, `cow/index`):**
  - Canonical `NaN` ordering and `-0.0` rejection in `cow/keyenc`, plus `I8`/`I16`/`F32` encoders.
  - Strict range bounds, recursion depth limit, holey enum validation, portable `Table`/`HashSet`/`Option`/`Opt` encoding, zero-size `seq` safety, compile-time `case` object rejection, and decoded memory budget in `cow/codec`.
  - Bounded `decodeZoneMaps`, automatic `.dat` byte-length staleness detection in `loadZoneMaps` and store-aware `pruneSegments`, and Bloom overflow/short-buffer guards.
  - Shared per-`(Volume, namespace)` locks for multi-handle `Collection` thread safety, persisted index catalog validation (`cowSchemaMismatch` / `autoSyncIndexes`), chunked `rebuildIndex`, `forceDelete`, `dropIndex`, and zero-leak `VolumeCursor`/`Collection` destructors verified under ASan + LeakSanitizer (ORC & ARC).
