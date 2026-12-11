# Changelog

All notable changes to `nim-cow` are documented in this file.

## Unreleased

Pre-release hardening and architecture pass preparing for `1.0.0`:

- **True O(1) persistent path-copying CoW B-tree (`cow/btree`, `cow/volume`):** `snapshot()`, `openCursor()`, and index queries share immutable refcounted B-tree roots (~61 ns/op at 100k keys), path-copying only mutated paths in O(log N). `BTreeCursor` retains an immutable root snapshot so `clear()` / deletes never cause use-after-free.
- **Libc-backed off-GC shared memory (`cow/private/cmem`, `cow/private/arena`, `cow/volume`, `cow/segments`):** All cross-thread storage state (`BlockArena`, `BTree` nodes and byte keys, `VolumeState` buffers, O(1) free-list snapshot table, `SegmentStoreState`, and locks) allocates directly via libc `malloc`/`calloc`/`realloc`/`free` — zero Nim thread-local GC heap ownership, so ephemeral OS writer threads never SIGSEGV or leak even without `-d:useMalloc`.
- **Typed error model & safer APIs (`cow/types`, `cow/volume`, `cow/index`):**
  - Replaced bare `Result[T, string]` with structured `Result[T, CowError]` (`CowErrorKind`).
  - Upgraded `BlockRef.gen` to 64-bit (24-byte naturally aligned POD) and bumped `gen` on in-place `patch` so older `BlockRef` handles stay strictly immutable (`cowStaleHandle`).
  - Switched `cowKey(uint64)` / `cowKey(uint32)` / `cowKey(int64)` to order-preserving big-endian encodings.
  - Renamed `toBytes` / `fromBytes` to `cowBytes` / `cowString` to avoid clashing with `stew/byteutils`.
  - Replaced error-prone `hasStart`/`hasStop` boolean flags on `Volume` and `Collection` range APIs with `Opt[string]` bounds and bounded 2-arg `(startKey, stopKey)` overloads (`BTree.scanRange`/`countRange` keep low-level `hasStart`/`hasStop` flags).
  - Moved internal modules (`cmem`, `arena`, `fsops`, `wal`) under `cow/private/` and narrowed `cow.nim` exports; marked `VolumeCursorObj` non-copyable (`=copy`/`=dup` `{.error.}`).
- **Crash-safe raw-FD durability & replication (`cow/private/fsops`, `cow/private/wal`, `cow/volume`, `cow/segments`):**
  - Replaced stdio `flushFile` with checked raw OS descriptor I/O (`open`/`write`/`pread`/`fsync`/`ftruncate` with `O_CLOEXEC`, `EINTR` retry loops, `_FILE_OFFSET_BITS=64` on 32-bit POSIX, and macOS `F_FULLFSYNC`; `CreateFileW`/`WriteFile`/`ReadFile`/`FlushFileBuffers`/`SetEndOfFile`/`MoveFileExW` with sharing retries on Windows).
  - Per-frame `headerCrc` in WAL frames and per-record `CREC` `headerCrc` in `SegmentStore` records for deterministic O(1) torn-tail vs mid-file bit-flip distinction without false truncation or false refusal.
  - Automatic WAL & segment rollback (`ftruncate`) with rollback-failure poisoning (`ENOSPC`/`EIO`), atomic offline recovery & `applySnapshot` (preserving live state under `maxBytes`/pinned readers, truncating WAL before snapshot rename, `allowRollback` guard), `save()` post-rename `durableFrameSeq` safety, lock-first `deleteData = true` preserving sibling files, O(1) WAL `Clone` op, deduplicated snapshot block table, hostile-count OOM bounds, strict sequence-continuity replication (`cowSeqGap`), sealed-segment `.idx` integrity checks on open, `.drop` crash markers, `meta_`-prefixed `.meta` files with Windows reserved name checks, and unlocked `iterRecords` callbacks.
- **Hardened query stack (`cow/keyenc`, `cow/codec`, `cow/zonemap`, `cow/index`):**
  - Canonical `NaN` ordering, `-0.0` rejection, `pos()` accessor, error-safe decoder position preservation, and full ascending/descending `I8`..`I64`, `U8`..`U64`, `F32`/`F64`, string/bytes encoders in `cow/keyenc`.
  - Integer & float subrange bounds (including `NaN` rejection under `-d:danger`), `cowEncodeResult[T]` with symmetric depth & byte budgets, holey enum validation, duplicate-key rejection in `Table`/`HashSet`, exact container sizing, `decodeFrom` `pos` restore on error, and compile-time rejection of `case` objects (including inherited), `{.union.}`, bitfields, and stateful containers (`CountTable`/`Deque`/`HeapQueue`/`Atomic`/`Lock`) in `cow/codec`.
  - Bounded `decodeZoneMaps` with Bloom/uniqueness decode invariants, `NaN` `fpRate` guard, and content-fingerprinted staleness detection (catching same-size rewritten segments as well as appends) in `cow/zonemap`.
  - Shared per-`(Volume, namespace)` locks, atomic `Collection.get`, `IndexDef.version` schema evolution, all-or-nothing crash-atomic shadow-generation `rebuildIndex` / `rebuildAllIndexes` / `autoSyncIndexes` (with corrupt-catalog auto-repair and O(K log N) orphan cleanup), `keys`/`eachPrimary`/`scanPrimary`, symmetric encode/decode record budgets, recursive record type support, `forceDelete`, `dropIndex`, preserved query error kinds, and zero-leak destructors verified under ASan + LeakSanitizer (`orc` & `arc`, both with and without `-d:useMalloc`).
