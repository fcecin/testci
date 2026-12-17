# Changelog

All notable changes to `nim-cow` are documented in this file.

## Unreleased (`0.1.0`)

Initial `0.1.0` architecture and hardening release:

- **Persistent Copy-on-Write `Volume` & off-GC shared memory (`cow/btree`, `cow/volume`, `cow/private/*`):**
  - Path-copying CoW B-tree with O(1) `snapshot()`, O(1) `reflink` `clone()`, CoW in-place-or-clone `patch()`, and lock-free `VolumeCursor` / `BTreeCursor` iteration.
  - Libc-backed shared memory (`BlockArena`, `BTree` nodes and keys, WAL buffers, snapshot tables, `SegmentStoreState`, hook multiplexers, and locks) safe across ephemeral OS threads without requiring `-d:useMalloc`.
  - Structured `Result[T, CowError]` (`CowErrorKind`) across the core, 24-byte `BlockRef` (64-bit `gen`), 16-byte `SnapId`, order-preserving big-endian `cowKey`, and `Opt[string]` + bounded 2-arg range APIs.
- **Streaming non-blocking compaction, WAL-before-RAM, and serializable OCC transactions (`cow/volume`):**
  - Two-tier `writeLock -> stateLock` split so pure readers (`readView`, `readString`, `readBytes`, `exists`, `stat`, `lookup`, `keys`, `scanRange`, `countRange`, `snapshot`, `openCursor`, `stats`) never block on `flush(sync = true)`, `syncOnWrite = true` `fsync()` (including `maxBytes > 0` volumes whenever quota headroom covers worst-case allocation), WAL tail compaction, `exportFramesEx()`, or `exportSnapshot()`.
  - Pure-Nim slicing-by-8 IEEE 802.3 CRC32 (`cow/crc32`) and unzeroed `cTryMalloc` arena block allocation (`cow/private/arena`), plus opt-in `verifyExternalChanges = false` default (`true` for hostile directories) on `openVolume` and `openSegmentStore`.
  - Optional `maxBytes` (live payload bytes) and `maxKeys` (live key count including 0-byte values and `Collection[T]` secondary-index entries, enforced across writes, batches, `applySnapshot`, and reopen) quotas on `openVolume`.
  - Non-blocking streaming CoW `save()` over an internal O(1) snapshot using a 64 KiB rolling-CRC buffer and 64-block batched reader pins, with atomic post-save WAL tail compaction (`wal.cow.tmp -> fsync -> rename -> fsyncDir`) when concurrent flushes land mid-save.
  - Streaming disk recovery in `openVolume()` and disk-mode `crash()` (eliminating whole-file multi-copy RAM spikes).
  - Optional `syncOnWrite = true` mode on `openVolume` persisting and `fsync`ing WAL frames before mutating live RAM on every single-op and batch write.
  - Serializable optimistic multi-key MVCC transactions (`VolumeTx`, `beginTx`, `commit`, `abort`, `transact`) with ABA-free `(existed, version, slot, gen)` read-set validation and read-your-own-writes overlay.
- **Crash-safe raw-FD persistence & fault-model verification (`cow/private/fsops`, `cow/private/wal`, `cow/volume`, `cow/segments`):**
  - Checked raw OS descriptors (`open`/`write`/`pread`/`fsync`/`ftruncate` with `O_CLOEXEC`, `EINTR` retry loops, `_FILE_OFFSET_BITS=64` on 32-bit Linux, macOS `F_FULLFSYNC`, Windows `CreateFileW`/`FlushFileBuffers`/`MoveFileExW`).
  - Per-frame `headerCrc` + IEEE CRC32 WAL framing, obsolete pre-snapshot WAL corruption immunity when `snapshot.cow` is intact, rollback-on-error + fsync-failure poisoning (`walPoisoned` / segment poisoning) preventing blind retries from certifying lost writes, strict `fsyncDir` error propagation (never swallowing `EROFS`/`EBADF`), exclusive `<dir>/.lock`, and single-leader log shipping (`exportFramesEx` / `applyFrames` / `exportSnapshot` / `applySnapshot`).
  - Compile-time `-d:cowFaultHooks` syscall fault injection + mini-ALICE POSIX crash-reordering test suite (`tests/test_cow_crash_model.nim`), real multi-process OS `SIGKILL` (`TerminateProcess`) crash torture (`tests/test_cow_sigkill.nim`), and reproducible benchmark suite (`benchmarks/bench_cow.nim` / `nimble bench`).
- **Self-describing binary codec, secondary indexes & unlocked cold archives (`cow/keyenc`, `cow/codec`, `cow/index`, `cow/segments`, `cow/zonemap`):**
  - Self-describing length-prefixed named-field object wire format in `cow/codec` (automatic field addition for defaultable types, removal, and reordering), `cowInspectObject` for schema-free inspection, empty-container OOM budget hardening, strict integer/float subrange & holey-enum validation, and compile-time rejection of unsupported reference/sync/variant types.
  - Atomic secondary-indexed `Collection[T]` with `putBatch`/`delBatch` bulk atomic commits, versioned index catalog (`IndexDef.version`) and ABA-free per-handle prefix caching, shadow-generation `rebuildIndex` / `autoSyncIndexes`, `verifyCollection` integrity verification, atomic WAL-before-RAM `dropIndex(flushNow = true)`, and ZigZag `intersect`.
  - Unlocked concurrent `SegmentStore.read()` `pread()` via a configurable refcounted `ReadFdBox` LRU (`maxOpenReadFds`), 20-byte incarnation-stamped `.dat` headers (`SegFormatVersion = 2`), atomic brand-new segment header+first-record writes, sealed `.idx` verification, `.drop` crash markers, atomic `meta_*.meta` files, and content-fingerprinted `SegmentZoneMap` + Bloom pruning.
- **Composable hook bus & ergonomic sugar (`cow/hooks`, `cow/sugar`):**
  - Priority-ordered, LIFO-draining, fault-isolated off-GC `VolumeMux` and `SegmentMux` backed by a unified generic core with an 8-slot inline stack snapshot buffer (zero per-event heap allocation for `<= 8` hooks), live `add`/`detach`/`setEnabled` (re-entrancy and AB-BA deadlock hardened), and built-in zero-thread profiles (`manualFlush`, `writeThrough`, `coalescedFlush`, `walCompactor`, `retentionBudget`, `syncOnRotate` with `onCrash` reconciliation).
  - `cow/sugar` scoped RAII macros (`withVolume`, `withEphemeralVolume`, `withSegmentStore`, `withSnapshot`, `withCursor`, `withPrefixCursor`, `withBatch`, `withTx`), strict `{.raises: [CowException].}` compatibility, transparent outer-loop `break`, and `Collection[T]` sugar parity (`len`, `getOrDefault`, `pairs`).
