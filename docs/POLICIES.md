# Durability Policies, Middleware & Operational Guide

`nim-cow` separates storage mechanism from operational policy across three layers:

1. **Deterministic storage core (`Volume`, `SegmentStore`):** no hidden background threads, no async runtime dependencies, checked raw-FD sequential I/O.
2. **Off-GC hook bus (`VolumeHooks`, `SegmentHooks`) + multiplexers (`VolumeMux`, `SegmentMux`):** priority-ordered dispatch, step-by-step LIFO shutdown drain, `critical` fault isolation, live hot-plug/detach, zero Nim GC heap ownership.
3. **Built-in zero-thread startup profiles:** configure durability, compaction, and cold retention once at open, while keeping exact locking boundaries and failure modes explicit.

---

## 1. Choosing a Durability Contract

> **Default behavior:** `openVolume(dir = path)` with default arguments uses **`manualFlush()`** (`syncOnWrite = false`, empty `hooks`). Unflushed writes stay in RAM until `flush()`, `commit(flushNow = true)`, `tx.commit(flushNow = true)`, `save()`, or `closeChecked(flushFirst = true)` runs; void `vol.close()` drops uncommitted RAM writes. Choose a durability profile explicitly for disk volumes.

| Profile | Startup config | Crash loss window (`SIGKILL` / power cut) | RAM/disk consistency on `ENOSPC`/`EIO` | Best fit |
| --- | --- | --- | --- | --- |
| **1. Explicit / Deterministic** *(default)* | `openVolume(dir = path, hooks = manualFlush())` | **Zero** per `commit(batch, flushNow = true)`, `tx.commit(flushNow = true)`, or `col.put(..., flushNow = true)`; otherwise writes since the last `flush()` / `save()`. | **WAL-before-RAM:** `flushNow = true` paths write and `fsync` the WAL *before* mutating RAM (no ghost RAM writes on `ENOSPC`). | Explicit batch boundaries, transactional updates, deterministic `crash()` simulation |
| **2. Strict Core `syncOnWrite`** | `openVolume(dir = path, syncOnWrite = true, hooks = walCompactor(4 shl 20, onError = myErr))` | **Zero** once any write (`put`, `putIfVersion`, `patch`, `clone`, `del`, `delRange`, `link`, `commit`) returns `ok()`. | **WAL-before-RAM + group commit:** concurrent waiting synced writers (`put`, `del`, `commit`, `VolumeTx.commit`, `flush`) coalesce into one combined CRC32 WAL frame and one `fsync` under `writeLock` *before* live RAM is mutated (leaving pure readers unblocked during `fsync` whenever `maxBytes == 0` or headroom covers worst-case allocation) — zero ghost writes on `ENOSPC`/`EIO` and zero un-fsynced multi-thread reads. | Control tables, auth/key state, and multi-threaded durable write workloads wanting strict WAL-first durability without manually batching writes |
| **3. Hook `writeThrough()`** | `chainVolumeHooks(writeThrough(), walCompactor(4 shl 20, onError = myErr))` | **Zero** once a write returns `ok()` (every op runs `flush(sync = true)`; concurrent flushes coalesce via group commit). | **Post-RAM hook:** `onWrite` runs *after* live RAM is updated — if `flush()` fails with `ENOSPC`/`EIO`, the error is returned while the op stays in RAM + `pendingOps` until space frees or `crash()`/reopen discards it. | Dynamic `VolumeMux` setups that need to toggle per-write flushing live via `mux.setEnabled(...)` (prefer Profile 2 `syncOnWrite = true` when strict WAL-before-RAM is required) |
| **4. Count/Byte Coalesced + Compaction** | `chainVolumeHooks(coalescedFlush(maxOps = 64, maxBytes = 64 * 1024), walCompactor(4 shl 20, onError = myErr))` | **Count/byte-bounded only (no wall-clock timer):** up to `maxOps - 1` ops and `< maxBytes` on abrupt crash; **zero** on graceful `closeChecked().get()`. | Same post-RAM hook semantics; ops `1..N-1` already returned `ok()`, op `N` surfaces `ENOSPC`/`EIO`. | Continuous-traffic stores, batch pipelines, flash wear reduction (pair with a periodic timer in §4 if idle writes need a wall-clock bound) |

For **cold append-only archives (`SegmentStore`)**, combine the two built-in segment policies:

```nim
let segMux = newSegmentMux(onError = mySegErrHandler)
discard segMux.add(syncOnRotate(syncOnClose = true), name = "sync-on-rotate", priority = 0).get()
discard segMux.add(
  retentionBudget(maxBytes = 10'u64 * 1024'u64 * 1024'u64 * 1024'u64),
  name = "retention-10gib",
  priority = 10,
).get()

let archive = openSegmentStore(dir = "data/archive", hooks = segMux.toHooks()).get()
# Rotate ascending segIds, sealing each closed segment so startup stays O(active segment + .idx sidecars).
# On rotation: archive.sealIndex(prevSegId, emptyOrIndexBytes).get()
archive.closeChecked().get() # Non-discardable: surfaces any final syncSegment error
```

| Cold Archive Policy | Crash loss window (`SIGKILL` / power cut) | Disk budget & startup semantics |
| --- | --- | --- |
| **`syncOnRotate(syncOnClose = true)`** | Rotated segments are `fsync`ed; **up to the current unsynced active segment** if power fails before rotation or `closeChecked()` (no wall-clock timer — call `s.syncSegment(activeSegId)` periodically for a time bound). | Failed `syncSegment` stays in `dirtySegs` for retry on future rotations or `closeChecked()`. Calling `sealIndex(..., sync = true)` also clears `segId` from `dirtySegs`. |
| **`retentionBudget(maxBytes, syncDir = false)`** | Process-crash (`SIGKILL`) atomic via `.drop` markers; pass **`syncDir = true`** for strict power-cut directory ordering on sealed drops. | **Soft post-append budget:** drops only segments with `id < ev.segId`, so transient disk usage can reach `maxBytes + activeSegmentSize`. `totalBytes()` tracks `.dat` + `.idx` (excluding `.meta` and `.lock`). |

> **Operational checklist:**
> - **Seal rotated cold segments (`sealSegment` / `sealIndex`) for fast restarts:** `openSegmentStore()` linearly CRC-verifies every unsealed `.dat` file to repair torn tails, and verifies `.idx` sidecar CRCs plus `.dat` incarnation/size bindings on open. Sealing rotated segments (even with empty index bytes via `sealSegment`) keeps startup `O(active segment + total .idx bytes)` instead of rescanning cold `.dat` history.
> - **Pair WAL durability with compaction:** use **either** `walCompactor(..., onError = ...)` **or** `openVolume(autoCompactWalBytes = ...)` (not both). Always supply `onError` to `walCompactor` because `onFlush` returns `void`. Default `ratio = 2` triggers at `max(maxWalBytes, liveBytes * ratio)` (`ratio = 0` enforces a strict byte cap).
> - **Use `closeChecked().get()` on graceful shutdown:** void `close()` is intended for `defer:` cleanup on early error exits and discards close errors; `closeChecked()` surfaces final flush/sync/close errors explicitly (pass `closeChecked(flushFirst = true).get()` under `manualFlush()` if you want unsynced pending writes flushed before closing).

---

## 2. Architecture, Locking & Failure-Mode Semantics

### Hot Working Set vs. Cold Archive

1. **Hot working state (`Volume` + `Collection[T]`):**
   - Live keys, secondary indexes, and physical block arenas reside in off-GC libc RAM behind a persistent path-copying CoW B-tree.
   - Disk persistence is sequential (`wal.cow`) plus streaming deduplicated snapshots (`snapshot.cow.tmp -> fsync -> rename -> fsyncDir -> truncate or trim wal.cow`).
2. **Cold immutable history (`SegmentStore` + `SegmentZoneMap`):**
   - Multi-gigabyte payloads stay on disk in write-once `.dat` files + sealed `.idx` sidecars.
   - Reads use unlocked concurrent `pread()` riding the OS kernel page cache (avoiding `mmap` `SIGBUS` and unmap hazards). Retention is O(1) `dropSegment()`, not in-place compaction.

### Scope Boundaries

- **Single-process exclusive ownership:** `<dir>/.lock` permits one active writable handle per directory. Handles opened with `readOnly = true` take a shared lock on an existing `.lock` (they never create it), so several readers can share a directory, but never with a writer (`cowAlreadyLocked`).
- **Read-only opens without `.lock`:** if `<dir>/.lock` does not exist (for example in a copy of `snapshot.cow` alone, or in segment files copied to a new directory), a read-only handle takes no lock. A writer that opens the same directory later is then not blocked. Do not open a writer on such a directory while a read-only handle reads it.
- **In-RAM hot dataset:** `Volume` holds live keys and blocks in memory. `save()` and `openVolume()` stream through a 64 KiB buffer (avoiding whole-file multi-copy RAM spikes), while the live dataset itself still fits in RAM. Keep `Volume` sized to working state and place large historical payloads in `SegmentStore`.
- **Memory & key quotas (`maxBytes`, `maxKeys`) & OS OOM:** `maxBytes` strictly caps `BlockArena` payload bytes (`CowStats.liveBytes`); `maxKeys` strictly caps total live keys (`CowStats.liveKeys`, including 0-byte values and `Collection[T]` secondary-index entries, enforced across writes, batches, `applySnapshot`, and reopen). Neither caps buffered `pendingOpBuf` before flush. Arena value-block allocations return `cowFull` cleanly on libc OOM (batch commits pre-allocate blocks before WAL write or RAM mutation so a failed batch leaves zero partial changes); internal B-tree/state libc allocations raise `OutOfMemDefect` on OS/cgroup OOM.
- **Single-leader replication:** `exportFramesEx` / `applyFrames` / `exportSnapshot` / `applySnapshot` provide single-leader log shipping to standby followers, not distributed consensus or automatic failover.
- **Transaction scope:** `VolumeTx` / `transact` / `withTx` validate point reads (`exists`, `readBytes`, `readString`, `readVal`) on raw `Volume` keys, with `(existed, version, slot, gen, bindSeq)`. `bindSeq` is new for each write of a key, so a delete followed by a `clone` of the same block back to the key is a conflict too. Range-scan predicate serializability and `Collection[T]` multi-record transactions are not provided.
- **Single-key CAS:** `putIfVersion` compares the version of a key, which restarts at `1` after a delete. `putIfHandle` compares the live block (`slot`, `gen`). `putIfEntry` compares `version`, `bindSeq`, `slot` and `gen` of an `EntryMeta` from `stat`, so every later write of the key makes it fail.
- **Nested `Collection[T]` writes:** a `Collection` write (to any namespace) inside the `modifier` of `col.update`, or inside a volume hook that a `Collection` write fires, returns `cowInvalidArg` at once. It never waits, so two namespaces can never deadlock (AB-BA). Every `Collection` write commits only if no `crash()` or snapshot install replaced the volume state after it took its namespace lock (else `cowVersionMismatch` with no change), so a write never applies an index diff to another state.

### Locking & Concurrency Behavior

1. **`Volume` reads, writes, `flush()`, and streaming `save()`:**
   - **Two-tier `writeLock -> stateLock` concurrency:** `Volume` separates its outer `writeLock` (serializing mutations, `alloc()`, WAL appends, `fsync`, WAL tail compaction, `exportFramesEx()`, and `exportSnapshot()`) from its inner `stateLock` (guarding brief in-RAM B-tree/arena metadata transitions).
   - **Lock-free scans & cursors:** `VolumeCursor` traversal (`seek`, `next`, `prev`, `key`, `handle`) as well as `keys()`, `scanRange()`, and `countRange()` walk an O(1) pinned immutable CoW B-tree root **lock-free**.
   - **Pure readers (`readView`, `readBytes`, `readString`, `exists`, `stat`, `lookup`, `keys`, `scanRange`, `countRange`, `snapshot`, `openCursor`, `stats`)** acquire only the inner `stateLock` briefly (and run CRC32 verification + `readView` visitors completely unlocked), so they **never block on writer `fsync()`, WAL append, WAL tail compaction, `exportFramesEx()`, or `exportSnapshot()`**.
   - **`flush(sync = true)` and `syncOnWrite = true` writes (multi-writer group commit):** On multi-threaded disk volumes (`--threads:on`), concurrent waiting synced callers (`put`/`putEx`/`putVal`, `del`, `commit(..., flushNow = true, sync = true)`, `VolumeTx.commit(..., flushNow = true, sync = true)`, and `flush(sync = true)`) queue on a disjoint leaf `gcLock` and elect a leader that validates every request in FIFO order (isolating individual `cowFull`/`cowVersionMismatch` errors without aborting valid peers), builds one combined CRC32 WAL frame, executes a single `write` + `osSync` under `writeLock`, and applies live RAM mutations only after `fsync` succeeds. `stateLock` stays released across disk writes and `fsync()` whenever `maxBytes == 0` OR current quota headroom covers the batch's worst-case allocation (only holding `stateLock` when `maxBytes > 0` AND a tight patch or multi-op batch depends on in-place updates or intermediate block frees to stay within quota).
   - **`save()`** (on healthy directory volumes, including `autoCompactWalBytes` and `walCompactor`) pins an O(1) internal CoW snapshot under `stateLock`, then **streams `snapshot.cow.tmp` and `osSync` completely unlocked** using a 64 KiB rolling-CRC buffer and 64-block batched reader pins. Concurrent readers, writers, and `flush()` calls continue unblocked; Phase 3 takes `writeLock` to run the atomic `rename` + `fsyncDir` and WAL truncate/trim (`wal.cow.tmp -> fsync -> rename -> fsyncDir`) while keeping `stateLock` released during disk I/O so readers stay unblocked. Exclusive whole-volume operations (`save`, `crash`, `applySnapshot`, `close`) serialize cleanly on `saveCond`.
   - **Opt-in live external tamper checks (`verifyExternalChanges`):** By default (`verifyExternalChanges = false`), `openVolume` and `openSegmentStore` rely on exclusive `<dir>/.lock`, per-record/per-frame CRC32, and open/recovery/save/export/seal verification so hot-path `flush`, `append`, and `read` stay single-syscall. Pass `verifyExternalChanges = true` in hostile directories where external processes may unlink or replace live files beneath `<dir>/.lock`.
2. **`SegmentStore` symmetric two-tier `writeLock -> stateLock` & unlocked reads:**
   - **Two-tier writer/reader separation:** Mirroring `Volume`, `SegmentStore` separates its outer `writeLock` (serializing `append`, `syncSegment`, `sealIndex`, `writeMeta`/`saveZoneMaps`, `dropSegment`, `iterRecords` setup/recovery, `crash`, and `closeChecked` teardown) from its inner `stateLock` (guarding brief in-memory size/incarnation maps, read-FD LRU pins, and lifecycle state). Disk writes, `osSync`, and `fsyncDir` run under `writeLock` with `stateLock` unlocked, so concurrent `SegmentStore.read()`, `readIndex()`, `preadIndexBody()`, `readMeta()`, `hasMeta()`, and metadata queries never stall on cold-archive `fsync()`.
   - **Unlocked concurrent reads:** `SegmentStore.read()` acquires `stateLock` briefly to validate bounds and pin a refcounted `ReadFdBox` from the configurable bounded read-FD LRU (`maxOpenReadFds`, default `32`), then executes `pread()` and slicing-by-8 CRC32 verification **completely unlocked** (adding `verifyDataFile` checks when `verifyExternalChanges = true`, with live in-flight append size awareness so concurrent unlocked appends are distinguished from external tampering). Sidecar reads (`readIndex`, `preadIndexBody`, `readMeta`, `hasMeta`) pin `activeReads` under `stateLock` and execute disk I/O + CRC32 unlocked as well. `closeChecked()`, `crash()`, and Windows `dropSegment()` release `writeLock` before waiting on `closeCond` so in-flight reads and re-entrant `iterRecords` callbacks drain cleanly without AB-BA deadlocks.
3. **Shutdown drain (`csClosing` / `scsClosing`):**
   - Once `closeChecked()` / `close()` begins, new mutating calls are immediately rejected with `cowClosed`. In-flight hooks and active `save()` / `read()` operations drain before `onClose` finishes, descriptors close, and `<dir>/.lock` is released.
   - `flush(sync = true)` tracks `walSynced` and `walDirSynced`, so calling `flush(sync = true)` or `closeChecked(flushFirst = true)` after an unsynced flush or failed directory sync retries the pending `fsync` / `fsyncDir` even when `pendingOps == 0`.
4. **Thread-local wrappers:**
   - `Volume`, `SegmentStore`, `VolumeMux`, and `SegmentMux` are libc-backed off-GC handles safe to clone and share across OS threads even without `-d:useMalloc`.
   - `Collection[T]`, `VolumeCursor`, and `VolumeTx` are thread-local Nim `ref` objects: open one `Collection[T]` per worker thread on the shared `Volume`, and close/abort cursors and transactions on the thread that created them.
5. **Schema evolution in `cow/codec`:**
   - Plain `object` values serialize with self-describing length-prefixed named fields (`[0xC0, 0x01, fieldCount]` + `[nameLen][name][wireTag][byteLen][val]`). Adding fields with valid zero defaults, removing fields, reordering fields, and Nim style-only renames (`user_id` ↔ `userId`) decode cleanly without migrations; missing fields whose type lacks a valid zero default (`range[1..10]`, holey enums without `0`) and mismatched wire tags (`int64` ↔ `uint64`/`float64`/`enum`) fail cleanly with `cowCodec`. Changing a field's type or doing a semantic rename still requires a custom versioned codec or namespace migration.

### Failure-Mode Matrix

Verified in CI under `-d:cowFaultHooks` syscall fault injection + mini-ALICE POSIX crash-reordering synthesis (`tests/test_cow_crash_model.nim`), real multi-process OS `SIGKILL` / `TerminateProcess` crash torture (`tests/test_cow_sigkill.nim`), deterministic `crash(corruptTail = true)`, ASan+LSan, and TSan *(note: kernel block-layer / hardware power-cut suites such as `dm-flakey` or CrashMonkey are outside in-repo CI)*:

| Failure event | On-disk & in-RAM behavior | Recovery |
| --- | --- | --- |
| **`SIGKILL` / power cut mid-`wal.cow` append** | Partial EOF frame fails independent `headerCrc` or payload CRC32. | Streaming `openVolume` truncates only the torn tail via `ftruncate` + `fsync`; all earlier flushed frames survive. |
| **Mid-file disk bit-flip in `wal.cow`** | `headerCrc` distinguishes torn EOF from mid-file corruption. Obsolete corruption strictly `<= snapshot.cow`'s sequence number is ignored when `snapshot.cow` is intact. | Live mid-WAL corruption is refused loudly with `cowCorrupt` (copy directory offline before considering `allowTruncateCorruptMidWal = true`). |
| **Power cut mid-`save()` or mid-WAL-trim** | `snapshot.cow.tmp` / `wal.cow.tmp` is incomplete; prior `snapshot.cow` + `wal.cow` remain intact. | `openVolume` removes stale `*.tmp` files and replays cleanly. |
| **Power cut or error mid-`applySnapshot`** | A forward install syncs the directory after it renames `snapshot.cow.tmp` and before it empties `wal.cow`, also with `sync = false`. A two-phase install keeps `rollback.cow` until its rename to `snapshot.cow` succeeds, and it empties `wal.cow` only after a directory sync made the name `rollback.cow` durable. If that sync fails and `rollback.cow` cannot be removed, the install stays pending: RAM shows the new image and WAL writes wait. | `save()` or a reopen syncs the directory first, then empties `wal.cow` and renames `rollback.cow`. A crash lands on the old state or on the new state, never on an empty one. |
| **Torn `CSEG` header write (power cut during a segment tail repair)** | The repair writes the new `tailTruncCount` into one of the two header slots only, so the other slot stays valid. | A reopen takes the valid slot, a writable open writes it into the bad slot, and the repair runs again. `segs.verify()` reports a bad slot (`cowCorrupt`) until then. |
| **Failed `osSync` (`EIO`, fsyncgate)** | On Linux, dirty pages may be evicted after failed `fsync` so a retry can falsely return `0`. Both `Volume` WAL and `SegmentStore` immediately **poison** the affected writer and close its fd on `osSync` error. | Blind `flush()` / `syncSegment()` retries are refused (`cowIo`). Heal `Volume` with `vol.save()` (fresh `snapshot.cow` + WAL reset) or reopen; heal `SegmentStore` via reopen/`iterRecords` or `dropSegment()`. |
| **`fsyncDir` failure (`EROFS` / `EIO`)** | Never swallowed (`EINVAL`/`ENOTSUP` only tolerated for virtual filesystems). `walDirSynced` stays `false`, and `durableFrameSeq` does not advance until a directory sync succeeds. A failed sync in `createDir` removes the empty directories that the open made. A failed sync in `deleteMeta(sync = true)` is remembered. | Propagated to caller; retried cleanly on subsequent `flush(sync = true)` or `closeChecked(flushFirst = true)`. An open of an empty store directory syncs its parent again. `deleteMeta(name, sync = true)` (also for an absent file) and `syncAll()` retry the directory sync. |
| **`deleteMeta` on Windows** | `fsyncDir` does nothing on Windows. NTFS writes the `DeleteFileW` change to its metadata journal later, so a power cut soon after the call can bring the file back. | Write the metadata again with `writeMeta(..., sync = true)` (`MoveFileExW` with `MOVEFILE_WRITE_THROUGH`) when a delete must be durable at once, for example with an empty body that the reader treats as deleted. |
| **`ENOSPC` / `EIO` during write** | Checked raw-FD write rolls back (`ftruncate`), poisoning writer if rollback itself fails. Under `syncOnWrite = true` or `flushNow = true`, live RAM is untouched. | Healthy and retryable after freeing disk space if rollback succeeded; `vol.save()` or reopen heals poisoned state. |
| **`ENOSPC` / `EIO` during `walCompactor`** | Reports error to `onError` and backs off until `wal.cow` grows by another `maxWalBytes` (or `save()` succeeds). | Primary write/flush path stays healthy without retry storms. |
| **Silent RAM bit-flip (`verifyOnRead = true`)** | Block IEEE CRC32 verified unlocked during `readView` / `readBytes` and before `save()` / `patch()` / `link()`. | Returns `cowBitRot` and increments `stats().bitRotDetected`; never certifies damaged bytes into a snapshot. |
| **Caller drops last handle without `close()`** | `=destroy` runs `onClose` automatically when `closeState == csOpen`. | Worker threads join and multiplexers close cleanly (call `closeChecked()` on graceful shutdown to inspect errors). |

---

## 3. Composing Production Stacks (`VolumeMux` & `SegmentMux`)

Mount independent policies in `VolumeMux` or `SegmentMux`:

```nim
import cow

let mux = newVolumeMux(onError = myErrorReporter, errorCtx = errCtx)
let shipId  = mux.add(myWalShipper, name = "wal-shipper", priority = -10).get()
let flushId = mux.add(coalescedFlush(maxOps = 64), name = "flusher", priority = 0).get()
let compId  = mux.add(
  walCompactor(maxWalBytes = 4 shl 20, ratio = 2, onError = myCompactErr),
  name = "compactor",
  priority = 10,
).get()
let metId   = mux.add(myMetricsHook, name = "metrics", priority = 100, critical = false).get()

let vol = openVolume(dir = "data/peers", hooks = mux.toHooks()).get()
let peers = openCollection[PeerInfo](vol, "peers", peerIndexes).get()

peers.put(peerId, peerInfo).get()
vol.closeChecked().get()
```

- **`critical = false`:** non-critical observers are fault-isolated across `Attach`, `Write`, `Append`, and `Close`; errors route to `onError` without aborting caller operations or `openVolume`.
- **Priority order & LIFO teardown:** slots run in ascending `(priority, insertionOrder)` on attach/events and pop one-by-one in strict reverse order during `onClose` so lower-priority shippers (`-10`) remain active to receive final frames flushed by higher-priority flushers (`0`).
- **Compaction vs. replication:** mounting a shipper at `-10` and `walCompactor` at `+10` orders shipping before compaction within a single `onFlush` dispatch. Under concurrent multi-thread flushes or explicit `vol.save()`, shippers must still handle `cowSeqGap` from `exportFramesEx` via `exportSnapshot()` + `applySnapshot()`.
- **Runtime controls:** `mux.setEnabled(id, false/true)` pauses/resumes event callbacks (not `onClose` teardown); `mux.add` attaches live; `mux.detach(id)` drains active callbacks, runs `onClose`, and destroys the slot safely; `mux.list()` exposes per-slot `calls`, `errors`, `hasError`, and `lastErrorKind`.

---

## 4. Custom Policy Patterns

Because callbacks execute outside internal store locks, custom policies stay compact:

### Pattern A — Time-Bounded Background OS-Thread Flusher

1. In `onAttach(ctx, v)`: store `volId = v.id()` and start a worker thread waiting on a `Lock` + `Cond` (or sleep interval).
2. In `onWrite(ctx, v, ev)`: mark `dirty = true` under the flusher's lock.
3. In the worker loop: resolve `let vr = volumeById(volId); if vr.isOk: discard vr.value.flush(sync = true)` and alert on errors.
4. In `onClose(ctx, v)`: set `stopFlag = true`, signal `cond`, `joinThread(worker)` (the worker must exit by dropping its handle without calling `v.close()`), then call one final `v.flush(sync = true)`.

See `makeBgFlusher` in [tests/test_cow_hooks.nim](../tests/test_cow_hooks.nim) for a TSan-verified implementation.

### Pattern B — Single-Leader WAL Log Shipping

1. Mount at `priority = -10`, hooking both `onFlush` and `onSave`, and serialize outbound shipping under a small lock.
2. On `onFlush(ctx, v, ev)`: skip if `not ev.synced` or `ev.seqNo <= lastShippedSeq`; call `v.exportFramesEx(sinceSeq = lastShippedSeq, maxBytes = ...)` (uses an in-memory per-frame WAL offset index for O(newBytes) `pread` and captures `(bytes, lastSeq)` atomically under `vol.lock`). By default it exports only frames that `fsync` made durable, so a standby never holds a frame that a leader power loss can erase. Advance `lastShippedSeq = exp.value.lastSeq` only after the standby applies `exp.value.bytes`.
3. On `onSave(ctx, v, ev)` (when `ev.seqNo > lastShippedSeq`) or `cowSeqGap` (a compacted WAL, or a standby of another history): ship `let snap = v.exportSnapshotEx()` -> `follower.applySnapshot(snap.bytes)` -> advance `lastShippedSeq = snap.snapSeq`, then immediately call `exportFramesEx(sinceSeq = snap.snapSeq)` to ship any frames written concurrently during `save()`. `exportSnapshotEx` returns the image and its sequence atomically under `writeLock` (or `cowNotFound` before the first `save()`).
4. Copy exported bytes onto an async queue inside the hook so network RTT never stalls local writers.

### Pattern C — Durability Waiters (`VolumeWriteEvent.writtenFrameSeq` / `durableFrameSeq`)

```nim
let targetSeq =
  if ev.pendingOps == 0: ev.writtenFrameSeq       # already in a frame (syncOnWrite / flushNow)
  else: ev.writtenFrameSeq + 1'u64                # buffered; next flush writes it
```

`ev.durableFrameSeq` is the last frame that `fsync` made durable, so the write is durable once `durableFrameSeq >= targetSeq`. Wake waiters with `targetSeq <= ev.seqNo` in `onFlush` when `ev.synced == true` (or when `v.stats().durableFrameSeq >= targetSeq`); fail remaining waiters on `onCrash` (`targetSeq > recoveredSeq`) or `onClose`.

### Hard Rules for Custom Hooks

1. **No Nim GC heap references in cross-thread `ctx`:** allocate shared hook `ctx` via C `malloc`/`calloc`/`free` (`{.importc, header: "<stdlib.h>".}`) and use `std/atomics` or `std/locks` for shared counters/flags.
2. **Signatures:** every callback is `{.nimcall, gcsafe, raises: [].}`.
3. **Teardown:** worker threads joined inside `onClose` must exit by dropping their handle copy, never calling `close()`.
4. **No unguarded recursion or same-namespace `Collection` re-entry (depth limit `64`):** mutating the same raw `Volume` inside `onWrite` (or `SegmentStore` inside `onAppend`) won't deadlock, but an unguarded loop will recurse; per-thread re-entrant hook tracking (`MaxTlsHookStack`) is bounded to 64 nested active hook scopes. However, `VolumeHooks` callbacks triggered by a `Collection[T]` mutation (`put`, `putBatch`, `del`, `delBatch`, `rebuildIndex`) still run while that collection's non-reentrant per-namespace write lock is held — never invoke mutating `Collection` operations or `openCollection` on the **same** `(Volume, namespace)` from a `VolumeHooks` callback (raw `v.flush()`, `v.save()`, `v.exportFramesEx()`, and `v.stats()` remain safe).
5. **Cleanup on early abort:** if you construct a hook (`coalescedFlush()`, `mux.toHooks()`, `chain*Hooks()`) and abort before passing it to `open*` / `add`, call `destroy(h)`.

---

## 5. Operational Runbook

`nim-cow` is an embedded library (no standalone server or CLI daemon). Expose a small `admin inspect` / `admin verify` / `admin compact` command in your service binary using the library APIs directly:

- **Schema-free offline inspection (`cowInspectObject`):** when inspecting raw `Collection[T]` or `cowEncode` payloads without the original Nim object definition, iterate keys via `vol.openCursor()` and call `cowInspectObject(bytes)` to list every stored field name and raw value slice.
- **Secondary index verification (`Collection.verifyCollection`):** run `col.verifyCollection()` on a live or offline volume to verify the index catalog, decode every primary record, and confirm an exact 1:1 match with every secondary index entry (catching missing or orphan index rows). If drift is detected after external tampering, repair atomically with `col.rebuildAllIndexes()`.
- **`openVolume` refuses to start with `cowCorrupt` (mid-WAL bit-flip):**
  1. Copy the entire directory (`snapshot.cow`, `wal.cow`) to a forensic backup first.
  2. If a healthy standby replica exists, prefer reseeding from its `exportSnapshot()`.
  3. If this node is the sole copy and losing frames at/after the corrupted byte offset is acceptable, open once with `allowTruncateCorruptMidWal = true`, run `vol.save().get()`, verify invariants with `verifyCollection()`, and return to `allowTruncateCorruptMidWal = false`.
- **Disk full (`cowFull`) or poisoned writer (`cowIo` after failed `osSync` or rollback):**
  1. Free disk space.
  2. For a poisoned `Volume` WAL: call `vol.save().get()` (writes a fresh streaming `snapshot.cow` and resets `wal.cow`, clearing `walPoisoned` live) or reopen.
  3. For a poisoned `SegmentStore` segment: repair live with `s.iterRecords(segId, ...)` (if unsealed), reopen the store, or `dropSegment(segId)` if expendable.
- **`cowSchemaMismatch` on startup:** declared `Collection` indexes or `IndexDef.version` changed without `autoSyncIndexes = true`. Re-open with `autoSyncIndexes = true` for a crash-atomic shadow-generation index rebuild.
- **Hot backup without a service stop (`backupTo`):** in the service, call `vol.backupTo(path)`. It streams a CRC32-verified `CSNP` image of the live state through a 64 KiB buffer to a new temporary file `path & ".tmp." & <16 random hex digits>` (created with `O_EXCL` / `CREATE_NEW`, so it never writes through an existing name or link), syncs it, renames it, and syncs the directory. On an error it removes only that temporary file. It refuses a `path` that names a file of the volume through a symbolic link, a hard link or another letter case. Readers and writers continue. It never truncates or compacts `wal.cow`. If the volume holds unflushed writes, it first seals them in one WAL frame (as `flush()` does), so that the image matches a frame sequence. The return value is that sequence.
- **Restore a backup (`applySnapshotFromFile`):** call `vol.applySnapshotFromFile(path)` on a volume without unflushed writes. It verifies the header and the footer CRC32, loads the image through a 64 KiB buffer, and installs it with the same crash-atomic protocol as `applySnapshot` (the copy writes the verified CRC as its footer and returns `cowCorrupt` if the source changed after the check) (pass `allowRollback = true` for an older sequence). Then resume log shipping with `exportFramesEx(sinceSeq = <returned sequence>)`. To seed a new directory instead, copy the image to `<dir>/snapshot.cow`.
- **Scrub for bit-rot (`verify`):** `vol.verify()` checks the CRC32 of every live RAM block and streams `snapshot.cow` and `wal.cow`. `segs.verify()` streams every `.dat` record, `.idx` and `.meta` file. Neither changes a byte. Run them from an `admin verify` command or a timer. A `cowBitRot` or `cowCorrupt` result names the damaged file, and the copy that you restore from must pass `verify` too.
- **Inspecting a directory offline:** stop the writer, then open the directory with `readOnly = true` (`openVolume`, `openSegmentStore`). A read-only open changes no byte on disk: it does not create `.lock`, remove `*.tmp` files, finish a `.drop` or a `rollback.cow` install, or cut a torn tail. It recovers all of these in memory only, so it also works on a read-only mount or a `chmod a-w` copy. While the writer runs, use `backupTo` from the service instead.
- **Standby followers and `Collection[T]`:** a plain `openCollection` with a matching catalog never writes, so it is safe on a follower that receives `applyFrames`. Open follower collections with `readOnly = true` to also refuse writes and catalog creation. Orphan index generations are removed only with `autoSyncIndexes = true`, `rebuildAllIndexes`, or `col.cleanupOrphanGenerations()` on the leader.
