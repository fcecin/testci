# Durability Policies, Middleware & Operational Guide

Most embedded storage libraries force an awkward choice:

- **Either zero policy** (a single raw C callback pointer where the second library silently overwrites the first), **or**
- **Hundreds of hardcoded engine flags** baking background threads, compaction heuristics, and async runtimes into the core storage engine.

`nim-cow` separates **mechanism** from **policy** across three layers:

1. **Deterministic storage actuators (`Volume`, `SegmentStore`):** zero hidden threads, zero async runtime dependencies, zero random in-place 4 KB page rewrites on disk.
2. **Off-GC Layer 0 bus (`VolumeHooks`, `SegmentHooks`) + Layer 1 multiplexer (`VolumeMux`, `SegmentMux`):** priority-ordered, LIFO-draining, fault-isolated, hot-pluggable, zero Nim GC heap ownership.
3. **Zero-thread built-in startup policies:** declare your durability, compaction, and disk-budget contract **once at open**, without scattering `flush()` calls across business logic — while explicitly documenting every locking boundary, RAM peak, and failure mode.

---

## 1. Choose Your Contract (The 4 Profiles)

> **Important default warning:** `openVolume(dir = path)` with no `hooks` defaults to **`manualFlush()`** (explicit transactions). On a disk-backed volume, if you omit `hooks` and never call `flush()` / `commit(flushNow = true)` / `save()`, `vol.close()` (`flushFirst = false`) drops uncommitted writes. Always choose a durability profile explicitly for disk volumes.

| Profile | Startup config | Crash loss window (`SIGKILL` / power cut) | RAM/disk consistency on `ENOSPC`/`EIO` | Best fit |
| --- | --- | --- | --- | --- |
| **1. Explicit ACID / Deterministic** *(default)* | `openVolume(dir = path, hooks = manualFlush())` | **Zero** per `commit(batch, flushNow = true)` / `col.put(..., flushNow = true)`; otherwise everything since last `flush()` / `save()`. | **Strict atomic rollback:** `commit(..., flushNow = true)` & `col.put(..., flushNow = true)` persist the WAL frame *before* mutating live RAM (zero RAM/disk split-brain). | Identity keys, TLS certs, auth/config tables, `nim-programs`, deterministic simulation (`crash()`) |
| **2. Write-Through Hook + Compaction** | `chainVolumeHooks(writeThrough(), walCompactor(4 shl 20, onError = myErr))` | **Zero** once `put`/`Collection` batch returns `ok()` (every op calls `fsync` under `vol.lock`; ~200 ops/s single-SSD ceiling, no group commit). | `onWrite` runs *after* RAM commit — failed `flush()` returns `CowError` while the op stays buffered in RAM + `pendingOps` until space frees or `crash()`/reopen discards it (see §2). | Low-rate single-key control tables that want automatic per-write `fsync` without changing caller code (prefer Profile 1 `flushNow = true` whenever strict RAM rollback on `ENOSPC` is required!) |
| **3. Count/Byte Coalesced + Compaction** | `chainVolumeHooks(coalescedFlush(maxOps = 64, maxBytes = 64 * 1024), walCompactor(4 shl 20, onError = myErr))` | **Count/byte-bounded only (NO wall-clock timer!):** up to `maxOps - 1` ops and `< maxBytes` on crash; **zero** on graceful `closeChecked().get()`. | Same `onWrite` post-RAM semantics; ops `1..N-1` already returned `ok()`, op `N` surfaces `ENOSPC`/`EIO`. | Continuous-traffic peer stores, batch pipelines, flash wear reduction (**pair with a periodic timer in §4** if low-rate/idle writes must flush within `T` ms!) |
| **4. Composed Production Pipeline** | `VolumeMux` / `SegmentMux` *(see §3)* | Configurable: strict, count/byte, or timer-driven background flush + WAL replication + bounded compaction/retention | Full priority ordering, LIFO close drain, `critical` isolation (including `onAttach`), central `onError`, live hot-plug | Replicated P2P nodes, bounded-disk cold archives, services with observability/alerting |

For **cold append-only archives (`SegmentStore`)**, pair the two zero-thread built-in policies:

```nim
let segMux = newSegmentMux(onError = mySegErrHandler)
discard segMux.add(syncOnRotate(syncOnClose = true), name = "sync-on-rotate", priority = 0).get()
discard segMux.add(
  retentionBudget(maxBytes = 10'u64 * 1024'u64 * 1024'u64 * 1024'u64),
  name = "retention-10gib",
  priority = 10,
).get()

let archive = openSegmentStore(dir = "data/archive", hooks = segMux.toHooks()).get()
# Rotate ascending segIds, sealing each closed segment so startup stays O(active segment)!
# ... archive.append(segId, payload, sync = false).get() ...
# On rotation: archive.sealIndex(prevSegId, emptyOrIndexBytes).get()
archive.closeChecked().get() # Non-discardable: surfaces any final syncSegment error!
```

| Cold Archive Policy | Crash loss window (`SIGKILL` / power cut) | Disk budget & startup semantics |
| --- | --- | --- |
| **`syncOnRotate(syncOnClose = true)`** | All rotated segments are `fsync`ed; **up to the current unsynced active segment** if power fails before rotation or `closeChecked()` (no wall-clock timer — call `s.syncSegment(activeSegId)` periodically if you need a time bound). Designed for single-writer ascending segment rotation. | Failed `syncSegment` on `EIO` stays in `dirtySegs` for retry on future rotations or `closeChecked()`. Calling `sealIndex` also clears `segId` from `dirtySegs`. |
| **`retentionBudget(maxBytes, syncDir = false)`** | Process-crash (`SIGKILL`) atomic via `.drop` markers when `syncDir = false`; pass **`syncDir = true`** if you require strict power-cut atomicity for `.drop` markers on sealed segments. | **Soft post-append cap:** runs *after* append and drops only segments with `id < ev.segId`, so peak disk usage can reach `maxBytes + activeSegmentSize`. `totalBytes()` tracks `.dat` + `.idx` (excluding `.meta` and `.lock`). |

> **Always seal rotated cold segments (`sealIndex`) for fast restarts!** On `openSegmentStore()`, every unsealed `.dat` file (lacking an `.idx` sidecar) is scanned sequentially from byte 0 to EOF with full CRC32 verification to repair torn tails. Seal every rotated segment once closed (calling `sealIndex(prevSegId, [])` even if you only query via `ZoneMap`) so restart only scans the single active segment instead of reading gigabytes of cold history.

> **Always pair `writeThrough()` or `coalescedFlush()` with `walCompactor(..., onError = ...)`** (or `autoCompactWalBytes` on `openVolume` — never both at once).
> - Note `walCompactor`'s default **`ratio = 2`**: compaction triggers when `walBytes >= max(maxWalBytes, liveBytes * ratio)` so a large live volume does not compact on tiny WAL growth (pass `ratio = 0` for a strict `maxWalBytes` ceiling).
> - Because `onFlush` returns `void`, `VolumeMux`'s central `onError` does **not** observe `walCompactor` failures — **always pass `onError`** in production so `ENOSPC`/`EIO` alerts your operator. On failure, `walCompactor` backs off until `wal.cow` grows by another `maxWalBytes` (or an explicit `save()` succeeds) to prevent `ENOSPC` retry storms.
>
> **Always call `closeChecked().get()` (not void `vol.close()` / `archive.close()`) on graceful shutdown** whenever using `coalescedFlush` or `syncOnRotate`: `close()` intentionally returns `void` for `defer:` error-exit cleanup and discards `onClose` errors, whereas `closeChecked()` is non-discardable and surfaces final `flush()`/`syncSegment()` failures explicitly.

---

## 2. Architecture, Locking & Failure-Mode Guarantees

### Why two stores (`Volume` + `SegmentStore`) instead of one in-place page engine?

1. **Hot working / control state (`Volume` + `Collection[T]`):**
   - Peer tables, routing tables, subscriptions, cursors, and configs (**compact working state: KB to tens of MB**) live in off-GC libc RAM behind a persistent CoW B-tree.
   - Reads issue zero disk syscalls; `snapshot()` is O(1) (~38 ns/pair) so snapshots freeze views instantaneously.
   - Disk persistence is strictly sequential append (`wal.cow`) + deduplicated atomic replace (`snapshot.cow.tmp` → `fsync` → `rename` → `fsyncDir` → `ftruncate` `wal.cow`).
2. **Cold immutable history (`SegmentStore` + `ZoneMap`):**
   - Multi-gigabyte message logs and blobs stay on disk in write-once `.dat` files + sealed `.idx` sidecars.
   - Closed segments are never mutated in place — zero dirty-page writeback storms, zero cache invalidation.
   - Reads use `pread()` riding the **OS kernel page cache** (avoiding `mmap` `SIGBUS`, 32-bit VA exhaustion, and Windows unmap-lock hazards). Retention is `dropSegment()` (`O(1)` file unlink), never `VACUUM`.

### Honest Scope Boundaries (When to Use SQLite / PostgreSQL Instead)

- **Why not SQLite WAL + flat files?** If you need ad-hoc SQL queries, mature standalone CLI tooling, multi-process shared access, group commit, or unblocked readers during multi-hundred-MB checkpoints, **use SQLite WAL or PostgreSQL**. Reach for `nim-cow` when you specifically want zero-C-dependency Nim off-GC cross-thread sharing (`BlockRef` / `Volume` across OS threads without `-d:useMalloc`), deterministic in-process `crash()` simulation (`nim-programs`), O(1) CoW `reflink`/snapshots, or append-only `SegmentStore` + `ZoneMap` cold archives without 4 KB in-place page rewrites.
- **Do NOT size `Volume` to hundreds of MB or multi-GB datasets:** `Volume` keeps its entire live arena in RAM (same durability class as Redis AOF+RDB / Prevayler / `logkv`) and **`save()` temporarily allocates ~2–3× live dataset size on the calling thread's Nim GC heap while holding `vol.lock`** (`openVolume` recovery transiently holds ~3–4× live size across raw files + decoded structs + new arena). Keep `Volume` sized to compact hot state (KB to tens of MB) so `save()` pauses stay within your latency SLA, and offload large or growing payloads to `SegmentStore`.
- **Single-process exclusive ownership:** `<dir>/.lock` enforces one active handle per directory.
- **Memory quota (`maxBytes`) & libc OOM behavior:** `maxBytes` strictly caps `BlockArena` payload bytes (`CowStats.liveBytes`); it does **not** cap persistent B-tree node pointers, `pendingOpBuf` before flush, or transient `save()` encoding buffers. If libc `malloc`/`calloc`/`realloc` ever returns `NULL` under OS/cgroup OOM, `nim-cow` raises `OutOfMemDefect` cleanly (never dereferencing `NULL`). Budget container cgroup RAM limits for `maxBytes + B-tree overhead + pendingOpBuf + ~3× save() peak`.

### Locking, Shutdown & Consistency Model (Exact Behavior, No Surprises)

1. **`vol.lock` during `flush()` and `save()`:**
   - `flush(sync = true)` holds `vol.lock` during WAL `write` + `fsync`, and `save()` holds `vol.lock` during snapshot serialization + `write` + `fsync` + `rename` + `fsyncDir` + WAL truncation.
   - **`VolumeCursor` key/handle iteration** (`seek`, `next`, `prev`, `key`, `handle`) runs **completely lock-free** over its pinned immutable CoW B-tree root.
   - **Dereferencing a `BlockRef`** (`readView`, `readBytes`, `Collection` value decode) acquires `vol.lock` briefly on entry (`pinReader`) and exit (`unpinReader` in `finally`), while the CRC32 check and user `visitor` body itself run concurrently outside `vol.lock`. Consequently, `put`, `lookup`, new `snapshot()`, and `readView` pin/unpin wait on `vol.lock` while a `flush()` or `save()` is executing.
2. **Shutdown drain (`csClosing` / `scsClosing`):**
   - As soon as `closeChecked()` or `close()` starts, the store transitions to `csClosing` / `scsClosing`: **all new mutating calls (`put`, `putIfVersion`, `patch`, `clone`, `del`, `delRange`, `commit`, `alloc`, `link`, `applyFrames`, `applySnapshot`, `append`) are immediately rejected with `cowClosed`**, while in-flight hook callbacks (reserved atomically under the store lock before lock release) finish first and `flush`, `save`, `exportFramesEx`, `syncSegment`, `sealIndex`, `dropSegment`, `writeMeta`, and reads remain available so `onClose` hooks can drain cleanly with zero silent write loss.
   - `flush(sync = true)` also tracks whether prior `flush(sync = false)` frames were ever `fsync`ed: calling `vol.flush(sync = true)` or `vol.closeChecked(flushFirst = true)` after an unsynced flush fsyncs `wal.cow` + directory even when `pendingOps == 0`.
   - Even with these guards, quiesce application writer threads before calling `closeChecked()` so in-flight callers don't observe expected `cowClosed` errors during shutdown.
3. **RAM vs Disk on `ENOSPC` / `EIO`:**
   - **`vol.commit(batch, flushNow = true)` and `col.put(..., flushNow = true)`** encode and persist the WAL frame **before** mutating live RAM — on `ENOSPC`/`EIO`, RAM is untouched (true atomic rollback, zero RAM/disk divergence).
   - **`onWrite` hooks (`writeThrough()`, `coalescedFlush()`)** fire *after* the mutation commits to live RAM. If `v.flush()` then fails with `ENOSPC`/`EIO`, `put()` returns `err(CowError)` while the mutation stays in live RAM + `pendingOps` (identical to calling `v.put()` then `v.flush()` manually). Free disk space and retry `v.flush()`, or call `v.crash()` / reopen to discard unflushed RAM state.
4. **Thread-local handles (`Collection[T]`, `VolumeCursor`):**
   - `Volume`, `SegmentStore`, `VolumeMux`, and `SegmentMux` are libc-backed off-GC handles safe to clone and share across OS threads even without `-d:useMalloc`.
   - **`Collection[T]` and `VolumeCursor` are Nim GC `ref` objects** (thread-local under `--mm:orc` / `--mm:arc`). Open one `Collection[T]` handle per worker thread on the same shared `Volume` (they share a libc-backed per-`(Volume, namespace)` write lock internally), and close each `VolumeCursor` on the thread that opened it.
5. **Schema evolution with `cow/codec`:**
   - `cow/codec` is a positional binary serializer with **zero field tags**. Adding, removing, or reordering fields in a persisted record type breaks decoding of existing data. For long-lived production schemas, pass a versioned custom `encode`/`decode` pair to `openCollection` (e.g. a 1-byte schema version prefix) or migrate under a new namespace.

### Measured Reference Numbers

Measured on Linux x86_64 (ext4 on NVMe, Nim 2.2.6, `nim c -d:release`, 8-byte `uint64` keys, 64-byte values):

| Operation | Measured latency / throughput | Notes |
| --- | --- | --- |
| 100k `put` (RAM buffered) | `36.1 ms` (**~361 ns/op**) | Includes persistent CoW B-tree update + pending WAL append |
| `snapshot()` + `releaseSnapshot()` (100k keys) | **~38 ns/pair** | O(1) root refcount increment/decrement |
| `flush(sync = true)` of 100k buffered ops (7.72 MiB) | `30.5 ms` | Single CRC32 WAL frame + `fsync` |
| `save()` of 100k keys (8.77 MiB snapshot) | `62.0 ms` | Holds `vol.lock` + ~2–3× transient GC heap peak; deduplicates blocks + atomic rename + WAL truncate |
| Reopen 100k snapshot (`openVolume`) | `64.8 ms` | Full CRC32 verification + arena/B-tree rebuild |
| Reopen 100k WAL-only (7.72 MiB) | `52.1 ms` (**~148 MiB/s**) | Sequential CRC32 frame verification + replay |
| 200 `put`s with `writeThrough()` (200 `fsync`s) | `1017 ms` (**~5.1 ms/op**) | Dominated by raw SSD `fsync` latency (~200 ops/s ceiling) |
| 200 `put`s with `coalescedFlush(maxOps = 64)` + `closeChecked()` (4 `fsync`s) | `20.9 ms` (**~0.10 ms/op**) | Amortized across 64-op batches |

### Failure-Mode Matrix

Verified under `LD_PRELOAD` syscall fault injection, `crash(corruptTail = true)`, ASan+LSan, and TSan *(note: kernel page-cache reordering / hardware power-cut suites such as `dm-flakey` or CrashMonkey have not yet been run; initial `createDir` best-effort syncs `parentDir(dir)`)*:

| Failure event | On-disk & in-RAM behavior | Recovery |
| --- | --- | --- |
| **`SIGKILL` / power cut mid-`wal.cow` append** | Partial EOF frame fails independent `headerCrc` or payload CRC32. | `openVolume` truncates only the torn tail via `ftruncate` + `fsync`; all earlier flushed frames survive. |
| **Mid-file disk bit-flip in `wal.cow`** | `headerCrc` distinguishes torn EOF from mid-file corruption (even on all-zero records). | Refused loudly with `cowCorrupt` (copy directory offline before considering `allowTruncateCorruptMidWal = true` salvage). |
| **Power cut mid-`save()`** | `snapshot.cow.tmp` is incomplete; prior `snapshot.cow` + `wal.cow` are untouched. | `openVolume` removes stale `.tmp` and replays cleanly. |
| **`ENOSPC` / `EIO` during `flush()` or `append()`** | Checked raw-FD write rolls back (`ftruncate`). | Healthy and retryable if rollback succeeds; if rollback itself hits `EIO`, writer is **poisoned** (`cowIo`) until `save()` (Volume) or reopen heals cleanly. |
| **`ENOSPC` / `EIO` during `walCompactor`** | Reports error to `onError` and backs off until `wal.cow` grows by another `maxWalBytes` (or `save()` succeeds). | Primary write/flush path stays healthy with zero retry storm; operator alerted to disk pressure. |
| **`EIO` during `syncOnRotate`** | Failed segment stays in `dirtySegs` (never forgotten on error). | Retried on subsequent rotations or `closeChecked()`. |
| **Concurrent `put`/`append` racing `closeChecked()`** | Rejected immediately with `cowClosed` once `csClosing`/`scsClosing` starts. | Zero silent write loss; `onClose` drains every previously accepted op cleanly. |
| **Silent RAM bit-flip (`verifyOnRead = true`)** | Block IEEE CRC32 verified outside lock during `readView` / `readBytes`. | Returns `cowBitRot` and increments `stats().bitRotDetected`. |
| **Caller drops last handle without `close()`** | `=destroy` runs `onClose` automatically when `closeState == csOpen`. | Worker threads join cleanly and `VolumeMux`/`SegmentMux` transition to closed (note: `=destroy` cannot return errors — call `closeChecked()` on graceful shutdown!). |

---

## 3. Composing Production Stacks (`VolumeMux` & `SegmentMux`)

When a node combines independent policies (replication + flushing + compaction + observability), mount them in `VolumeMux` or `SegmentMux`:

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
let peers = openCollection[PeerInfo](vol, "peers", peerIndexes, encode = encodeV1, decode = decodeV1).get()

peers.put(peerId, peerInfo).get()
# ...
vol.closeChecked().get()
```

Note on **`critical = false`**: non-critical observers are fault-isolated across **every** fallible phase (`Attach`, `Write`, `Append`, `Close`). If a non-critical observer's `onAttach` fails during `openVolume` / `openSegmentStore`, the error is sent to `onError`, that slot is cleanly detached and destroyed, and the store still opens with all remaining hooks active.

### Priority Ordering & Step-by-Step LIFO Teardown

```text
Attach / Event order (ascending priority):
  wal-shipper (-10)  ──▶  flusher (0)  ──▶  compactor (+10)  ──▶  metrics (+100)
     ▲                                          │
     └──── runs BEFORE compactor within the same onFlush dispatch!

Shutdown order on vol.closeChecked() (step-by-step LIFO pop):
  1. Pop & close metrics (+100)
  2. Pop & close compactor (+10)
  3. Pop & close flusher (0)  ──▶ flusher calls vol.flush()!
                                  └──▶ wal-shipper (-10) is STILL ACTIVE, receives onFlush,
                                       and ships the final frame to the replica!
  4. Pop & close wal-shipper (-10)
```

> **Compaction vs replication ordering caveat:** Do **not** enable `openVolume(autoCompactWalBytes = ...)` together with `walCompactor` or a `wal-shipper`. Mounting `wal-shipper` at `-10` and `walCompactor` at `+10` guarantees shipping runs before compaction **within a single `onFlush` dispatch**; under concurrent multi-thread `flush()` calls or a direct `vol.save()` with pending ops, compaction may still advance `walBaseSeq` ahead of an in-flight shipper. Every replication shipper **must** treat `cowSeqGap` from `exportFramesEx` as a normal catch-up signal and fall back to `exportSnapshot()` + `applySnapshot()`.

### Cold Archive Notes (`retentionBudget` + `syncOnRotate` + `ZoneMap`)

- **Segment rotation & sealing (`retentionBudget` + `syncOnRotate`):** `retentionBudget(maxBytes)` is a **soft post-append budget** (`totalBytes()` tracks `.dat` + `.idx`) that only drops segments strictly older than the appended segment (`id < ev.segId`). Rotate to a new ascending `segId` once `segmentDataBytes(segId)` reaches your target chunk size (e.g. 32 MiB) so peak usage stays within `maxBytes + activeSegmentSize`, and **call `sealIndex(prevSegId, ...)` on every rotated segment** (even with an empty index body if you only use `ZoneMap`) so `openSegmentStore()` does not linearly CRC-scan the entire cold archive on restart. Avoid writing concurrently to multiple active `segId`s under `retentionBudget` / `syncOnRotate`.
- **`ZoneMap` interaction:** Store-aware `pruneSegments(segs, maps, q)` automatically skips dropped segments (`segmentDataBytes(segId) == 0`). For long-lived archives, also hook `onDrop` to prune dropped `segId`s out of your persisted `ZoneMap` list so metadata doesn't accumulate dead Bloom filters.
- **Concurrent readers & locking in `SegmentStore`:** `SegmentStore.read()` holds `s.raw.lock` across `pread()` (serializing concurrent cold reads against appends/syncs) and validates `SegmentLoc.incarnation` (`cowStaleHandle` if a dropped segment ID was recreated). `dropSegment` immediately closes any cached read FD for that segment, so subsequent `read()` calls fail with `cowNotFound` unconditionally, whereas `iterRecords` opens its own private FD outside the read-FD LRU; keep retention headroom well above active reader windows.

### Runtime Operational Controls

Keeping the `VolumeMux` / `SegmentMux` handle gives you live controls while the store runs (dropping it after `open*` is equally safe — `toHooks()` retains the mux with zero refcount cycles):

- **Chunked bulk import:** Pause `shipId`, `flushId`, and `compId` (so replicas never receive unsynced frames mid-import), flush bounded chunks (`sync = false` still writes each chunk to `wal.cow` to keep `pendingOpBuf` well below 4 GiB — note that aborting mid-import after earlier chunk flushes leaves those chunks on disk unless you stage into a temporary namespace or snapshot first!), then re-enable `shipId` *before* calling `vol.save().get()` (so Pattern B's `onSave` hook triggers follower snapshot catch-up cleanly):
  ```nim
  discard mux.setEnabled(shipId, false)
  discard mux.setEnabled(flushId, false)
  discard mux.setEnabled(compId, false)
  for chunk in chunksOf(records, 4096):
    for r in chunk:
      peers.put(r.id, r).get()
    discard vol.flush(sync = false).get() # bounds pendingOpBuf (writes to wal.cow without fsync)
  discard mux.setEnabled(shipId, true)    # re-enable BEFORE save() so onSave triggers replica catch-up
  discard mux.setEnabled(flushId, true)
  discard mux.setEnabled(compId, true)
  discard vol.save().get()                # durable atomic snapshot of entire import
  ```
  *(Note: `setEnabled(id, false)` pauses event callbacks, not `onClose` lifecycle teardown, and **`mux.detach(flushId)` invokes `onClose`** — which flushes pending RAM ops if `flushOnClose = true`! If you want an abortable import that discards uncommitted RAM ops without flushing on abort, configure `coalescedFlush(..., flushOnClose = false)`, call `vol.crash()` to discard unflushed RAM writes before closing, or stage the import under a temporary namespace.)*
- **Live hot-plug / unplug:** `mux.add(tap, name = "debug-tap", critical = false)` attaches live; `mux.detach(tapId)` waits for concurrent callbacks on that slot to drain, invokes `onClose`, and destroys the slot safely.
- **Introspection:** `mux.list()` returns every mounted slot's `id`, `name`, `priority`, `enabled`, `critical`, `calls`, `errors`, **`hasError`**, and `lastErrorKind` (check `hasError` before reading `lastErrorKind`).
- **Multi-library nesting:** `subMux.toHooks()` returns a plain `VolumeHooks` / `SegmentHooks` and mounts inside an outer mux (direct self-nesting is rejected with `cowInvalidArg`).

---

## 4. Writing Custom Policies (Time-Bounded Flusher, WAL Replication, Watchdogs)

Because `Volume` and `SegmentStore` release internal locks before invoking hooks, custom policies take ~30 lines with zero core changes:

### Pattern A — Time-Bounded Background OS-Thread Flusher

To guarantee a wall-clock durability bound (e.g. *"lose at most 250 ms even when idle"*) without manual timer calls in business logic:

1. In `onAttach(ctx, v)`: store `volId = v.id()` and spawn a dedicated OS worker thread waiting on a `Lock` + `Cond` (or timed sleep interval).
2. In `onWrite(ctx, v, ev)`: signal `dirty = true` under the flusher's lock.
3. In the worker loop: wake on `dirty` / timer interval, resolve `let vr = volumeById(volId); if vr.isOk: discard vr.value.flush(sync = true)` (reporting any `CowError` to your alerting hook). Note that `flush(sync = true)` acquires `vol.lock` for the duration of the WAL write + `fsync`.
4. In `onClose(ctx, v)`: set `stopFlag = true`, signal `cond`, `joinThread(worker)` (the worker must exit by dropping its handle without calling `v.close()`!), and run one final `v.flush(sync = true)`.

See `makeBgFlusher` in [tests/test_cow_hooks.nim](../tests/test_cow_hooks.nim) for a complete ASan+TSan-verified reference implementation.

### Pattern B — Continuous WAL Replication / Off-Box Backup

1. Mount at `priority = -10` (before `walCompactor` at `+10`), hooking **both `onFlush` and `onSave`**, and serialize shipping under a small lock (since concurrent `flush()` calls may deliver callbacks outside `vol.lock`).
2. On `onFlush(ctx, v, ev)`: skip if `not ev.synced` (unless replicating async/unsynced intentionally) or `ev.seqNo <= lastShippedSeq`; call **`let exp = v.exportFramesEx(sinceSeq = lastShippedSeq)`**.
   - `exportFramesEx` uses an in-memory per-frame WAL offset index (`O(newBytes)` via `pread`, never rescanning `wal.cow` from byte 0) and returns **`(bytes, lastSeq)` atomically captured under `vol.lock`**.
   - Advance `lastShippedSeq = exp.value.lastSeq` (never `v.stats().durableFrameSeq`!) only after the follower applies `exp.value.bytes` cleanly.
3. On `onSave(ctx, v, ev)` (when `ev.seqNo > lastShippedSeq`) **or whenever `exportFramesEx` returns `cowSeqGap`**:
   - Call `let snap = v.exportSnapshot().get()`, apply `let snapSeq = follower.applySnapshot(snap).get()`, update `lastShippedSeq = snapSeq`, and **immediately re-call `v.exportFramesEx(sinceSeq = snapSeq)`** to ship any WAL frames committed *after* the snapshot so no trailing frames sit stranded until the next write.
4. For remote/network replicas, copy exported bytes into an async queue inside the hook (so network RTT never stalls local writers).

### Pattern C — `VolumeWriteEvent.durableFrameSeq` & Waiter Coordination

Every `VolumeWriteEvent` carries `durableFrameSeq`, `pendingOps`, `pendingBytes`, `walBytes`, `snapshotBytes`, `liveBytes`, `maxBytes`, and `liveSnapshots`:

- Compute the exact target frame sequence for a write:
  ```nim
  let targetSeq =
    if ev.pendingOps == 0: ev.durableFrameSeq       # already flushed by commit(flushNow = true)
    else: ev.durableFrameSeq + 1'u64                # buffered in pendingOps; next flush commits it
  ```
- In `onFlush(ctx, v, ev)`: wake durability waiters with `targetSeq <= ev.seqNo` **only when `ev.synced == true`**.
- In `onCrash(ctx, v, recoveredSeq)` and `onClose(ctx, v)`: wake and fail any remaining waiters whose `targetSeq > recoveredSeq` (or still waiting at close) so waiters never hang indefinitely.

### The 5 Hard Rules for Custom Hooks

1. **No Nim GC `ref` / `string` / `seq` inside shared `ctx` across OS threads:** allocate cross-thread hook `ctx` with standard C `malloc`/`calloc`/`free` (`{.importc, header: "<stdlib.h>".}` — do not import internal `cow/private/*` modules) so the hook stays safe under `--mm:orc`/`--mm:arc` even without `-d:useMalloc`.
2. **Every callback must be `{.nimcall, gcsafe, raises: [].}`:** return `CowError` via `Result` on `onAttach`, `onWrite`, `onAppend`, and `onClose`.
3. **Never call `v.close()` / `s.close()` from a worker thread joined inside `onClose`:** workers exit by dropping their handle copy; the closing thread owns `close()`.
4. **Guard against self-recursion:** callbacks run outside internal locks, so mutating the same store inside `onWrite`/`onAppend` won't deadlock, but an unguarded write will recurse infinitely.
5. **Dispose unconsumed hooks on early abort:** `openVolume`, `openSegmentStore`, `mux.add`, and `chain*Hooks` take ownership immediately (calling `onDestroy` even on failure). If you allocate a hook (`coalescedFlush()`, `mux.toHooks()`, `chain*Hooks()`) and abort *before* passing it to `open*`/`add`, call `destroy(h)` to free its context cleanly.

---

## 5. 3 AM Operational Runbook

`nim-cow` is an embedded storage library (no standalone CLI ships in the package yet). Before deploying to production, wire a tiny `admin inspect` / `admin compact` subcommand into your service binary (`openVolume` + `openCursor` / `exportSnapshot` / `listSegments` + `iterRecords`) and follow these incident steps:

- **`openVolume` refuses to start with `cowCorrupt` (mid-WAL bit-flip):**
  1. **Stop and copy the entire volume directory** (`snapshot.cow`, `wal.cow`) to a forensic backup before touching anything.
  2. If you run a healthy replica (Pattern B), prefer promoting the replica or reseeding from its `exportSnapshot()`.
  3. Only if this node is the sole copy and losing frames at/after the corrupted byte offset is acceptable, open once with `allowTruncateCorruptMidWal = true` to salvage every verified prefix frame, immediately run `vol.save().get()`, verify application invariants, and resume normal startup (`allowTruncateCorruptMidWal = false`).
- **Disk full (`ENOSPC` / `cowFull`) or poisoned WAL/segment writer (`cowIo`):**
  1. Free disk space (and check `walCompactor`'s `onError` alerts or `retentionBudget` segment rotation).
  2. For a **poisoned `Volume` WAL** (rare — happens only if `ftruncate` rollback itself failed after a disk error): once space is available, call **`vol.save().get()`** (writes a fresh `snapshot.cow` and truncates `wal.cow`, clearing `walPoisoned` live) or restart/reopen the volume. Note that `save()` can even recover a `Volume` whose `pendingOpBuf` grew past the 4 GiB single-WAL-frame limit.
  3. For a **poisoned `SegmentStore` segment**: reopen the store (runs `iterRecords` tail repair) or `dropSegment(segId)` if that segment is expendable.
- **`cowSchemaMismatch` or `cowCodec` on startup:**
  - `cowSchemaMismatch`: a deployed `Collection` added/removed an index or bumped `IndexDef.version` without `autoSyncIndexes = true`. Re-run with `autoSyncIndexes = true` (crash-atomic shadow-generation rebuild) after verifying your schema change.
  - `cowCodec`: record wire format changed without a versioned custom codec. Restore the previous binary or run a dedicated migration tool reading with the old decoder and writing with the new versioned encoder.
- **Inspecting a live directory offline:** `<dir>/.lock` is exclusive. Stop the service — or copy `<dir>` excluding `.lock` (after a clean `save()` / quiescent window) — before pointing an offline inspection subcommand at it.
