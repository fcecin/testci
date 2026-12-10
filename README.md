# nim-cow

```
       ^__^
       (oo)\_______
       (__)\       )\/\
           ||----w |
           ||     ||
```

**Single-level Copy-on-Write persistent shared memory for Nim.**

Instead of fighting move semantics or sharing raw mutable `ref` pointers across subsystems and OS threads, `nim-cow` gives you one radical, bureaucratic OS primitive — a **Copy-on-Write persistent `Volume`** inspired by ZFS/APFS, `/dev/shm`, and [logkv](https://github.com/fcecin/logkv):

- **Binary by construction:** keys are raw byte sequences (`uint64`, fixed `[N, byte]` hashes, arbitrary binary, or strings); handles are fixed-size copyable POD structs (`BlockRef` = 20 bytes, `SnapId` = 16 bytes — `supportsCopyMem == true`).
- **Zero-copy shared memory across subsystems & OS threads:** physical block bytes live once in `allocShared` memory, never on a thread-local GC heap. Unlocked `readView` pins the block while reading at memory speed, and stale/freed handles fail cleanly on generation mismatch (`gen`) instead of ever UAF-crashing.
- **True Copy-on-Write + MVCC snapshots:**
  - `clone(src, dst)` is O(1) zero-copy (`reflink`).
  - `patch(key, offset, delta)` mutates in place if unshared, or clones on write if any snapshot, clone, or concurrent reader holds the block.
  - `snapshot()` freezes the entire key-value tree in O(1).
- **Zero-copy volatile → durable promotion:** `alloc(bytes)` creates a volatile CoW block (never touches the WAL), pass its 20-byte `BlockRef` across tasks/threads, then `link(h, key)` + `flush()` promotes the *exact same* physical block into durable storage.
- **`logkv`-style durability, replication & time-travel:** atomic IEEE CRC32-framed WAL (`flush`), atomic compacted snapshots (`save`), clean garbage-tail recovery on disk (`dir = "data"`) or RAM (`dir = ""`), plus `exportFrames` / `applyFrames(stopAtSeq)`.
- **Zero-SQL querying, indexing & cold segment pruning:**
  - `cow/keyenc`: order-preserving binary tuple encoding (`int64`, `uint64`, `float64`, ascending/descending escaped byte strings) so composite keys sort natively in `BTree` / `Volume`.
  - `VolumeCursor` & `BTreeCursor`: O(log N) seekable, bidirectional, lock-free-during-iteration MVCC snapshot cursors (`openCursor`, `openPrefixCursor`, `openBetweenCursor`, `eachRange`, `scanRangeAt`, `scanBetween`).
  - `cow/codec`: zero-dependency portable little-endian binary serializer (`cowEncode[T]` / `cowDecode[T]`) for share-nothing Nim value types (structs, tuples, enums, sets, strings, arrays, seqs, distinct types).
  - `cow/index`: atomic secondary-index `Collection[T]` (zero-boilerplate `openCollection[T](vol, ns, indexes)` via `cow/codec`, or custom encode/decode; single, sparse, composite, and multi-value/tag indexes updated in one crash-safe `WriteBatch`, online `rebuildIndex`, and O(min * log max) ZigZag / leapfrog multi-index `intersect`).
  - `cow/segments` + `cow/zonemap`: append-only cold blob segments with O(1) drop, bounded FDs, per-segment min/max zone maps + Bloom filters (`saveZoneMaps`, `loadZoneMaps`, `pruneSegments`).
- **Built-in deterministic fault injection:** `crash(corruptTail = true)`, `injectBitRot(h)` caught by per-block CRC32, `maxBytes` (`ENOSPC`) quotas, and exact `CowStats` leak accounting.

## Quickstart

```nim
import cow

let vol = openVolume(dir = "data").get()
defer: vol.close()

# Binary integer key (8 raw bytes, zero UTF-8 formatting)
let h1 = vol.put(42'u64, "hello persistent cow").get()
discard vol.flush() # Seals into an atomic CRC32 WAL frame

# O(1) MVCC snapshot + CoW patch
let snap = vol.snapshot().get()
let h2 = vol.patch(42'u64, 6, toBytes("IMMUTABLE ")).get()

echo vol.readString(vol.openAt(snap, 42'u64).get()).get() # "hello persistent cow"
echo vol.readString(h2).get()                              # "hello IMMUTABLE  cow"

discard vol.releaseSnapshot(snap)
discard vol.save() # Compacts snapshot + truncates WAL
```

## Dependencies

Pure Nim (`std` + `results`). Zero async runtime or framework lock-in.

## Running Tests

```bash
nimble test
```
