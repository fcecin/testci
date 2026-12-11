## Core tests for `nim-cow`: binary keys, POD handles, CoW patch/clone,
## MVCC snapshots, generation UAF protection, CAS, batches, and volatile->durable link.

import std/[strutils, typetraits, unittest]
import ../cow

type PodRecord = object
  magic: uint32
  seqNo: uint64
  score: int32

suite "nim-cow core: binary handles, CoW, snapshots, CAS, volatile promotion":
  test "BlockRef and SnapId are compact copyable binary POD structs":
    check:
      supportsCopyMem(BlockRef)
      sizeof(BlockRef) == 24
      supportsCopyMem(SnapId)
      sizeof(SnapId) == 16

  test "binary keys (uint64, [32, byte], embedded NULs) and POD putVal/readVal":
    let vol = openVolume().get()
    defer: vol.close()

    # 1) uint64 binary key (8 raw bytes)
    let h1 = vol.put(0x0102030405060708'u64, "inode-payload").get()
    check:
      vol.exists(0x0102030405060708'u64)
      vol.readString(h1).get() == "inode-payload"
      readString(h1).get() == "inode-payload" # handle-only lookup via volId!

    # 2) 32-byte raw hash key
    var hashKey: array[32, byte]
    for i in 0 ..< 32:
      hashKey[i] = byte(i * 7)
    let h2 = vol.put(cowKey(hashKey), @[byte(0), byte(255), byte(128)]).get()
    check vol.readBytes(h2).get() == @[byte(0), byte(255), byte(128)]

    # 3) Binary key with embedded NUL bytes
    let nulKey = "a\0b\0c"
    let h3 = vol.put(nulKey, "nul-safe").get()
    check vol.readString(vol.open(nulKey).get()).get() == "nul-safe"
    check h3 == vol.open(nulKey).get()

    # 4) Zero-copy sub-slice
    let sub = h1.slice(6, 13).get()
    check:
      vol.readString(sub).get() == "payload"
      h1.slice(10, 50).isErr
      h1.slice(-1, 2).isErr

    # 5) Typed POD putVal / readVal
    let rec = PodRecord(magic: 0xDEADBEEF'u32, seqNo: 999'u64, score: -42'i32)
    let hPod = vol.putVal(77'u64, rec).get()
    check:
      readVal[PodRecord](vol, hPod).get() == rec
      readVal[PodRecord](hPod).get() == rec

  test "Copy-on-Write patch mutates in-place when unshared and clones when shared":
    let vol = openVolume().get()
    defer: vol.close()

    let h0 = vol.put(1'u64, "aaaaaaaaaa").get()
    # Unshared -> patch mutates IN PLACE (zero allocation, same slot, bumped gen
    # so pre-patch handle h0 stays strictly immutable and fails with cowStaleHandle)!
    let h1 = vol.patch(1'u64, 2, cowBytes("BB")).get()
    check:
      h1.slot == h0.slot
      h1.gen == h0.gen + 1'u64
      vol.readBytes(h0).isErr
      vol.readBytes(h0).error.kind == cowStaleHandle
      vol.readString(h1).get() == "aaBBaaaaaa"
      vol.stats().inPlacePatches == 1
      vol.stats().cowCopies == 0

    # Take an MVCC snapshot -> block is now shared!
    let snap = vol.snapshot().get()
    let h2 = vol.patch(1'u64, 4, cowBytes("CCC")).get()
    check:
      h2.slot != h1.slot # Copy-on-Write allocated a new block!
      vol.stats().cowCopies == 1
      vol.readString(h2).get() == "aaBBCCCaaa"
      # Snapshot still sees the frozen pre-patch bytes!
      vol.readString(vol.openAt(snap, 1'u64).get()).get() == "aaBBaaaaaa"

    # Deleting key 1 keeps snapshot block alive until releaseSnapshot!
    check vol.del(1'u64).get() == true
    check:
      not vol.exists(1'u64)
      vol.readString(vol.openAt(snap, 1'u64).get()).get() == "aaBBaaaaaa"
      vol.stats().liveBlocks == 1

    # Releasing snapshot frees the last block and bumps gen so old handles fail!
    let snapH = vol.openAt(snap, 1'u64).get()
    check vol.releaseSnapshot(snap).isOk
    check:
      vol.stats().liveBlocks == 0
      vol.stats().liveBytes == 0'u64
      vol.readBytes(snapH).isErr
      "stale block handle" in $vol.readBytes(snapH).error

  test "O(1) reflink clone shares physical block until mutated":
    let vol = openVolume().get()
    defer: vol.close()

    let src = vol.put("orig", "0123456789").get()
    let cloned = vol.clone("orig", "copy").get()
    check:
      cloned.slot == src.slot
      vol.stats().liveKeys == 2
      vol.stats().liveBlocks == 1 # Physical block shared zero-copy!

    # Patching `copy` triggers CoW, leaving `orig` completely untouched!
    let patched = vol.patch("copy", 0, cowBytes("XXXX")).get()
    check:
      patched.slot != src.slot
      vol.stats().liveBlocks == 2
      vol.readString(vol.open("orig").get()).get() == "0123456789"
      vol.readString(vol.open("copy").get()).get() == "XXXX456789"

  test "volatile alloc() -> zero-copy link() promotion and release()":
    let vol = openVolume().get()
    defer: vol.close()

    # Volatile scratch block (never queued in WAL!)
    let s1 = vol.alloc("drop-me").get()
    let s2 = vol.alloc("promote-me").get()
    check:
      vol.stats().pinnedScratch == 2
      vol.stats().pendingOps == 0
      vol.readString(s1).get() == "drop-me"

    # Drop rejected scratch block -> immediately freed & stale!
    check vol.release(s1).isOk
    check:
      vol.stats().pinnedScratch == 1
      vol.readString(s1).isErr

    # Promote accepted scratch block into persistent KV map with ZERO RAM copy!
    let meta = vol.link(s2, 99'u64).get()
    check:
      meta.handle.slot == s2.slot
      meta.handle.gen == s2.gen
      vol.stats().pinnedScratch == 0
      vol.stats().pendingOps == 1
      vol.readString(vol.open(99'u64).get()).get() == "promote-me"

  test "optimistic CAS putIfVersion and atomic WriteBatch":
    let vol = openVolume().get()
    defer: vol.close()

    # Create-if-absent (expectedVersion = 0)
    let m1 = vol.putIfVersion(10'u64, 0'u64, cowBytes("v1")).get()
    check m1.version == 1'u64
    # Conflicting CAS fails cleanly!
    let bad = vol.putIfVersion(10'u64, 0'u64, cowBytes("v1-race"))
    check bad.isErr and "version conflict" in $bad.error
    # Matching CAS advances version!
    let m2 = vol.putIfVersion(10'u64, 1'u64, cowBytes("v2")).get()
    check m2.version == 2'u64

    var batch: WriteBatch
    batch.put("k1", "one")
    batch.put("k2", "two")
    batch.patch("k1", 0, cowBytes("O"))
    batch.del(10'u64)
    check vol.commit(batch, flushNow = true).isOk
    check:
      vol.readString(vol.open("k1").get()).get() == "One"
      vol.readString(vol.open("k2").get()).get() == "two"
      not vol.exists(10'u64)
      vol.stats().durableFrameSeq == 1'u64
      vol.stats().pendingOps == 0
