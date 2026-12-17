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
    check vol.readString(vol.lookup(nulKey).get()).get() == "nul-safe"
    check h3 == vol.lookup(nulKey).get()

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
      vol.readString(vol.lookupAt(snap, 1'u64).get()).get() == "aaBBaaaaaa"

    # Deleting key 1 keeps snapshot block alive until releaseSnapshot!
    check vol.del(1'u64).get() == true
    check:
      not vol.exists(1'u64)
      vol.readString(vol.lookupAt(snap, 1'u64).get()).get() == "aaBBaaaaaa"
      vol.stats().liveBlocks == 1

    # Releasing snapshot frees the last block and bumps gen so old handles fail!
    let snapH = vol.lookupAt(snap, 1'u64).get()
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
      vol.readString(vol.lookup("orig").get()).get() == "0123456789"
      vol.readString(vol.lookup("copy").get()).get() == "XXXX456789"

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
      vol.readString(vol.lookup(99'u64).get()).get() == "promote-me"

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
      vol.readString(vol.lookup("k1").get()).get() == "One"
      vol.readString(vol.lookup("k2").get()).get() == "two"
      not vol.exists(10'u64)
      vol.stats().durableFrameSeq == 1'u64
      vol.stats().pendingOps == 0

  test "direct atomic key reads (readString, readBytes, readVal) and lookup":
    type PointPod = object
      x, y: int32
    let vol = openVolume().get()
    defer: vol.close()

    let hEggs = vol.put("eggs", "6").get()
    let hNum = vol.put(42'u64, "forty-two").get()
    discard vol.putVal("pt", PointPod(x: 3, y: 7)).get()
    discard vol.putVal(7'u64, PointPod(x: -1, y: 9)).get()

    check:
      vol.lookup("eggs").get() == hEggs
      vol.lookup(42'u64).get() == hNum
      vol.readString("eggs").get() == "6"
      vol.readString(42'u64).get() == "forty-two"
      vol.readBytes("eggs").get() == cowBytes("6")
      vol.readBytes(42'u64).get() == cowBytes("forty-two")
      readVal[PointPod](vol, "pt").get() == PointPod(x: 3, y: 7)
      readVal[PointPod](vol, 7'u64).get() == PointPod(x: -1, y: 9)
      vol.readString("missing").error.kind == cowNotFound
      vol.readBytes(999'u64).error.kind == cowNotFound
      readVal[PointPod](vol, "eggs").error.kind == cowCodec

    check vol.injectBitRot(hEggs).isOk
    check vol.readString("eggs").error.kind == cowBitRot
    check vol.readBytes("eggs").error.kind == cowBitRot

  test "serializable OCC VolumeTx: write-skew prevention, delete+recreate ABA detection, RYOW, and transact":
    let vol = openVolume().get()
    defer: vol.close()

    discard vol.putVal("acct/a", 100'i64).get()
    discard vol.putVal("acct/b", 100'i64).get()
    discard vol.put("doc", "hello world").get()

    # 1. Write-skew prevention: tx1 and tx2 both read (a, b); tx1 writes a, tx2 writes b.
    let tx1 = vol.beginTx().get()
    let tx2 = vol.beginTx().get()
    check readVal[int64](tx1, "acct/a").get() == 100'i64
    check readVal[int64](tx1, "acct/b").get() == 100'i64
    check readVal[int64](tx2, "acct/a").get() == 100'i64
    check readVal[int64](tx2, "acct/b").get() == 100'i64
    tx1.putVal("acct/a", 0'i64)
    tx2.putVal("acct/b", 0'i64)
    check tx1.commit().isOk
    let r2 = tx2.commit()
    check r2.isErr and r2.error.kind == cowVersionMismatch
    check readVal[int64](vol, "acct/a").get() == 0'i64
    check readVal[int64](vol, "acct/b").get() == 100'i64
    check vol.stats().liveSnapshots == 0

    # 2. Delete + recreate ABA detection (version resets to 1, but slot/gen differs!):
    discard vol.put("aba", "v1").get()
    let txAba = vol.beginTx().get()
    check txAba.readString("aba").get() == "v1"
    check vol.del("aba").get() == true
    discard vol.put("aba", "v1-recreated").get()
    txAba.put("aba", "stale-write")
    let rAba = txAba.commit()
    check rAba.isErr and rAba.error.kind == cowVersionMismatch
    check vol.readString("aba").get() == "v1-recreated"

    # 3. Read-your-own-writes: put, patch, clone, del, delRange, put-after-delRange
    let tx3 = vol.beginTx().get()
    tx3.put("r/1", "one")
    tx3.put("r/2", "two")
    check tx3.readString("r/1").get() == "one"
    check tx3.patch("doc", 6, "nim!!").isOk
    check tx3.readString("doc").get() == "hello nim!!"
    check tx3.clone("doc", "doc_copy").isOk
    check tx3.readString("doc_copy").get() == "hello nim!!"
    tx3.delPrefix("r/")
    check tx3.exists("r/1").get() == false
    tx3.put("r/1", "reborn")
    check tx3.exists("r/1").get() == true
    check tx3.readString("r/1").get() == "reborn"
    check tx3.commit(flushNow = true).isOk
    check vol.readString("doc").get() == "hello nim!!"
    check vol.readString("doc_copy").get() == "hello nim!!"
    check vol.readString("r/1").get() == "reborn"
    check not vol.exists("r/2")
    check vol.stats().pendingOps == 0
    check vol.stats().liveSnapshots == 0

    # 4. transact() retries cleanly when a concurrent write conflicts on attempt 1
    var attempts = 0
    let tr = vol.transact(
      proc(tx: VolumeTx): Result[void, CowError] {.gcsafe, raises: [].} =
        inc attempts
        let cur = readVal[int64](tx, "acct/b")
        if cur.isErr:
          return err(cur.error)
        if attempts == 1:
          # Simulate concurrent conflict before first commit
          discard vol.putVal("acct/b", cur.value + 5'i64)
        tx.putVal("acct/b", cur.value + 10'i64)
        ok(),
      maxRetries = 4,
    )
    check tr.isOk
    check attempts == 2
    check readVal[int64](vol, "acct/b").get() == 115'i64
    check vol.stats().liveSnapshots == 0

  test "slicing-by-8 CRC32 matches 1-byte IEEE 802.3 reference across all lengths, alignments, and chunk splits":
    proc refCrc32(data: openArray[byte]): uint32 =
      var c = 0xFFFFFFFF'u32
      for b in data:
        c = c xor uint32(b)
        for _ in 0 ..< 8:
          if (c and 1'u32) != 0'u32:
            c = 0xEDB88320'u32 xor (c shr 1)
          else:
            c = c shr 1
      not c

    # Standard IEEE 802.3 check vector ("123456789" -> 0xCBF43926)
    let stdVec = cowBytes("123456789")
    check crc32(stdVec) == 0xCBF43926'u32
    check crc32(stdVec) == refCrc32(stdVec)

    # All lengths 0..65 and unaligned start offsets 0..7
    var buf = newSeq[byte](128)
    for i in 0 ..< buf.len:
      buf[i] = byte((i * 73 + 19) and 0xFF)
    for n in 0 .. 65:
      for off in 0 .. 7:
        if n == 0:
          var empty: array[0, byte]
          check crc32(empty) == refCrc32(empty)
        else:
          let got = crc32(buf.toOpenArray(off, off + n - 1))
          let exp = refCrc32(buf.toOpenArray(off, off + n - 1))
          check got == exp

    # 8 KiB buffer + arbitrary multi-chunk streaming splits
    var big = newSeq[byte](8192)
    for i in 0 ..< big.len:
      big[i] = byte((i * 131 + (i shr 5) + 7) and 0xFF)
    let bigExpected = refCrc32(big)
    check crc32(big) == bigExpected
    for split in [1, 3, 7, 8, 9, 15, 16, 17, 63, 64, 1000, 4095, 4096]:
      var acc = 0xFFFFFFFF'u32
      acc = crc32Update(acc, big.toOpenArray(0, split - 1))
      acc = crc32Update(acc, big.toOpenArray(split, big.len - 1))
      check (not acc) == bigExpected
