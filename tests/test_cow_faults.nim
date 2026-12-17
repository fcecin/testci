## Fault-injection & deterministic fuzzing tests for `nim-cow`:
## crash() dropping unflushed writes + torn tails, bit-rot CRC32 detection,
## ENOSPC quota enforcement, and 50-seed shadow-model fuzzing.

import std/[os, strutils, tables, unittest]
import ../cow

type MiniRng = object
  state: uint64

func nextU64(r: var MiniRng): uint64 =
  r.state += 0x9E3779B97F4A7C15'u64
  var z = r.state
  z = (z xor (z shr 30)) * 0xBF58476D1CE4E5B9'u64
  z = (z xor (z shr 27)) * 0x94D049BB133111EB'u64
  z xor (z shr 31)

func nextInt(r: var MiniRng, hi: int): int =
  int(r.nextU64() mod uint64(hi))

suite "nim-cow deterministic fault injection (crash, bit-rot, ENOSPC, chaos fuzz)":
  test "crash() drops unflushed ops & volatile scratch, truncates torn tail, invalidates pre-crash handles":
    let vol = openVolume().get()
    defer: vol.close()

    let hDurable = vol.put(1'u64, "safe").get()
    check vol.flush().get() == 1'u64

    # Unflushed overwrite + volatile scratch + RAM snapshot
    discard vol.put(1'u64, "unflushed-overwrite").get()
    discard vol.put(2'u64, "unflushed-new").get()
    let scratch = vol.alloc("ephemeral-buf").get()
    let snap = vol.snapshot().get()

    let rec = vol.crash(corruptTail = true).get()
    check:
      rec.recoveredSeq == 1'u64
      rec.truncatedTail == true
      vol.stats().crashesSimulated == 1'u64
      vol.stats().pendingOps == 0
      vol.stats().pinnedScratch == 0
      vol.stats().liveSnapshots == 0
      # Pre-crash handles MUST fail cleanly as stale!
      vol.readString(hDurable).isErr
      vol.readString(scratch).isErr
      vol.lookupAt(snap, 1'u64).isErr
      # Durable state recovered intact!
      vol.readString(vol.lookup(1'u64).get()).get() == "safe"
      not vol.exists(2'u64)

  test "injectBitRot is caught immediately on readView/readBytes by per-block IEEE CRC32":
    let vol = openVolume(verifyOnRead = true).get()
    defer: vol.close()

    let h = vol.put("critical", "integrity-checked-payload").get()
    check vol.readString(h).get() == "integrity-checked-payload"

    check vol.injectBitRot(h).isOk
    let corrupted = vol.readString(h)
    check:
      corrupted.isErr
      "bit-rot" in $corrupted.error
      vol.stats().bitRotDetected == 1'u64

  test "compaction refuses to certify bit rot and keeps the good WAL":
    for payload in ["hello", ""]:
      let vol = openVolume().get()
      defer: vol.close()
      let h = vol.put("k", payload).get()
      discard vol.clone("k", "alias").get()
      discard vol.flush().get()
      let wal = vol.exportFrames().get()
      vol.injectBitRot(h).get()

      let saved = vol.save()
      check:
        saved.isErr and saved.error.kind == cowBitRot
        vol.stats().bitRotDetected == 1
        vol.exportSnapshot().get().len == 0
        vol.exportFrames().get(@[]) == wal
      discard vol.crash().get()
      check vol.readString("alias").get() == payload

  test "link rejects damaged scratch bytes before replacing a key or writing the WAL":
    let vol = openVolume().get()
    defer: vol.close()
    discard vol.put("k", "original").get()
    discard vol.flush().get()
    let h = vol.alloc("hello").get()
    vol.injectBitRot(h).get()
    let linked = vol.link(h, "k")
    check:
      linked.isErr and linked.error.kind == cowBitRot
      vol.stats().bitRotDetected == 1
      vol.stats().pendingOps == 0
      vol.stats().pinnedScratch == 1
      vol.release(h).isOk
    discard vol.flush().get()
    discard vol.crash().get()
    check vol.readString("k").get() == "original"

  test "link checks empty and already linked blocks even when read checks are off":
    for trackWal in [true, false]:
      let vol = openVolume(verifyOnRead = false, trackWal = trackWal).get()
      defer: vol.close()
      let dst = vol.put("dest", "good").get()
      let live = vol.put("source", "hello").get()
      let scratch = vol.alloc("").get()
      let before = vol.stats()
      for h in [scratch, live]:
        vol.injectBitRot(h).get()
        let linked = vol.link(h, "dest")
        check:
          linked.isErr and linked.error.kind == cowBitRot
          vol.lookup("dest").get() == dst
          vol.stats().pendingOps == before.pendingOps
          vol.stats().pendingBytes == before.pendingBytes
          vol.stats().pinnedScratch == 1
      check vol.stats().bitRotDetected == 2
      vol.release(scratch).get()
      discard vol.del("source").get()
      check vol.stats().liveBlocks == 1

  test "patch rejects a damaged base before in-place and copy-on-write updates":
    for shared in [false, true]:
      let vol = openVolume(verifyOnRead = false).get()
      defer: vol.close()
      let h = vol.put("k", "hello").get()
      if shared:
        discard vol.clone("k", "alias").get()
      discard vol.flush().get()
      let meta = vol.stat("k").get()
      vol.injectBitRot(h).get()
      let patched = vol.patch("k", 4, "!")
      check:
        patched.isErr and patched.error.kind == cowBitRot
        vol.stat("k").get() == meta
        vol.stats().pendingOps == 0
        vol.stats().bitRotDetected == 1
        vol.stats().inPlacePatches == 0
        vol.stats().cowCopies == 0
      discard vol.crash().get()
      check vol.readString("k").get() == "hello"

  test "batch validates patch sources through clones before any write or flush":
    for flushNow in [false, true]:
      let vol = openVolume().get()
      defer: vol.close()
      let h = vol.put("k", "hello").get()
      vol.injectBitRot(h).get()
      var batch: WriteBatch
      batch.put("first", "uncommitted")
      batch.clone("k", "alias")
      batch.put("k", "replacement")
      batch.patch("alias", 4, cowBytes("!"))
      let committed = vol.commit(batch, flushNow = flushNow)
      check:
        committed.isErr and committed.error.kind == cowBitRot
        not vol.exists("first")
        not vol.exists("alias")
        vol.lookup("k").get() == h
        vol.stats().bitRotDetected == 1
        vol.stats().pendingOps == 1
        vol.stats().walBytes == 0

      # Earlier writes and deletions in the batch can remove the bad base.
      var repair: WriteBatch
      repair.clone("k", "alias")
      repair.delPrefix("a")
      repair.patch("alias", 0, cowBytes("new"))
      repair.put("k", "hello")
      repair.patch("k", 4, cowBytes("!"))
      vol.commit(repair, flushNow = true).get()
      check vol.readString("k").get() == "hell!"
      check vol.readString("alias").get() == "new"

  test "replication checks damaged patch bases before persisting the first frame":
    let leader = openVolume().get()
    let follower = openVolume().get()
    defer:
      leader.close()
      follower.close()
    discard leader.put("k", "hello").get()
    discard leader.flush().get()
    let first = leader.exportFrames().get()
    discard follower.applyFrames(first).get()
    follower.injectBitRot(follower.lookup("k").get()).get()
    discard leader.clone("k", "alias").get()
    discard leader.flush().get()
    discard leader.patch("alias", 4, "!").get()
    discard leader.flush().get()
    let tail = leader.exportFrames(1).get()
    let applied = follower.applyFrames(tail)
    check:
      applied.isErr and applied.error.kind == cowBitRot
      not follower.exists("alias")
      follower.stats().bitRotDetected == 1
      follower.exportFrames().get() == first
    discard follower.crash().get()
    check follower.applyFrames(tail).get() == 2
    check follower.readString("alias").get() == "hell!"

  test "maxBytes enforces ENOSPC without corrupting live state or leaking partial batches":
    let vol = openVolume(maxBytes = 32'u64).get()
    defer: vol.close()

    discard vol.put("a", "0123456789012345").get() # 16 bytes
    let tooBig = vol.put("b", "012345678901234567890") # 21 bytes -> 37 > 32
    check:
      tooBig.isErr
      "ENOSPC" in $tooBig.error
      not vol.exists("b")
      vol.stats().liveBytes == 16'u64

    # Atomic batch exceeding quota leaves nothing applied!
    var batch: WriteBatch
    batch.put("b", "1234567890") # 10 bytes
    batch.put("c", "1234567890") # 10 bytes -> 16 + 20 = 36 > 32
    let bRes = vol.commit(batch)
    check:
      bRes.isErr
      "ENOSPC" in $bRes.error
      not vol.exists("b")
      not vol.exists("c")

  test "batch and replication quotas follow peak live bytes across operations":
    let vol = openVolume(maxBytes = 5).get()
    let follower = openVolume(maxBytes = 5).get()
    defer:
      vol.close()
      follower.close()
    discard vol.put("k", "hello").get()
    discard vol.flush().get()
    var batch: WriteBatch
    batch.clone("k", "alias")
    batch.del("k")
    batch.patch("alias", 4, cowBytes("!"))
    batch.patch("alias", 0, cowBytes("H"))
    check vol.commit(batch, flushNow = true).isOk
    check vol.readString("alias").get("") == "Hell!"
    var replace: WriteBatch
    replace.delPrefix("a")
    replace.put("b", "world")
    replace.clone("b", "c")
    replace.delRange("b", "d")
    replace.put("final", "works")
    check vol.commit(replace).isOk
    discard vol.flush().get()
    let applied = follower.applyFrames(vol.exportFrames().get())
    check applied.isOk and applied.get() == 3
    discard follower.crash().get()
    check follower.readString("final").get("") == "works"
    check follower.stats().liveBytes == 5

  test "batch quota respects clones, snapshot paths, scratch and pinned readers":
    let vol = openVolume(maxBytes = 6).get()
    defer: vol.close()
    let h = vol.put("k", "hello").get()
    let scratch = vol.alloc("x").get()
    var batch: WriteBatch
    batch.put("marker", "")
    batch.patch("k", 4, cowBytes("!"))
    let snap = vol.snapshot().get()
    let snapResult = vol.commit(batch, flushNow = true)
    check snapResult.isErr and snapResult.error.kind == cowFull
    check vol.readString(vol.lookupAt(snap, "k").get()).get() == "hello"
    vol.releaseSnapshot(snap).get()
    var blocked = false
    vol.readView(h, proc(data: openArray[byte]) {.gcsafe, raises: [].} =
      var whilePinned: WriteBatch
      whilePinned.patch("k", 4, cowBytes("!"))
      let r = vol.commit(whilePinned, flushNow = true)
      blocked = r.isErr and r.error.kind == cowFull
    ).get()
    check blocked
    var shared: WriteBatch
    shared.clone("k", "alias")
    shared.patch("k", 4, cowBytes("!"))
    let r = vol.commit(shared, flushNow = true)
    check:
      r.isErr and r.error.kind == cowFull
      not vol.exists("marker")
      not vol.exists("alias")
      vol.stats().pendingOps == 1
      vol.stats().walBytes == 0
    vol.release(scratch).get()
    check vol.commit(batch, flushNow = true).isOk

  test "maxKeys enforces key-count quota across 0-byte values, WriteBatch, Collection indexes, applySnapshot, and reopen":
    block:
      let vol = openVolume(maxKeys = 3).get()
      defer: vol.close()
      check vol.stats().maxKeys == 3'u64

      # 0-byte values bypass maxBytes payload quota, so maxKeys caps metadata growth.
      discard vol.put("a", "").get()
      discard vol.put("b", "").get()
      discard vol.put("c", "").get()
      check vol.stats().liveBytes == 0'u64 and vol.stats().liveKeys == 3

      # Overwriting or patching existing keys stays within quota.
      discard vol.put("a", "hi").get()
      discard vol.patch("a", 0, "HI").get()
      discard vol.clone("a", "b").get()

      # Every new-key path rejects the 4th key with cowFull.
      check vol.put("d", "").error.kind == cowFull
      check vol.patch("d", 0, "x").error.kind == cowFull
      check vol.clone("a", "d").error.kind == cowFull
      let scratch = vol.alloc("sc").get()
      check vol.link(scratch, "d").error.kind == cowFull
      # Scratch remains valid and can overwrite an existing key.
      discard vol.link(scratch, "c").get()
      check vol.readString("c").get() == "sc"

      # WriteBatch: replacing a deleted key in the same batch succeeds; exceeding peak fails atomically.
      var swapBatch: WriteBatch
      swapBatch.del("c")
      swapBatch.put("d", "")
      check vol.commit(swapBatch).isOk
      check not vol.exists("c") and vol.exists("d")

      var overPeak: WriteBatch
      overPeak.put("e", "")
      overPeak.del("a")
      check vol.commit(overPeak).error.kind == cowFull
      check vol.exists("a") and not vol.exists("e")

      # WriteBatch delRange reclaims key slots for subsequent puts in the same batch.
      var rangeReplace: WriteBatch
      rangeReplace.delRange("a", "c") # deletes "a", "b"
      rangeReplace.put("x", "1")
      rangeReplace.put("y", "2")
      check vol.commit(rangeReplace).isOk
      check vol.stats().liveKeys == 3

      # applySnapshot rejects snapshots exceeding maxKeys without altering follower state.
      discard vol.flush().get()
      let src = openVolume().get()
      defer: src.close()
      for k in ["s1", "s2", "s3", "s4"]:
        discard src.put(k, "").get()
      discard src.save().get()
      let snapBytes = src.exportSnapshot().get()
      check vol.applySnapshot(snapBytes).error.kind == cowFull
      check vol.stats().liveKeys == 3 and vol.readString("x").get() == "1"

    # Collection[T]: secondary index entries are 0-byte keys counted by maxKeys!
    block:
      type NoteRec = object
        tag: string
      let vol = openVolume(maxKeys = 4).get()
      defer: vol.close()
      # Catalog takes 1 key; each record takes 1 primary + 1 secondary = 2 keys.
      let col = openCollection[NoteRec](
        vol,
        "notes",
        indexes = @[indexDef[NoteRec]("by_tag", func(r: NoteRec): seq[string] = @[r.tag])],
      ).get()
      col.put("n1", NoteRec(tag: "t1")).get() # 1 + 2 = 3 keys <= 4
      check vol.stats().liveKeys == 3
      let r2 = col.put("n2", NoteRec(tag: "t2")) # 3 + 2 = 5 > 4 -> cowFull!
      check r2.isErr and r2.error.kind == cowFull
      check col.verifyCollection().get() == 1

    # Disk reopen enforces maxKeys against both snapshot.cow and wal.cow replay.
    let dir = getTempDir() / ("nim_cow_maxkeys_reopen_" & $getCurrentProcessId())
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)
    block:
      let v = openVolume(dir).get()
      defer: v.close()
      discard v.put("k1", "").get()
      discard v.put("k2", "").get()
      discard v.save().get()
      discard v.put("k3", "").get()
      discard v.flush(sync = true).get()
    # Snapshot alone has 2 keys, WAL adds 3rd -> maxKeys = 2 fails during WAL replay.
    let rWal = openVolume(dir, maxKeys = 2)
    check rWal.isErr and rWal.error.kind == cowFull
    # Snapshot alone has 2 keys -> maxKeys = 1 fails immediately while loading snapshot.
    let rSnap = openVolume(dir, maxKeys = 1)
    check rSnap.isErr and rSnap.error.kind == cowFull
    # Exact quota = 3 reopens cleanly.
    let rOk = openVolume(dir, maxKeys = 3).get()
    check rOk.stats().liveKeys == 3
    rOk.close()

  test "50-seed randomized chaos fuzz against shadow reference model (put/patch/clone/del/snap/flush/save/crash)":
    for seed in 1'u64 .. 50'u64:
      var rng = MiniRng(state: seed * 9973'u64 + 17'u64)
      let vol = openVolume().get()
      var liveModel = initTable[uint64, seq[byte]]()
      var durableModel = initTable[uint64, seq[byte]]()
      var snapModels: seq[tuple[id: SnapId, state: Table[uint64, seq[byte]]]]

      for step in 0 ..< 80:
        let op = rng.nextInt(10)
        let k = uint64(rng.nextInt(8))
        case op
        of 0, 1: # put
          let n = rng.nextInt(24)
          var buf = newSeq[byte](n)
          for i in 0 ..< n:
            buf[i] = byte(rng.nextInt(256))
          check vol.put(k, buf).isOk
          liveModel[k] = buf
        of 2: # patch
          let off = rng.nextInt(12)
          let dn = rng.nextInt(8)
          var delta = newSeq[byte](dn)
          for i in 0 ..< dn:
            delta[i] = byte(rng.nextInt(256))
          check vol.patch(k, off, delta).isOk
          var cur = liveModel.getOrDefault(k)
          let newLen = max(cur.len, off + dn)
          if newLen > cur.len:
            cur.setLen(newLen)
          for i in 0 ..< dn:
            cur[off + i] = delta[i]
          liveModel[k] = cur
        of 3: # clone
          let dst = uint64(rng.nextInt(8))
          if k in liveModel:
            check vol.clone(k, dst).isOk
            liveModel[dst] = liveModel[k]
        of 4: # del
          check vol.del(k).isOk
          liveModel.del(k)
        of 5: # snapshot
          let sid = vol.snapshot().get()
          snapModels.add((sid, liveModel))
        of 6: # release oldest snapshot & verify it was 100% frozen!
          if snapModels.len > 0:
            let item = snapModels[0]
            snapModels.delete(0)
            for sk, sval in item.state.pairs:
              let sh = vol.lookupAt(item.id, sk).get()
              check vol.readBytes(sh).get() == sval
            check vol.releaseSnapshot(item.id).isOk
        of 7: # flush
          check vol.flush().isOk
          durableModel = liveModel
        of 8: # save
          check vol.save().isOk
          durableModel = liveModel
        else: # crash with torn tail!
          let cr = vol.crash(corruptTail = (rng.nextInt(2) == 1))
          check cr.isOk
          liveModel = durableModel
          snapModels.setLen(0)

      # Release remaining snapshots and verify zero leaked blocks!
      for item in snapModels:
        check vol.releaseSnapshot(item.id).isOk
      check vol.stats().liveKeys == liveModel.len
      for k, expected in liveModel.pairs:
        check vol.readBytes(vol.lookup(k).get()).get() == expected
      vol.close()
      check vol.stats().liveBlocks == 0
