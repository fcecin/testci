## Fault-injection & deterministic fuzzing tests for `nim-cow`:
## crash() dropping unflushed writes + torn tails, bit-rot CRC32 detection,
## ENOSPC quota enforcement, and 50-seed shadow-model fuzzing.

import std/[strutils, tables, unittest]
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
