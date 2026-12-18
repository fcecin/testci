## Multi-threaded (`--threads:on`) zero-copy concurrency tests for `nim-cow`.
##
## Verifies that 4 reader OS threads can read frozen MVCC snapshots and live
## `BlockRef` handles concurrently via unlocked `readView` / `readBytes` while
## a writer thread continuously mutates keys via `put`, `patch`, `clone`, `del`,
## and `flush` — with zero corruption, zero UAF, and zero leaked blocks.

import std/unittest
when compileOption("threads"):
  import std/[atomics, os, strutils]
  import ../cow

when compileOption("threads"):
  type
    ReaderArg = object
      volId: uint32
      snap: SnapId
      readyCount: ptr Atomic[int]
      stopFlag: ptr Atomic[bool]
      readsDone: ptr Atomic[int]
      errors: ptr Atomic[int]

  proc readerWorker(arg: ReaderArg) {.thread.} =
    var signaled = false
    defer:
      if not signaled:
        signaled = true
        discard arg.readyCount[].fetchAdd(1, moRelease)

    let volRes = volumeById(arg.volId)
    if volRes.isErr:
      discard arg.errors[].fetchAdd(1, moRelaxed)
      return
    let vol = volRes.value
    while not arg.stopFlag[].load(moAcquire) or not signaled:
      # 1) Frozen snapshot MUST ALWAYS return exact pre-mutation bytes!
      for k in 0'u64 ..< 8'u64:
        let hRes = vol.lookupAt(arg.snap, k)
        if hRes.isErr:
          discard arg.errors[].fetchAdd(1, moRelaxed)
          return
        let h = hRes.value
        var okMatch = false
        let vr = vol.readView(
          h,
          proc(bytes: openArray[byte]) {.gcsafe, raises: [].} =
            if bytes.len == 256 and bytes[0] == byte(k) and bytes[255] == byte(k xor 0xAA'u64):
              okMatch = true,
        )
        if vr.isErr or not okMatch:
          discard arg.errors[].fetchAdd(1, moRelaxed)
          return
        discard arg.readsDone[].fetchAdd(1, moRelaxed)

      # 2) Live key handle may be replaced/deleted concurrently -> MUST either
      #    return intact bytes of SOME valid generation OR fail cleanly with stale handle!
      let liveH = vol.lookup(100'u64)
      if liveH.isOk:
        var validLive = false
        let lr = readView(
          liveH.value,
          proc(bytes: openArray[byte]) {.gcsafe, raises: [].} =
            # Writer fills all 128 bytes with the same byte value `v`.
            if bytes.len == 128:
              let first = bytes[0]
              validLive = true
              for b in bytes:
                if b != first:
                  validLive = false
                  break,
        )
        if lr.isOk and not validLive:
          discard arg.errors[].fetchAdd(1, moRelaxed)
          return
      if not signaled:
        signaled = true
        discard arg.readyCount[].fetchAdd(1, moRelease)

  suite "nim-cow multi-threaded zero-copy concurrency":
    test "4 concurrent OS reader threads + 1 CoW writer thread with zero races or torn reads":
      let vol = openVolume(verifyOnRead = true).get()
      defer: vol.close()

      # Seed 8 keys for frozen snapshot + 1 hot live key (100).
      for k in 0'u64 ..< 8'u64:
        var buf = newSeq[byte](256)
        for i in 0 ..< 256:
          buf[i] = byte(k)
        buf[255] = byte(k xor 0xAA'u64)
        discard vol.put(k, buf).get()
      discard vol.put(100'u64, newSeq[byte](128)).get()
      discard vol.flush().get()

      let snap = vol.snapshot().get()

      var readyCount: Atomic[int]
      var stopFlag: Atomic[bool]
      var readsDone: Atomic[int]
      var errors: Atomic[int]
      readyCount.store(0, moRelaxed)
      stopFlag.store(false, moRelaxed)

      var threads: array[4, Thread[ReaderArg]]
      for i in 0 ..< 4:
        createThread(
          threads[i],
          readerWorker,
          ReaderArg(
            volId: vol.id,
            snap: snap,
            readyCount: addr readyCount,
            stopFlag: addr stopFlag,
            readsDone: addr readsDone,
            errors: addr errors,
          ),
        )

      # Wait until all 4 reader threads have completed at least one full pass
      # before writing, guaranteeing genuine overlap even under CPU load or -d:danger!
      while readyCount.load(moAcquire) < 4:
        sleep(1)

      # Writer hammers keys 0..7 AND hot key 100 with patches, puts, and deletes!
      for round in 1 .. 400:
        let fill = byte(round and 0xFF)
        var hotBuf = newSeq[byte](128)
        for i in 0 ..< 128:
          hotBuf[i] = fill
        let k = uint64(round mod 8)
        discard vol.patch(k, 0, @[fill, fill, fill, fill]).get()
        if round mod 17 == 0:
          discard vol.del(100'u64).get()
        else:
          discard vol.put(100'u64, hotBuf).get()
        if round mod 50 == 0:
          discard vol.flush().get()

      stopFlag.store(true, moRelease)
      for i in 0 ..< 4:
        joinThread(threads[i])

      check:
        errors.load(moAcquire) == 0
        readsDone.load(moAcquire) >= 32
        vol.releaseSnapshot(snap).isOk
        vol.stats().bitRotDetected == 0'u64
        vol.stats().cowCopies > 0'u64
      discard vol.delRange().get()
      check vol.stats().liveBlocks == 0
      check vol.stats().liveBytes == 0'u64

    test "non-blocking streaming CoW save() with concurrent writers, flushes, readers, and WAL tail compaction":
      let dir = getTempDir() / ("nim_cow_mt_save_" & $getCurrentProcessId())
      if dirExists(dir):
        removeDir(dir)
      defer:
        if dirExists(dir):
          removeDir(dir)

      let vol = openVolume(dir = dir, verifyOnRead = true).get()
      # Seed 220 keys of 4 KiB each (~880 KiB > 13 streaming 64 KiB buffers & 4 PinBatches)
      # so unlocked CoW save() spans multiple batches and overlaps with concurrent writes/flushes!
      for k in 0 ..< 220:
        var buf = newSeq[byte](4096)
        for j in 0 ..< buf.len:
          buf[j] = byte((k + j) and 0xFF)
        discard vol.put("seed/" & $k, buf).get()
      discard vol.flush(sync = true).get()

      type
        SaveStressArg = object
          vol: Volume
          tid: int
          stopFlag: ptr Atomic[bool]
          savesDone: ptr Atomic[int]
          writesDone: ptr Atomic[int]
          errors: ptr Atomic[int]

      proc mtWriterWorker(arg: SaveStressArg) {.thread.} =
        for i in 0 ..< 60:
          let key = "w" & $arg.tid & "/" & $i
          let val = "payload-" & $arg.tid & "-" & $i
          let pr = arg.vol.put(key, val)
          if pr.isErr:
            discard arg.errors[].fetchAdd(1, moRelaxed)
            return
          if i mod 3 == 0:
            let fr = arg.vol.flush(sync = false)
            if fr.isErr:
              discard arg.errors[].fetchAdd(1, moRelaxed)
              return
          discard arg.writesDone[].fetchAdd(1, moRelaxed)
        # Final durable flush for this writer thread's keys
        if arg.vol.flush(sync = true).isErr:
          discard arg.errors[].fetchAdd(1, moRelaxed)

      proc mtSaverWorker(arg: SaveStressArg) {.thread.} =
        while not arg.stopFlag[].load(moAcquire):
          let sr = arg.vol.save()
          if sr.isErr:
            discard arg.errors[].fetchAdd(1, moRelaxed)
            return
          discard arg.savesDone[].fetchAdd(1, moRelaxed)

      proc mtReaderWorker(arg: SaveStressArg) {.thread.} =
        var idx = 0
        while not arg.stopFlag[].load(moAcquire):
          let k = "seed/" & $(idx mod 220)
          let r = arg.vol.readBytes(k)
          if r.isErr or r.value.len != 4096 or r.value[0] != byte((idx mod 220) and 0xFF):
            discard arg.errors[].fetchAdd(1, moRelaxed)
            return
          inc idx

      var stopFlag: Atomic[bool]
      var savesDone: Atomic[int]
      var writesDone: Atomic[int]
      var errors: Atomic[int]
      stopFlag.store(false, moRelaxed)

      var w1, w2, saver, r1: Thread[SaveStressArg]
      createThread(saver, mtSaverWorker, SaveStressArg(
        vol: vol, tid: 0, stopFlag: addr stopFlag, savesDone: addr savesDone,
        writesDone: addr writesDone, errors: addr errors,
      ))
      createThread(r1, mtReaderWorker, SaveStressArg(
        vol: vol, tid: 0, stopFlag: addr stopFlag, savesDone: addr savesDone,
        writesDone: addr writesDone, errors: addr errors,
      ))
      createThread(w1, mtWriterWorker, SaveStressArg(
        vol: vol, tid: 1, stopFlag: addr stopFlag, savesDone: addr savesDone,
        writesDone: addr writesDone, errors: addr errors,
      ))
      createThread(w2, mtWriterWorker, SaveStressArg(
        vol: vol, tid: 2, stopFlag: addr stopFlag, savesDone: addr savesDone,
        writesDone: addr writesDone, errors: addr errors,
      ))
      joinThread(w1)
      joinThread(w2)
      stopFlag.store(true, moRelease)
      joinThread(saver)
      joinThread(r1)

      check errors.load(moAcquire) == 0
      check writesDone.load(moAcquire) == 120
      check savesDone.load(moAcquire) >= 1
      # Ensure any trailing buffered writes are flushed, then close & reopen via streaming recovery!
      discard vol.flush(sync = true).get()
      vol.close()

      let vol2 = openVolume(dir = dir, verifyOnRead = true).get()
      defer: vol2.close()
      check vol2.stats().liveKeys == 220 + 120
      for k in 0 ..< 220:
        let got = vol2.readBytes("seed/" & $k).get()
        check got.len == 4096 and got[0] == byte(k and 0xFF)
      for tid in 1 .. 2:
        for i in 0 ..< 60:
          check vol2.readString("w" & $tid & "/" & $i).get() == "payload-" & $tid & "-" & $i

    test "4-thread concurrent serializable OCC transact() bank transfers conserve exact total":
      let vol = openVolume().get()
      defer: vol.close()
      const NumAccts = 4
      const InitBal = 1000'i64
      for a in 0 ..< NumAccts:
        discard vol.putVal(uint64(a), InitBal).get()

      type
        TxWorkerArg = object
          vol: Volume
          tid: int
          errors: ptr Atomic[int]

      proc txTransferWorker(arg: TxWorkerArg) {.thread.} =
        var state = uint64(arg.tid + 1) * 0x9E3779B97F4A7C15'u64
        for step in 0 ..< 80:
          state = state xor (state shl 13)
          state = state xor (state shr 7)
          state = state xor (state shl 17)
          let src = state mod uint64(NumAccts)
          let dst = (src + 1'u64 + ((state shr 8) mod uint64(NumAccts - 1))) mod uint64(NumAccts)
          let amt = int64(1 + (step mod 7))
          let tr = arg.vol.transact(
            proc(tx: VolumeTx): Result[void, CowError] {.gcsafe, raises: [].} =
              let sRes = readVal[int64](tx, src)
              if sRes.isErr: return err(sRes.error)
              let dRes = readVal[int64](tx, dst)
              if dRes.isErr: return err(dRes.error)
              tx.putVal(src, sRes.value - amt)
              tx.putVal(dst, dRes.value + amt)
              ok(),
            maxRetries = 256,
          )
          if tr.isErr:
            discard arg.errors[].fetchAdd(1, moRelaxed)
            return

      var errs: Atomic[int]
      errs.store(0, moRelaxed)
      var workers: array[4, Thread[TxWorkerArg]]
      for t in 0 ..< workers.len:
        createThread(workers[t], txTransferWorker, TxWorkerArg(vol: vol, tid: t, errors: addr errs))
      for t in 0 ..< workers.len:
        joinThread(workers[t])

      check errs.load(moAcquire) == 0
      var total = 0'i64
      for a in 0 ..< NumAccts:
        total += readVal[int64](vol, uint64(a)).get()
      check total == int64(NumAccts) * InitBal
      check vol.stats().liveSnapshots == 0

    test "concurrent lock-free keys/scanRange/countRange, unlocked exportFramesEx, alloc/release, and mutations under TSan":
      let dir = getTempDir() / ("nim_cow_mt_scans_export_" & $getCurrentProcessId())
      if dirExists(dir): removeDir(dir)
      defer:
        if dirExists(dir): removeDir(dir)
      let vol = openVolume(dir, maxBytes = 1024'u64 * 1024'u64, deleteData = true).get()
      defer: vol.close()
      for i in 0 ..< 64:
        discard vol.put("k:" & align($i, 3, '0'), "init-" & $i).get()
      discard vol.flush(sync = true).get()

      type
        ScanExportArg = object
          vol: Volume
          stop: ptr Atomic[bool]
          errs: ptr Atomic[int]
          ops: ptr Atomic[int]

      proc scanWorker(arg: ScanExportArg) {.thread.} =
        var it = 0
        while not arg.stop[].load(moAcquire):
          let ks = arg.vol.keys()
          let sr = arg.vol.scanRange("k:000", "k:999", reverse = (it and 1) == 1, limit = 32)
          let cr = arg.vol.countRange("k:010", "k:050")
          if ks.len == 0 or sr.isErr or cr.isErr:
            discard arg.errs[].fetchAdd(1, moRelaxed)
            return
          inc it
          discard arg.ops[].fetchAdd(1, moRelaxed)

      proc exportWorker(arg: ScanExportArg) {.thread.} =
        var seqCursor = 0'u64
        while not arg.stop[].load(moAcquire):
          let ex = arg.vol.exportFramesEx(sinceSeq = seqCursor)
          if ex.isErr:
            if ex.error.kind != cowSeqGap:
              discard arg.errs[].fetchAdd(1, moRelaxed)
              return
          else:
            if ex.value.lastSeq > seqCursor:
              seqCursor = ex.value.lastSeq
          discard arg.ops[].fetchAdd(1, moRelaxed)
          sleep(1)

      proc mutWorker(arg: ScanExportArg) {.thread.} =
        for i in 0 ..< 60:
          let k = "k:" & align($(i mod 64), 3, '0')
          let pr = arg.vol.put(k, "mut-" & $i)
          if pr.isErr:
            discard arg.errs[].fetchAdd(1, moRelaxed)
            return
          let ar = arg.vol.alloc("scratch-" & $i)
          if ar.isErr:
            discard arg.errs[].fetchAdd(1, moRelaxed)
            return
          if arg.vol.release(ar.value).isErr:
            discard arg.errs[].fetchAdd(1, moRelaxed)
            return
          if (i mod 5) == 0:
            let fr = arg.vol.flush(sync = (i mod 15) == 0)
            if fr.isErr:
              discard arg.errs[].fetchAdd(1, moRelaxed)
              return
          discard arg.ops[].fetchAdd(1, moRelaxed)

      var stop: Atomic[bool]
      var errs, ops: Atomic[int]
      stop.store(false, moRelease)
      errs.store(0, moRelaxed)
      ops.store(0, moRelaxed)
      var tScan1, tScan2, tExp, tMut: Thread[ScanExportArg]
      let arg = ScanExportArg(vol: vol, stop: addr stop, errs: addr errs, ops: addr ops)
      createThread(tScan1, scanWorker, arg)
      createThread(tScan2, scanWorker, arg)
      createThread(tExp, exportWorker, arg)
      createThread(tMut, mutWorker, arg)
      joinThread(tMut)
      stop.store(true, moRelease)
      joinThread(tScan1)
      joinThread(tScan2)
      joinThread(tExp)
      check errs.load(moAcquire) == 0
      check ops.load(moAcquire) > 60
      check vol.stats().pinnedScratch == 0
      check vol.stats().liveSnapshots == 0

    test "8-thread multi-writer group commit (syncOnWrite puts, OCC transact, readers, and autoCompact) under TSan":
      let dir = getTempDir() / ("nim_cow_mt_group_commit_" & $getCurrentProcessId())
      if dirExists(dir): removeDir(dir)
      defer:
        if dirExists(dir): removeDir(dir)

      const
        NumAccts = 8
        InitBal = 1_000'i64
        WritesPerThread = 20

      block:
        let vol = openVolume(
          dir,
          deleteData = true,
          syncOnWrite = true,
          autoCompactWalBytes = 16 * 1024,
        ).get()
        defer: vol.close()

        for a in 0 ..< NumAccts:
          discard vol.putVal(uint64(a), InitBal).get()

        type
          GcMtArg = object
            vol: Volume
            tid: int
            stop: ptr Atomic[bool]
            errs: ptr Atomic[int]

        proc gcPutWorker(arg: GcMtArg) {.thread.} =
          for i in 0 ..< WritesPerThread:
            let k = "w" & $arg.tid & ":" & $i
            let r = arg.vol.put(k, "val-" & $arg.tid & "-" & $i)
            if r.isErr:
              discard arg.errs[].fetchAdd(1, moRelaxed)
              return
            if (i and 3) == 3:
              var b: WriteBatch
              b.put("b" & $arg.tid & ":" & $i, "batch-val")
              if arg.vol.commit(b, flushNow = true, sync = true).isErr:
                discard arg.errs[].fetchAdd(1, moRelaxed)
                return

        proc gcTxWorker(arg: GcMtArg) {.thread.} =
          var s = uint64(arg.tid * 131 + 7)
          for _ in 0 ..< WritesPerThread:
            s = s * 6364136223846793005'u64 + 1442695040888963407'u64
            let src = uint64((s shr 16) mod uint64(NumAccts))
            let dst = uint64(((s shr 24) mod uint64(NumAccts - 1) + src + 1'u64) mod uint64(NumAccts))
            let amt = int64((s shr 32) mod 17'u64) + 1'i64
            let tr = arg.vol.transact(
              proc(tx: VolumeTx): Result[void, CowError] {.gcsafe, raises: [].} =
                let sr = readVal[int64](tx, src)
                if sr.isErr: return err(sr.error)
                let dr = readVal[int64](tx, dst)
                if dr.isErr: return err(dr.error)
                tx.putVal(src, sr.value - amt)
                tx.putVal(dst, dr.value + amt)
                ok(),
              maxRetries = 128,
              flushNow = true,
              sync = true,
            )
            if tr.isErr:
              discard arg.errs[].fetchAdd(1, moRelaxed)
              return

        proc gcReaderWorker(arg: GcMtArg) {.thread.} =
          while not arg.stop[].load(moAcquire):
            discard arg.vol.keys()
            let sr = arg.vol.scanRange("w0:", "w9:", limit = 16)
            if sr.isErr:
              discard arg.errs[].fetchAdd(1, moRelaxed)
              return

        var stop: Atomic[bool]
        var errs: Atomic[int]
        stop.store(false, moRelease)
        errs.store(0, moRelaxed)

        var putThrs: array[4, Thread[GcMtArg]]
        var txThrs: array[2, Thread[GcMtArg]]
        var rdThrs: array[2, Thread[GcMtArg]]
        for t in 0 ..< 4:
          createThread(putThrs[t], gcPutWorker, GcMtArg(vol: vol, tid: t, stop: addr stop, errs: addr errs))
        for t in 0 ..< 2:
          createThread(txThrs[t], gcTxWorker, GcMtArg(vol: vol, tid: t, stop: addr stop, errs: addr errs))
        for t in 0 ..< 2:
          createThread(rdThrs[t], gcReaderWorker, GcMtArg(vol: vol, tid: t, stop: addr stop, errs: addr errs))

        for t in 0 ..< 4:
          joinThread(putThrs[t])
        for t in 0 ..< 2:
          joinThread(txThrs[t])
        stop.store(true, moRelease)
        for t in 0 ..< 2:
          joinThread(rdThrs[t])

        check errs.load(moAcquire) == 0
        check vol.stats().liveSnapshots == 0
        check vol.stats().pendingOps == 0
        var total = 0'i64
        for a in 0 ..< NumAccts:
          total += readVal[int64](vol, uint64(a)).get()
        check total == int64(NumAccts) * InitBal

      # Verify full durability on reopen!
      let vol2 = openVolume(dir).get()
      defer: vol2.close()
      var totalReopen = 0'i64
      for a in 0 ..< NumAccts:
        totalReopen += readVal[int64](vol2, uint64(a)).get()
      check totalReopen == int64(NumAccts) * InitBal
      for t in 0 ..< 4:
        for i in 0 ..< WritesPerThread:
          check vol2.readString("w" & $t & ":" & $i).get() == "val-" & $t & "-" & $i
else:
  suite "nim-cow multi-threaded zero-copy concurrency":
    test "skipped when compiled with --threads:off":
      check true
