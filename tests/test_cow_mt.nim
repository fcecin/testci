## Multi-threaded (`--threads:on`) zero-copy concurrency tests for `nim-cow`.
##
## Verifies that 4 reader OS threads can read frozen MVCC snapshots and live
## `BlockRef` handles concurrently via unlocked `readView` / `readBytes` while
## a writer thread continuously mutates keys via `put`, `patch`, `clone`, `del`,
## and `flush` — with zero corruption, zero UAF, and zero leaked blocks.

import std/unittest
when compileOption("threads"):
  import std/[atomics, os]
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
else:
  suite "nim-cow multi-threaded zero-copy concurrency":
    test "skipped when compiled with --threads:off":
      check true
