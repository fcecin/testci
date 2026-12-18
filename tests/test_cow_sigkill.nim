## Real multi-process OS `SIGKILL` (`TerminateProcess` on Windows) crash torture suite.
##
## Spawns this same binary as a child worker hammering a real on-disk `Volume` +
## `Collection[T]` (and a real on-disk `SegmentStore` + `SegmentZoneMap`), kills
## the child abruptly via `osproc.kill()` (zero `defer`, zero `atexit`, zero
## `close()`), waits for kernel process exit, and reopens the directory to prove:
##   1. Exclusive `<dir>/.lock` is immediately released by the OS kernel.
##   2. Zero acknowledged `fsync`ed WAL frames or synced segment records are lost.
##   3. Multi-key conservation invariants (`acct_a + acct_b == 100_000`) never tear.
##   4. Secondary indexes (`Collection.verifyCollection()`) stay 100% consistent.
##   5. Torn unsealed `.dat` / `wal.cow` tails, `.tmp` files, and `.drop` markers
##      recover cleanly with zero `cowCorrupt` or `cowBitRot`.

import std/[os, osproc, streams, strutils, unittest]
import ../cow

type
  KillOrder = object
    acct: string
    status: string
    amount: int64
    note: string

proc orderIndexes(): seq[IndexDef[KillOrder]] =
  @[
    indexDef[KillOrder]("by_acct", func(o: KillOrder): seq[string] = @[o.acct]),
    indexDef[KillOrder]("by_status", func(o: KillOrder): seq[string] = @[o.status]),
  ]

const
  TotalBalance = 100_000'i64
  VolCycles = 14
  SegCycles = 10

proc appendLineFlush(path: string, line: string) =
  try:
    let f = open(path, fmAppend)
    f.writeLine(line)
    f.flushFile()
    f.close()
  except IOError:
    discard

proc runVolumeChild(dir, readyPath, ackPath: string, seed: uint64) =
  let vol = openVolume(
    dir = dir,
    createDir = true,
    autoCompactWalBytes = 24 * 1024,
    autoCompactWalRatio = 0,
  ).get()
  let col = openCollection[KillOrder](vol, "orders", indexes = orderIndexes()).get()

  # Initialize bank accounts once on first cycle.
  if not vol.exists("acct_a"):
    var initBatch: WriteBatch
    var aBuf, bBuf: array[8, byte]
    var aVal = TotalBalance div 2
    var bVal = TotalBalance - aVal
    copyMem(addr aBuf[0], addr aVal, 8)
    copyMem(addr bBuf[0], addr bVal, 8)
    initBatch.put("acct_a", aBuf)
    initBatch.put("acct_b", bBuf)
    vol.commit(initBatch, flushNow = true, sync = true).get()
    appendLineFlush(ackPath, "ACK " & $vol.stats().durableFrameSeq & " END")

  # Signal parent that store is open and ready for abrupt SIGKILL.
  writeFile(readyPath, "1")

  var rng = seed xor 0x9E3779B97F4A7C15'u64
  template nextU64(): uint64 =
    rng += 0x9E3779B97F4A7C15'u64
    var z = rng
    z = (z xor (z shr 30)) * 0xBF58476D1CE4E5B9'u64
    z = (z xor (z shr 27)) * 0x94D049BB133111EB'u64
    z xor (z shr 31)

  let accts = ["alice", "bob", "carol", "dave"]
  let statuses = ["open", "paid", "shipped"]
  var step = 0
  while true:
    inc step
    let mode = step mod 6
    case mode
    of 0, 1:
      # Atomic OCC bank transfer conserving acct_a + acct_b == TotalBalance.
      let delta = int64((nextU64() mod 250'u64) + 1'u64)
      let dirFlag = (nextU64() and 1'u64) == 0'u64
      vol.transact(
        proc(tx: VolumeTx): Result[void, CowError] {.gcsafe, raises: [].} =
          let aRes = readVal[int64](tx, "acct_a")
          if aRes.isErr: return err(aRes.error)
          let bRes = readVal[int64](tx, "acct_b")
          if bRes.isErr: return err(bRes.error)
          if dirFlag:
            tx.putVal("acct_a", aRes.value - delta)
            tx.putVal("acct_b", bRes.value + delta)
          else:
            tx.putVal("acct_a", aRes.value + delta)
            tx.putVal("acct_b", bRes.value - delta)
          ok(),
        flushNow = (mode == 0),
        sync = true,
      ).get()
      if mode == 0:
        appendLineFlush(ackPath, "ACK " & $vol.stats().durableFrameSeq & " END")
    of 2:
      # Collection.putBatch with secondary index diffs + durable flush.
      let baseId = int(nextU64() mod 64'u64)
      var items = newSeq[(string, KillOrder)](4)
      for j in 0 ..< 4:
        let id = (baseId + j) mod 64
        items[j] = (
          "ord:" & align($id, 3, '0'),
          KillOrder(
            acct: accts[(id + step) mod accts.len],
            status: statuses[(step + j) mod statuses.len],
            amount: int64(step * 10 + j),
            note: "batch-" & $step & "-" & $j,
          ),
        )
      col.putBatch(items, flushNow = true, sync = true).get()
      appendLineFlush(ackPath, "ACK " & $vol.stats().durableFrameSeq & " END")
    of 3:
      # CoW patch + reflink clone + buffered flush(sync = false) + occasional sync.
      let k = "blob:" & $(nextU64() mod 16'u64)
      let payload = repeat(char(ord('a') + (step mod 26)), 256)
      discard vol.put(k, payload).get()
      discard vol.clone(k, k & ":copy").get()
      discard vol.patch(k, 16, "PATCH-" & $step).get()
      discard vol.flush(sync = false).get()
    of 4:
      # Collection.delBatch + explicit flush(sync = true).
      let p1 = "ord:" & align($(nextU64() mod 64'u64), 3, '0')
      let p2 = "ord:" & align($(nextU64() mod 64'u64), 3, '0')
      discard col.delBatch([p1, p2], flushNow = true, sync = true).get()
      appendLineFlush(ackPath, "ACK " & $vol.stats().durableFrameSeq & " END")
    else:
      # Explicit streaming save() compaction (leaves snapshot.cow.tmp / wal.cow.tmp if killed mid-flight).
      let seqSaved = vol.save().get()
      appendLineFlush(ackPath, "ACK " & $seqSaved & " END")

proc runSegmentChild(dir, readyPath, ackPath: string, seed: uint64) =
  let s = openSegmentStore(dir = dir, createDir = true).get()
  writeFile(readyPath, "1")

  var rng = seed xor 0x517CC1B727220A95'u64
  template nextU64(): uint64 =
    rng += 0x9E3779B97F4A7C15'u64
    var z = rng
    z = (z xor (z shr 30)) * 0xBF58476D1CE4E5B9'u64
    z = (z xor (z shr 27)) * 0x94D049BB133111EB'u64
    z xor (z shr 31)

  # Find highest existing rotating segId (>= 10) to keep rotating cleanly across restarts.
  var rotSeg = 10'u64
  for id in s.listSegments():
    if id >= rotSeg:
      rotSeg = id + 1'u64

  var step = 0
  while true:
    inc step
    # 1. Pinned permanent segments 1..3: append + syncSegment -> ACK for strict survival check.
    let pinSeg = uint64((step mod 3) + 1)
    let sz = 32 + int(nextU64() mod 512'u64)
    var payload = newSeq[byte](sz)
    for i in 0 ..< sz:
      payload[i] = byte((uint64(step * 31 + i * 17) xor rng) and 0xFF'u64)
    let wantSync = (step and 1) == 1
    let loc = s.append(pinSeg, payload, sync = wantSync).get()
    if wantSync:
      let c = crc32(payload)
      appendLineFlush(
        ackPath,
        "REC " & $loc.segId & " " & $loc.incarnation & " " & $loc.offset & " " & $loc.len & " " &
          $loc.payloadCrc & " " & $loc.tailTruncCount & " " & $c & " END",
      )

    # 2. Rotating segments >= 10: append + sealIndex + saveZoneMaps + dropSegment churn.
    var zm = initZoneMap(rotSeg, @[("tag", 16, 0.01)])
    for j in 0 ..< 4:
      let rData = cowBytes("rot-" & $rotSeg & "-" & $j & "-" & repeat('x', 64))
      let rLoc = s.append(rotSeg, rData, sync = false).get()
      zm.observeLoc(rLoc)
      zm.observeInt(int64(rotSeg * 100'u64 + uint64(j)))
      zm.observeField("tag", "t" & $j)
    s.syncSegment(rotSeg).get()
    s.sealIndex(rotSeg, cowBytes("idx-" & $rotSeg), sync = true).get()
    s.saveZoneMaps([zm], name = "sigkill_zm", sync = true).get()
    if rotSeg >= 12'u64:
      # Drop old rotating segments (exercises .drop markers + crash cleanup!).
      s.dropSegment(rotSeg - 2'u64, syncDir = true).get()
    inc rotSeg

proc parseMaxVolAck(ackPath: string): uint64 =
  if not fileExists(ackPath):
    return 0'u64
  for line in readFile(ackPath).splitLines():
    let parts = line.splitWhitespace()
    if parts.len == 3 and parts[0] == "ACK" and parts[2] == "END":
      try:
        let s = parseBiggestUInt(parts[1])
        if s > result:
          result = s
      except ValueError:
        discard

type AckRec = object
  loc: SegmentLoc
  crc: uint32

proc parseSegAcks(ackPath: string): seq[AckRec] =
  if not fileExists(ackPath):
    return
  for line in readFile(ackPath).splitLines():
    let parts = line.splitWhitespace()
    # A locator is a POD value: a process that keeps it must keep every field.
    if parts.len == 9 and parts[0] == "REC" and parts[8] == "END":
      try:
        result.add(
          AckRec(
            loc: SegmentLoc(
              segId: parseBiggestUInt(parts[1]),
              incarnation: parseBiggestUInt(parts[2]),
              offset: uint32(parseBiggestUInt(parts[3])),
              len: uint32(parseBiggestUInt(parts[4])),
              payloadCrc: uint32(parseBiggestUInt(parts[5])),
              tailTruncCount: uint32(parseBiggestUInt(parts[6])),
            ),
            crc: uint32(parseBiggestUInt(parts[7])),
          )
        )
      except ValueError:
        discard

proc waitForReadyOrExit(p: Process, readyPath: string, timeoutMs = 15_000): bool =
  var waited = 0
  while waited < timeoutMs:
    if fileExists(readyPath):
      return true
    if not p.running():
      return false
    sleep(2)
    waited += 2
  fileExists(readyPath)

proc cleanupChild(p: Process, closed: var bool) =
  if closed or p.isNil:
    return
  closed = true
  try:
    if p.running():
      p.kill()
  except OSError:
    discard
  try:
    discard p.waitForExit()
  except CatchableError:
    discard
  try:
    p.close()
  except CatchableError:
    discard

proc failChildOutput(p: Process): string =
  if p.isNil:
    return ""
  try:
    if p.running():
      p.kill()
  except OSError:
    discard
  try:
    discard p.waitForExit()
  except CatchableError:
    discard
  try:
    if not p.outputStream.isNil:
      return p.outputStream.readAll()
  except CatchableError:
    discard
  ""

when isMainModule:
  let params = commandLineParams()
  if params.len >= 5 and params[0] == "--sigkill-volume":
    runVolumeChild(params[1], params[2], params[3], parseBiggestUInt(params[4]))
    quit(0)
  elif params.len >= 5 and params[0] == "--sigkill-segments":
    runSegmentChild(params[1], params[2], params[3], parseBiggestUInt(params[4]))
    quit(0)

  suite "nim-cow real multi-process OS SIGKILL crash torture":
    test "Volume + Collection[T] survives 14 abrupt OS SIGKILL cycles with zero lost fsyncs, zero torn batches, and intact secondary indexes":
      let baseDir = getTempDir() / ("nim_cow_sigkill_vol_" & $getCurrentProcessId())
      if dirExists(baseDir): removeDir(baseDir)
      createDir(baseDir)
      defer:
        if dirExists(baseDir): removeDir(baseDir)

      let dataDir = baseDir / "vol"
      let readyPath = baseDir / "ready"
      let ackPath = baseDir / "acks.log"
      let exe = getAppFilename()
      let delays = [25, 2, 35, 5, 50, 1, 18, 12, 45, 3, 22, 15, 40, 10]
      var maxSeqSeen = 0'u64
      var cyclesWithCommits = 0

      for cycle in 0 ..< VolCycles:
        if fileExists(readyPath):
          removeFile(readyPath)
        let prevAck = parseMaxVolAck(ackPath)
        block runChild:
          let p = startProcess(
            exe,
            args = ["--sigkill-volume", dataDir, readyPath, ackPath, $(cycle + 1)],
            options = {poStdErrToStdOut},
          )
          var pClosed = false
          defer:
            cleanupChild(p, pClosed)
          let ready = waitForReadyOrExit(p, readyPath)
          if not ready:
            checkpoint("child output: " & failChildOutput(p))
          check ready
          if ready:
            if cycle == 0:
              # Ensure at least one durable commit lands even on slow CI / F_FULLFSYNC disks.
              var waited = 0
              while waited < 10_000 and parseMaxVolAck(ackPath) <= prevAck and p.running():
                sleep(5)
                waited += 5
            sleep(delays[cycle mod delays.len])
          # Abrupt kernel SIGKILL (TerminateProcess on Windows) — no graceful close!
          cleanupChild(p, pClosed)

        let ackedSeq = parseMaxVolAck(ackPath)
        if ackedSeq > prevAck:
          inc cyclesWithCommits

        # Reopen immediately: proves OS released <dir>/.lock and recovery is clean!
        let vRes = openVolume(dataDir)
        check vRes.isOk
        let v = vRes.get()
        defer: v.close()

        let curSeq = v.stats().durableFrameSeq
        check curSeq >= ackedSeq
        check curSeq >= maxSeqSeen
        maxSeqSeen = curSeq

        # Bank conservation invariant MUST never tear across SIGKILL!
        if v.exists("acct_a"):
          let a = readVal[int64](v, "acct_a").get()
          let b = readVal[int64](v, "acct_b").get()
          check a + b == TotalBalance

        # Every live key must pass CRC32 read verification!
        for k in v.keys():
          check v.readBytes(k).isOk

        # Collection secondary indexes MUST pass full verifyCollection()!
        let col = openCollection[KillOrder](v, "orders", indexes = orderIndexes()).get()
        check col.verifyCollection().isOk

      check maxSeqSeen >= 1'u64
      check cyclesWithCommits >= 1

    test "SegmentStore + SegmentZoneMap survives 10 abrupt OS SIGKILL cycles with zero lost synced records and clean drop/seal recovery":
      let baseDir = getTempDir() / ("nim_cow_sigkill_seg_" & $getCurrentProcessId())
      if dirExists(baseDir): removeDir(baseDir)
      createDir(baseDir)
      defer:
        if dirExists(baseDir): removeDir(baseDir)

      let dataDir = baseDir / "segs"
      let readyPath = baseDir / "ready"
      let ackPath = baseDir / "acks.log"
      let exe = getAppFilename()
      let delays = [25, 3, 35, 6, 50, 2, 20, 14, 45, 8]
      var totalAckedRecs = 0

      for cycle in 0 ..< SegCycles:
        if fileExists(readyPath):
          removeFile(readyPath)
        let prevRecs = parseSegAcks(ackPath).len
        block runChild:
          let p = startProcess(
            exe,
            args = ["--sigkill-segments", dataDir, readyPath, ackPath, $(cycle + 101)],
            options = {poStdErrToStdOut},
          )
          var pClosed = false
          defer:
            cleanupChild(p, pClosed)
          let ready = waitForReadyOrExit(p, readyPath)
          if not ready:
            checkpoint("child output: " & failChildOutput(p))
          check ready
          if ready:
            if cycle == 0:
              var waited = 0
              while waited < 10_000 and parseSegAcks(ackPath).len <= prevRecs and p.running():
                sleep(5)
                waited += 5
            sleep(delays[cycle mod delays.len])
          cleanupChild(p, pClosed)

        let acked = parseSegAcks(ackPath)
        totalAckedRecs = acked.len

        # Reopen immediately: sweeps any .drop / .tmp markers & recovers torn tails.
        let sRes = openSegmentStore(dataDir)
        check sRes.isOk
        let s = sRes.get()
        defer: s.close()

        # Every surviving segment must scan cleanly end-to-end with zero corruption!
        for segId in s.listSegments():
          let ir = s.iterRecords(
            segId,
            proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} =
              true,
          )
          check ir.isOk

        # Every synced record in pinned segments 1..3 MUST survive bit-for-bit!
        for rec in acked:
          let rr = s.read(rec.loc)
          check rr.isOk
          check uint32(rr.value.len) == rec.loc.len
          check crc32(rr.value) == rec.crc

        # Zone maps must either load cleanly or not exist yet (never corrupt/bit-rot).
        let zmRes = s.loadZoneMaps(name = "sigkill_zm")
        check zmRes.isOk or zmRes.error.kind == cowNotFound

      check totalAckedRecs >= 1
