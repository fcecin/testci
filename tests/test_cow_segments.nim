import std/[os, unittest]
when compileOption("threads"):
  import std/[atomics, strutils]
import ../cow
from ../cow/segments import SegHeaderSize
from ../cow/private/fsops import renameFileAtomic

proc scanAll(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} =
  true

proc runSegmentSuite(dir: string) =
  let s = openSegmentStore(dir = dir, createDir = true, deleteData = dir.len > 0).get()
  var locs: seq[(uint64, SegmentLoc, string)]

  # Append across 12 segments to exercise FD LRU eviction too.
  for seg in 1'u64 .. 12'u64:
    for i in 0 ..< 15:
      let payload = "seg=" & $seg & ",idx=" & $i & ",body=0123456789abcdef"
      let loc = s.append(seg, cowBytes(payload), sync = false).get()
      locs.add((seg, loc, payload))
    let idxPayload = cowBytes("index-for-seg-" & $seg)
    s.sealIndex(seg, idxPayload, sync = true).get()
    check s.hasIndex(seg)

  check s.listSegments().len == 12
  check s.totalBytes() > 0'u64

  # Random pread across all 12 segments (exercises read-FD LRU rotation).
  for item in locs:
    let got = s.read(item[1]).get()
    check cowString(got) == item[2]

  for seg in 1'u64 .. 12'u64:
    let idxBytes = s.readIndex(seg).get()
    check cowString(idxBytes) == "index-for-seg-" & $seg

  # O(1) dropSegment reclaims space cleanly.
  let bytesBefore = s.totalBytes()
  s.dropSegment(1'u64).get()
  s.dropSegment(2'u64).get()
  check s.listSegments().len == 10
  check s.totalBytes() < bytesBefore
  check s.read(locs[0][1]).isErr

  # Crash with torn tail on a new unsealed hot segment -> iterRecords recovers & truncates!
  let hotSeg = 13'u64
  var hotExpected: seq[string]
  for i in 0 ..< 5:
    let p = "hot-" & $i
    discard s.append(hotSeg, cowBytes(p)).get()
    hotExpected.add(p)
  s.crash(corruptSegId = hotSeg, corruptTail = true).get()

  var recovered: seq[string]
  let scanRes = s.iterRecords(
    hotSeg,
    proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} =
      recovered.add(cowString(data))
      true,
  ).get()
  check scanRes.truncatedTail
  check scanRes.count == 5
  check recovered == hotExpected

  # Appending AFTER torn-tail truncation works cleanly and scans without truncation!
  let postLoc = s.append(hotSeg, cowBytes("after-recovery")).get()
  check cowString(s.read(postLoc).get()) == "after-recovery"
  var recovered2: seq[string]
  let scanRes2 = s.iterRecords(
    hotSeg,
    proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} =
      recovered2.add(cowString(data))
      true,
  ).get()
  check not scanRes2.truncatedTail
  check scanRes2.count == 6
  check recovered2[^1] == "after-recovery"

  s.close()

suite "nim-cow SegmentStore: append-only CRC32 segments, pread, atomic idx, O(1) drop, crash DST":
  test "sealIndex needs a segment and reopen checks sealed data headers":
    let dir = getTempDir() / ("nim_cow_sealed_header_" & $getCurrentProcessId())
    defer:
      if dirExists(dir): removeDir(dir)
    for location in ["", dir]:
      let s = openSegmentStore(location).get()
      defer: s.close()
      let missing = s.sealIndex(3, cowBytes("index"))
      check missing.isErr and missing.error.kind == cowNotFound
      check not s.hasIndex(3)
      check s.totalBytes() == 0
      discard s.append(1, "payload").get()
      s.sealIndex(1, cowBytes("index")).get()

    let path = dir / "seg_0000000000000001.dat"
    let good = readFile(path)
    var damaged = good
    damaged[10] = char(uint8(damaged[10]) xor 1'u8)
    for data in [damaged, good[0 ..< SegHeaderSize - 1], ""]:
      writeFile(path, data)
      let opened = openSegmentStore(dir)
      check opened.isErr and opened.error.kind == cowCorrupt
      check readFile(path) == data
      if opened.isOk: opened.get().close()
    removeFile(path)
    let absent = openSegmentStore(dir)
    check absent.isErr and absent.error.kind == cowCorrupt
    if absent.isOk: absent.get().close()
    writeFile(path, good)
    let reopened = openSegmentStore(dir).get()
    defer: reopened.close()
    check reopened.readIndex(1).get() == cowBytes("index")

  test "rotation cannot hide a torn record, replaced header or missing file":
    let dir = getTempDir() / ("nim_cow_rotated_data_" & $getCurrentProcessId())
    defer:
      if dirExists(dir): removeDir(dir)
    let path = dir / "seg_0000000000000001.dat"
    for change in ["short", "header", "replaced", "missing"]:
      for action in ["append", "seal", "async seal"]:
        let s = openSegmentStore(dir, deleteData = true, verifyExternalChanges = true).get()
        defer: s.close()
        let loc = s.append(1, "first").get()
        discard s.append(2, "other").get()
        var data = readFile(path)
        case change
        of "short": data.setLen(data.len - 1)
        of "header": data[10] = char(uint8(data[10]) xor 1'u8)
        of "replaced": data = readFile(dir / "seg_0000000000000002.dat")
        else: discard
        if change == "missing": removeFile(path)
        else: writeFile(path, data)
        if action == "append":
          check s.append(1, "more").isErr
        else:
          check s.sealIndex(1, [], sync = action == "seal").isErr
          check not s.hasIndex(1)
        if change == "missing":
          check not fileExists(path)
        else:
          check readFile(path) == data
        if change == "header":
          s.crash().get()
          let read = s.read(loc)
          check read.isErr and read.error.kind == cowCorrupt

  test "sync and rotation report changed files and retry outstanding data":
    let dir = getTempDir() / ("nim_cow_sync_changed_" & $getCurrentProcessId())
    defer:
      if dirExists(dir): removeDir(dir)
    let path = dir / "seg_0000000000000001.dat"
    proc onSync(ctx: pointer, s: SegmentStore, id: uint64) {.nimcall, gcsafe, raises: [].} =
      inc cast[ptr int](ctx)[]
    for rotated in [false, true]:
      for change in ["short", "header", "replaced", "missing"]:
        var syncs = 0
        let s = openSegmentStore(dir, deleteData = true, verifyExternalChanges = true, hooks = chainSegmentHooks(
          SegmentHooks(ctx: addr syncs, onSync: onSync), syncOnRotate()
        )).get()
        defer: s.close()
        s.syncSegment(99).get()
        discard s.append(0, "removed").get()
        s.dropSegment(0).get()
        s.syncSegment(0).get()
        check syncs == 0
        discard s.append(2, "other", sync = true).get()
        discard s.append(1, "first").get()
        if rotated:
          discard s.iterRecords(1, scanAll).get() # closes the active writer
        let good = readFile(path)
        case change
        of "short": writeFile(path, good[0 ..< good.high])
        of "header":
          var damaged = good
          damaged[10] = char(uint8(damaged[10]) xor 1'u8)
          writeFile(path, damaged)
        of "replaced": writeFile(path, readFile(dir / "seg_0000000000000002.dat"))
        else: moveFile(path, dir / "saved")
        check s.syncSegment(1).isErr
        check syncs == 0
        check s.append(3, "rotate", sync = true).isErr
        check syncs == 0
        if change == "missing":
          check not fileExists(path)
          check s.closeChecked().isErr
          moveFile(dir / "saved", path)
        else:
          writeFile(path, good)
          s.closeChecked().get()
          check syncs == 1

  test "an active writer refuses a changed header or detached descriptor":
    let dir = getTempDir() / ("nim_cow_active_changed_" & $getCurrentProcessId())
    defer:
      if dirExists(dir): removeDir(dir)
    let path = dir / "seg_0000000000000001.dat"
    proc onAppend(
        ctx: pointer, s: SegmentStore, ev: SegmentAppendEvent
    ): Result[void, CowError] {.nimcall, gcsafe, raises: [].} =
      inc cast[ptr int](ctx)[]
      ok()
    for change in ["header", "replaced", "missing", "copy"]:
      var appends = 0
      let s = openSegmentStore(dir, deleteData = true, verifyExternalChanges = true,
        hooks = SegmentHooks(ctx: addr appends, onAppend: onAppend)).get()
      defer: s.close()
      discard s.append(2, "other").get()
      discard s.append(1, "first").get()
      let before = s.totalBytes()
      let good = readFile(path)
      var data = good
      case change
      of "header": data[10] = char(uint8(data[10]) xor 1'u8)
      of "replaced": data = readFile(dir / "seg_0000000000000002.dat")
      else: moveFile(path, dir / "old")
      if change != "missing": writeFile(path, data)
      check s.append(1, "after", sync = true).isErr
      check s.totalBytes() == before
      check appends == 2
      if change == "missing": check not fileExists(path)
      else: check readFile(path) == data
      if change in ["missing", "copy"]:
        check readFile(dir / "old") == good
        removeFile(dir / "old")

  test "read and scan detect missing, shortened and replaced live segments":
    let dir = getTempDir() / ("nim_cow_read_changed_" & $getCurrentProcessId())
    defer:
      if dirExists(dir): removeDir(dir)
    let path = dir / "seg_0000000000000001.dat"
    for sealed in [false, true]:
      for change in ["short", "empty", "long", "header", "replaced", "missing"]:
        let s = openSegmentStore(dir, deleteData = true, verifyExternalChanges = true).get()
        defer: s.close()
        discard s.append(2, "other").get()
        discard s.append(2, "final").get()
        let first = s.append(1, "first").get()
        let last = s.append(1, "final").get()
        if sealed: s.sealIndex(1, []).get()
        check s.readString(first).get() == "first" # populate the descriptor cache
        var data = readFile(path)
        case change
        of "short": data.setLen(int(last.offset))
        of "empty": data.setLen(0)
        of "long": data.add("more")
        of "header": data[10] = char(uint8(data[10]) xor 1'u8)
        of "replaced": data = readFile(dir / "seg_0000000000000002.dat")
        else: moveFile(path, dir / "old")
        if change != "missing": writeFile(path, data)
        let cached = s.read(first)
        check cached.isErr and cached.error.kind == cowCorrupt
        let fresh = s.read(first, verifyCrc = false)
        check fresh.isErr and fresh.error.kind == cowCorrupt
        var visited = 0
        let scan = s.iterRecords(1,
          proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} =
            inc visited
            true)
        check scan.isErr and scan.error.kind == cowCorrupt
        check visited == 0
        if change == "missing":
          check not fileExists(path)
          moveFile(dir / "old", path)
        else:
          check readFile(path) == data
        s.dropSegment(1).get()
        check s.iterRecords(1, scanAll).get().count == 0
        check s.iterRecords(99, scanAll).get().count == 0

  test "losing an index does not reopen a sealed segment for writes or tail repair":
    let dir = getTempDir() / ("nim_cow_lost_index_" & $getCurrentProcessId())
    defer:
      if dirExists(dir): removeDir(dir)
    let s = openSegmentStore(dir).get()
    defer: s.close()
    discard s.append(1, "first").get()
    discard s.append(1, "final").get()
    s.sealIndex(1, []).get()
    let path = dir / "seg_0000000000000001.dat"
    removeFile(dir / "seg_0000000000000001.idx")
    var data = readFile(path)
    check s.append(1, "more").isErr
    check readFile(path) == data
    data[^1] = char(uint8(data[^1]) xor 1'u8)
    writeFile(path, data)
    let scan = s.iterRecords(1, scanAll, allowTruncateCorruptMid = true)
    check scan.isErr and scan.error.kind == cowCorrupt
    check readFile(path) == data

  test "tail repair refuses a file replaced during the scan":
    let dir = getTempDir() / ("nim_cow_scan_swap_" & $getCurrentProcessId())
    defer:
      if dirExists(dir): removeDir(dir)
    proc runSwap(dir, change: string) =
      let path = dir / "seg_0000000000000001.dat"
      let saved = dir / "saved"
      let swap = dir / "swap"
      let s = openSegmentStore(dir, deleteData = true).get()
      defer: s.close()
      discard s.append(1, "first").get()
      s.crash(corruptSegId = 1, corruptTail = true).get()
      let torn = readFile(path)
      discard s.append(2, newSeq[byte](torn.len - SegHeaderSize - SegRecordHeaderSize)).get()
      var replacement = readFile(dir / "seg_0000000000000002.dat")
      if change == "same header":
        replacement[0 ..< SegHeaderSize] = torn[0 ..< SegHeaderSize]
      elif change == "empty":
        replacement.setLen(0)
      if change != "missing": writeFile(swap, replacement)
      var swapped = false
      let scan = s.iterRecords(1,
        proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} =
          swapped = renameFileAtomic(path, saved).isOk and
            (change == "missing" or renameFileAtomic(swap, path).isOk)
          swapped)
      require swapped
      check scan.isErr and scan.error.kind == cowCorrupt
      check readFile(saved) == torn
      if change == "missing":
        check not fileExists(path)
      else:
        check readFile(path) == replacement
        removeFile(path)
      moveFile(saved, path)
      check s.iterRecords(1, scanAll).get().truncatedTail
    for change in ["different", "same header", "empty", "missing"]:
      runSwap(dir, change)

  test "sync waits for recovery of a known torn tail":
    let dir = getTempDir() / ("nim_cow_sync_torn_" & $getCurrentProcessId())
    defer:
      if dirExists(dir): removeDir(dir)
    proc onSync(ctx: pointer, s: SegmentStore, id: uint64) {.nimcall, gcsafe, raises: [].} =
      inc cast[ptr int](ctx)[]
    for location in ["", dir]:
      var syncs = 0
      let s = openSegmentStore(location, hooks = chainSegmentHooks(
        SegmentHooks(ctx: addr syncs, onSync: onSync), syncOnRotate()
      )).get()
      defer: s.close()
      discard s.append(1, "first").get()
      s.crash(corruptTail = true).get()
      check s.syncSegment(1).isErr
      check syncs == 0
      check s.iterRecords(1, scanAll).get().truncatedTail
      s.closeChecked().get()
      check syncs == 1

  test "RAM virtual-disk mode":
    runSegmentSuite("")

  test "real directory mode with reopen and FD LRU":
    proc runDisk() =
      let dir = getTempDir() / ("nim_cow_segments_test_" & $getCurrentProcessId())
      if dirExists(dir):
        removeDir(dir)
      defer:
        if dirExists(dir):
          removeDir(dir)
      runSegmentSuite(dir)

      # Reopen from disk and verify surviving segments remain intact!
      let s2 = openSegmentStore(dir = dir, createDir = false).get()
      defer:
        s2.close()
      check s2.listSegments() == @[3'u64, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
      check cowString(s2.readIndex(3'u64).get()) == "index-for-seg-3"
      var count13 = 0
      let sr = s2.iterRecords(
        13'u64,
        proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} =
          inc count13
          true,
      ).get()
      check not sr.truncatedTail and count13 == 6
    runDisk()

  test "preadIndexBody with length=0 still validates closed store, missing index, and offset bounds":
    # Regression (L1): preadIndexBody(..., length = 0) previously returned ok(@[])
    # before acquiring lock or checking closed state, index existence, or offset bounds.
    let s = openSegmentStore().get()
    let missingRes = s.preadIndexBody(999'u64, 0'i64, 0)
    check missingRes.isErr and missingRes.error.kind == cowNotFound
    discard s.append(1'u64, "payload").get()
    s.sealIndex(1'u64, cowBytes("idxbody")).get()
    check s.preadIndexBody(1'u64, 0'i64, 0).get().len == 0
    check s.preadIndexBody(1'u64, 7'i64, 0).get().len == 0
    let oobRes = s.preadIndexBody(1'u64, 8'i64, 0)
    check oobRes.isErr and oobRes.error.kind == cowInvalidArg
    s.close()
    let closedRes = s.preadIndexBody(1'u64, 0'i64, 0)
    check closedRes.isErr and closedRes.error.kind == cowClosed

  when compileOption("threads"):
    test "concurrent unlocked SegmentStore.read across FD LRU eviction, live appends, and drops":
      let dir = getTempDir() / ("nim_cow_seg_mt_pread_" & $getCurrentProcessId())
      if dirExists(dir):
        removeDir(dir)
      defer:
        if dirExists(dir):
          removeDir(dir)
      let s = openSegmentStore(dir, maxOpenReadFds = 8).get()
      defer: s.close()

      # Populate 14 segments (> MaxOpenReadFds = 8) so readers continuously churn
      # the refcounted ReadFdBox LRU while reading concurrently unlocked.
      const NumSegs = 14
      const RecsPerSeg = 20
      var locs = newSeq[tuple[loc: SegmentLoc, expected: string]]()
      for seg in 1'u64 .. uint64(NumSegs):
        for r in 0 ..< RecsPerSeg:
          let payload = "seg-" & $seg & "-rec-" & $r & "-" & repeat("x", 128 + (r * 17) mod 256)
          let loc = s.append(seg, payload).get()
          locs.add((loc, payload))
      # Seal half of them and keep the rest writable for concurrent appends.
      for seg in 1'u64 .. 7'u64:
        s.sealIndex(seg, cowBytes("idx-" & $seg)).get()

      type
        SegReaderArg = object
          store: SegmentStore
          locsPtr: ptr UncheckedArray[tuple[loc: SegmentLoc, expected: string]]
          locsLen: int
          tid: int
          errs: ptr Atomic[int]
        SegWriterArg = object
          store: SegmentStore
          errs: ptr Atomic[int]

      proc segReaderWorker(arg: SegReaderArg) {.thread.} =
        for iter in 0 ..< 400:
          let idx = (arg.tid * 97 + iter * 13) mod arg.locsLen
          let item = arg.locsPtr[idx]
          let res = arg.store.readString(item.loc)
          if res.isErr:
            # Segments 13 and 14 are dropped concurrently by the writer thread.
            if item.loc.segId >= 13'u64 and res.error.kind in {cowNotFound, cowStaleHandle}:
              continue
            discard arg.errs[].fetchAdd(1, moRelaxed)
          elif res.value != item.expected:
            discard arg.errs[].fetchAdd(1, moRelaxed)

      proc segWriterWorker(arg: SegWriterArg) {.thread.} =
        # Concurrently append to active segments 8..12 and drop segments 13..14
        # while 6 reader threads hammer pread unlocked.
        for i in 0 ..< 80:
          let segId = 8'u64 + uint64(i mod 5)
          let r = arg.store.append(segId, "live-append-" & $i)
          if r.isErr:
            discard arg.errs[].fetchAdd(1, moRelaxed)
        for dropId in [13'u64, 14'u64]:
          let dr = arg.store.dropSegment(dropId)
          if dr.isErr:
            discard arg.errs[].fetchAdd(1, moRelaxed)

      var errs: Atomic[int]
      errs.store(0, moRelaxed)
      var readers: array[6, Thread[SegReaderArg]]
      var writer: Thread[SegWriterArg]
      for t in 0 ..< readers.len:
        createThread(
          readers[t],
          segReaderWorker,
          SegReaderArg(
            store: s,
            locsPtr: cast[ptr UncheckedArray[tuple[loc: SegmentLoc, expected: string]]](addr locs[0]),
            locsLen: locs.len,
            tid: t,
            errs: addr errs,
          ),
        )
      createThread(writer, segWriterWorker, SegWriterArg(store: s, errs: addr errs))
      for t in 0 ..< readers.len:
        joinThread(readers[t])
      joinThread(writer)
      check errs.load(moAcquire) == 0

    test "concurrent crash() waking after closeChecked() during iterRecords returns cowClosed":
      let dir = getTempDir() / ("nim_cow_seg_crash_close_" & $getCurrentProcessId())
      if dirExists(dir): removeDir(dir)
      defer:
        if dirExists(dir): removeDir(dir)

      type
        IterHoldArg = object
          storeId: uint32
          entered: ptr Atomic[bool]
          release: ptr Atomic[bool]
          iterOk: ptr Atomic[bool]

        CrashArg = object
          storeId: uint32
          gotClosed: ptr Atomic[bool]

      proc iterHoldWorker(a: IterHoldArg) {.thread, gcsafe.} =
        let sr = segmentStoreById(a.storeId)
        if sr.isErr:
          return
        let st = sr.value
        let r = st.iterRecords(
          1'u64,
          proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} =
            a.entered[].store(true, moRelease)
            while not a.release[].load(moAcquire):
              sleep(1)
            true
        )
        if r.isOk:
          a.iterOk[].store(true, moRelease)

      proc crashRaceWorker(a: CrashArg) {.thread, gcsafe.} =
        let sr = segmentStoreById(a.storeId)
        if sr.isErr:
          return
        let r = sr.value.crash(corruptTail = true)
        if r.isErr and r.error.kind == cowClosed:
          a.gotClosed[].store(true, moRelease)

      proc closeRaceWorker(storeId: uint32) {.thread, gcsafe.} =
        let sr = segmentStoreById(storeId)
        if sr.isOk:
          discard sr.value.closeChecked()

      var loc1: SegmentLoc
      block:
        let s = openSegmentStore(dir).get()
        loc1 = s.append(1'u64, "survives-close-crash-race", sync = true).get()

        var entered, release, iterOk, gotClosed: Atomic[bool]
        entered.store(false, moRelease)
        release.store(false, moRelease)
        iterOk.store(false, moRelease)
        gotClosed.store(false, moRelease)

        var iterThr: Thread[IterHoldArg]
        var crashThr: Thread[CrashArg]
        var closeThr: Thread[uint32]

        createThread(iterThr, iterHoldWorker, IterHoldArg(
          storeId: s.id, entered: addr entered, release: addr release, iterOk: addr iterOk
        ))
        while not entered.load(moAcquire):
          sleep(1)

        # Start crash() while activeIters == 1, let it block on closeCond, then closeChecked()!
        createThread(crashThr, crashRaceWorker, CrashArg(
          storeId: s.id, gotClosed: addr gotClosed
        ))
        sleep(15)
        createThread(closeThr, closeRaceWorker, s.id)
        sleep(15)

        release.store(true, moRelease)
        joinThread(iterThr)
        joinThread(crashThr)
        joinThread(closeThr)

        check iterOk.load(moAcquire)
        check gotClosed.load(moAcquire)

      # Reopen must find clean segment 1 with zero torn tail written after close!
      let s2 = openSegmentStore(dir).get()
      defer: s2.close()
      check s2.readString(loc1).get() == "survives-close-crash-race"

  test "default verifyExternalChanges=false still catches CRC32 bit-rot, torn tails, pending drops, and reopen tamper":
    let dir = getTempDir() / ("nim_cow_seg_verify_default_" & $getCurrentProcessId())
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)
    block:
      let s = openSegmentStore(dir, deleteData = true).get()
      defer: s.close()
      let loc = s.append(1'u64, "hello-world-payload", sync = true).get()
      check s.readString(loc).get() == "hello-world-payload"
      # Flip payload byte in place: default read() still verifies record CRC32!
      let p = dir / "seg_0000000000000001.dat"
      var raw = readFile(p)
      let flipPos = int(loc.offset) + SegRecordHeaderSize + 2
      raw[flipPos] = char(uint8(raw[flipPos]) xor 0xFF'u8)
      writeFile(p, raw)
      let bad = s.read(loc)
      check bad.isErr and bad.error.kind == cowBitRot
      # Restore payload, then place a .drop marker + crash() -> pendingDrops blocks append!
      raw[flipPos] = char(uint8(raw[flipPos]) xor 0xFF'u8)
      writeFile(p, raw)
      writeFile(dir / "seg_0000000000000001.drop", "")
      s.crash().get()
      let blocked = s.append(1'u64, "blocked-by-pending-drop")
      check blocked.isErr and blocked.error.kind == cowIo
    # Reopening cleans up the pending drop marker and removes segment 1 cleanly.
    block:
      let s2 = openSegmentStore(dir).get()
      defer: s2.close()
      check s2.listSegments().len == 0
      let l2 = s2.append(2'u64, "survives-torn", sync = true).get()
      s2.crash(corruptSegId = 2'u64, corruptTail = true).get()
      # Reopening recovers the torn tail automatically.
      s2.close()
      let s3 = openSegmentStore(dir).get()
      defer: s3.close()
      # The repair dropped bytes, so the segment has a new incarnation: the old
      # locator fails cleanly and the record keeps its offset under the new one.
      check s3.readString(l2).error.kind == cowStaleHandle
      var found: seq[SegmentLoc]
      discard s3.iterRecords(
        2'u64,
        proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} =
          {.cast(gcsafe).}:
            found.add(loc)
          true,
      ).get()
      check found.len == 1 and found[0].offset == l2.offset
      check found[0].incarnation != l2.incarnation
      check s3.readString(found[0]).get() == "survives-torn"
