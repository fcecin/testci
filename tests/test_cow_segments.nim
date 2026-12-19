import std/[os, strutils, tables, unittest]
when compileOption("threads"):
  import std/atomics
when defined(posix):
  import std/posix
import ../cow
from ../cow/segments import SegHeaderSize, SegHeaderSlotSize, SegIdxHeaderSize

proc flipBothHeaderSlots(data: var string) =
  ## Changes the incarnation in both `.dat` header slots, so no slot is valid.
  for slot in 0 .. 1:
    let pos = slot * SegHeaderSlotSize + 10
    data[pos] = char(uint8(data[pos]) xor 1'u8)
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
    damaged.flipBothHeaderSlots()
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
        of "header": data.flipBothHeaderSlots()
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
          damaged.flipBothHeaderSlots()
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
      of "header": data.flipBothHeaderSlots()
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
        of "header": data.flipBothHeaderSlots()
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
      # The repair keeps the incarnation and bumps tailTruncCount, so the
      # synced record keeps its locator.
      check s3.readString(l2).get() == "survives-torn"
      var found: seq[SegmentLoc]
      discard s3.iterRecords(
        2'u64,
        proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} =
          {.cast(gcsafe).}:
            found.add(loc)
          true,
      ).get()
      check found.len == 1 and found[0].offset == l2.offset
      check found[0].incarnation == l2.incarnation
      check found[0].payloadCrc == l2.payloadCrc
      check found[0].tailTruncCount == l2.tailTruncCount + 1'u32
      check s3.readString(found[0]).get() == "survives-torn"

# --- Milestone 2: tail-repair locators, read-only mode, cursors, scrub -------

proc m2SegDir(tag: string): string =
  getTempDir() / ("cow_m2_seg_" & tag & "_" & $getCurrentProcessId())

proc m2Files(dir: string): Table[string, string] =
  ## Every file in `dir` with its bytes (recording `.lock` by presence so
  ## Windows does not fail with `ERROR_SHARING_VIOLATION` on an exclusively
  ## locked `.lock` handle).
  for kind, p in walkDir(dir):
    if kind == pcFile:
      let name = extractFilename(p)
      if name == ".lock":
        result[name] = ""
      else:
        result[name] = readFile(p)

proc m2FlipByte(path: string, pos: int) =
  var raw = readFile(path)
  raw[pos] = char(uint8(raw[pos]) xor 0x5A'u8)
  writeFile(path, raw)

proc m2Le32(raw: string, off: int): uint32 =
  for i in 0 ..< 4:
    result = result or (uint32(uint8(raw[off + i])) shl (i * 8))

proc m2Le64(raw: string, off: int): uint64 =
  for i in 0 ..< 8:
    result = result or (uint64(uint8(raw[off + i])) shl (i * 8))

proc m2Recs(s: SegmentStore, segId: uint64): seq[(SegmentLoc, string)] =
  var outRecs: seq[(SegmentLoc, string)]
  discard s.iterRecords(
    segId,
    proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} =
      {.cast(gcsafe).}:
        outRecs.add((loc, cowString(data)))
      true,
  ).get()
  outRecs

suite "Milestone 2 SegmentStore: tail-repair locators, read-only mode, cursors, scrub, and day-1 APIs":
  test "CSEG has two 24-byte slots and a repair keeps the incarnation, bumps tailTruncCount in one slot, and keeps surviving locators across 1 and 2 crashes (disk reopen)":
    check sizeof(SegmentLoc) == 32 and SegHeaderSlotSize == 24 and SegHeaderSize == 48
    let dir = m2SegDir("ttc")
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)
    let datP = dir / "seg_0000000000000001.dat"
    var a, b, c: SegmentLoc
    block:
      let s = openSegmentStore(dir, deleteData = true).get()
      a = s.append(1'u64, "alpha", sync = true).get()
      b = s.append(1'u64, "bravo", sync = true).get()
      check a.tailTruncCount == 0'u32 and b.incarnation == a.incarnation
      let raw = readFile(datP)
      check m2Le32(raw, 16) == 0'u32 and m2Le64(raw, 8) == a.incarnation
      check raw[0 ..< SegHeaderSlotSize] == raw[SegHeaderSlotSize ..< SegHeaderSize]
      s.crash(corruptSegId = 1'u64, corruptTail = true).get()
      s.close()
    block:
      let s = openSegmentStore(dir).get()
      # The first repair writes slot 1 only. Slot 0 keeps the old count.
      check m2Le32(readFile(datP), 16) == 0'u32
      check m2Le32(readFile(datP), SegHeaderSlotSize + 16) == 1'u32
      check m2Le64(readFile(datP), SegHeaderSlotSize + 8) == a.incarnation
      check s.readString(a).get() == "alpha" and s.readString(b).get() == "bravo"
      c = s.append(1'u64, "charlie", sync = true).get()
      check c.incarnation == a.incarnation and c.tailTruncCount == 1'u32
      s.crash(corruptSegId = 1'u64, corruptTail = true).get()
      s.close()
    block:
      let s = openSegmentStore(dir).get()
      defer: s.close()
      # The second repair writes slot 0 only.
      check m2Le32(readFile(datP), 16) == 2'u32
      check m2Le32(readFile(datP), SegHeaderSlotSize + 16) == 1'u32
      check s.readString(a).get() == "alpha"
      check s.readString(b).get() == "bravo"
      check s.readString(c).get() == "charlie"
      let d = s.append(1'u64, "delta", sync = true).get()
      check d.tailTruncCount == 2'u32
      let recs = m2Recs(s, 1'u64)
      check recs.len == 4 and recs[3][1] == "delta"
      check recs[0][0].payloadCrc == a.payloadCrc and recs[2][0].payloadCrc == c.payloadCrc

  test "an in-process iterRecords repair keeps surviving locators across 2 crashes (disk and RAM)":
    let dir = m2SegDir("ttc_iter")
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)
    for d in [dir, ""]:
      let s = openSegmentStore(d, deleteData = d.len > 0).get()
      defer: s.close()
      var kept: seq[(SegmentLoc, string)]
      for round in 0 ..< 2:
        for i in 0 ..< 3:
          let p = "round" & $round & "-rec" & $i
          kept.add((s.append(9'u64, p, sync = true).get(), p))
        s.crash(corruptSegId = 9'u64, corruptTail = true).get()
        let ir = s.iterRecords(9'u64, scanAll).get()
        check ir.truncatedTail and ir.count == kept.len
        for item in kept:
          check s.readString(item[0]).get() == item[1]
      let last = s.append(9'u64, "after", sync = true).get()
      check last.incarnation == kept[0][0].incarnation
      check last.tailTruncCount == 2'u32

  test "a locator of a cut record never reads a same-length replacement, a record over its offset, or bytes past the end":
    let dir = m2SegDir("stale")
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)
    var keepA, lostA, keepB, lostB1, lostB2: SegmentLoc
    block:
      let s = openSegmentStore(dir, deleteData = true).get()
      keepA = s.append(2'u64, "keep", sync = true).get()
      lostA = s.append(2'u64, "LOST-AAAA", sync = true).get()
      keepB = s.append(6'u64, "keep", sync = true).get()
      lostB1 = s.append(6'u64, "LOST-B1", sync = true).get()
      lostB2 = s.append(6'u64, "LOST-B2", sync = true).get()
      s.close()
    # Damage the tail records. A reopen finds no intact record after the first
    # bad one, so it cuts them as a torn tail.
    m2FlipByte(dir / "seg_0000000000000002.dat", int(lostA.offset) + SegRecordHeaderSize + 1)
    m2FlipByte(dir / "seg_0000000000000006.dat", int(lostB1.offset) + SegRecordHeaderSize + 1)
    m2FlipByte(dir / "seg_0000000000000006.dat", int(lostB2.offset) + SegRecordHeaderSize + 1)
    let s = openSegmentStore(dir).get()
    defer: s.close()
    check s.segmentDataBytes(2'u64) == uint64(lostA.offset)
    check s.segmentDataBytes(6'u64) == uint64(lostB1.offset)
    check s.readString(keepA).get() == "keep" and s.readString(keepB).get() == "keep"
    # Past the end of the repaired data.
    check s.readString(lostA).error.kind == cowStaleHandle
    check s.readString(lostB2).error.kind == cowStaleHandle
    # A same-length replacement at the same offset.
    let repl = s.append(2'u64, "LOST-BBBB", sync = true).get()
    check repl.offset == lostA.offset and repl.len == lostA.len
    check repl.incarnation == lostA.incarnation
    check s.readString(lostA).error.kind == cowStaleHandle
    check s.readString(repl).get() == "LOST-BBBB"
    # A wildcard locator (incarnation 0) only checks the bounds and the CRCs.
    var wild = lostA
    wild.incarnation = 0'u64
    check s.readString(wild).get() == "LOST-BBBB"
    # A longer record starts at the offset of `lostB1` and covers `lostB2`.
    let big = s.append(6'u64, repeat('Z', 64), sync = true).get()
    check big.offset == lostB1.offset
    check uint64(lostB2.offset) < uint64(big.offset) + uint64(SegRecordHeaderSize) + uint64(big.len)
    check s.readString(lostB1).error.kind == cowStaleHandle
    check s.readString(lostB2).error.kind == cowStaleHandle
    check s.readString(big).get() == repeat('Z', 64)

  test "a zone map saved before a tail cut is stale after same-size regrowth (saved and in-memory maps)":
    let dir = m2SegDir("zmcut")
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)
    let datP = dir / "seg_0000000000000003.dat"
    var zm = initZoneMap(3'u64, @[(field: "topic", expectedItems: 16, fpRate: 0.01)])
    var last: SegmentLoc
    var sizeBefore = 0'u64
    block:
      let s = openSegmentStore(dir, deleteData = true).get()
      for i in 0 ..< 4:
        last = s.append(3'u64, "rec-" & $i & "-AAAA", sync = true).get()
        zm.observeLoc(last)
        zm.observeField("topic", "alpha")
      check not zm.stale
      s.saveZoneMaps(@[zm], name = "zm").get()
      sizeBefore = s.segmentDataBytes(3'u64)
      check s.pruneSegments(s.loadZoneMaps(name = "zm").get(),
        ZoneQuery(clauses: @[ZoneFieldClause(field: "topic", values: @["omega"])])).len == 0
      s.close()
    m2FlipByte(datP, int(last.offset) + SegRecordHeaderSize + 2)
    let s = openSegmentStore(dir).get()
    defer: s.close()
    check s.segmentDataBytes(3'u64) == uint64(last.offset)
    let repl = s.append(3'u64, "rec-3-BBBB", sync = true).get()
    check repl.offset == last.offset
    check s.segmentDataBytes(3'u64) == sizeBefore
    let q = ZoneQuery(clauses: @[ZoneFieldClause(field: "topic", values: @["omega"])])
    let loaded = s.loadZoneMaps(name = "zm").get()
    check loaded[0].stale
    check s.pruneSegments(loaded, q) == @[3'u64]
    check s.pruneSegments(@[zm], q) == @[3'u64]
    # A map built from the locators after the repair is fresh again.
    var fresh = initZoneMap(3'u64)
    for item in m2Recs(s, 3'u64):
      fresh.observeLoc(item[0])
    check not fresh.stale
    check fresh.segFingerprint == s.segmentFingerprint(3'u64)

  test "read-only SegmentStore never changes a byte on disk, hides dropped segments, and refuses every write":
    let dir = m2SegDir("ro")
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)
    var sealedLocs, liveLocs: seq[SegmentLoc]
    var droppedLoc: SegmentLoc
    block:
      let s = openSegmentStore(dir, deleteData = true).get()
      for i in 0 ..< 3:
        sealedLocs.add(s.append(1'u64, "sealed-" & $i, sync = true).get())
      s.sealIndex(1'u64, "idx-1").get()
      for i in 0 ..< 4:
        liveLocs.add(s.append(2'u64, "live-" & $i, sync = true).get())
      droppedLoc = s.append(3'u64, "doomed", sync = true).get()
      s.writeMeta("m", "meta-body").get()
      s.crash(corruptSegId = 2'u64, corruptTail = true).get()
      s.close()
    # An interrupted drop of segment 3 and leftover temp files.
    writeFile(dir / "seg_0000000000000003.drop", "")
    writeFile(dir / "meta_x.meta.tmp", "partial")
    writeFile(dir / "seg_0000000000000004.idx.tmp", "partial")
    removeFile(dir / ".lock")
    let before = m2Files(dir)
    block:
      let ro = openSegmentStore(dir, readOnly = true).get()
      check ro.isReadOnly and ro.stats().readOnly
      check ro.listSegments() == @[1'u64, 2'u64]
      check not ro.hasSegment(3'u64)
      check ro.read(droppedLoc).error.kind == cowNotFound
      for i, loc in sealedLocs:
        check ro.readString(loc).get() == "sealed-" & $i
      for i, loc in liveLocs:
        check ro.readString(loc).get() == "live-" & $i
      # The torn tail stays on disk; the store stops before it in memory.
      check ro.segmentDataBytes(2'u64) == uint64(liveLocs[^1].offset) + uint64(SegRecordHeaderSize) + uint64(liveLocs[^1].len)
      let ir = ro.iterRecords(2'u64, scanAll).get()
      check ir.count == 4
      check ro.readIndexString(1'u64).get() == "idx-1"
      check ro.readMetaString("m").get() == "meta-body"
      check ro.listMeta().get() == @["m"]
      let rep = ro.verify().get()
      check rep.segmentsChecked == 2 and rep.recordsChecked == 7'u64 and rep.indexesChecked == 1 and rep.metasChecked == 1
      var n = 0
      for item in ro.records(2'u64):
        check item.loc == liveLocs[n]
        inc n
      check n == 4
      check ro.append(2'u64, "x").error.kind == cowReadOnly
      check ro.syncSegment(2'u64).error.kind == cowReadOnly
      check ro.syncAll().error.kind == cowReadOnly
      check ro.sealIndex(2'u64, "i").error.kind == cowReadOnly
      check ro.sealSegment(2'u64).error.kind == cowReadOnly
      check ro.dropSegment(1'u64).error.kind == cowReadOnly
      check ro.writeMeta("m", "y").error.kind == cowReadOnly
      check ro.deleteMeta("m").error.kind == cowReadOnly
      check ro.crash().error.kind == cowReadOnly
      check ro.saveZoneMaps(@[initZoneMap(1'u64)]).error.kind == cowReadOnly
      ro.closeChecked().get()
    check m2Files(dir) == before
    check not fileExists(dir / ".lock")
    # A read-write reopen finishes the drop and repairs the tail as usual.
    let rw = openSegmentStore(dir).get()
    check rw.listSegments() == @[1'u64, 2'u64]
    check not fileExists(dir / "seg_0000000000000003.drop")
    check not fileExists(dir / "meta_x.meta.tmp")
    for i, loc in liveLocs:
      check rw.readString(loc).get() == "live-" & $i
    rw.close()

  test "read-only SegmentStore argument checks and shared directory lock":
    let dir = m2SegDir("rolock")
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)
    check openSegmentStore("", readOnly = true).error.kind == cowInvalidArg
    check openSegmentStore(dir, readOnly = true).error.kind == cowNotFound
    check not dirExists(dir)
    block:
      let rw = openSegmentStore(dir).get()
      discard rw.append(1'u64, "x", sync = true).get()
      check openSegmentStore(dir, readOnly = true, deleteData = true).error.kind == cowInvalidArg
      check openSegmentStore(dir, readOnly = true).error.kind == cowAlreadyLocked
      rw.close()
    block:
      let ro1 = openSegmentStore(dir, readOnly = true).get()
      let ro2 = openSegmentStore(dir, readOnly = true).get()
      check openSegmentStore(dir).error.kind == cowAlreadyLocked
      ro1.close()
      ro2.close()
    let rw2 = openSegmentStore(dir).get()
    rw2.close()

  when defined(posix):
    test "read-only SegmentStore opens, reads and scrubs a chmod 0555 directory":
      let dir = m2SegDir("chmod")
      if dirExists(dir): removeDir(dir)
      var loc: SegmentLoc
      block:
        let s = openSegmentStore(dir, deleteData = true).get()
        loc = s.append(1'u64, "frozen", sync = true).get()
        s.writeMeta("m", "v").get()
        s.close()
      removeFile(dir / ".lock")
      for kind, p in walkDir(dir):
        if kind == pcFile:
          discard chmod(p.cstring, Mode(0o444))
      discard chmod(dir.cstring, Mode(0o555))
      defer:
        discard chmod(dir.cstring, Mode(0o755))
        if dirExists(dir): removeDir(dir)
      let ro = openSegmentStore(dir, readOnly = true).get()
      check ro.readString(loc).get() == "frozen"
      check ro.verify().get().recordsChecked == 1'u64
      check ro.readMetaString("m").get() == "v"
      ro.close()
      check not fileExists(dir / ".lock")

  test "stats, getters, syncAll, sealSegment, listMeta, deleteMeta and string overloads (disk and RAM)":
    let dir = m2SegDir("api")
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)
    for d in [dir, ""]:
      let s = openSegmentStore(d, deleteData = d.len > 0).get()
      check not s.isClosed() and not s.isReadOnly()
      check s.dir == (if d.len > 0: normalizedPath(absolutePath(d)) else: "")
      discard s.append(1'u64, "one", sync = false).get()
      discard s.append(2'u64, "two", sync = false).get()
      discard s.append(3'u64, "three", sync = true).get()
      var st = s.stats()
      check st.totalSegments == 3 and st.sealedSegments == 0 and st.unsealedSegments == 3
      check st.unsyncedSegments == 2 and st.poisonedSegments == 0
      check st.datBytes == s.totalBytes() and st.idxBytes == 0'u64 and st.metaBytes == 0'u64
      check not st.readOnly and not st.closed
      check s.syncAll().get() == 2
      check s.stats().unsyncedSegments == 0
      check s.syncAll().get() == 0
      s.sealSegment(1'u64).get()
      check s.hasIndex(1'u64) and s.readIndexString(1'u64).get() == ""
      s.sealIndex(2'u64, "idx-two").get()
      check s.readIndexString(2'u64).get() == "idx-two"
      st = s.stats()
      check st.sealedSegments == 2 and st.unsealedSegments == 1 and st.idxBytes > 0'u64
      check st.datBytes + st.idxBytes == s.totalBytes()
      check s.hasSegment(1'u64) and not s.hasSegment(99'u64)
      s.writeMeta("Alpha", "one").get()
      s.writeMeta("beta", "two").get()
      check s.readMetaString("alpha").get() == "one"
      check s.listMeta().get() == @["alpha", "beta"]
      check s.stats().metaBytes > 0'u64
      check s.deleteMeta("ALPHA").get()
      check not s.deleteMeta("alpha").get()
      check s.deleteMeta("../x").error.kind == cowInvalidArg
      check s.listMeta().get() == @["beta"]
      let metaBytes = s.stats().metaBytes
      if d.len > 0:
        check not fileExists(d / "meta_alpha.meta")
        s.close()
        let re = openSegmentStore(d).get()
        check re.listMeta().get() == @["beta"]
        check re.stats().metaBytes == metaBytes
        check re.readIndexString(2'u64).get() == "idx-two"
        re.close()
        check re.isClosed() and re.stats().closed
      else:
        s.close()
        check s.isClosed() and s.stats().closed
        check s.listMeta().error.kind == cowClosed

  test "readView, SegmentCursor lifecycle (startOffset, tailing, torn tail, drop, close) and iterRecords startOffset":
    let dir = m2SegDir("cursor")
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)
    for d in [dir, ""]:
      let s = openSegmentStore(d, deleteData = d.len > 0).get()
      defer: s.close()
      var locs: seq[SegmentLoc]
      for i in 0 ..< 10:
        locs.add(s.append(5'u64, "r" & $i).get())
      var viewed = ""
      s.readView(locs[3], proc(data: openArray[byte]) {.gcsafe, raises: [].} =
        {.cast(gcsafe).}:
          viewed = cowString(data)
      ).get()
      check viewed == "r3"
      var stale = locs[3]
      stale.payloadCrc = stale.payloadCrc xor 1'u32
      check s.readView(stale, proc(data: openArray[byte]) {.gcsafe, raises: [].} = discard).error.kind == cowStaleHandle

      let c = s.openSegmentCursor(5'u64).get()
      var i = 0
      while c.valid():
        check c.loc() == locs[i]
        check c.dataString() == "r" & $i and cowString(c.data()) == "r" & $i
        inc i
        discard c.next()
      check i == 10 and c.status().isOk and not c.truncatedTail
      # The cursor follows records that `append` adds after it reached the end.
      let tail = s.append(5'u64, "r10").get()
      check c.next() and c.loc() == tail and c.dataString() == "r10"
      check not c.next()
      c.close()
      c.close()
      check not c.valid() and not c.next()

      let c2 = s.openSegmentCursor(5'u64, startOffset = locs[4].offset).get()
      check c2.valid() and c2.loc() == locs[4]
      c2.close()
      let atEnd = s.openSegmentCursor(5'u64, startOffset = uint32(s.segmentDataBytes(5'u64))).get()
      check not atEnd.valid() and atEnd.status().isOk
      atEnd.close()
      check s.openSegmentCursor(5'u64, startOffset = locs[4].offset + 1'u32).error.kind == cowInvalidArg
      check s.openSegmentCursor(77'u64).error.kind == cowNotFound

      var fromSix: seq[string]
      let ir = s.iterRecords(
        5'u64,
        proc(loc: SegmentLoc, data: openArray[byte]): bool {.gcsafe, raises: [].} =
          {.cast(gcsafe).}:
            fromSix.add(cowString(data))
          true,
        startOffset = locs[6].offset,
      ).get()
      check ir.count == 5 and fromSix == @["r6", "r7", "r8", "r9", "r10"]
      check s.iterRecords(5'u64, scanAll, startOffset = locs[6].offset + 3'u32).error.kind == cowInvalidArg

      # A sealed segment streams the same way.
      s.sealSegment(5'u64).get()
      var sealedCount = 0
      for item in s.records(5'u64):
        inc sealedCount
      check sealedCount == 11

      # A torn tail of an unsealed segment ends the cursor without an error.
      for j in 0 ..< 3:
        discard s.append(7'u64, "t" & $j).get()
      s.crash(corruptSegId = 7'u64, corruptTail = true).get()
      let ct = s.openSegmentCursor(7'u64).get()
      var tornCount = 0
      while ct.valid():
        inc tornCount
        discard ct.next()
      check tornCount == 3 and ct.truncatedTail and ct.status().isOk
      ct.close()

      # A drop stops the cursor at the next step with cowStaleHandle.
      for j in 0 ..< 3:
        discard s.append(8'u64, "d" & $j).get()
      let cd = s.openSegmentCursor(8'u64).get()
      check cd.valid()
      s.dropSegment(8'u64).get()
      check not cd.next()
      check cd.status().error.kind == cowStaleHandle
      cd.close()

    # A closed store stops the cursor with cowClosed.
    let s2 = openSegmentStore().get()
    discard s2.append(1'u64, "a").get()
    discard s2.append(1'u64, "b").get()
    let cc = s2.openSegmentCursor(1'u64).get()
    s2.close()
    check not cc.next()
    check cc.status().error.kind == cowClosed
    cc.close()

  test "verify scrubs records, indexes and metadata without any change and reports each kind of damage":
    let dir = m2SegDir("verify")
    if dirExists(dir): removeDir(dir)
    defer:
      if dirExists(dir): removeDir(dir)
    let s = openSegmentStore(dir, deleteData = true).get()
    defer: s.close()
    var locs: seq[SegmentLoc]
    for i in 0 ..< 3:
      discard s.append(1'u64, "sealed-" & $i, sync = true).get()
    s.sealIndex(1'u64, "idx-body").get()
    for i in 0 ..< 5:
      locs.add(s.append(2'u64, "live-record-" & $i, sync = true).get())
    s.writeMeta("m", "meta-body").get()
    let before = m2Files(dir)
    let rep = s.verify().get()
    check rep.segmentsChecked == 2 and rep.recordsChecked == 8'u64
    check rep.indexesChecked == 1 and rep.metasChecked == 1
    check rep.totalBytesChecked >= s.totalBytes()
    check m2Files(dir) == before
    let datP = dir / "seg_0000000000000002.dat"
    let idxP = dir / "seg_0000000000000001.idx"
    let metaP = dir / "meta_m.meta"
    # Payload bit-rot in a middle record.
    m2FlipByte(datP, int(locs[2].offset) + SegRecordHeaderSize + 3)
    let damaged = m2Files(dir)
    check s.verify().error.kind == cowBitRot
    check m2Files(dir) == damaged
    m2FlipByte(datP, int(locs[2].offset) + SegRecordHeaderSize + 3)
    # A damaged record header.
    m2FlipByte(datP, int(locs[1].offset))
    check s.verify().error.kind == cowCorrupt
    m2FlipByte(datP, int(locs[1].offset))
    # A damaged segment header.
    m2FlipByte(datP, 9)
    check s.verify().error.kind == cowCorrupt
    m2FlipByte(datP, 9)
    # A damaged index body.
    m2FlipByte(idxP, SegIdxHeaderSize + 2)
    check s.verify().error.kind == cowCorrupt
    m2FlipByte(idxP, SegIdxHeaderSize + 2)
    # A damaged metadata body.
    m2FlipByte(metaP, 9)
    check s.verify().error.kind == cowBitRot
    m2FlipByte(metaP, 9)
    check s.verify().isOk
    check m2Files(dir) == before
    # RAM stores scrub the same way.
    let ram = openSegmentStore().get()
    defer: ram.close()
    discard ram.append(4'u64, "ram-a").get()
    discard ram.append(4'u64, "ram-b").get()
    ram.sealSegment(4'u64).get()
    discard ram.append(5'u64, "ram-c").get()
    ram.writeMeta("z", "zz").get()
    let rr = ram.verify().get()
    check rr.segmentsChecked == 2 and rr.recordsChecked == 3'u64 and rr.indexesChecked == 1 and rr.metasChecked == 1

  when compileOption("threads"):
    test "verify and a tailing SegmentCursor run concurrently with appends without spurious errors":
      let dir = m2SegDir("verify_mt")
      if dirExists(dir): removeDir(dir)
      defer:
        if dirExists(dir): removeDir(dir)
      let s = openSegmentStore(dir, deleteData = true).get()
      defer: s.close()
      discard s.append(1'u64, "seed", sync = true).get()
      const Total = 5000
      var done: Atomic[bool]
      done.store(false, moRelaxed)
      proc appender(args: tuple[id: uint32, done: ptr Atomic[bool]]) {.thread.} =
        let st = segmentStoreById(args.id).get()
        for i in 0 ..< Total:
          discard st.append(1'u64, "rec-" & $i, sync = (i mod 500) == 0).get()
        args.done[].store(true, moRelease)
      var th: Thread[tuple[id: uint32, done: ptr Atomic[bool]]]
      createThread(th, appender, (s.id, addr done))
      let c = s.openSegmentCursor(1'u64).get()
      var seen = 0
      var rounds = 0
      while not done.load(moAcquire) or rounds < 3:
        check s.verify().isOk
        while c.valid():
          inc seen
          discard c.next()
        discard c.next()
        inc rounds
      joinThread(th)
      # Drain what the appender wrote after the last round.
      while c.valid() or c.next():
        inc seen
        discard c.next()
      check c.status().isOk and seen == Total + 1
      check s.verify().get().recordsChecked == uint64(Total + 1)
      c.close()
