import std/[os, unittest]
import ../cow

proc runSegmentSuite(dir: string) =
  let s = openSegmentStore(dir = dir, createDir = true, deleteData = dir.len > 0).get()
  var locs: seq[(uint64, SegmentLoc, string)]

  # Append across 12 segments (> MaxOpenReadFds = 8) to exercise FD LRU eviction too.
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
