## LLVM libFuzzer target: `cow/zonemap` binary decoder, Bloom filter matching,
## and encode/decode round-trip invariance.

import cow

proc NimMain() {.importc.}
proc cAbort() {.importc: "abort", header: "<stdlib.h>".}
var inited = false

proc runOne(raw: openArray[byte]) =
  if raw.len == 0:
    discard decodeZoneMaps(raw)
    return
  let mode = raw[0] and 1'u8
  let body = if raw.len > 1: @(raw.toOpenArray(1, raw.len - 1)) else: newSeq[byte]()
  var buf: seq[byte]
  if mode == 0'u8:
    buf = body
  else:
    buf = newSeq[byte](8 + body.len)
    buf[0] = byte('C'); buf[1] = byte('Z'); buf[2] = byte('M'); buf[3] = byte('1')
    buf[4] = 1'u8; buf[5] = 0'u8; buf[6] = 0'u8; buf[7] = 0'u8
    if body.len > 0:
      copyMem(addr buf[8], unsafeAddr body[0], body.len)

  let dec = decodeZoneMaps(buf)
  if dec.isOk:
    let maps = dec.value
    var q = ZoneQuery(
      hasMinInt: true, minInt: -50'i64,
      hasMaxInt: true, maxInt: 100'i64,
      hasMinKey: true, minKey: "a",
      hasMaxKey: true, maxKey: "z",
    )
    q.addFieldEq("tag", "urgent")
    q.addFieldEq("missing", "x")
    for zm in maps:
      discard zm.matches(q)
    let reEnc = encodeZoneMaps(maps)
    let reDec = decodeZoneMaps(reEnc)
    doAssert reDec.isOk and reDec.value.len == maps.len

proc LLVMFuzzerTestOneInput(data: ptr UncheckedArray[byte], size: csize_t): cint {.exportc, cdecl.} =
  if not inited:
    inited = true
    NimMain()
  try:
    if size > 0:
      runOne(toOpenArray(data, 0, int(size) - 1))
    else:
      var empty: array[0, byte]
      runOne(empty)
  except CatchableError as e:
    stderr.writeLine("UNHANDLED CatchableError: " & e.msg)
    cAbort()
  except Defect as d:
    stderr.writeLine("UNHANDLED Defect: " & d.msg)
    cAbort()
  0
