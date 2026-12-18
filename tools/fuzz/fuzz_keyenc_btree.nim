## LLVM libFuzzer target: `cow/keyenc` KeyDecoder error-position restoration
## and differential CoW `BTree` + bidirectional `BTreeCursor` oracle.

import std/[algorithm, tables]
import cow

proc NimMain() {.importc.}
proc cAbort() {.importc: "abort", header: "<stdlib.h>".}
var inited = false

proc runKeyDecoder(raw: openArray[byte]) =
  var s = newString(raw.len)
  if raw.len > 0:
    copyMem(addr s[0], unsafeAddr raw[0], raw.len)
  var d = newKeyDecoder(s)
  var steps = 0
  while not d.atEnd() and steps < 64:
    inc steps
    let prevPos = d.pos
    let choice = int(raw[steps mod raw.len]) mod 12
    var failed = false
    case choice
    of 0: failed = d.readString().isErr
    of 1: failed = d.readBytes().isErr
    of 2: failed = d.readU64().isErr
    of 3: failed = d.readI64().isErr
    of 4: failed = d.readF64().isErr
    of 5: failed = d.readBool().isErr
    of 6: failed = d.readDescU64().isErr
    of 7: failed = d.readDescI64().isErr
    of 8: failed = d.readDescF64().isErr
    of 9: failed = d.readDescString().isErr
    of 10: failed = d.readDescBytes().isErr
    else: failed = d.readF32().isErr
    if failed:
      doAssert d.pos == prevPos
      break

proc runBTreeDiff(raw: openArray[byte]) =
  var t = initBTree[string, int]()
  var oracle = initTable[string, int]()
  var snaps: seq[(BTree[string, int], Table[string, int])]
  var i = 0
  var ops = 0
  while i < raw.len and ops < 256:
    inc ops
    let op = raw[i] mod 6'u8
    inc i
    case op
    of 0'u8:
      if i >= raw.len: break
      let klen = int(raw[i] and 7'u8)
      inc i
      let take = min(klen, raw.len - i)
      var k = newString(take)
      if take > 0:
        copyMem(addr k[0], unsafeAddr raw[i], take)
      i += take
      let val = ops
      discard t.put(k, val)
      oracle[k] = val
    of 1'u8:
      if i >= raw.len: break
      let klen = int(raw[i] and 7'u8)
      inc i
      let take = min(klen, raw.len - i)
      var k = newString(take)
      if take > 0:
        copyMem(addr k[0], unsafeAddr raw[i], take)
      i += take
      let d1 = t.del(k)
      let d2 = k in oracle
      if d2: oracle.del(k)
      doAssert d1 == d2
    of 2'u8:
      if snaps.len < 4:
        var snapTree = t
        snaps.add((snapTree, oracle))
    of 3'u8:
      var got: seq[string]
      var c = t.initCursor()
      if c.seekFirst():
        while c.valid:
          got.add(c.key())
          doAssert oracle.getOrDefault(c.key(), -1) == c.val()
          discard c.next()
      var exp: seq[string]
      for k in oracle.keys: exp.add(k)
      exp.sort()
      doAssert got == exp
    of 4'u8:
      if i >= raw.len: break
      let klen = int(raw[i] and 7'u8)
      inc i
      let take = min(klen, raw.len - i)
      var k = newString(take)
      if take > 0:
        copyMem(addr k[0], unsafeAddr raw[i], take)
      i += take
      var c = t.initCursor()
      if c.seek(k):
        doAssert c.key() >= k
        doAssert oracle.getOrDefault(c.key(), -1) == c.val()
    else:
      var got: seq[string]
      var c = t.initCursor()
      if c.seekLast():
        while c.valid:
          got.add(c.key())
          discard c.prev()
      var exp: seq[string]
      for k in oracle.keys: exp.add(k)
      exp.sort()
      exp.reverse()
      doAssert got == exp

  for snap in snaps:
    var got: seq[string]
    var c = snap[0].initCursor()
    if c.seekFirst():
      while c.valid:
        got.add(c.key())
        doAssert snap[1].getOrDefault(c.key(), -1) == c.val()
        discard c.next()
    doAssert got.len == snap[1].len

proc LLVMFuzzerTestOneInput(data: ptr UncheckedArray[byte], size: csize_t): cint {.exportc, cdecl.} =
  if not inited:
    inited = true
    NimMain()
  try:
    if size > 0:
      let s = @(toOpenArray(data, 0, int(size) - 1))
      if (s[0] and 1'u8) == 0'u8:
        runKeyDecoder(s)
      else:
        runBTreeDiff(s)
  except CatchableError as e:
    stderr.writeLine("UNHANDLED CatchableError: " & e.msg)
    cAbort()
  except Defect as d:
    stderr.writeLine("UNHANDLED Defect: " & d.msg)
    cAbort()
  0
