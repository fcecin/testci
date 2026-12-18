## LLVM libFuzzer target: `cow/codec` binary object deserializer & schema
## evolution (`cowDecode[T]`, `cowInspectObject`, and encode/decode round-trip).

import std/tables
import cow

proc NimMain() {.importc.}
proc cAbort() {.importc: "abort", header: "<stdlib.h>".}
var inited = false

type
  Holey = enum
    hA = 1
    hB = 5
    hC = 42
  Color = enum
    cRed, cGreen, cBlue
  Inner = object
    name: string
    vals: seq[int32]
    flag: bool
  KitchenSink = object
    i8: int8
    i64: int64
    u8: uint8
    u64: uint64
    f32: float32
    f64: float64
    b: bool
    ch: char
    s: string
    raw: seq[byte]
    arr: array[4, uint16]
    cs: set[Color]
    he: Holey
    rg: range[10..200]
    rf: range[-1.5..1.5]
    optS: Opt[string]
    optI: Opt[Inner]
    tab: Table[string, seq[int32]]
    otab: OrderedTable[int64, string]
    tup: (string, uint32, bool)
  TinyEvolved = object
    s: string
    optI: Opt[Inner]
    addedField: uint64
  StrictRange = object
    rg: range[1..100]
    optR: Opt[range[5..10]]
    he: Holey
  DeepNest = object
    grid: seq[seq[Table[string, Opt[array[0, uint8]]]]]

proc runOne(raw: openArray[byte]) =
  discard cowInspectObject(raw)

  let r1 = cowDecode[KitchenSink](raw)
  if r1.isOk:
    let enc = cowEncode(r1.value)
    doAssert cowDecode[KitchenSink](enc).isOk

  let r2 = cowDecode[TinyEvolved](raw)
  if r2.isOk:
    let enc = cowEncode(r2.value)
    doAssert cowDecode[TinyEvolved](enc).isOk

  let r3 = cowDecode[StrictRange](raw)
  if r3.isOk:
    let enc = cowEncode(r3.value)
    doAssert cowDecode[StrictRange](enc).isOk

  let r4 = cowDecode[DeepNest](raw)
  if r4.isOk:
    let enc = cowEncode(r4.value)
    doAssert cowDecode[DeepNest](enc).isOk

  discard cowDecode[Table[string, seq[string]]](raw)
  discard cowDecode[seq[float64]](raw)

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
