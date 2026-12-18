## Non-zero random 64-bit identifiers (`cow/private/ids.nim`).
##
## `nim-cow` uses these values for volume lineage IDs and for segment
## incarnations. Each value comes from the OS random source (`std/sysrand`).
## The value also mixes a process counter, the monotonic clock, the wall clock
## and the process ID. Thus two calls give different values even if the OS
## random source fails.

{.push raises: [].}

import std/[atomics, monotimes, os, sysrand, times]

var gIdSeq: Atomic[uint64]

func splitMix64*(x: uint64): uint64 {.inline.} =
  ## Mixes the bits of `x` (SplitMix64 finalizer).
  var z = x + 0x9E3779B97F4A7C15'u64
  z = (z xor (z shr 30)) * 0xBF58476D1CE4E5B9'u64
  z = (z xor (z shr 27)) * 0x94D049BB133111EB'u64
  z xor (z shr 31)

proc osRandomU64(): uint64 {.gcsafe.} =
  var buf: array[8, byte]
  var ok = false
  {.cast(gcsafe).}:
    try:
      ok = urandom(buf)
    except CatchableError:
      ok = false
  if not ok:
    return 0'u64
  for i in 0 ..< 8:
    result = result or (uint64(buf[i]) shl (i * 8))

proc newRandomId64*(): uint64 {.gcsafe.} =
  ## Returns a random 64-bit value that is never `0`.
  let seqNo = gIdSeq.fetchAdd(1'u64, moRelaxed) + 1'u64
  let mono = uint64(getMonoTime().ticks)
  let wall = cast[uint64](int64(epochTime() * 1_000_000.0))
  let pid = uint64(getCurrentProcessId())
  let local = splitMix64(seqNo xor splitMix64(mono) xor splitMix64(wall xor (pid shl 32)))
  let h = osRandomU64() xor local
  if h == 0'u64: 1'u64 else: h
