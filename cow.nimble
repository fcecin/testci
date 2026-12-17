# Package
version       = "0.1.0"
author        = "Fabiana Cecin"
description   = "Single-level Copy-on-Write persistent shared memory for Nim: generational binary handles, MVCC snapshots, CRC32 WAL, zero-copy cross-thread sharing, and deterministic crash/fault simulation."
license       = "Unlicense"
skipDirs      = @["tests", "examples", "docs", "local", "build", "tmp"]

# Dependencies
requires "nim >= 2.2.0"
requires "results >= 0.5.1 & < 0.6.0"

const tests = [
  "test_cow_core",
  "test_cow_persistence",
  "test_cow_faults",
  "test_cow_mt",
  "test_cow_btree",
  "test_cow_segments",
  "test_cow_hardening",
  "test_cow_query",
  "test_cow_query_mt",
  "test_cow_hooks",
  "test_cow_sugar",
  "test_cow_crash_model",
  "test_cow_regressions",
]

task test, "Run all cow test suites and runnable examples":
  for t in tests:
    exec "nim c -r --outdir:build --hints:off tests/" & t & ".nim"
  exec "nim c -r --path:. --outdir:build --hints:off examples/peer_and_archive_query.nim"
