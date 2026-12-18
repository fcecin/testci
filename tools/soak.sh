#!/usr/bin/env bash
# Intense RAM-only bug-hunting soak for nim-cow (zero SSD wear via /dev/shm).
# Combines:
#   1. Sharded multi-core VOPR power-loss & fault-injection oracle (tests/test_cow_vopr.nim)
#   2. Extended multi-threaded chaos concurrency & deadlock fuzzer (tests/test_cow_fuzz_mt.nim)
#   3. Parallel LLVM libFuzzer + ASan + LSan + UBSan parser campaign (tools/fuzz/run_fuzz.sh)
#
# Usage:
#   ./tools/soak.sh                                              # ~2-3 min balanced soak
#   ./tools/soak.sh --vopr-seeds 500 --vopr-ops 1500 --mt-ms 5000 --fuzz-seconds 180
#   ./tools/soak.sh --skip-fuzz                                  # when clang is absent

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"

VOPR_SEEDS=100
VOPR_OPS=1500
VOPR_SHARDS=8
MT_MS=2000
FUZZ_SECONDS=60
SKIP_FUZZ=0

while [ $# -gt 0 ]; do
  case "$1" in
    --vopr-seeds) VOPR_SEEDS="$2"; shift 2 ;;
    --vopr-ops) VOPR_OPS="$2"; shift 2 ;;
    --vopr-shards) VOPR_SHARDS="$2"; shift 2 ;;
    --mt-ms) MT_MS="$2"; shift 2 ;;
    --fuzz-seconds) FUZZ_SECONDS="$2"; shift 2 ;;
    --skip-fuzz) SKIP_FUZZ=1; shift ;;
    -h|--help)
      sed -n '2,12p' "$0"
      exit 0
      ;;
    *) echo "Unknown argument: $1" >&2; exit 2 ;;
  esac
done

if [ -d /dev/shm ]; then
  BASE="/dev/shm/nimcow_soak"
else
  BASE="${TMPDIR:-/tmp}/nimcow_soak"
fi
rm -rf "$BASE"
mkdir -p "$BASE"/{bin,nc,logs,tmp}
export TMPDIR="$BASE/tmp"

cd "$REPO_ROOT"

echo "=== [1/3] Sharded VOPR Power-Loss Oracle (${VOPR_SEEDS} seeds x ${VOPR_OPS} ops x 2 oracles across ${VOPR_SHARDS} shards) ==="
nim c --mm:orc -d:release --hints:off \
  --nimcache:"$BASE/nc/vopr" -o:"$BASE/bin/vopr" tests/test_cow_vopr.nim

seeds_per_shard=$(( (VOPR_SEEDS + VOPR_SHARDS - 1) / VOPR_SHARDS ))
vopr_pids=()
for shard in $(seq 0 $((VOPR_SHARDS - 1))); do
  (
    start_idx=$((shard * seeds_per_shard))
    end_idx=$((start_idx + seeds_per_shard))
    if [ "$end_idx" -gt "$VOPR_SEEDS" ]; then end_idx="$VOPR_SEEDS"; fi
    for idx in $(seq "$start_idx" $((end_idx - 1))); do
      seed=$((20260000 + idx))
      if ! COW_VOPR_SEED="$seed" COW_VOPR_OPS="$VOPR_OPS" "$BASE/bin/vopr" >>"$BASE/logs/vopr_${shard}.log" 2>&1; then
        echo "VOPR shard $shard FAILED on seed=$seed" >&2
        tail -n 50 "$BASE/logs/vopr_${shard}.log" >&2
        exit 1
      fi
    done
  ) &
  vopr_pids+=($!)
done
for p in "${vopr_pids[@]}"; do
  wait "$p"
done
echo "VOPR PASSED ($((VOPR_SEEDS * VOPR_OPS * 2)) total randomized ops)!"

echo "=== [2/3] Multi-Threaded Chaos Concurrency & Deadlock Fuzzer (COW_FUZZ_MS=${MT_MS}) ==="
nim c --mm:orc -d:release --hints:off \
  --nimcache:"$BASE/nc/fuzz_mt" -o:"$BASE/bin/fuzz_mt" tests/test_cow_fuzz_mt.nim
COW_FUZZ_MS="$MT_MS" "$BASE/bin/fuzz_mt"

if [ "$SKIP_FUZZ" -eq 0 ]; then
  echo "=== [3/3] LLVM libFuzzer + ASan + LSan + UBSan (${FUZZ_SECONDS}s/target) ==="
  "$SCRIPT_DIR/fuzz/run_fuzz.sh" --seconds "$FUZZ_SECONDS" --workdir "$BASE/libfuzzer"
else
  echo "=== [3/3] Skipping libFuzzer (--skip-fuzz) ==="
fi

rm -rf "$BASE"
echo "ALL SOAK CAMPAIGNS PASSED!"
