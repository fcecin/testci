#!/usr/bin/env bash
# Coverage-guided LLVM libFuzzer + ASan + LSan + UBSan runner for nim-cow parsers.
# Runs entirely in RAM (/dev/shm on Linux) for zero SSD wear.
#
# Usage:
#   ./tools/fuzz/run_fuzz.sh                         # 60s per target in parallel (all 5)
#   ./tools/fuzz/run_fuzz.sh --seconds 15            # fast CI smoke
#   ./tools/fuzz/run_fuzz.sh --seconds 300 --keep    # deep campaign, keep corpus
#   ./tools/fuzz/run_fuzz.sh --targets "fuzz_codec fuzz_zonemap"

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../.." && pwd)"

SECONDS_PER_TARGET=60
TARGETS="fuzz_wal_snap_repl fuzz_segments fuzz_codec fuzz_zonemap fuzz_keyenc_btree"
KEEP_WORKDIR=0
if [ -d /dev/shm ]; then
  WORKDIR="/dev/shm/nimcow_fuzz"
else
  WORKDIR="${TMPDIR:-/tmp}/nimcow_fuzz"
fi

while [ $# -gt 0 ]; do
  case "$1" in
    --seconds) SECONDS_PER_TARGET="$2"; shift 2 ;;
    --targets) TARGETS="$2"; shift 2 ;;
    --workdir) WORKDIR="$2"; shift 2 ;;
    --keep) KEEP_WORKDIR=1; shift ;;
    -h|--help)
      sed -n '2,10p' "$0"
      exit 0
      ;;
    *) echo "Unknown argument: $1" >&2; exit 2 ;;
  esac
done

# Auto-detect Clang with libFuzzer support.
CLANG_BIN="${CLANG:-}"
if [ -z "$CLANG_BIN" ]; then
  for cand in clang clang-20 clang-19 clang-18 clang-17; do
    if command -v "$cand" >/dev/null 2>&1; then
      CLANG_BIN="$cand"
      break
    fi
  done
fi
if [ -z "$CLANG_BIN" ]; then
  echo "ERROR: clang with libFuzzer runtime not found (set CLANG=clang-18 or install clang)." >&2
  exit 1
fi

# Detect optional GCC libstdc++ path when Ubuntu ships an empty higher-version GCC dir.
EXTRA_LINK_FLAGS=""
PROBE_DIR="$WORKDIR/probe_$$"
mkdir -p "$PROBE_DIR"
cat <<'EOF' > "$PROBE_DIR/p.c"
#include <stdint.h>
#include <stddef.h>
int LLVMFuzzerTestOneInput(const uint8_t *Data, size_t Size) { return 0; }
EOF
if ! "$CLANG_BIN" -fsanitize=fuzzer,address,undefined "$PROBE_DIR/p.c" -o "$PROBE_DIR/p" >/dev/null 2>&1; then
  for gdir in /usr/lib/gcc/*/*; do
    if [ -f "$gdir/libstdc++.so" ] || [ -f "$gdir/libstdc++.a" ]; then
      if "$CLANG_BIN" -L"$gdir" -fsanitize=fuzzer,address,undefined "$PROBE_DIR/p.c" -o "$PROBE_DIR/p" >/dev/null 2>&1; then
        EXTRA_LINK_FLAGS="-L$gdir"
        break
      fi
    fi
  done
fi
rm -rf "$PROBE_DIR"

export TMPDIR="$WORKDIR/tmp"
export COW_FUZZ_WORKDIR="$WORKDIR"
mkdir -p "$WORKDIR"/{bin,nc,logs,crashes,tmp,c_wal,c_seg,c_codec,c_zm,c_kb,work_wal,work_seg}

cd "$REPO_ROOT"

echo "=== Generating real valid seed corpora ($WORKDIR) ==="
nim c -r --mm:orc --threads:on --path:. --hints:off \
  --nimcache:"$WORKDIR/nc/seeds" -o:"$WORKDIR/bin/gen_seeds" \
  "$SCRIPT_DIR/gen_seeds.nim" "$WORKDIR"

echo "=== Compiling libFuzzer + ASan + UBSan targets with $CLANG_BIN $EXTRA_LINK_FLAGS ==="
compile_target() {
  local name=$1
  nim c \
    --cc:clang --clang.exe:"$CLANG_BIN" --clang.linkerexe:"$CLANG_BIN" \
    --noMain --mm:orc -d:useMalloc --threads:on --path:. --hints:off \
    --passC:"-fsanitize=fuzzer-no-link,address,undefined -fno-omit-frame-pointer -O2" \
    --passL:"$EXTRA_LINK_FLAGS -fsanitize=fuzzer,address,undefined" \
    --nimcache:"$WORKDIR/nc/$name" \
    -o:"$WORKDIR/bin/$name" \
    "$SCRIPT_DIR/$name.nim"
}

build_pids=()
for t in $TARGETS; do
  compile_target "$t" &
  build_pids+=($!)
done
for p in "${build_pids[@]}"; do
  wait "$p"
done

corpus_for() {
  case "$1" in
    fuzz_wal_snap_repl) echo "c_wal 8192" ;;
    fuzz_segments)      echo "c_seg 8192" ;;
    fuzz_codec)         echo "c_codec 4096" ;;
    fuzz_zonemap)       echo "c_zm 4096" ;;
    fuzz_keyenc_btree)  echo "c_kb 4096" ;;
    *) echo "Unknown target: $1" >&2; exit 2 ;;
  esac
}

echo "=== Running libFuzzer (${SECONDS_PER_TARGET}s per target in parallel) ==="
export ASAN_OPTIONS="detect_leaks=1:abort_on_error=1:handle_abort=1"
export UBSAN_OPTIONS="print_stacktrace=1:halt_on_error=1"

run_pids=()
for t in $TARGETS; do
  read -r corp maxlen <<< "$(corpus_for "$t")"
  (
    set +e
    "$WORKDIR/bin/$t" "$WORKDIR/$corp" \
      -artifact_prefix="$WORKDIR/crashes/${t}_" \
      -max_total_time="$SECONDS_PER_TARGET" \
      -max_len="$maxlen" \
      -rss_limit_mb=2048 \
      -timeout=10 \
      -print_funcs=0 \
      -print_final_stats=1 \
      >"$WORKDIR/logs/${t}.log" 2>&1
    rc=$?
    echo "$rc" > "$WORKDIR/logs/${t}.rc"
    exit "$rc"
  ) &
  run_pids+=($!)
done

any_fail=0
for p in "${run_pids[@]}"; do
  if ! wait "$p"; then
    any_fail=1
  fi
done

echo "=== libFuzzer Summary ==="
for t in $TARGETS; do
  rc="$(cat "$WORKDIR/logs/${t}.rc" 2>/dev/null || echo 1)"
  echo "--- $t (exit=$rc) ---"
  grep -E "stat::number_of_executed_units|stat::peak_rss_mb|DONE|ERROR|SUMMARY|UNHANDLED|Test unit written" \
    "$WORKDIR/logs/${t}.log" | tail -n 8 || true
  if [ "$rc" -ne 0 ]; then
    echo "Tail of $WORKDIR/logs/${t}.log:"
    tail -n 30 "$WORKDIR/logs/${t}.log" || true
  fi
done

if [ "$any_fail" -ne 0 ]; then
  echo "FAIL: Crash artifacts preserved in $WORKDIR/crashes/" >&2
  ls -la "$WORKDIR/crashes/" >&2 || true
  exit 1
fi

if [ "$KEEP_WORKDIR" -eq 0 ]; then
  rm -rf "$WORKDIR"
fi
echo "ALL LIBFUZZER TARGETS PASSED!"
