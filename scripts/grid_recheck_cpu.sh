#!/usr/bin/env bash
# grid_recheck_cpu.sh [-C PROJECT_DIR] FILE.lean...
#
# Raises the trust level of proofs made in fast mode: elaborates each file again with
# REALFP_GRID_CHECK=cpu, so every interval_grid certificate (the same cached certificates: no
# search, no edits to the proof files) is checked by native_decide on the CPU, and prints the
# file's trust report (`#grid_trust_report`), where the GPU axiom
# RealFP.Grid.gpu_check_trusted no longer appears. Each file is elaborated from a temporary copy
# next to it (`.FILE.recheck.lean`, removed afterwards) with `#grid_trust_report` appended.
# To make the rebuilt .olean files CPU-checked too, add
#   leanOptions := #[⟨`weak.realfp.grid.check, "cpu"⟩]
# to the package in lakefile.lean and run `lake build` (docs/Flyspeck.md).
set -euo pipefail
dir=.
if [ "${1:-}" = "-C" ]; then dir=$2; shift 2; fi
if [ $# -eq 0 ]; then echo "usage: $0 [-C PROJECT_DIR] FILE.lean..." >&2; exit 2; fi
cd "$dir"
lake=${LAKE:-lake}
status=0
for f in "$@"; do
  d=$(dirname "$f"); b=$(basename "$f" .lean)
  tmp="$d/.$b.recheck.lean"
  { cat "$f"; printf '\n#grid_trust_report\n'; } > "$tmp"
  echo "== $f (REALFP_GRID_CHECK=cpu)"
  t0=$(date +%s.%N)
  if REALFP_GRID_CHECK=cpu "$lake" lean "$tmp" > "$tmp.log" 2>&1; then :; else status=1; grep -E '^[^ ]*error' "$tmp.log" || true; fi
  t1=$(date +%s.%N)
  awk '/grid trust report/ { buf = ""; on = 1 } on { buf = buf $0 "\n" } END { printf "%s", buf }' "$tmp.log"
  # the check times, if the file has `set_option trace.interval true`
  c=$(grep -oE 'check [0-9]+ ms \((cpu|gpu)\)' "$tmp.log" | tr '\n' ' ' || true)
  [ -n "$c" ] && echo "checks: $c"
  awk -v a="$t0" -v b="$t1" 'BEGIN { printf "elapsed %.1f s\n", b - a }'
  rm -f "$tmp" "$tmp.log"
done
exit $status
