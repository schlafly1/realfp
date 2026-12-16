#!/bin/bash
# Split-rule experiment runner (docs/SplitExperiment.md).
# run.sh OUT BUDGET TIMEOUT "rules" problem...   CPU depth-first search (--engine cpu), one STATS
# line per (problem, rule) appended to OUT. EXTRA="--budget nodes" etc. is passed to prove.
# RFG overrides the tool (default: this checkout's grid/build/realfp-grid).
G=${RFG:-$(cd "$(dirname "$0")/../.." && pwd)/grid/build/realfp-grid}
OUT=$1; B=$2; TO=$3; RULES=$4; shift 4
for p in "$@"; do for r in $RULES; do
  n=$(basename "$p" .problem)
  # resumable: skip a (problem, budget, rule) already in OUT
  grep -q "^$n budget=$B $EXTRA STATS rule=$r " "$OUT" 2>/dev/null && continue
  t0=$(date +%s)
  s=$(timeout -k 10 "$TO" "$G" prove "$p" -o /tmp/splitexp_$$.cert --engine cpu --max-boxes "$B" --split-rule "$r" $EXTRA 2>/dev/null | grep "^STATS")
  [ -z "$s" ] && s="STATS rule=$r closed=0 timeout=1 secs=$(( $(date +%s) - t0 ))"
  echo "$n budget=$B $EXTRA $s host=$(hostname)" >> "$OUT"
done; done
rm -f /tmp/splitexp_$$.cert
