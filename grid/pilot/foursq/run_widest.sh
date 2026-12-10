#!/usr/bin/env bash
# Widest-rule (format 4c) campaign for the four-squares problem. The commands of the w2 run
# (cyber1, WSL, 32 threads). Usage:
#   run_widest.sh DIR [JOBS] [extra `campaign run` args, e.g. --shard 0/1024 or --passes 1]
# DIR is created by `campaign init` if it does not exist. The widest problem is foursq.problem with
# the line `splitrule widest` after `d 9` (what `gen_foursq.py --widest` exports); its SHA-256 is
# checked. Env: REALFP_GRID = the realfp-grid tool (default grid/build/realfp-grid).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
G=${REALFP_GRID:-$here/../../build/realfp-grid}
dir=$1; jobs=${2:-$(nproc)}; [ $# -gt 0 ] && shift; [ $# -gt 0 ] && shift
want=8b89b33b07e5541db19f76c9e29681af8e5120aa7ee8689dff7e8ff3fa65b446
if [ ! -d "$dir" ]; then
  tmp=$(mktemp -d)
  awk '{print} /^d [0-9]+$/ && !x {print "splitrule widest"; x=1}' "$here/foursq.problem" > "$tmp/foursq_widest.problem"
  # the Lean-side description is the same; only the fnv in its first line (a comment) differs
  sed '1s/f7b3ff1e14c8fd4a/bbbf3792322cfb6c/' "$here/foursq.problem.lean.txt" > "$tmp/foursq_widest.problem.lean.txt"
  got=$(sha256sum "$tmp/foursq_widest.problem" | cut -d' ' -f1)
  [ "$got" = "$want" ] || { echo "run_widest.sh: widest problem sha256 $got, expected $want" >&2; exit 1; }
  # the w2 run: nodes budget, one pass of 4096 chunks closes everything with the widest rule
  "$G" campaign init "$dir" "$tmp/foursq_widest.problem" --depth0 12 --resplit 1 \
    --caps 5000000,10000000 --max-passes 12 --depth 270 --face-cap 128 --par 0 --budget nodes
  rm -rf "$tmp"
fi
# one thread per chunk process, JOBS processes (w2: --jobs 30 on 32 threads, 1h49m)
rc=0; "$G" campaign run "$dir" --jobs "$jobs" --threads 1 "$@" || rc=$?
"$G" campaign status "$dir"
exit $rc
