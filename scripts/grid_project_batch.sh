#!/usr/bin/env bash
# grid_project_batch.sh [-C PROJECT_DIR] [-j N] FILE.lean... [-- REALFP_GRID_BATCH_OPTIONS]
#
# Searches the certificates of many files at once with `realfp-grid batch` (one process: the
# CUDA context and the compiled kernels are shared), then builds with the cached certificates:
#   1. collect: each file is elaborated with REALFP_GRID_COLLECT=1; every interval_grid goal
#      without a cached certificate writes its problem to the cache (<cache>/<key>.problem)
#      and stops (those goals fail in this pass, which is expected);
#   2. search:  realfp-grid batch on all problems without a certificate (--engine fast by default;
#      certificates <cache>/<key>.cert);
#   3. check:   each file is elaborated again (fast mode), now from the cache.
# The cache is REALFP_GRID_CACHE (default .realfp-grid-cache in the project directory); the files
# should use fast mode (set_option realfp.grid.fast true, or REALFP_GRID_FAST=1 is set here).
# Environment: REALFP_GRID (the tool), LAKE. See docs/Flyspeck.md.
set -euo pipefail
dir=.; jobs=1
while [ $# -gt 0 ]; do
  case "$1" in
    -C) dir=$2; shift 2 ;;
    -j) jobs=$2; shift 2 ;;
    *) break ;;
  esac
done
files=()
while [ $# -gt 0 ] && [ "$1" != "--" ]; do files+=("$1"); shift; done
[ "${1:-}" = "--" ] && shift
opts=("$@"); [ ${#opts[@]} -eq 0 ] && opts=(--engine fast)
if [ ${#files[@]} -eq 0 ]; then echo "usage: $0 [-C DIR] [-j N] FILE.lean... [-- OPTIONS]" >&2; exit 2; fi
cd "$dir"
lake=${LAKE:-lake}
export REALFP_GRID_FAST=${REALFP_GRID_FAST:-1}
export REALFP_GRID_CACHE=${REALFP_GRID_CACHE:-.realfp-grid-cache}
mkdir -p "$REALFP_GRID_CACHE"
tool=${REALFP_GRID:-$(command -v realfp-grid || true)}
if [ -z "$tool" ]; then echo "$0: realfp-grid not found (set REALFP_GRID or put it on PATH)" >&2; exit 2; fi
t0=$(date +%s)
# a goal stops at its first uncached conjunct, so collect and search until nothing new is found
for round in 1 2 3 4 5 6 7 8; do
  echo "== 1. collect, round $round (${#files[@]} files, -j $jobs)"
  printf '%s\n' "${files[@]}" | xargs -P "$jobs" -I{} env REALFP_GRID_COLLECT=1 "$lake" lean {} > /dev/null 2>&1 || true
  list="$REALFP_GRID_CACHE/batch.list"; : > "$list"
  for p in "$REALFP_GRID_CACHE"/*.problem; do
    [ -e "$p" ] || continue
    c=${p%.problem}.cert
    [ -s "$c" ] || echo "$p $c" >> "$list"
  done
  n=$(wc -l < "$list")
  [ "$n" -eq 0 ] && break
  echo "== 2. search: $n problem(s): $tool batch $list ${opts[*]}"
  "$tool" batch "$list" "${opts[@]}" || true
  # problems the tool could not prove: stop instead of collecting them again
  left=0; while read -r p c; do [ -s "$c" ] || left=$((left + 1)); done < "$list"
  [ "$left" -gt 0 ] && { echo "== $left problem(s) without a certificate (see above)"; break; }
done
t1=$(date +%s)
echo "== 3. check (${#files[@]} files)"
status=0
for f in "${files[@]}"; do
  if "$lake" lean "$f" > "$REALFP_GRID_CACHE/last.log" 2>&1; then echo "ok   $f"
  else echo "FAIL $f"; grep -E 'error' "$REALFP_GRID_CACHE/last.log" | head -5; status=1; fi
done
t2=$(date +%s)
echo "== search $((t1 - t0)) s, check $((t2 - t1)) s"
exit $status
