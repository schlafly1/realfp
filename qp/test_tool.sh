#!/usr/bin/env bash
# Smoke tests for qp/realfp_qp.py (untrusted Clarabel solve + its own re-check).
# Usage: qp/test_tool.sh [python]   (default $REALFP_QP_PYTHON, else python3; needs cvxpy and
# clarabel). The Lean checks are in RealFPMathlib/Examples/QP.lean and Tests/QPTest.lean.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
py=${1:-${REALFP_QP_PYTHON:-python3}}
tool="$here/realfp_qp.py"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
fail=0
check() {  # name, lo, hi (the bound must lie in [lo, hi]), file, args...
  local name=$1 lo=$2 hi=$3 f=$4; shift 4
  "$py" "$tool" "$f" "$@" -o "$tmp/c" 2>/dev/null || { echo "FAIL $name (tool error)"; fail=1; return; }
  local b; b=$(awk '$1=="bound"{print $2}' "$tmp/c")
  if ! "$py" -c "from fractions import Fraction as F; import sys; b=F('$b'); sys.exit(0 if F('$lo') <= b <= F('$hi') else 1)"; then
    echo "FAIL $name (bound $b not in [$lo, $hi])"; fail=1; return; fi
  if ! "$py" "$tool" "$f" "$@" --check "$tmp/c" >/dev/null 2>&1; then echo "FAIL $name (re-check)"; fail=1; return; fi
  echo "ok   $name"
}
t=$here/tests
check small  -4.000001 -4 "$t/small.qp"
check free   -2.000001 -2 "$t/free.qp" --no-point
check lsq    -11.00001 -11 "$t/lsq.qp"
check socp   -1.4142136 -1.4142135 "$t/socp.qp"
check infeas 0.000001 1000 "$t/infeas.qp" --sense inf
# a tampered bound must be rejected
"$py" "$tool" "$t/small.qp" -o "$tmp/c" 2>/dev/null
sed -i 's/^bound .*/bound -3/' "$tmp/c"
if "$py" "$tool" "$t/small.qp" --check "$tmp/c" >/dev/null 2>&1; then echo "FAIL tampered accepted"; fail=1
else echo "ok   tampered-rejected"; fi
exit $fail
