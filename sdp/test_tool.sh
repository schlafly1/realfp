#!/usr/bin/env bash
# Smoke tests for sdp/realfp_sdp.py (untrusted certificate search). Needs numpy + cvxpy/Clarabel.
# Usage: sdp/test_tool.sh [python]   (default $REALFP_SDP_PYTHON, else python3)
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
py=${1:-${REALFP_SDP_PYTHON:-python3}}
tool="$here/realfp_sdp.py"
fail=0
check() {  # name, expected header, expected bound prefix, args...
  local name=$1 hdr=$2 want=$3; shift 3
  local out; out=$("$py" "$tool" "$@" 2>/dev/null) || { echo "FAIL $name (tool error)"; fail=1; return; }
  if [[ $(head -1 <<<"$out") != "$hdr" ]]; then echo "FAIL $name (header)"; fail=1; return; fi
  if ! grep -q "^bound $want" <<<"$out"; then echo "FAIL $name (bound: $(grep ^bound <<<"$out"))"; fail=1; return; fi
  echo "ok   $name"
}
check maxcut-c5-float "realfp-sdpf-cert 1" "4.52254" "$here/tests/c5_maxcut.sdp"
check maxcut-c5-exact "realfp-sdp-cert 1" "" "$here/tests/c5_maxcut.sdp" --exact
check mix3-le "realfp-sdp-cert 1" "" "$here/tests/mix3.sdp" --exact
check mix3-ge-float "realfp-sdpf-cert 1" "-1.23606" "$here/tests/mix3.sdp" --sense ge
check inf3-exact "realfp-sdp-cert 1" "0" "$here/tests/inf3.sdp" --sense inf --exact
check inf3-float "realfp-sdpf-cert 1" "0" "$here/tests/inf3.sdp" --sense inf
check blk2-float "realfp-sdpf-cert 1" "1.0000000" "$here/tests/blk2.sdp"
check blk2-exact "realfp-sdp-cert 1" "" "$here/tests/blk2.sdp" --exact
check blk2-ge "realfp-sdpf-cert 1" "-1.0000000" "$here/tests/blk2.sdp" --sense ge
check c5x3-float "realfp-sdpf-cert 1" "13.5676" "$here/tests/c5x3_maxcut.sdp"
check c5x3-exact "realfp-sdp-cert 1" "" "$here/tests/c5x3_maxcut.sdp" --exact
# a feasible problem has no infeasibility certificate
if "$py" "$tool" "$here/tests/c5_maxcut.sdp" --sense inf >/dev/null 2>&1; then
  echo "FAIL feasible-inf (tool claimed infeasible)"; fail=1
else echo "ok   feasible-inf rejected"; fi
exit $fail
