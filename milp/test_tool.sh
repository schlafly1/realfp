#!/usr/bin/env bash
# Smoke tests for milp/realfp_milp.py (untrusted branch-and-bound search + its own re-check).
# Usage: milp/test_tool.sh [python]   (default $REALFP_MILP_PYTHON, else python3). Works without
# scipy (exact simplex at the nodes; small problems only); with scipy it uses HiGHS.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
py=${1:-${REALFP_MILP_PYTHON:-python3}}
tool="$here/realfp_milp.py"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
fail=0
check() {  # name, expected bound line ("" = none), args...
  local name=$1 want=$2; shift 2
  local out; out=$("$py" "$tool" "$@" 2>/dev/null) || { echo "FAIL $name (tool error)"; fail=1; return; }
  if [[ $(head -1 <<<"$out") != "realfp-milp-cert 1" ]]; then echo "FAIL $name (header)"; fail=1; return; fi
  if [[ -n $want ]] && ! grep -qx "bound $want" <<<"$out"; then
    echo "FAIL $name (bound: $(grep ^bound <<<"$out"))"; fail=1; return; fi
  printf '%s' "$out" > "$tmp/c"
  if ! "$py" "$tool" "${@:1:1}" --check "$tmp/c" >/dev/null 2>&1; then echo "FAIL $name (re-check)"; fail=1; return; fi
  echo "ok   $name"
}
t=$here/tests
check knap10-float 92 "$t/knap10.milp"
check knap10-exact 92 "$t/knap10.milp" --mode exact
check small3-ge 0 "$t/small3.milp" --sense ge
check setcover-ge 10 "$t/setcover.milp" --sense ge
check mixed-float 127/4 "$t/mixed.milp"
check mixed-exact 127/4 "$t/mixed.milp" --mode exact
check unb-int 5 "$t/unb_int.milp"
check unb-int-exact 5 "$t/unb_int.milp" --mode exact
check parity-inf "" "$t/infeas.milp" --sense inf
check parity-inf-exact "" "$t/infeas.milp" --sense inf --mode exact
# feasible problems have no infeasibility certificate
if "$py" "$tool" "$t/knap10.milp" --sense inf >/dev/null 2>&1; then
  echo "FAIL feasible-inf (tool claimed infeasible)"; fail=1
else echo "ok   feasible-inf rejected"; fi
# a tampered bound is rejected by the re-check
"$py" "$tool" "$t/knap10.milp" -o "$tmp/k" 2>/dev/null
sed 's/^bound 92$/bound 91/' "$tmp/k" > "$tmp/k2"
if "$py" "$tool" "$t/knap10.milp" --check "$tmp/k2" >/dev/null 2>&1; then
  echo "FAIL tampered bound accepted"; fail=1
else echo "ok   tampered bound rejected"; fi
exit $fail
