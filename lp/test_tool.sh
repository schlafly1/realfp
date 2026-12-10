#!/usr/bin/env bash
# Tests for realfp-lp (standard library only): every problem in lp/tests/*.problem must get a
# certificate (re-checked exactly by the tool), every *.fail must get none, and the randomized
# unit tests must pass. Float data (tests/*.lp) must get a bound, tests/*.inf.lp an
# infeasibility certificate.
set -euo pipefail
cd "$(dirname "$0")"
PY="${REALFP_LP_PYTHON:-python3}"
fail=0
for p in tests/*.problem; do
  if "$PY" realfp_lp.py "$p" -o /dev/null 2>/dev/null; then echo "ok   $p"; else echo "FAIL $p"; fail=1; fi
done
for p in tests/*.fail; do
  if "$PY" realfp_lp.py "$p" -o /dev/null 2>/dev/null; then echo "FAIL $p (got a certificate)"; fail=1
  else echo "ok   $p (no certificate)"; fi
done
# float (phase 2) data: bounds for *.lp, infeasibility for *.inf.lp
for p in tests/*.lp; do
  case "$p" in
    *.inf.lp) args=(--sense inf) ;;
    *) args=(--sense le) ;;
  esac
  if "$PY" realfp_lp.py "$p" "${args[@]}" -o /dev/null 2>/dev/null; then echo "ok   $p"; else echo "FAIL $p"; fail=1; fi
done
"$PY" -m unittest discover -s tests -q || fail=1
exit $fail
