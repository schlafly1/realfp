#!/usr/bin/env bash
# Tests for realfp-lp (standard library only): every problem in lp/tests/*.problem must get a
# certificate (re-checked exactly by the tool), every *.fail must get none, and the randomized
# unit tests must pass.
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
"$PY" -m unittest discover -s tests -q || fail=1
exit $fail
