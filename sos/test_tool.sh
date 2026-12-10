#!/usr/bin/env bash
# Smoke test for realfp-sos: every problem in sos/tests/ must get a certificate, both the exact
# one (realfp-sos-cert 1) and the Gram one (--gram, realfp-sos-gram 1); and --lower must find the
# minimum -5/4 of x^4 - 3x^2 + 1 to 6 digits.
# (The tool re-checks each certificate's identity exactly before writing it.)
set -euo pipefail
cd "$(dirname "$0")"
PY="${REALFP_SOS_PYTHON:-python3}"
fail=0
for mode in "" "--gram"; do
  for p in tests/*.problem; do
    args=""
    [ "$(basename "$p")" = box3.problem ] && args="--products 3"
    if "$PY" realfp_sos.py "$p" $args $mode -o /dev/null 2>/dev/null; then
      echo "ok   $p $mode"
    else
      echo "FAIL $p $mode"; fail=1
    fi
  done
done
tmp=$(mktemp)
printf 'realfp-sos-problem 1\nvars 1\ngoal nonneg\np 1@4 -3@2 1@\n' > "$tmp"
if "$PY" realfp_sos.py "$tmp" --lower --gram 2>/dev/null | grep -q '^# lower -125001/100000$'; then
  echo "ok   --lower"
else
  echo "FAIL --lower"; fail=1
fi
rm -f "$tmp"
exit $fail
