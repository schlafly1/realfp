#!/usr/bin/env bash
# Smoke test for realfp-sos: every problem in sos/tests/ must get a certificate.
# (The tool re-checks each certificate exactly before writing it.)
set -euo pipefail
cd "$(dirname "$0")"
PY="${REALFP_SOS_PYTHON:-python3}"
fail=0
for p in tests/*.problem; do
  args=""
  [ "$(basename "$p")" = box3.problem ] && args="--products 3"
  if "$PY" realfp_sos.py "$p" $args -o /dev/null 2>/dev/null; then
    echo "ok   $p"
  else
    echo "FAIL $p"; fail=1
  fi
done
exit $fail
