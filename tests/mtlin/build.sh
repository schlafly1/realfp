#!/usr/bin/env bash
# Build the standalone multithreaded-kernel test (no Lake needed): tests/mtlin/build/mt_test.
# With an argument OLD_C_DIR, also build build/mt_ref against the kernels in OLD_C_DIR
# (e.g. a checkout of c/ before the row-range split) for `mt_test hashes` comparisons.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p build
ARCHF=""
# (no `| grep -q` under pipefail: grep exiting early can SIGPIPE gcc and silently drop AVX-512)
if [ "$(uname -m)" = x86_64 ] && [ -n "$(gcc -march=native -dM -E - </dev/null | grep __AVX512F__)" ]; then ARCHF="-march=native"; fi
FL="-O2 $ARCHF -mfma -ffp-contract=off -frounding-math -fno-math-errno"
[ "$(uname -m)" = x86_64 ] || FL="-O2 -ffp-contract=off -frounding-math -fno-math-errno"
gcc $FL -I ../../c mt_test.c -o build/mt_test -lpthread -lm
echo "built tests/mtlin/build/mt_test (${ARCHF:-no -march=native: portable backend})"
if [ $# -ge 1 ]; then
  gcc $FL -DREF_ONLY -I "$1" mt_test.c -o build/mt_ref -lm
  echo built tests/mtlin/build/mt_ref
fi
