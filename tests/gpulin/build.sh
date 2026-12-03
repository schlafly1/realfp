#!/usr/bin/env bash
# Build the standalone GPU differential test / benchmark (no Lake needed).
# Needs gcc and python3; CUDA is loaded at run time.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p build
python3 embed.py ../../c build/iv64_gpu_embed.h
ARCHF=""
if [ "$(uname -m)" = x86_64 ] && gcc -march=native -dM -E - </dev/null | grep -q __AVX512F__; then ARCHF="-march=native"; fi
gcc -O2 $ARCHF -ffp-contract=off -frounding-math -fno-math-errno -I build \
  gpulin_bench.c -o build/gpulin_bench -ldl -lpthread -lm
gcc -O2 $ARCHF -ffp-contract=off -frounding-math -fno-math-errno -I build \
  gpucount_test.c -o build/gpucount_test -ldl -lpthread -lm
echo built tests/gpulin/build/gpulin_bench tests/gpulin/build/gpucount_test
