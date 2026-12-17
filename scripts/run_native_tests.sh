#!/usr/bin/env bash
# Standalone C tests of the code that native mode (`native_decide`, `#eval`) trusts and that the
# Lean test executables do not cover on their own. No Lean needed; CI runs this script.
#
#   scripts/run_native_tests.sh                    # backend chosen like the Lake build
#   BACKEND=portable scripts/run_native_tests.sh   # RN + exact error term (no AVX-512 code)
#   BACKEND=avx512 RUN="sde64 -spr --" scripts/run_native_tests.sh   # AVX-512 under Intel SDE
#   N=1000000 scripts/run_native_tests.sh          # more random pairs in test_rnerr
#
# Tests (each exits non-zero on any mismatch):
#   1. tests/test_rnerr.c     RN+err kernels vs fesetround reference (and vs AVX-512 rounding
#                             when the AVX-512 backend is tested)
#   2. tests/test_transc.c,   CORE-MATH-based transcendental bounds vs mpmath oracles
#      tests/test_func.c
#   3. tests/selftest_main.c  the library's own C self-test (c/interval64.c, chosen backend)
#      tests/test_soft_oracle.c  soft add/sub/mul/div/sqrt oracles vs fesetround and the backend
#   4. tests/mtlin            multithreaded drivers vs single-thread kernels, bit for bit
#   5. tests/gpulin           gpucount_test: GPU counting/Gram entry points vs the single-thread
#                             and multithreaded CPU kernels. By default REALFP_NO_GPU=1, so this
#                             tests the CPU fallback that the `…Gpu` functions use without a GPU.
#                             GPU=1 (CUDA machine): the GPU kernels are compared, and
#                             gpulin_bench test (GPU-only: lin check and mulXP) runs too.
#
# BACKEND: auto (AVX-512 if this x86_64 CPU has it, as the Lake build decides), avx512, portable.
# RUN: a command prefix for every test binary (e.g. an emulator).
# TMO=seconds: kill any single test binary that runs longer (exit status 124), so a hang fails
#   fast. SKIP_MT=1 skips step 4; ONLY_MT=1 runs only step 4.
set -euo pipefail
cd "$(dirname "$0")/.."
N="${N:-300000}"
BACKEND="${BACKEND:-auto}"
RUN="${RUN:-}"
if [ -n "${TMO:-}" ]; then RUN="timeout -k 10 $TMO $RUN"; fi
ARCH="$(uname -m)"
CC="${CC:-cc}"
OUT="${OUT:-$(mktemp -d "${TMPDIR:-/tmp}/realfp_native.XXXXXX")}"
mkdir -p "$OUT"

if [ "$BACKEND" = auto ]; then
  BACKEND=portable
  if [ "$ARCH" = x86_64 ] && [ -n "$($CC -march=native -dM -E - </dev/null 2>/dev/null | grep __AVX512F__ || true)" ]; then
    BACKEND=avx512
  fi
fi
case "$BACKEND" in
  avx512)
    [ "$ARCH" = x86_64 ] || { echo "BACKEND=avx512 needs x86_64"; exit 2; }
    BFLAGS="-mavx512f -mavx512vl -mfma" ;;
  portable)
    if [ "$ARCH" = x86_64 ]; then BFLAGS="-mfma -DIV64_FORCE_RNERR"; else BFLAGS=""; fi ;;
  *) echo "unknown BACKEND=$BACKEND (auto, avx512, portable)"; exit 2 ;;
esac
FP="-ffp-contract=off -frounding-math -fno-math-errno"
echo "== arch $ARCH, backend $BACKEND, cc $($CC --version | head -1)${RUN:+, run prefix: $RUN}"
echo "   flags: -O2 $FP $BFLAGS; output in $OUT"

if [ "${ONLY_MT:-0}" != 1 ]; then
echo "== 1. test_rnerr: RN+err vs fesetround ($N random pairs + specials)"
$CC -O2 $FP $BFLAGS -Ic tests/test_rnerr.c -o "$OUT/test_rnerr" -lm
$RUN "$OUT/test_rnerr" --vs-fe "$N"
if [ "$BACKEND" = avx512 ]; then
  echo "== 1b. test_rnerr: RN+err vs AVX-512 embedded rounding"
  $RUN "$OUT/test_rnerr" --vs-avx "$N"
fi

echo "== 2. transcendental bounds vs mpmath oracles"
TFLAGS="-O2 -frounding-math -ffp-contract=off -fno-math-errno"
if [ "$ARCH" = x86_64 ]; then TFLAGS="$TFLAGS -mfma"; fi
for f in exp log sin cos atan atan2 tan asin acos sinh cosh tanh log2 log10/log10 pow/pow; do
  $CC $TFLAGS -c "c/coremath/$f.c" -o "$OUT/cm_$(basename "$f").o"
done
$CC $TFLAGS -c c/iv64_transc.c -o "$OUT/iv64_transc.o"
$CC -O2 tests/test_transc.c "$OUT"/cm_*.o "$OUT/iv64_transc.o" -o "$OUT/test_transc" -lm
$RUN "$OUT/test_transc" tests/transc_oracle.txt
$CC -O2 tests/test_func.c "$OUT"/cm_*.o "$OUT/iv64_transc.o" -o "$OUT/test_func" -lm
$RUN "$OUT/test_func" tests/func_oracle.txt

echo "== 3. library C self-test (backend vs fesetround, RN+err vs fesetround, interval policy)"
$CC -O2 $FP $BFLAGS -fPIC -Ic c/interval64.c tests/selftest_main.c -o "$OUT/selftest" -lm
$RUN "$OUT/selftest"
echo "== 3b. software oracles (iv64_soft_*) vs fesetround and the backend, structured random operands"
$CC -O2 $FP $BFLAGS -fPIC -Ic c/interval64.c tests/test_soft_oracle.c -o "$OUT/test_soft_oracle" -lm
$RUN "$OUT/test_soft_oracle" "$N"

fi
if [ "${SKIP_MT:-0}" != 1 ]; then
echo "== 4. multithreaded kernels vs single thread (tests/mtlin)"
$CC -O2 $FP $BFLAGS -Ic tests/mtlin/mt_test.c -o "$OUT/mt_test" -lpthread -lm
$RUN "$OUT/mt_test" test

fi
if [ "${ONLY_MT:-0}" != 1 ]; then
echo "== 5. GPU entry points vs CPU kernels (tests/gpulin)"
python3 tests/gpulin/embed.py c "$OUT/iv64_gpu_embed.h"
$CC -O2 $FP $BFLAGS -I "$OUT" tests/gpulin/gpulin_bench.c -o "$OUT/gpulin_bench" -ldl -lpthread -lm
$CC -O2 $FP $BFLAGS -I "$OUT" tests/gpulin/gpucount_test.c -o "$OUT/gpucount_test" -ldl -lpthread -lm
if [ "${GPU:-0}" = 1 ]; then
  unset REALFP_NO_GPU
  $RUN "$OUT/gpulin_bench" test     # needs a GPU: exits with status 3 if the GPU is not used
else
  export REALFP_NO_GPU=1            # gpulin_bench is GPU-only; gpucount_test checks the fallback
fi
$RUN "$OUT/gpucount_test" test

fi
echo "== native tests passed (backend $BACKEND)"
