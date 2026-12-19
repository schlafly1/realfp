#!/bin/sh
# Build wasm/realfp.wasm: the realfp binary64 interval kernels compiled to
# WebAssembly (wasm32-wasi, reactor model: no main, exports only).
#
# Requirements: clang with the wasm32 target and wasm-ld (tested: clang 19.1.7),
# wasi-libc (tested: Debian package wasi-libc 0.0~git20241209), and optionally
# binaryen (wasm-opt) -- without wasm-opt the module is linked by wasm-ld with
# --gc-sections, which is enough.
#
#   sh wasm/build.sh            # writes wasm/realfp.wasm
#   CC=clang OUT=/tmp/x.wasm sh wasm/build.sh
#
# Flags: -O2 -ffp-contract=off (no fused multiply-add contraction; the error
# terms rely on separate rounding), no -ffast-math.  -frounding-math is not
# passed: WebAssembly has no rounding modes, and clang warns about it.
# Copyright Roger Schlafly.  Apache-2.0.
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/.." && pwd)
CC=${CC:-clang}
OUT=${OUT:-$HERE/realfp.wasm}
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT

CFLAGS="--target=wasm32-wasi -O2 -ffp-contract=off -fno-math-errno -fno-fast-math -I$ROOT/c"
$CC $CFLAGS -c "$ROOT/c/interval64.c" -o "$TMP/interval64.o"
$CC $CFLAGS -c "$HERE/realfp_wasm.c" -o "$TMP/realfp_wasm.o"


$CC --target=wasm32-wasi -nostartfiles -Wl,--no-entry -Wl,--gc-sections \
    -Wl,--strip-all -Wl,--export-memory -Wl,-z,stack-size=262144 \
    "$TMP/realfp_wasm.o" "$TMP/interval64.o" -lm -o "$TMP/realfp.wasm"

if command -v wasm-opt >/dev/null 2>&1; then
  wasm-opt -O2 "$TMP/realfp.wasm" -o "$OUT"
else
  cp "$TMP/realfp.wasm" "$OUT"
fi
echo "wrote $OUT ($(wc -c < "$OUT") bytes)"
