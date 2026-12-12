#!/usr/bin/env bash
# Build realfp's directed-rounding kernels in a temp dir and check the C argMod2 reference against
# Lean's results (DRAFT, N=6 minimal build).
set -euo pipefail
cd "$(dirname "$0")/../.."
R=$(pwd); T=$(mktemp -d)
F="-O2 -ffp-contract=off -frounding-math -fno-math-errno"
gcc -c $F -DIV64_FORCE_RNERR c/interval64.c -o $T/interval64.o
gcc -c $F c/iv64_transc.c -o $T/iv64_transc.o
for f in exp log sin cos atan atan2 tan asin acos sinh cosh tanh log2; do gcc -c $F -mfma c/coremath/$f.c -o $T/cm_$f.o; done
gcc -c $F -mfma -Ic/coremath/log10 c/coremath/log10/log10.c -o $T/cm_log10.o
gcc -c $F -mfma -Ic/coremath/pow c/coremath/pow/pow.c -o $T/cm_pow.o
gcc $F -o $T/t grid/n6/test_argmod2.c $T/*.o -lquadmath -lm
$T/t grid/n6/argmod2_vectors.txt
rm -rf $T
