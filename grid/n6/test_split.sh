#!/usr/bin/env bash
# Test the C sr = 2 split rule against the Python reference vectors (DRAFT, N=6 minimal build).
set -euo pipefail
cd "$(dirname "$0")/../.."
out=$(mktemp)
${CC:-cc} -O2 -ffp-contract=off -frounding-math -o "$out" grid/n6/test_split.c
"$out" grid/n6/split_vectors.txt
rm -f "$out"
