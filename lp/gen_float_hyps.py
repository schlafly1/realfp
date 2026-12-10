#!/usr/bin/env python3
"""Hypothesis-style LP benchmark for `realfp_lp`'s float mode (docs/LP.md).

Writes a Lean theorem over real variables x0 … x(n-1) with the rows of
`RealFP.LP.F.randomLP m n dens seed` (same LCG, `gen_float_bench.random_lp`) and the box
0 ≤ xⱼ ≤ 10 as hypotheses, and the goal  c·x ≤ v  (v = the float bound from the tool, or the
exact optimum with --exact).

    python3 lp/gen_float_hyps.py M N DENS SEED NAME [CERT] > File.lean
"""
import sys
from fractions import Fraction as F

import gen_float_bench as G
import realfp_lp as L


def term(j, a):
    return f"x{j}" if a == 1 else f"{a} * x{j}"


def main():
    m, n, dens, seed = map(int, sys.argv[1:5])
    name = sys.argv[5]
    cert = sys.argv[6] if len(sys.argv) > 6 else None
    opts = sys.argv[7] if len(sys.argv) > 7 else ""
    d = G.random_lp(m, n, dens, seed)
    st, y, v = L.float_certificate(d, "le", "auto")
    print(f"/-- `randomLP {m} {n} {dens} {seed}` as hypotheses: {m} rows, {n} variables, box [0, 10]. -/")
    print(f"theorem {name}")
    xs = " ".join(f"x{j}" for j in range(n))
    print(f"    ({xs} : ℝ)")
    for i, (_, r, b) in enumerate(d.rows):
        lhs = " + ".join(term(j, a.numerator) for j, a in r) or "0"
        print(f"    (h{i} : {lhs} ≤ {b.numerator})")
    for j in range(n):
        print(f"    (l{j} : 0 ≤ x{j}) (u{j} : x{j} ≤ 10)")
    goal = " + ".join(term(j, a.numerator) for j, a in d.obj)
    k = -((-v * 10**8).numerator // (-v * 10**8).denominator)      # ceil(v · 10⁸)
    vd = f"{k // 10**8}.{k % 10**8:08d}"
    assert F(vd) >= v
    print(f"    : {goal} ≤ {vd} := by")
    c = f' (cert := "{cert}")' if cert else ""
    print(f"  realfp_lp{c}{opts}")


if __name__ == "__main__":
    main()
