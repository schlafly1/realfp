#!/usr/bin/env python3
"""Random box-bounded packing LPs for the float certificates (docs/LP.md, phase 2).

Mirrors `RealFP.LP.F.randomLP m n dens seed` in `RealFPMathlib/RealFPLPFloat.lean` exactly
(same 31-bit LCG): m rows over n variables, each entry present with probability 1/dens,
coefficients 1..9, right-hand sides 10..109, objective 1..9, box [0, 10].

    python3 lp/gen_float_bench.py M N DENS SEED > lp500.lp          # realfp-lp-data 1
    python3 lp/gen_float_bench.py M N DENS SEED --problem > p.txt   # phase-1 problem (exact mode)
    python3 lp/gen_float_bench.py M N DENS SEED --mixed      # signed decimals, equalities, box [-5, 5]
    python3 lp/gen_float_bench.py M N DENS SEED --infeasible # --mixed plus a cut above the optimum
"""
import random
import sys
from fractions import Fraction as F

import realfp_lp as L


def lcg(s):
    return (1103515245 * s + 12345) % 2147483648


def random_lp(m, n, dens, seed):
    s = seed
    d = L.LPData(n)
    for _ in range(m):
        r = []
        for j in range(n):
            s = lcg(s)
            if (s // 65536) % dens == 0:
                s = lcg(s)
                r.append((j, F((s // 65536) % 9 + 1)))
        s = lcg(s)
        d.rows.append((False, r, F((s // 65536) % 100 + 10)))
    for j in range(n):
        s = lcg(s)
        d.obj.append((j, F((s // 65536) % 9 + 1)))
    d.lo = [F(0)] * n
    d.hi = [F(10)] * n
    return d


def random_mixed(m, n, dens, seed):
    """Signed decimal coefficients, every 5th row an equality, box [-5, 5]; feasible (built
    around a random point x0 of the box)."""
    rng = random.Random(seed)
    d = L.LPData(n)
    x0 = [F(rng.randint(-40, 40), 10) for _ in range(n)]
    for i in range(m):
        r = [(j, F(rng.randint(-90, 90), 10)) for j in range(n) if rng.randrange(dens) == 0]
        r = [(j, a) for j, a in r if a != 0] or [(i % n, F(1))]
        ax = sum(a * x0[j] for j, a in r)
        if i % 5 == 4:
            d.rows.append((True, r, ax))
        else:
            d.rows.append((False, r, ax + F(rng.randint(0, 50), 10)))
    d.obj = [(j, F(rng.randint(-50, 50), 10)) for j in range(n)]
    d.lo = [F(-5)] * n
    d.hi = [F(5)] * n
    return d


def problem_text(d, v):
    """The same LP as a phase-1 problem: rows, box rows, goal c·x <= v."""
    out = ["realfp-lp-problem 1", f"vars {d.n}"]
    for e, r, b in d.rows:
        out.append(f"row {'eq' if e else 'le'} {L.fmt(b)} " + " ".join(f"{j}:{L.fmt(a)}" for j, a in r))
    for j in range(d.n):
        out.append(f"row le {L.fmt(d.hi[j])} {j}:1")
        out.append(f"row le {L.fmt(-d.lo[j])} {j}:-1")
    out.append(f"goal le {L.fmt(v)} " + " ".join(f"{j}:{L.fmt(a)}" for j, a in d.obj))
    return "\n".join(out) + "\n"


def main():
    m, n, dens, seed = map(int, sys.argv[1:5])
    if "--mixed" in sys.argv or "--infeasible" in sys.argv:
        d = random_mixed(m, n, dens, seed)
        if "--infeasible" in sys.argv:
            st, y, v = L.float_certificate(d, "le", "auto")
            # c·x >= v + 1 is beyond the maximum: the rows become infeasible
            d.rows.append((False, [(j, -a) for j, a in d.obj], -(v.__ceil__() + 1)))
        sys.stdout.write(L.data_text(d))
        return
    d = random_lp(m, n, dens, seed)
    if "--problem" in sys.argv:
        v = F(sys.argv[sys.argv.index("--problem") + 1]) if len(sys.argv) > sys.argv.index("--problem") + 1 else F(10**9)
        sys.stdout.write(problem_text(d, v))
    else:
        sys.stdout.write(L.data_text(d))


if __name__ == "__main__":
    main()
