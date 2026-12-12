#!/usr/bin/env python3
"""Synthetic Flyspeck-like batch of infeasible interval LPs (memory/time benchmark for IntLP batches).

    python3 lp/gen_batch_bench.py OUT_PREFIX N [--seed S] [--vars 865] [--rows 1500]

writes OUT_PREFIX.lps (N concatenated 'realfp-lp-data 1' blocks) and OUT_PREFIX.certs (N
'realfp-lpf-cert 1' blocks). Each LP: box [0, pi] on every variable, ~1500 sparse rows with
~3.4 nonzeros (6-digit decimals, shown as decimals or reduced p/q), feasible around a random
point, plus 3 dense combination rows that contradict 8 of them (the dual is those 8 rows with
random weights + the combination row, so the certificate is sparse but valid). ~12% of the
non-integer entries and right-hand sides are written as 16-decimal intervals [lo,hi] (relative
half-width 1e-13). The LPs are infeasible for every datum in the enclosure (margin 0.5).
Entirely synthetic.
"""
import argparse
import math
import random
import struct
from decimal import Decimal, getcontext
from fractions import Fraction as F

getcontext().prec = 60
PI = "3.141592653589793"


def dec(q: F, digits: int, up: bool) -> str:
    """q rounded down/up to 'digits' decimals, as a decimal string."""
    s = 10 ** digits
    n = math.floor(q * s) if not up else math.ceil(q * s)
    sign = "-" if n < 0 else ""
    n = abs(n)
    ip, fp = divmod(n, s)
    return f"{sign}{ip}.{str(fp).zfill(digits)}"


def exact_dec(q: F) -> str:
    """finite decimal expansion of q (denominator 2^a 5^b)."""
    d = q.denominator
    k = 0
    while d != 1 and k < 40:
        k += 1
        d = (q * 10 ** k).denominator
    k = max(k, 1)
    return dec(q, k, False)


def tok(q: F, rng, intervals: bool) -> str:
    if q.denominator == 1:
        return str(q.numerator)
    if intervals and rng.random() < 0.12:
        h = abs(q) * F(1, 10 ** 13)
        return "[" + dec(q - h, 16, False) + "," + dec(q + h, 16, True) + "]"
    if rng.random() < 0.5:
        return f"{q.numerator}/{q.denominator}"
    return exact_dec(q)


def fhex(x: float) -> str:
    return format(struct.unpack(">Q", struct.pack(">d", x))[0], "016x")


def one(rng, nvars, nrows, intervals=True):
    pi = F(3141592653589793, 10 ** 15)
    x0 = [F(rng.randrange(0, 3141592), 10 ** 6) for _ in range(nvars)]
    rows = []  # (dict var->F, rhs F)
    for _ in range(nrows):
        k = rng.choice([2, 3, 3, 4, 4, 5])
        vs = rng.sample(range(nvars), k)
        a = {}
        for v in vs:
            c = rng.choice([1, -1, 1, -1]) if rng.random() < 0.35 else F(rng.randrange(-999999, 1000000), 10 ** rng.choice([3, 4, 6]))
            if c != 0:
                a[v] = F(c)
        if not a:
            a[vs[0]] = F(1)
        ax = sum(c * x0[v] for v, c in a.items())
        slack = F(rng.randrange(0, 1000000), 10 ** 6)
        b = F(math.ceil((ax + slack) * 10 ** 6), 10 ** 6)
        rows.append((a, b))
    y = [0.0] * nrows
    picks = rng.sample(range(nrows), 8)
    ws = [F(rng.randrange(1, 1000000), 10 ** 6) for _ in picks]
    s = {}
    sb = F(0)
    for i, w in zip(picks, ws):
        for v, c in rows[i][0].items():
            s[v] = s.get(v, 0) + w * c
        sb += w * rows[i][1]
        y[i] = float(w)
    s = {v: c for v, c in s.items() if c != 0}
    comb = ({v: -c for v, c in s.items()}, -sb - F(1, 2))
    rows.append(comb)
    y.append(1.0)
    lines = ["realfp-lp-data 1", f"vars {nvars}"]
    for j in range(nvars):
        lines.append(f"box {j} 0.0 {PI}")
    for a, b in rows:
        ent = " ".join(f"{v}:{tok(c, rng, intervals)}" for v, c in sorted(a.items()))
        lines.append(f"row le {tok(b, rng, intervals)} {ent}")
    nnz = sum(len(a) for a, _ in rows)
    return "\n".join(lines) + "\n", y, nnz


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("prefix")
    ap.add_argument("n", type=int)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--vars", type=int, default=865)
    ap.add_argument("--rows", type=int, default=1500)
    ap.add_argument("--no-intervals", action="store_true")
    a = ap.parse_args()
    with open(a.prefix + ".lps", "w") as fl, open(a.prefix + ".certs", "w") as fc:
        tot = 0
        for i in range(a.n):
            rng = random.Random(a.seed * 100003 + i)
            txt, y, nnz = one(rng, a.vars, a.rows, not a.no_intervals)
            fl.write(txt)
            fc.write("realfp-lpf-cert 1\ny " + " ".join(fhex(t) for t in y) + "\n")
            tot += nnz
    print(f"{a.n} LPs, avg nonzeros {tot / a.n:.0f}")


if __name__ == "__main__":
    main()
