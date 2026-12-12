#!/usr/bin/env python3
"""Synthetic interval split trees with extra rows, for tests and timings (docs/LP.md "Split trees
with extra rows"). Not used by any proof.

Root: n variables in [0, 1], the row sum x_j >= n - depth, and m slack noise rows with interval
coefficients (density rho). The tree is complete of the given depth: the node at depth d splits on
x_d <= 1/2, and each child gets k extra rows [1, 1+w]·x_p <= 1 - eps on fresh variables p (case
facts of an imagined model). Every leaf needs its extra rows (k·eps > 1 per level).

    python3 lp/gen_ilptree_bench.py --n 60 --m 200 --depth 6 --k 2 -o /tmp/bench   # bench.lp, bench.json
"""
import argparse
import json
import random
from fractions import Fraction as F


def gen(n=60, m=200, depth=6, k=2, rho=0.3, eps="0.6", w="1/1000", seed=1):
    rnd = random.Random(seed)
    eps, w = F(eps), F(w)
    assert n >= depth + depth * k, "need n >= depth*(k+1) variables"
    lines = ["realfp-lp-data 1", f"vars {n}", "boxall 0 1",
             f"row le {-(n - depth)} " + " ".join(f"{j}:-1" for j in range(n))]
    for _ in range(m):
        es, tot = [], F(0)
        for j in range(n):
            if rnd.random() < rho:
                c = F(rnd.randint(-999, 999), 100)
                lo, hi = c - F(1, 10**6), c + F(1, 10**6)
                es.append(f"{j}:[{lo},{hi}]")
                tot += max(abs(lo), abs(hi))
        if es:
            lines.append(f"row le {tot + 1} " + " ".join(es))
    data = "\n".join(lines) + "\n"

    def node(d, used):
        if d == depth:
            return "leaf"
        rows = []
        for side in range(2):
            rs = []
            for i in range(k):
                p = depth + d * k + i
                rs.append(f"le {1 - eps} {p}:[1,{1 + w}]")
            rows.append(rs)
        return {"a": {str(d): "1"}, "t": "1/2", "rowsL": rows[0], "rowsR": rows[1],
                "left": node(d + 1, used), "right": node(d + 1, used)}
    return data, node(0, set())


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, default=60)
    ap.add_argument("--m", type=int, default=200)
    ap.add_argument("--depth", type=int, default=6)
    ap.add_argument("--k", type=int, default=2)
    ap.add_argument("--rho", type=float, default=0.3)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("-o", "--out", default="bench")
    a = ap.parse_args()
    data, spec = gen(a.n, a.m, a.depth, a.k, a.rho, seed=a.seed)
    open(a.out + ".lp", "w").write(data)
    json.dump(spec, open(a.out + ".json", "w"))


if __name__ == "__main__":
    main()
