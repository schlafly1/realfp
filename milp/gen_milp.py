#!/usr/bin/env python3
"""Deterministic random MILP instances for examples and benchmarks (docs/Optimization.md).

    gen_milp.py knapsack N SEED      # 0-1 knapsack, N items
    gen_milp.py setcover M N SEED    # weighted set cover: M elements, N sets (minimize)
    gen_milp.py facility F C SEED    # capacitated facility location (mixed: open y_f binary,
                                     # flows x_fc continuous; minimize)
"""
import random
import sys


def knapsack(n, seed):
    r = random.Random(seed)
    w = [r.randint(10, 100) for _ in range(n)]
    v = [wi + r.randint(-5, 15) for wi in w]          # correlated: hard-ish
    cap = sum(w) // 2
    out = ["realfp-milp-data 1", f"# 0-1 knapsack, {n} items, seed {seed}", f"vars {n}", "boxall 0 1",
           f"row le {cap} " + " ".join(f"{j}:{w[j]}" for j in range(n)),
           "obj " + " ".join(f"{j}:{v[j]}" for j in range(n)), "intall"]
    return "\n".join(out) + "\n"


def setcover(m, n, seed):
    r = random.Random(seed)
    sets = [set(r.sample(range(m), r.randint(2, max(2, m // 4)))) for _ in range(n)]
    for e in range(m):                      # every element covered at least twice
        while sum(e in s for s in sets) < 2:
            sets[r.randrange(n)].add(e)
    cost = [r.randint(1, 9) + len(s) // 2 for s in sets]
    out = ["realfp-milp-data 1", f"# weighted set cover: {m} elements, {n} sets, seed {seed}",
           f"vars {n}", "boxall 0 1"]
    for e in range(m):
        out.append("row le -1 " + " ".join(f"{s}:-1" for s in range(n) if e in sets[s]))
    out.append("obj " + " ".join(f"{s}:{cost[s]}" for s in range(n)))
    out.append("intall")
    return "\n".join(out) + "\n"


def facility(nf, nc, seed):
    r = random.Random(seed)
    # vars: y_f (0..nf-1) binary, x_fc = nf + f*nc + c in [0, 1] continuous (fraction of demand)
    n = nf + nf * nc
    dem = [r.randint(5, 20) for _ in range(nc)]
    cap = [r.randint(30, 60) for _ in range(nf)]
    fixed = [r.randint(40, 90) for _ in range(nf)]
    cost = [[r.randint(1, 20) for _ in range(nc)] for _ in range(nf)]
    out = ["realfp-milp-data 1", f"# capacitated facility location: {nf} sites, {nc} customers",
           f"vars {n}", "boxall 0 1"]
    for c in range(nc):                     # demand met:  Σ_f x_fc = 1
        out.append("row eq 1 " + " ".join(f"{nf + f * nc + c}:1" for f in range(nf)))
    for f in range(nf):                     # capacity:  Σ_c d_c x_fc - cap_f y_f <= 0
        out.append("row le 0 " + " ".join(f"{nf + f * nc + c}:{dem[c]}" for c in range(nc))
                   + f" {f}:{-cap[f]}")
    for f in range(nf):                     # x_fc <= y_f
        for c in range(nc):
            out.append(f"row le 0 {nf + f * nc + c}:1 {f}:-1")
    out.append("obj " + " ".join(f"{f}:{fixed[f]}" for f in range(nf)) + " " +
               " ".join(f"{nf + f * nc + c}:{cost[f][c] * dem[c]}" for f in range(nf) for c in range(nc)))
    out.append("int " + " ".join(str(f) for f in range(nf)))
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    k = sys.argv[1]
    a = [int(t) for t in sys.argv[2:]]
    sys.stdout.write({"knapsack": knapsack, "setcover": setcover, "facility": facility}[k](*a))
