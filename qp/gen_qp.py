#!/usr/bin/env python3
"""Deterministic test problems in `realfp-qp-data 1` (docs/Optimization.md).

    python3 gen_qp.py portfolio N SEED    # Markowitz: min x'Σx - μ·x, Σx = 1, 0 <= x <= 3/10
    python3 gen_qp.py fermat K SEED       # Fermat–Weber point of K points (SOCP)
    python3 gen_qp.py boxqp N SEED        # sparse positive definite QP on a box, with rows
"""
import random
import sys


def portfolio(n, seed):
    r = random.Random(seed)
    k = 3  # factors
    F = [[r.randint(-10, 10) for _ in range(n)] for _ in range(k)]
    out = ["realfp-qp-data 1", f"# Markowitz portfolio, {n} assets, seed {seed}", f"vars {n}",
           "boxall 0 3/10", "row eq 1 " + " ".join(f"{j}:1" for j in range(n))]
    mu = [r.randint(1, 20) for _ in range(n)]
    out.append("obj " + " ".join(f"{j}:-{mu[j]}/100" for j in range(n)))
    # Σ = Fᵀ F / 1000 + diag(d) / 100
    for i in range(n):
        for j in range(i, n):
            v = sum(F[t][i] * F[t][j] for t in range(k))
            if i == j:
                v_tot = f"{v}/1000"
                d = r.randint(1, 5)
                out.append(f"quad {i} {i} {v + 10 * d}/1000")
            elif v:
                out.append(f"quad {i} {j} {2 * v}/1000")
    return "\n".join(out) + "\n"


def fermat(k, seed):
    r = random.Random(seed)
    pts = [(r.randint(-20, 20), r.randint(-20, 20)) for _ in range(k)]
    n = 2 + k
    out = ["realfp-qp-data 1", f"# Fermat-Weber point of {k} points, seed {seed}: min Σ t_i, "
           "||(x,y) - p_i|| <= t_i", "# points: " + " ".join(f"({a},{b})" for a, b in pts),
           f"vars {n}", "box 0 -100 100", "box 1 -100 100"]
    for i in range(k):
        out.append(f"box {2 + i} 0 200")
    out.append("obj " + " ".join(f"{2 + i}:1" for i in range(k)))
    for i, (a, b) in enumerate(pts):
        out.append(f"soc 0 {2 + i}:1")
        out.append(f"socrow {-a} 0:1")
        out.append(f"socrow {-b} 1:1")
    return "\n".join(out) + "\n"


def boxqp(n, seed):
    r = random.Random(seed)
    out = ["realfp-qp-data 1", f"# sparse PD QP on a box, {n} variables, seed {seed}", f"vars {n}",
           "boxall -1 1"]
    for i in range(n // 4):
        cols = r.sample(range(n), 5)
        out.append("row le 1 " + " ".join(f"{j}:{r.randint(-5, 5)}" for j in cols))
    out.append("obj " + " ".join(f"{j}:{r.randint(-10, 10)}" for j in range(n)))
    for i in range(n):
        out.append(f"quad {i} {i} {r.randint(4, 8)}")
        if i + 1 < n:
            out.append(f"quad {i} {i + 1} {r.randint(-2, 2)}")
        j = r.randrange(n)
        if j != i:
            out.append(f"quad {i} {j} {r.randint(-1, 1)}")
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    kind, a, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    sys.stdout.write({"portfolio": portfolio, "fermat": fermat, "boxqp": boxqp}[kind](a, seed))
