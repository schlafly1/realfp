#!/usr/bin/env python3
"""realfp-lp: exact certificates for linear inequalities (docs/LP.md).

Reads a problem (rows  a·x (<=|<|=) b  and a goal  c·x (<=|<) v), solves the dual LP

    minimize  b·y   subject to  Aᵀy = c,  y_i >= 0 for the <= / < rows

with an exact rational two-phase simplex (Bland's rule, Python's `fractions`; no other
dependency), and prints multipliers y. The certificate is untrusted: Lean re-checks it
(`RealFP.LP.check`, by `decide +kernel`). When the bound does not follow from the rows, the
tool says so and prints the best bound and a point attaining it.

Problem file (`realfp-lp-problem 1`):
    vars N
    row le|lt|eq RHS j:COEF j:COEF ...      # Σ COEF·x_j  (<= | < | =)  RHS
    goal le|lt RHS j:COEF ...               # prove  Σ COEF·x_j  (<= | <)  RHS
    name j TEXT                             # optional: how to print x_j in messages
Numbers are integers or fractions p/q (also decimals). Certificate (`realfp-lp-cert 1`):
    y Y0 Y1 ...                             # one multiplier per row, in order
"""
from __future__ import annotations

import argparse
import sys
from fractions import Fraction as F
from math import gcd

__all__ = ["Problem", "parse_problem", "find_certificate", "check", "simplex", "NoCertificate"]


class NoCertificate(Exception):
    pass


class Problem:
    def __init__(self, n, rows, goal):
        self.n = n            # number of variables
        self.rows = rows      # list of (kind, coef: dict j->F, rhs: F)
        self.goal = goal      # (kind, coef, rhs)
        self.names = {}       # j -> display name


def num(s: str) -> F:
    return F(s)


def fmt(q: F) -> str:
    return str(q.numerator) if q.denominator == 1 else f"{q.numerator}/{q.denominator}"


def parse_terms(ws):
    d = {}
    for t in ws:
        j, c = t.split(":")
        j = int(j)
        d[j] = d.get(j, F(0)) + num(c)
    return {j: c for j, c in d.items() if c != 0}


def parse_problem(txt: str) -> Problem:
    n, rows, goal, names = 0, [], None, {}
    for ln in txt.splitlines():
        if ln.startswith("name "):
            _, j, *t = ln.split(" ", 2)
            names[int(j)] = (t[0] if t else "").strip()
            continue
        ln = ln.split("#")[0].strip()
        if not ln:
            continue
        ws = ln.split()
        if ws[0] == "realfp-lp-problem":
            continue
        if ws[0] == "vars":
            n = int(ws[1])
        elif ws[0] == "row":
            if ws[1] not in ("le", "lt", "eq"):
                raise ValueError(f"bad row kind {ws[1]}")
            rows.append((ws[1], parse_terms(ws[3:]), num(ws[2])))
        elif ws[0] == "goal":
            if ws[1] not in ("le", "lt"):
                raise ValueError(f"bad goal kind {ws[1]}")
            goal = (ws[1], parse_terms(ws[3:]), num(ws[2]))
        else:
            raise ValueError(f"bad problem line: {ln}")
    if goal is None:
        raise ValueError("no goal line")
    for _, a, _ in rows + [goal]:
        if a:
            n = max(n, max(a) + 1)
    p = Problem(n, rows, goal)
    p.names = names
    return p


# ---------------------------------------------------------------- exact check (mirrors Lean)

def check(p: Problem, ys) -> bool:
    """The same test as `RealFP.LP.check` (docs/LP.md)."""
    c = [F(0)] * p.n
    s, st = F(0), False
    for (k, a, b), y in zip(p.rows, ys):
        if k != "eq" and y < 0:
            return False
        for j, v in a.items():
            c[j] += y * v
        s += y * b
        st = st or (k == "lt" and y > 0)
    gk, gc, gv = p.goal
    if all(c[j] == gc.get(j, 0) for j in range(p.n)):
        if gk == "le" and s <= gv:
            return True
        if gk == "lt" and (s < gv or (st and s <= gv)):
            return True
    if all(x == 0 for x in c) and (s < 0 or (st and s <= 0)):
        return True
    return False


# ---------------------------------------------------------------- exact simplex

def simplex(M, r, cost, max_dantzig_stall=50):
    """Minimize cost·z subject to M z = r, z >= 0 (exact, two-phase).

    Integer-preserving (Edmonds/Bareiss) tableau: rows are scaled to integers and every entry
    is an integer multiple of 1/d, so no fractions are reduced during pivoting. Dantzig's
    rule, switching to Bland's rule (which cannot cycle) after `max_dantzig_stall` pivots
    without progress. Returns ("optimal", z, value, pi) with the dual multipliers `pi` of the
    rows (pi·M <= cost, pi·M_k = cost_k on the basis) | ("infeasible",) | ("unbounded", z, ray).
    """
    p, q = len(M), len(cost)
    T, sg = [], []
    for i in range(p):
        row = [F(x) for x in M[i]] + [F(r[i])]
        s_ = -1 if row[-1] < 0 else 1
        den = 1
        for x in row:
            den = den * x.denominator // gcd(den, x.denominator)
        sg.append((s_, den))
        T.append([int(s_ * x * den) for x in row[:q]] + [1 if k == i else 0 for k in range(p)]
                 + [int(s_ * row[-1] * den)])
    # the artificial of row i stands for den_i·(row i): column entries are 1, not den_i, so
    # the row equation is (M̃ z)_i + a_i = r̃_i with M̃ = sign·den·M (integers)
    d = 1
    basis = [q + i for i in range(p)]
    nb = q + p

    O = []  # objective row: O[k] = L·d·(reduced cost of column k), integers

    def pivot(i, k):
        nonlocal d, O
        piv = T[i][k]
        Ti = T[i]
        for h in range(p + 1):
            Th = O if h == p else T[h]
            if h == i:
                continue
            f = Th[k]
            if f != 0:
                new = [(piv * x - f * y) // d for x, y in zip(Th, Ti)]
            else:
                new = [(piv * x) // d for x in Th]
            if h == p:
                O = new
            else:
                T[h] = new
        d = piv
        basis[i] = k
        if d < 0:
            for h in range(p):
                T[h] = [-x for x in T[h]]
            O = [-x for x in O]
            d = -d

    def price(cst):
        """Set the objective row for the costs `cst` (rational) at the current basis."""
        nonlocal O
        L = 1
        for x in cst:
            L = L * x.denominator // gcd(L, x.denominator)
        ci = [int(x * L) for x in cst]
        row = [ci[k] * d for k in range(nb)] + [0]
        for i in range(p):
            cb = ci[basis[i]]
            if cb:
                Ti = T[i]
                row = [x - cb * y for x, y in zip(row, Ti)]
        # row[k] = d·L·c_k - Σ L c_B T[i][k]  (= L·d·reduced cost); row[-1] = -L·d·value
        O = row
        return L

    def run(cst, ncols):
        L = price(cst)
        stall, bland = 0, False
        while True:
            inb = set(basis)
            neg = [k for k in range(ncols) if O[k] < 0 and k not in inb]
            if not neg:
                return "optimal", L
            enter = min(neg) if bland else min(neg, key=lambda k: (O[k], k))
            best = None
            for i in range(p):
                a = T[i][enter]
                if a > 0:
                    if best is None:
                        best = i
                    else:
                        b = T[best][enter]
                        lhs, rhs = T[i][-1] * b, T[best][-1] * a
                        if lhs < rhs or (lhs == rhs and basis[i] < basis[best]):
                            best = i
            if best is None:
                return "unbounded", enter
            degenerate = T[best][-1] == 0
            pivot(best, enter)
            if not bland:
                stall = stall + 1 if degenerate else 0
                if stall > max_dantzig_stall:
                    bland = True

    def point():
        z = [F(0)] * q
        for i, bv in enumerate(basis):
            if bv < q:
                z[bv] = F(T[i][-1], d)
        return z

    # phase 1
    c1 = [F(0)] * q + [F(1)] * p
    run(c1, nb)
    if any(basis[i] >= q and T[i][-1] != 0 for i in range(p)):
        return ("infeasible",)
    # drive artificials out of the basis where possible (rows left with an artificial are
    # redundant: all their original entries are 0, and stay 0)
    for i in range(p):
        if basis[i] >= q:
            k = next((k for k in range(q) if T[i][k] != 0), None)
            if k is not None:
                pivot(i, k)
    # phase 2 (artificials may not enter; their columns give the dual multipliers)
    cst = [F(x) for x in cost] + [F(0)] * p
    st, enter = run(cst, q)
    z = point()
    if st == "unbounded":
        ray = [F(0)] * q
        ray[enter] = F(1)
        for i, bv in enumerate(basis):
            if bv < q:
                ray[bv] = -F(T[i][enter], d)
        return ("unbounded", z, ray)
    L = enter
    # reduced cost of artificial i is 0 - pĩ_i, where pĩ multiplies row i of
    # M̃ = sign_i·den_i·M; so the multiplier of row i of M is -O[q+i]/(L d)·sign_i·den_i
    pi = [-F(O[q + i], L * d) * sg[i][0] * sg[i][1] for i in range(p)]
    return ("optimal", z, sum(c * x for c, x in zip(cost, z)), pi)


# ---------------------------------------------------------------- the dual LP

def dual_columns(p: Problem):
    """Columns of the dual LP: (row index, sign); free (=) rows get two columns."""
    cols = []
    for i, (k, _, _) in enumerate(p.rows):
        cols.append((i, 1))
        if k == "eq":
            cols.append((i, -1))
    return cols


def y_of(p: Problem, cols, z):
    y = [F(0)] * len(p.rows)
    for (i, sg), v in zip(cols, z):
        y[i] += sg * v
    return y


def solve_dual(p: Problem, c, extra=()):
    """min b·y  s.t. Aᵀy = c, plus `extra` constraints (coef-of-y function, rhs) each with a
    slack `<=`. Returns the simplex result and the column list."""
    cols = dual_columns(p)
    nc = len(cols)
    M, r = [], []
    for j in range(p.n):
        M.append([sg * p.rows[i][1].get(j, F(0)) for i, sg in cols] + [F(0)] * len(extra))
        r.append(c.get(j, F(0)))
    for e, (f, rhs) in enumerate(extra):
        M.append([sg * f(i) for i, sg in cols] + [F(1) if t == e else F(0) for t in range(len(extra))])
        r.append(rhs)
    return M, r, cols, nc


def run_dual(p: Problem, c, cost_of, extra=()):
    M, r, cols, nc = solve_dual(p, c, extra)
    cost = [sg * cost_of(i) for i, sg in cols] + [F(0)] * len(extra)
    return simplex(M, r, cost), cols, nc, M


def strict_phase(p: Problem, c, v):
    """y with Aᵀy = c, b·y <= v and some strict row y_i > 0, if one exists."""
    if not any(k == "lt" for k, _, _ in p.rows):
        return None
    extra = [(lambda i: p.rows[i][2], v),
             (lambda i: F(1) if p.rows[i][0] == "lt" else F(0), F(1))]
    res, cols, nc, _ = run_dual(p, c, lambda i: -F(1) if p.rows[i][0] == "lt" else F(0), extra)
    if res[0] == "optimal" and res[2] < 0:
        return y_of(p, cols, res[1][:nc])
    return None


def farkas(p: Problem):
    """y >= 0 (free on =) with Aᵀy = 0 and b·y < 0, or b·y <= 0 with a strict row used."""
    extra = [(lambda i: F(1), F(1))]  # normalization Σ z <= 1
    res, cols, nc, _ = run_dual(p, {}, lambda i: p.rows[i][2], extra)
    if res[0] == "optimal" and res[2] < 0:
        return y_of(p, cols, res[1][:nc])
    return strict_phase(p, {}, F(0))


def find_certificate(p: Problem):
    """Multipliers y that `check` accepts. Raises NoCertificate with an explanation."""
    gk, gc, gv = p.goal
    res, cols, nc, M = run_dual(p, gc, lambda i: p.rows[i][2])
    info = ""
    if res[0] == "unbounded":
        # a ray: Aᵀr = 0, b·r < 0, so the rows are infeasible
        y = y_of(p, cols, res[2][:nc])
        if check(p, y):
            return y
    elif res[0] == "optimal":
        s = res[2]
        y = y_of(p, cols, res[1][:nc])
        if check(p, y):
            return y
        if gk == "lt" and s == gv:
            y2 = strict_phase(p, gc, gv)
            if y2 is not None and check(p, y2):
                return y2
        # primal maximizer x: the dual multipliers of the rows Aᵀy = c
        xs = res[3][:p.n]
        ok = all((sum(a.get(j, 0) * xs[j] for j in range(p.n)) <= b) if k != "eq" else
                 (sum(a.get(j, 0) * xs[j] for j in range(p.n)) == b) for k, a, b in p.rows)
        val = sum(gc.get(j, 0) * xs[j] for j in range(p.n))
        info = (f"the best bound is {fmt(s)}" +
                (f", attained at {point_str(p, xs)}" if ok and val == s else ""))
    else:
        info = "the objective is not a combination of the rows: it is unbounded above on " \
               "the constraints (if they are feasible)"
    y = farkas(p)
    if y is not None and check(p, y):
        return y
    if res[0] == "optimal" and gk == "lt" and res[2] == gv:
        info += "; the bound is attained (the strict goal is false unless a strict row excludes it)"
    raise NoCertificate(info or "no certificate")


def point_str(p: Problem, xs) -> str:
    if p.names:
        return ", ".join(f"{p.names.get(j, f'x{j}')} = {fmt(t)}" for j, t in enumerate(xs))
    return f"x = [{', '.join(fmt(t) for t in xs)}]"


def cert_text(y) -> str:
    return "realfp-lp-cert 1\ny " + " ".join(fmt(t) for t in y) + "\n"


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("problem", help="problem file ('-' for stdin)")
    ap.add_argument("-o", "--output", help="write the certificate here (default stdout)")
    args = ap.parse_args(argv)
    txt = sys.stdin.read() if args.problem == "-" else open(args.problem).read()
    p = parse_problem(txt)
    try:
        y = find_certificate(p)
    except NoCertificate as e:
        print(f"realfp-lp: no certificate: {e}", file=sys.stderr)
        return 1
    out = cert_text(y)
    if args.output:
        with open(args.output, "w") as f:
            f.write(out)
    else:
        sys.stdout.write(out)
    return 0


if __name__ == "__main__":
    sys.exit(main())
