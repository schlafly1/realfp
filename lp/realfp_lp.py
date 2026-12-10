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

Float mode (phase 2, docs/LP.md): a file starting with `realfp-lp-data 1` (box-bounded LP data)
is solved in floating point (HiGHS via scipy when installed, else a built-in bounded simplex),
and the tool prints binary64 duals and a rigorous Neumaier–Shcherbina bound
(`realfp-lpf-cert 1`), re-checked by Lean (`RealFP.LP.F.check`, `native_decide`):
    python3 realfp_lp.py data.lp [--sense le|ge|inf] [--solver auto|highs|simplex] [-o CERT]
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



# ---------------------------------------------------------------------------------------------
# Phase 2: floating-point dual certificates (docs/LP.md, `RealFP.LP.F`).
#
# Data (`realfp-lp-data 1`): `vars N`, `box j LO HI` (or `boxall LO HI`), `row le|eq RHS j:a ...`,
# `obj j:a ...`. We maximize c·x over the box and the rows with a float LP solver (HiGHS via
# scipy when installed, else the pure-Python bounded simplex below), take the duals y, round
# them to binary64, and evaluate the Neumaier–Shcherbina bound
#     Σ yᵢ bᵢ + Σⱼ (c - Aᵀy)ⱼ [loⱼ, hiⱼ]
# in outward-rounded float intervals. Lean re-checks the bound (`RealFP.LP.F.check`).
# Certificate (`realfp-lpf-cert 1`): `sense le|ge|inf`, `bound V` (informational), `y HEX ...`
# (IEEE-754 bit patterns, 16 hex digits each).
# ---------------------------------------------------------------------------------------------
import math
import struct


class LPData:
    def __init__(self, n):
        self.n = n
        self.rows = []      # (is_eq, [(j, F)], F)
        self.obj = []       # [(j, F)]
        self.lo = [F(0)] * n
        self.hi = [F(0)] * n


def parse_data(txt: str) -> LPData:
    d = None
    header = False
    for ln, line in enumerate(txt.splitlines(), 1):
        ws = line.split()
        if not ws or ws[0].startswith("#"):
            continue
        try:
            if ws == ["realfp-lp-data", "1"]:
                header = True
            elif ws[0] == "vars":
                d = LPData(int(ws[1]))
            elif ws[0] == "boxall":
                d.lo = [num(ws[1])] * d.n
                d.hi = [num(ws[2])] * d.n
            elif ws[0] == "box":
                j = int(ws[1])
                d.lo[j], d.hi[j] = num(ws[2]), num(ws[3])
            elif ws[0] == "row":
                if ws[1] not in ("le", "eq"):
                    raise ValueError(ws[1])
                d.rows.append((ws[1] == "eq", parse_entries(ws[3:]), num(ws[2])))
            elif ws[0] == "obj":
                d.obj += parse_entries(ws[1:])
            else:
                raise ValueError(ws[0])
        except (ValueError, IndexError, AttributeError) as e:
            raise SystemExit(f"realfp-lp: line {ln}: cannot parse {line!r} ({e})")
    if not header or d is None:
        raise SystemExit("realfp-lp: missing 'realfp-lp-data 1' header or 'vars'")
    return d


def parse_entries(ws):
    out = []
    for w in ws:
        j, a = w.split(":")
        out.append((int(j), num(a)))
    return out


def data_text(d: LPData) -> str:
    out = ["realfp-lp-data 1", f"vars {d.n}"]
    for j in range(d.n):
        out.append(f"box {j} {fmt(d.lo[j])} {fmt(d.hi[j])}")
    for e, r, b in d.rows:
        out.append(f"row {'eq' if e else 'le'} {fmt(b)} " + " ".join(f"{j}:{fmt(a)}" for j, a in r))
    out.append("obj " + " ".join(f"{j}:{fmt(a)}" for j, a in d.obj))
    return "\n".join(out) + "\n"


# --- outward-rounded float intervals (each op rounded to nearest, then widened by one ulp: a
#     superset of Lean's directed-rounding result, so Lean's bound is <= ours) -----------------

def _dn(x):
    return math.nextafter(x, -math.inf)


def _up(x):
    return math.nextafter(x, math.inf)


_IV_CACHE = {}


def iv_rat(q: F):
    r = _IV_CACHE.get(q)
    if r is None:
        f = float(q)
        r = (f, f) if F(f) == q else (_dn(f), _up(f))
        if len(_IV_CACHE) < 100000:
            _IV_CACHE[q] = r
    return r


def iv_add(a, b):
    return (_dn(a[0] + b[0]), _up(a[1] + b[1]))


def iv_sub(a, b):
    return (_dn(a[0] - b[1]), _up(a[1] - b[0]))


def iv_mul(a, b):
    ps = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (_dn(min(ps)), _up(max(ps)))


def ns_bound(d: LPData, y, obj=None):
    """Upper end of the Neumaier–Shcherbina enclosure (a float, possibly inf/nan)."""
    obj = d.obj if obj is None else obj
    R = [(0.0, 0.0)] * d.n
    for j, a in obj:
        R[j] = iv_add(R[j], iv_rat(a))
    T = (0.0, 0.0)
    for i, (e, r, b) in enumerate(d.rows):
        yi = y[i]
        if yi == 0.0:
            continue
        Y = (yi, yi)
        for j, a in r:
            R[j] = iv_sub(R[j], iv_mul(Y, iv_rat(a)))
        T = iv_add(T, iv_mul(Y, iv_rat(b)))
    for j in range(d.n):
        T = iv_add(T, iv_mul(R[j], (iv_rat(d.lo[j])[0], iv_rat(d.hi[j])[1])))
    return T[1]


def round_up_dec(x: float) -> F:
    """A short decimal >= x (exactly)."""
    q = F(x)
    if x == 0:
        return F(0)
    s = max(0, 12 - int(math.floor(math.log10(abs(x)))))
    k = 10 ** s
    return F(math.ceil(q * k), k)


def float_hex(f: float) -> str:
    return struct.pack(">d", f).hex()


# --- pure-Python bounded-variable primal simplex (dense tableau, floats) ----------------------

class SimplexFail(Exception):
    pass


def bounded_simplex(d: LPData, obj, tol=1e-9, max_iter=None):
    """Maximize obj·x over the box and rows. Returns ('optimal', y) or ('infeasible', y) with
    y the row duals (for 'infeasible', the duals of the phase-1 problem: a Farkas vector)."""
    n, m = d.n, len(d.rows)
    lo = [float(t) for t in d.lo]
    w = [float(h - l) for l, h in zip(d.lo, d.hi)]
    if any(t < 0 for t in w):
        return "infeasible-box", None
    # columns: z_0..z_{n-1}, slack s_i (one per row), artificial a_i (one per row)
    N = n + 2 * m
    INF = math.inf
    U = w + [0.0 if e else INF for e, _, _ in d.rows] + [INF] * m
    T = []
    beta = []
    sigma = []
    for i, (e, r, b) in enumerate(d.rows):
        row = [0.0] * N
        bp = float(b) - sum(float(a) * lo[j] for j, a in r)
        sg = 1.0 if bp >= 0 else -1.0
        for j, a in r:
            row[j] += sg * float(a)
        row[n + i] = sg
        row[n + m + i] = 1.0
        T.append(row)
        beta.append(sg * bp)
        sigma.append(sg)
    basis = [n + m + i for i in range(m)]
    # le rows with b' >= 0: slack basic instead of the artificial
    for i, (e, _, _) in enumerate(d.rows):
        if not e and sigma[i] > 0:
            basis[i] = n + i
    at_upper = [False] * N
    isbasic = [False] * N
    for k in basis:
        isbasic[k] = True
    max_iter = max_iter or 50 * (n + m) + 1000

    def reduced(cost):
        dd = list(cost)
        for i, k in enumerate(basis):
            ck = cost[k]
            if ck:
                Ti = T[i]
                dd = [x - ck * t for x, t in zip(dd, Ti)]
        return dd

    def run(cost, U, allowed):
        dd = reduced(cost)
        it = 0
        degen = 0
        while True:
            it += 1
            if it > max_iter:
                raise SimplexFail("iteration limit")
            bland = degen > 50
            jin, best = -1, 0.0
            for j in range(N):
                if isbasic[j] or not allowed[j] or U[j] == 0.0:
                    continue
                dj = dd[j]
                if (not at_upper[j] and dj < -tol) or (at_upper[j] and dj > tol):
                    if bland:
                        jin = j
                        break
                    if abs(dj) > best:
                        jin, best = j, abs(dj)
            if jin < 0:
                return dd
            dl = -1.0 if at_upper[jin] else 1.0
            theta = U[jin]
            rleave, leave_up = -1, False
            for i in range(m):
                a = T[i][jin] * dl
                if a > tol:
                    t = beta[i] / a
                    if t < theta - 1e-12 or (rleave < 0 and t <= theta):
                        theta, rleave, leave_up = t, i, False
                elif a < -tol:
                    ub = U[basis[i]]
                    if ub < INF:
                        t = (ub - beta[i]) / (-a)
                        if t < theta - 1e-12 or (rleave < 0 and t <= theta):
                            theta, rleave, leave_up = t, i, True
            if theta == INF:
                raise SimplexFail("unbounded")
            theta = max(theta, 0.0)
            degen = degen + 1 if theta <= 1e-12 else 0
            for i in range(m):
                a = T[i][jin]
                if a:
                    beta[i] -= dl * theta * a
            if rleave < 0:
                at_upper[jin] = not at_upper[jin]
                continue
            kout = basis[rleave]
            newval = U[jin] - theta if at_upper[jin] else theta
            # pivot
            pr = T[rleave]
            pv = pr[jin]
            pr = [t / pv for t in pr]
            T[rleave] = pr
            beta[rleave] = newval
            for i in range(m):
                if i != rleave:
                    f = T[i][jin]
                    if f:
                        T[i] = [x - f * t for x, t in zip(T[i], pr)]
            f = dd[jin]
            if f:
                dd = [x - f * t for x, t in zip(dd, pr)]
            basis[rleave] = jin
            isbasic[jin] = True
            isbasic[kout] = False
            at_upper[kout] = leave_up
            at_upper[jin] = False

    def duals(dd, cost):
        y = []
        for i, (e, _, _) in enumerate(d.rows):
            if not e:
                y.append(dd[n + i])                       # d_s = -π_i σ_i
            else:
                y.append(-(cost[n + m + i] - dd[n + m + i]) * sigma[i])
        return y

    allowed = [True] * N
    cost1 = [0.0] * (n + m) + [1.0] * m
    if any(k >= n + m for k in basis):
        dd = run(cost1, U, allowed)
        infeas = sum(beta[i] for i, k in enumerate(basis) if k >= n + m)
        if infeas > 1e-7 * (1 + max((abs(b) for b in beta), default=0)):
            return "infeasible", duals(dd, cost1)
    U2 = U[: n + m] + [0.0] * m
    for k in range(n + m, N):
        allowed[k] = False
    cost2 = [-float(c) for c in dense_obj(d, obj)] + [0.0] * (2 * m)
    dd = run(cost2, U2, allowed)
    return "optimal", duals(dd, cost2)


def dense_obj(d: LPData, obj):
    c = [F(0)] * d.n
    for j, a in obj:
        c[j] += a
    return c


def highs_solve(d: LPData, obj):
    """('optimal'|'infeasible', y) via scipy's HiGHS, or None when scipy is not available."""
    try:
        import numpy as np
        from scipy.optimize import linprog
        from scipy.sparse import csr_matrix
    except ImportError:
        return None
    n, m = d.n, len(d.rows)
    ub = [i for i, (e, _, _) in enumerate(d.rows) if not e]
    eq = [i for i, (e, _, _) in enumerate(d.rows) if e]

    def mat(idx, extra=0, sign=None):
        rr, cc, vv = [], [], []
        for k, i in enumerate(idx):
            for j, a in d.rows[i][1]:
                rr.append(k); cc.append(j); vv.append(float(a))
            if extra:
                rr.append(k); cc.append(n + k); vv.append(-1.0)
        return csr_matrix((vv, (rr, cc)), shape=(len(idx), n + extra * len(idx)))

    bounds = [(float(l), float(h)) for l, h in zip(d.lo, d.hi)]
    c = np.array([-float(t) for t in dense_obj(d, obj)])
    kw = dict(method="highs", bounds=bounds)
    A_ub = mat(ub) if ub else None
    A_eq = mat(eq) if eq else None
    b_ub = np.array([float(d.rows[i][2]) for i in ub]) if ub else None
    b_eq = np.array([float(d.rows[i][2]) for i in eq]) if eq else None
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, **kw)
    y = [0.0] * m
    if res.status == 0:
        if ub:
            for k, i in enumerate(ub):
                y[i] = -float(res.ineqlin.marginals[k])
        if eq:
            for k, i in enumerate(eq):
                y[i] = -float(res.eqlin.marginals[k])
        return "optimal", y
    if res.status != 2:
        raise SimplexFail(f"HiGHS: {res.message}")
    # infeasible: minimize the total violation  Σ t  with  A x - t <= b  (t >= 0), eq rows split
    rows = ub + eq + eq
    sgn = [1.0] * len(ub) + [1.0] * len(eq) + [-1.0] * len(eq)
    rr, cc, vv = [], [], []
    for k, (i, sg) in enumerate(zip(rows, sgn)):
        for j, a in d.rows[i][1]:
            rr.append(k); cc.append(j); vv.append(sg * float(a))
        rr.append(k); cc.append(n + k); vv.append(-1.0)
    A = csr_matrix((vv, (rr, cc)), shape=(len(rows), n + len(rows)))
    bb = np.array([sg * float(d.rows[i][2]) for i, sg in zip(rows, sgn)])
    cc2 = np.array([0.0] * n + [1.0] * len(rows))
    res = linprog(cc2, A_ub=A, b_ub=bb, bounds=bounds + [(0, None)] * len(rows), method="highs")
    if res.status != 0:
        raise SimplexFail(f"HiGHS (phase 1): {res.message}")
    for k, (i, sg) in enumerate(zip(rows, sgn)):
        y[i] += -sg * float(res.ineqlin.marginals[k])
    return "infeasible", y


def clean_y(d: LPData, y):
    out = []
    for (e, _, _), t in zip(d.rows, y):
        t = float(t)
        if not math.isfinite(t):
            t = 0.0
        if not e and t < 0:
            t = 0.0
        out.append(t)
    return out


def float_certificate(d: LPData, sense="le", solver="auto"):
    """Returns (status, y, bound): status 'bound' (bound >= max of the objective, or for
    sense 'ge' the negated bound <= min) or 'infeasible' (bound < 0 for objective 0)."""
    obj = [(j, -a) for j, a in d.obj] if sense == "ge" else ([] if sense == "inf" else d.obj)
    res = None
    if solver in ("auto", "highs"):
        res = highs_solve(d, obj)
        if res is None and solver == "highs":
            raise SystemExit("realfp-lp: --solver highs needs scipy")
    if res is None:
        res = bounded_simplex(d, obj)
    status, y = res
    if status == "infeasible-box":
        raise NoCertificate("a box has lo > hi")
    y = clean_y(d, y)
    if status == "infeasible" or sense == "inf":
        if status == "optimal":
            raise NoCertificate("the LP is feasible (no infeasibility certificate)")
        b = ns_bound(d, y, obj=[])
        if not b < 0:
            raise NoCertificate(f"Farkas bound {b} is not negative")
        return "infeasible", y, round_up_dec(b) if b < 0 else F(0)
    b = ns_bound(d, y, obj=obj)
    if not math.isfinite(b):
        raise NoCertificate("bound is not finite")
    v = round_up_dec(b)
    return "bound", y, (-v if sense == "ge" else v)


def lpf_cert_text(sense, y, bound) -> str:
    return (f"realfp-lpf-cert 1\nsense {sense}\nbound {fmt(bound)}\ny "
            + " ".join(float_hex(t) for t in y) + "\n")


def parse_lpf_cert(txt):
    """(sense, bound or None, y floats) of a `realfp-lpf-cert 1` text."""
    sense, bound, y = None, None, None
    for line in txt.splitlines():
        w = line.split("#")[0].split()
        if not w:
            continue
        if w[0] == "sense":
            sense = w[1]
        elif w[0] == "bound":
            bound = num(w[1])
        elif w[0] == "y":
            y = [struct.unpack(">d", bytes.fromhex(h))[0] for h in w[1:]]
    if y is None:
        raise SystemExit("realfp-lp: certificate has no `y` line")
    return sense, bound, y


def verify_float(d: LPData, cert_txt, sense=None, bound=None):
    """Re-check a float certificate with the outward-rounded Neumaier–Shcherbina bound
    (`ns_bound`, a superset of Lean's directed-rounding enclosure: Lean's bound is <= ours).
    Returns (ok, certified bound as float, reason). A pre-check; Lean is the judge."""
    csense, cbound, y = parse_lpf_cert(cert_txt)
    sense = sense or csense or "le"
    if len(y) != len(d.rows):
        return False, None, f"{len(y)} multipliers for {len(d.rows)} rows"
    for (e, _, _), t in zip(d.rows, y):
        if not math.isfinite(t) or (not e and t < 0):
            return False, None, "a multiplier is not finite, or negative on a <= row"
    obj = [(j, -a) for j, a in d.obj] if sense == "ge" else ([] if sense == "inf" else d.obj)
    b = ns_bound(d, y, obj=obj)
    if not math.isfinite(b):
        return False, None, "the bound is not finite"
    if sense == "inf":
        return b < 0, b, "" if b < 0 else "the Farkas value is not negative"
    cert = -b if sense == "ge" else b       # >= the max, resp. <= the min
    want = bound if bound is not None else cbound
    if want is None:
        return True, cert, ""
    ok = F(cert) >= want if sense == "ge" else F(cert) <= want
    return ok, cert, "" if ok else f"certified bound {cert:.12g} misses {float(want):.12g}"


def main_float(args) -> int:
    txt = sys.stdin.read() if args.problem == "-" else open(args.problem).read()
    d = parse_data(txt)
    if args.check:
        ok, b, why = verify_float(d, open(args.check).read(), args.sense if args.sense != "le" else None)
        print(f"realfp-lp: ok: certified bound {b:.12g}" if ok else f"realfp-lp: REJECTED: {why}")
        return 0 if ok else 1
    try:
        status, y, bound = float_certificate(d, args.sense, args.solver)
    except (NoCertificate, SimplexFail) as e:
        print(f"realfp-lp: no certificate: {e}", file=sys.stderr)
        return 1
    if status == "infeasible" and args.sense != "inf":
        print("realfp-lp: the LP is infeasible; use --sense inf", file=sys.stderr)
        return 1
    rel = "<=" if args.sense == "le" else ">="
    msg = "infeasible" if status == "infeasible" else f"objective {rel} {fmt(bound)} (~{float(bound):.12g})"
    print(f"realfp-lp: {msg}", file=sys.stderr)
    out = lpf_cert_text(args.sense, y, bound)
    if args.output:
        with open(args.output, "w") as f:
            f.write(out)
    else:
        sys.stdout.write(out)
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("problem", help="problem file ('-' for stdin)")
    ap.add_argument("-o", "--output", help="write the certificate here (default stdout)")
    ap.add_argument("--sense", choices=["le", "ge", "inf"], default="le",
                    help="float mode: upper bound (le), lower bound (ge), or infeasibility (inf)")
    ap.add_argument("--check", metavar="CERT", help="do not search: re-check this certificate file "
                    "(float: outward-rounded bound; exact: the Lean check in rationals)")
    ap.add_argument("--solver", choices=["auto", "highs", "simplex"], default="auto",
                    help="float mode: HiGHS via scipy (auto: when installed) or the built-in simplex")
    args = ap.parse_args(argv)
    if args.problem != "-":
        with open(args.problem) as f:
            first = f.readline().strip()
        if first == "realfp-lp-data 1":
            return main_float(args)
    txt = sys.stdin.read() if args.problem == "-" else open(args.problem).read()
    p = parse_problem(txt)
    if args.check:
        ys = [num(t) for t in open(args.check).read().split("y", 1)[1].split()]
        ok = len(ys) == len(p.rows) and check(p, ys)
        print(f"realfp-lp: {'ok' if ok else 'REJECTED'}")
        return 0 if ok else 1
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
