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

__all__ = ["Problem", "parse_problem", "find_certificate", "check", "simplex", "NoCertificate",
           "LPData", "read_data", "read_data_many", "farkas", "check_inf", "certify_inf",
           "clean_dual", "write_cert", "write_certs", "read_cert", "read_certs", "batch_inf"]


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


def parse_problem(txt: str, need_goal=True) -> Problem:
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
        if need_goal:
            raise ValueError("no goal line")
        goal = ("le", {}, F(0))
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
from dataclasses import dataclass
from typing import Optional


class LPData:
    def __init__(self, n):
        self.n = n
        self.rows = []      # (is_eq, [(j, F)], F)
        self.obj = []       # [(j, F)]
        self.lo = [F(0)] * n    # F, or None: no lower bound
        self.hi = [F(0)] * n    # F, or None: no upper bound
        # interval data (Lean `IntLP`): per row ([(j, lo, hi)], (blo, bhi)); `rows` then holds
        # the midpoints (for the solver). None for point data.
        self.iv = None


def num_iv(w: str):
    """A number or an interval token `[LO,HI]`: (lo, hi)."""
    if w.startswith("[") and w.endswith("]"):
        a, b = w[1:-1].split(",")
        return num(a), num(b)
    q = num(w)
    return q, q


def _mid(lo, hi):
    return lo if lo == hi else (lo + hi) / 2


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
                d.lo = [num_lo(ws[1])] * d.n
                d.hi = [num_hi(ws[2])] * d.n
            elif ws[0] == "box":
                j = int(ws[1])
                if not 0 <= j < d.n:
                    raise ValueError(f"variable {j}")
                d.lo[j], d.hi[j] = num_lo(ws[2]), num_hi(ws[3])
            elif ws[0] == "free":
                j = int(ws[1])
                if not 0 <= j < d.n:
                    raise ValueError(f"variable {j}")
                d.lo[j], d.hi[j] = None, None
            elif ws[0] == "row":
                if ws[1] not in ("le", "eq"):
                    raise ValueError(ws[1])
                if "[" in line:
                    if d.iv is None:
                        d.iv = [([(j, a, a) for j, a in r], (b, b)) for _, r, b in d.rows]
                    es = parse_entries_iv(ws[3:])
                    bl, bh = num_iv(ws[2])
                    d.iv.append((es, (bl, bh)))
                    d.rows.append((ws[1] == "eq", [(j, _mid(lo, hi)) for j, lo, hi in es],
                                   _mid(bl, bh)))
                else:
                    r, b = parse_entries(ws[3:]), num(ws[2])
                    if d.iv is not None:
                        d.iv.append(([(j, a, a) for j, a in r], (b, b)))
                    d.rows.append((ws[1] == "eq", r, b))
            elif ws[0] == "obj":
                d.obj += parse_entries(ws[1:])
            else:
                raise ValueError(ws[0])
        except (ValueError, IndexError, AttributeError) as e:
            raise SystemExit(f"realfp-lp: line {ln}: cannot parse {line!r} ({e})")
    if not header or d is None:
        raise SystemExit("realfp-lp: missing 'realfp-lp-data 1' header or 'vars'")
    return d


def num_lo(w):
    """A lower bound: a number, `[LO,HI]` (its outer end LO), or `-inf` (None: no bound)."""
    return None if w in ("-inf", "-Inf") else num_iv(w)[0]


def num_hi(w):
    """An upper bound: a number, `[LO,HI]` (its outer end HI), or `inf` / `+inf` (None)."""
    return None if w in ("inf", "+inf", "Inf") else num_iv(w)[1]


def parse_entries_iv(ws):
    out = []
    for w in ws:
        j, a = w.split(":", 1)
        lo, hi = num_iv(a)
        out.append((int(j), lo, hi))
    return out


def iv_of(lo, hi):
    """Outward enclosure of the rational interval [lo, hi] (a superset of Lean's `civ2`)."""
    return iv_rat(lo) if lo == hi else (iv_rat(lo)[0], iv_rat(hi)[1])


def fmt_lo(q):
    return "-inf" if q is None else fmt(q)


def fmt_hi(q):
    return "inf" if q is None else fmt(q)


def parse_entries(ws):
    out = []
    for w in ws:
        j, a = w.split(":")
        out.append((int(j), num(a)))
    return out


def data_text(d: LPData) -> str:
    out = ["realfp-lp-data 1", f"vars {d.n}"]
    for j in range(d.n):
        out.append(f"box {j} {fmt_lo(d.lo[j])} {fmt_hi(d.hi[j])}")
    for e, r, b in d.rows:
        out.append(f"row {'eq' if e else 'le'} {fmt(b)} " + " ".join(f"{j}:{fmt(a)}" for j, a in r))
    out.append("obj " + " ".join(f"{j}:{fmt(a)}" for j, a in d.obj))
    return "\n".join(out) + "\n"


# --- outward-rounded float intervals (each op rounded to nearest, then widened by one ulp when
#     inexact: a superset of Lean's directed-rounding result, so Lean's bound is <= ours) -------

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


def _exact_add(x, y, s):
    """x + y == s exactly (TwoSum error term is zero)."""
    if not math.isfinite(s):
        return False
    bb = s - x
    return (x - (s - bb)) + (y - bb) == 0


def _exact_mul(x, y, p):
    if not math.isfinite(p):
        return False
    if _HAVE_FMA:
        return math.fma(x, y, -p) == 0
    return F(x) * F(y) == F(p)


_HAVE_FMA = hasattr(math, "fma")


def _add_dn(x, y):
    s = x + y
    return s if _exact_add(x, y, s) else _dn(s)


def _add_up(x, y):
    s = x + y
    return s if _exact_add(x, y, s) else _up(s)


def _mul_dn(x, y):
    p = x * y
    return p if _exact_mul(x, y, p) else _dn(p)


def _mul_up(x, y):
    p = x * y
    return p if _exact_mul(x, y, p) else _up(p)


# Each operation: round to nearest, widened by one ulp unless the result is exact (so exact
# results stay exact, as with Lean's directed rounding, and inexact ones contain Lean's).
def iv_add(a, b):
    return (_add_dn(a[0], b[0]), _add_up(a[1], b[1]))


def iv_sub(a, b):
    return (_add_dn(a[0], -b[1]), _add_up(a[1], -b[0]))


def iv_mul(a, b):
    ps = [(a[0], b[0]), (a[0], b[1]), (a[1], b[0]), (a[1], b[1])]
    return (min(_mul_dn(x, y) for x, y in ps), max(_mul_up(x, y) for x, y in ps))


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
        if d.iv is not None:            # interval data (Lean `IntLP.bound`)
            es, (bl, bh) = d.iv[i]
            for j, lo, hi in es:
                R[j] = iv_sub(R[j], iv_mul(Y, iv_of(lo, hi)))
            T = iv_add(T, iv_mul(Y, iv_of(bl, bh)))
            continue
        for j, a in r:
            R[j] = iv_sub(R[j], iv_mul(Y, iv_rat(a)))
        T = iv_add(T, iv_mul(Y, iv_rat(b)))
    for j in range(d.n):
        lo, hi = d.lo[j], d.hi[j]
        if lo is not None and hi is not None:
            Z = (iv_rat(lo)[0], iv_rat(hi)[1])
        elif lo is not None:            # x_j >= lo only: needs R_j <= 0 (Lean: `colOk`)
            if not R[j][1] <= 0:
                return math.inf
            Z = iv_rat(lo)
        elif hi is not None:            # x_j <= hi only: needs R_j >= 0
            if not R[j][0] >= 0:
                return math.inf
            Z = iv_rat(hi)
        else:                           # free: needs R_j = 0 exactly
            if not (R[j][0] >= 0 and R[j][1] <= 0):
                return math.inf
            continue
        T = iv_add(T, iv_mul(R[j], Z))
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


BIG_BOX = F(10) ** 7


def boxed(d: LPData, big=None) -> LPData:
    """A copy with every infinite bound replaced by +-big (for the bounded float simplex; the
    certificate is still checked against the true, infinite bounds)."""
    big = big or BIG_BOX
    scale = max([abs(t) for t in d.lo + d.hi if t is not None] + [F(1)])
    big = big * scale
    e = LPData(d.n)
    e.rows, e.obj = d.rows, d.obj
    e.lo = [(-big if t is None else t) for t in d.lo]
    e.hi = [(big if t is None else t) for t in d.hi]
    for j in range(d.n):
        if d.lo[j] is None and d.hi[j] is not None:
            e.lo[j] = d.hi[j] - 2 * big
        if d.hi[j] is None and d.lo[j] is not None:
            e.hi[j] = d.lo[j] + 2 * big
    return e


def bounded_simplex(d: LPData, obj, tol=1e-9, max_iter=None, return_x=False):
    """Maximize obj·x over the box and rows. Returns ('optimal', y) or ('infeasible', y) with
    y the row duals (for 'infeasible', the duals of the phase-1 problem: a Farkas vector).
    With return_x=True the result is (status, y, x): x the primal point (None unless optimal)."""
    n, m = d.n, len(d.rows)
    if any(t is None for t in d.lo + d.hi):
        d = boxed(d)
    lo = [float(t) for t in d.lo]
    w = [float(h - l) for l, h in zip(d.lo, d.hi)]
    if any(t < 0 for t in w):
        return ("infeasible-box", None, None) if return_x else ("infeasible-box", None)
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
            return ("infeasible", duals(dd, cost1), None) if return_x else ("infeasible", duals(dd, cost1))
    U2 = U[: n + m] + [0.0] * m
    for k in range(n + m, N):
        allowed[k] = False
    cost2 = [-float(c) for c in dense_obj(d, obj)] + [0.0] * (2 * m)
    dd = run(cost2, U2, allowed)
    if return_x:
        z = [U2[k] if at_upper[k] else 0.0 for k in range(N)]
        for i, k in enumerate(basis):
            z[k] = beta[i]
        return "optimal", duals(dd, cost2), [lo[j] + z[j] for j in range(n)]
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

    bounds = [(None if l is None else float(l), None if h is None else float(h))
              for l, h in zip(d.lo, d.hi)]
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


def perturbed(d: LPData, obj, eps):
    """`obj` with `+eps` on variables with only a lower bound and `-eps` on those with only an
    upper bound: the duals of the perturbed LP give reduced costs of the right sign with a
    margin (Neumaier–Shcherbina for infinite bounds)."""
    if not eps:
        return obj
    c = dense_obj(d, obj)
    for j in range(d.n):
        if d.lo[j] is not None and d.hi[j] is None:
            c[j] += eps
        elif d.lo[j] is None and d.hi[j] is not None:
            c[j] -= eps
    return [(j, a) for j, a in enumerate(c) if a]


def float_certificate(d: LPData, sense="le", solver="auto"):
    """Returns (status, y, bound): status 'bound' (bound >= max of the objective, or for
    sense 'ge' the negated bound <= min) or 'infeasible' (bound < 0 for objective 0).
    With infinite bounds the LP is re-solved with slightly perturbed costs until the reduced
    costs of the one-sided variables have a rigorous sign."""
    obj = [(j, -a) for j, a in d.obj] if sense == "ge" else ([] if sense == "inf" else d.obj)
    infb = any(t is None for t in d.lo + d.hi)
    scale = max([abs(a) for _, a in obj] + [F(1)])
    tries = [F(0)] + ([scale * F(10) ** -k for k in (12, 9, 7, 5, 3)] if infb and sense != "inf" else [])
    why = ""
    for eps in tries:
        o2 = perturbed(d, obj, eps)
        res = None
        if solver in ("auto", "highs"):
            try:
                res = highs_solve(d, o2)
            except SimplexFail as e:
                if "nbounded" in str(e):
                    raise NoCertificate("the LP is unbounded (use --sense unb for a ray certificate)")
                raise
            if res is None and solver == "highs":
                raise SystemExit("realfp-lp: --solver highs needs scipy")
        if res is None:
            try:
                res = bounded_simplex(d, o2)
            except SimplexFail as e:
                if "nbounded" in str(e):
                    raise NoCertificate("the LP is unbounded (use --sense unb for a ray certificate)")
                raise
        status, y = res
        if status == "infeasible-box":
            raise NoCertificate("a box has lo > hi")
        y = clean_y(d, y)
        if status == "infeasible" or sense == "inf":
            if status == "optimal":
                raise NoCertificate("the LP is feasible (no infeasibility certificate)")
            b = ns_bound(d, y, obj=[])
            if not b < 0:
                why = (f"Farkas bound {b} is not negative" if math.isfinite(b) else
                       "the Farkas multipliers violate the sign condition of a variable with an "
                       "infinite bound")
                continue
            return "infeasible", y, round_up_dec(b) if b < 0 else F(0)
        b = ns_bound(d, y, obj=obj)
        if not math.isfinite(b):
            why = ("a reduced cost has the wrong sign (or is not exactly 0) for a variable with "
                   "an infinite bound" if infb else "bound is not finite")
            continue
        v = round_up_dec(b)
        return "bound", y, (-v if sense == "ge" else v)
    raise NoCertificate(why + ("; free variables need reduced cost exactly 0: give them finite "
                               "bounds or split x = x+ - x-" if any(
                                   d.lo[j] is None and d.hi[j] is None for j in range(d.n)) else ""))


# --- point and ray certificates (`realfp-lpp-cert 1`, Lean `RealFP.LP.F.checkFeas` / `checkUnb`)
#
#     realfp-lpp-cert 1
#     sense feas|opt|unb|unb-min|encl
#     value V                # informational: c·x (opt / encl)
#     x Q0 Q1 ...            # the point: exact rationals (no inf / nan)
#     d Q0 Q1 ...            # unb: the ray
#     y HEX ...              # encl: binary64 duals for the upper bound (as realfp-lpf-cert)
#     bound B                # encl: the certified upper bound

def lin_q(r, x):
    return sum((a * x[j] for j, a in r), F(0))


def box_ok_q(d: LPData, x):
    return all((d.lo[j] is None or d.lo[j] <= x[j]) and (d.hi[j] is None or x[j] <= d.hi[j])
               for j in range(d.n))


def feas_q(d: LPData, x):
    """None when x is feasible, else a reason (exact rationals, as Lean's `checkFeas`)."""
    if len(x) < d.n:
        x = list(x) + [F(0)] * (d.n - len(x))
    for j in range(d.n):
        if d.lo[j] is not None and x[j] < d.lo[j]:
            return f"x{j} = {fmt(x[j])} is below its lower bound {fmt(d.lo[j])}"
        if d.hi[j] is not None and x[j] > d.hi[j]:
            return f"x{j} = {fmt(x[j])} is above its upper bound {fmt(d.hi[j])}"
    for i, (e, r, b) in enumerate(d.rows):
        v = lin_q(r, x)
        if (e and v != b) or (not e and v > b):
            return f"row {i} is violated ({float(v):.6g} {'=' if e else '<='} {float(b):.6g})"
    return None


def ray_q(d: LPData, dv, obj):
    """None when dv is a ray of increase for obj (as Lean's `checkUnb`), else a reason."""
    if len(dv) < d.n:
        dv = list(dv) + [F(0)] * (d.n - len(dv))
    for i, (e, r, _) in enumerate(d.rows):
        v = lin_q(r, dv)
        if (e and v != 0) or (not e and v > 0):
            return f"the ray violates row {i} (A d = {float(v):.6g}, needs {'= 0' if e else '<= 0'})"
    for j in range(d.n):
        if d.lo[j] is not None and dv[j] < 0:
            return f"the ray decreases x{j}, which has a lower bound"
        if d.hi[j] is not None and dv[j] > 0:
            return f"the ray increases x{j}, which has an upper bound"
    if not lin_q(obj, dv) > 0:
        return "the ray does not increase the objective (c·d <= 0)"
    return None


def exact_solve(d: LPData, obj):
    """Maximize obj·x exactly (rational simplex on the standard form). Returns
    ("optimal", x) | ("infeasible",) | ("unbounded", x0, ray)."""
    n = d.n
    # x_j = lo + p (lo finite), hi - p (only hi), p - q (free); p, q >= 0
    cols = []        # (j, sign) of each standard column
    shift = [F(0)] * n
    for j in range(n):
        lo, hi = d.lo[j], d.hi[j]
        if lo is not None:
            cols.append((j, 1)); shift[j] = lo
        elif hi is not None:
            cols.append((j, -1)); shift[j] = hi
        else:
            cols.append((j, 1)); cols.append((j, -1))
    q = len(cols)
    rows_M, rhs = [], []
    nslack = sum(1 for e, _, _ in d.rows if not e) + sum(
        1 for j in range(n) if d.lo[j] is not None and d.hi[j] is not None)
    k = 0
    colpos = {}
    for c, (j, sg) in enumerate(cols):
        colpos.setdefault(j, []).append((c, sg))
    for e, r, b in d.rows:
        row = [F(0)] * (q + nslack)
        bb = b
        for j, a in r:
            bb -= a * shift[j]
            for c, sg in colpos[j]:
                row[c] += a * sg
        if not e:
            row[q + k] = F(1); k += 1
        rows_M.append(row); rhs.append(bb)
    for j in range(n):
        if d.lo[j] is not None and d.hi[j] is not None:
            row = [F(0)] * (q + nslack)
            row[colpos[j][0][0]] = F(1)
            row[q + k] = F(1); k += 1
            rows_M.append(row); rhs.append(d.hi[j] - d.lo[j])
    c = dense_obj(d, obj)
    cost = [-(c[j] * sg) for j, sg in cols] + [F(0)] * nslack
    if not rows_M:
        rows_M, rhs = [[F(0)] * (q + nslack)], [F(0)]
    res = simplex(rows_M, rhs, cost)

    def to_x(z, lin=False):
        x = [F(0) if lin else shift[j] for j in range(n)]
        for cidx, (j, sg) in enumerate(cols):
            x[j] += sg * z[cidx]
        return x
    if res[0] == "infeasible":
        return ("infeasible",)
    if res[0] == "unbounded":
        return ("unbounded", to_x(res[1]), to_x(res[2], lin=True))
    return ("optimal", to_x(res[1]))


EXACT_LIMIT = 60000     # (rows + vars)^2 cells of the exact tableau


def rationalize(d: LPData, xf, check):
    """Exact rational candidates near the float vector xf; the first that `check` accepts."""
    cands = [[F(t) for t in xf]]
    for den in (10 ** 6, 10 ** 9, 10 ** 12, 2 ** 20, 2 ** 30):
        cands.append([F(t).limit_denominator(den) for t in xf])
    for x in cands:
        if check(x) is None:
            return x
    return None


def snap(d: LPData, xf):
    """Clip into the box, and put values within 1e-9 (relative) of a bound onto it."""
    out = []
    for j, t in enumerate(xf):
        lo, hi = d.lo[j], d.hi[j]
        for b in (lo, hi):
            if b is not None and abs(t - float(b)) <= 1e-9 * (1 + abs(float(b))):
                t = float(b)
        if lo is not None and t < float(lo):
            t = float(lo)
        if hi is not None and t > float(hi):
            t = float(hi)
        out.append(t)
    return out


def tightened(d: LPData, tau):
    """The <= rows with right-hand sides b - tau (1 + |b|) (equality rows unchanged)."""
    e = LPData(d.n)
    e.lo, e.hi, e.obj = d.lo, d.hi, d.obj
    e.rows = [(eq, r, b if eq else b - F(tau) * (1 + abs(b))) for eq, r, b in d.rows]
    return e


def highs_point(d: LPData, obj):
    """('optimal', x floats) | ('infeasible',) | ('unbounded',) | None (no scipy)."""
    try:
        import numpy as np
        from scipy.optimize import linprog
        from scipy.sparse import csr_matrix
    except ImportError:
        return None
    n = d.n
    ub = [i for i, (e, _, _) in enumerate(d.rows) if not e]
    eq = [i for i, (e, _, _) in enumerate(d.rows) if e]

    def mat(idx):
        rr, cc, vv = [], [], []
        for k, i in enumerate(idx):
            for j, a in d.rows[i][1]:
                rr.append(k); cc.append(j); vv.append(float(a))
        return csr_matrix((vv, (rr, cc)), shape=(len(idx), n))
    bounds = [(None if l is None else float(l), None if h is None else float(h))
              for l, h in zip(d.lo, d.hi)]
    c = np.array([-float(t) for t in dense_obj(d, obj)])
    res = linprog(c, A_ub=mat(ub) if ub else None,
                  b_ub=np.array([float(d.rows[i][2]) for i in ub]) if ub else None,
                  A_eq=mat(eq) if eq else None,
                  b_eq=np.array([float(d.rows[i][2]) for i in eq]) if eq else None,
                  bounds=bounds, method="highs")
    if res.status == 0:
        return "optimal", [float(t) for t in res.x]
    if res.status == 2:
        return ("infeasible",)
    if res.status == 3:
        return ("unbounded",)
    raise SimplexFail(f"HiGHS: {res.message}")


def ray_lp(d: LPData, obj) -> LPData:
    """max c·d  s.t.  A d <= 0 (= 0 on equality rows), d in the cone of the box, -1 <= d <= 1."""
    e = LPData(d.n)
    e.rows = [(eq, r, F(0)) for eq, r, _ in d.rows]
    e.obj = obj
    e.lo = [F(0) if d.lo[j] is not None else F(-1) for j in range(d.n)]
    e.hi = [F(0) if d.hi[j] is not None else F(1) for j in range(d.n)]
    return e


def point_certificate(d: LPData, sense="feas", solver="auto"):
    """(x, ray or None, value): exact rational point (and ray) that Lean's checks accept."""
    obj = d.obj
    if sense == "unb-min":
        obj = [(j, -a) for j, a in d.obj]
    want_ray = sense in ("unb", "unb-min")
    pobj = [] if sense == "feas" else obj
    small = (len(d.rows) + d.n) ** 2 <= EXACT_LIMIT
    x = ray = None
    if solver in ("auto", "exact", "simplex") and small:     # the built-in solver is exact here
        res = exact_solve(d, pobj)
        if res[0] == "infeasible":
            raise NoCertificate("the LP is infeasible (use --sense inf for a certificate)")
        if res[0] == "unbounded":
            if sense in ("opt", "encl"):
                raise NoCertificate("the LP is unbounded (use --sense unb)")
            x, ray = res[1], res[2]
        else:
            x = res[1]
            if want_ray:
                raise NoCertificate("the LP has a finite optimum (no ray of increase)")
    if x is None:
        if solver == "exact":
            raise NoCertificate(f"too large for the exact simplex ({len(d.rows)} rows, {d.n} vars)")
        fobj = [] if want_ray else pobj
        res = highs_point(d, fobj) if solver in ("auto", "highs") else None
        if res is None and solver == "highs":
            raise SystemExit("realfp-lp: --solver highs needs scipy")
        if res is None:
            raise NoCertificate(f"point certificates above the exact-simplex limit "
                                f"({len(d.rows)} rows, {d.n} vars) need scipy (HiGHS)")
        if res[0] == "infeasible":
            raise NoCertificate("the LP is infeasible (use --sense inf)")
        if res[0] == "unbounded" and sense in ("opt", "encl"):
            raise NoCertificate("the LP is unbounded (use --sense unb)")
        if res[0] == "optimal":
            x = rationalize(d, snap(d, res[1]), lambda x: feas_q(d, x))
            # a float vertex usually violates some rows by rounding: re-solve with the <= rows
            # and the boxes tightened by a small margin, so that the rounded point is inside
            tau = 1e-6
            while x is None and tau < 1e-2:
                r2 = highs_point(tightened(d, tau), fobj)
                if r2 and r2[0] == "optimal":
                    x = rationalize(d, snap(d, r2[1]), lambda x: feas_q(d, x))
                tau *= 100
            if x is None:
                raise NoCertificate("no exactly feasible rational point near the float solution "
                                    "(equality rows need an exact rational solution: try "
                                    "--solver exact on a smaller problem)")
        if want_ray:
            r = highs_point(ray_lp(d, obj), obj)
            if r[0] != "optimal" or sum(float(a) * r[1][j] for j, a in obj) <= 1e-12:
                raise NoCertificate("no ray of increase found (the LP looks bounded)")
            ray = rationalize(d, [t if abs(t) > 1e-12 else 0.0 for t in r[1]],
                              lambda v: ray_q(d, v, obj))
            if ray is None:
                raise NoCertificate("no exact rational ray near the float one")
    why = feas_q(d, x)
    if why:
        raise NoCertificate("internal: point not feasible: " + why)
    if want_ray:
        why = ray_q(d, ray, obj)
        if why:
            raise NoCertificate("internal: " + why)
    return x, ray, lin_q(d.obj, x)


def find_point(p: Problem):
    """An exact rational x satisfying every row of a problem (strict rows strictly), or
    NoCertificate. Maximizes the strict margin t (t <= 1) when there are strict rows."""
    strict = any(k == "lt" for k, _, _ in p.rows)
    n = p.n + (1 if strict else 0)
    d = LPData(n)
    d.lo = [None] * n
    d.hi = [None] * n
    for k, a, b in p.rows:
        r = sorted(a.items())
        if k == "lt":
            r = r + [(p.n, F(1))]
        d.rows.append((k == "eq", r, b))
    if strict:
        d.hi[p.n] = F(1)
        d.obj = [(p.n, F(1))]
    res = exact_solve(d, d.obj)
    if res[0] == "infeasible":
        raise NoCertificate("the constraints have no common solution")
    x = res[1]
    if strict:
        if res[0] == "unbounded":
            raise NoCertificate("internal: unbounded margin")
        if not x[p.n] > 0:
            raise NoCertificate("the strict constraints have no common solution (the best margin "
                                f"is {fmt(x[p.n])})")
    return x[:p.n]


def lpp_cert_text(sense, x, ray=None, value=None, y=None, bound=None) -> str:
    out = ["realfp-lpp-cert 1", f"sense {sense}"]
    if value is not None:
        out.append(f"value {fmt(value)}")
    out.append("x " + " ".join(fmt(t) for t in x))
    if ray is not None:
        out.append("d " + " ".join(fmt(t) for t in ray))
    if y is not None:
        out.append("y " + " ".join(float_hex(t) for t in y))
        out.append(f"bound {fmt(bound)}")
    return "\n".join(out) + "\n"


def parse_lpp_cert(txt):
    """dict with keys sense, x, d, y, bound (missing: None). Rejects inf / nan."""
    out = {"sense": None, "x": None, "d": None, "y": None, "bound": None, "value": None}
    for line in txt.splitlines():
        w = line.split("#")[0].split()
        if not w:
            continue
        if w[0] in ("x", "d"):
            try:
                out[w[0]] = [num(t) for t in w[1:]]
            except (ValueError, ZeroDivisionError):
                raise SystemExit(f"realfp-lp: bad number in the `{w[0]}` line (rationals only; "
                                 "no inf/nan)")
        elif w[0] == "y":
            out["y"] = [struct.unpack(">d", bytes.fromhex(h))[0] for h in w[1:]]
        elif w[0] in ("bound", "value"):
            out[w[0]] = num(w[1])
        elif w[0] == "sense":
            out["sense"] = w[1]
    return out


def verify_point(d: LPData, cert_txt, sense=None):
    """(ok, reason): the exact checks of Lean's checkFeas / checkUnb (+ the dual for encl)."""
    c = parse_lpp_cert(cert_txt)
    sense = sense or c["sense"] or "feas"
    if c["x"] is None:
        return False, "no `x` line"
    why = feas_q(d, c["x"])
    if why:
        return False, why
    if sense in ("unb", "unb-min"):
        if c["d"] is None:
            return False, "no `d` line"
        obj = d.obj if sense == "unb" else [(j, -a) for j, a in d.obj]
        why = ray_q(d, c["d"], obj)
        if why:
            return False, why
    if sense == "encl":
        if c["y"] is None:
            return False, "no `y` line"
        ok, b, why = verify_float(d, lpf_cert_text("le", c["y"], c["bound"] or F(0)), "le", c["bound"])
        if not ok:
            return False, why
    return True, ""


def main_point(args, d: LPData) -> int:
    if args.check:
        ok, why = verify_point(d, open(args.check).read(), args.sense)
        print("realfp-lp: ok" if ok else f"realfp-lp: REJECTED: {why}")
        return 0 if ok else 1
    try:
        x, ray, val = point_certificate(d, args.sense, args.solver)
        y = bound = None
        if args.sense == "encl" or (args.sense == "opt" and args.with_dual):
            _, y, bound = float_certificate(d, "le", "highs" if args.solver == "highs" else "auto"
                                            if args.solver != "simplex" else "simplex")
    except (NoCertificate, SimplexFail) as e:
        print(f"realfp-lp: no certificate: {e}", file=sys.stderr)
        return 1
    msg = {"feas": "feasible point", "opt": f"optimal point, objective {fmt(val)}",
           "encl": f"optimum in [{fmt(val)}, {fmt(bound) if bound is not None else '?'}]",
           "unb": "unbounded above (point and ray)", "unb-min": "unbounded below (point and ray)"}
    print(f"realfp-lp: {msg[args.sense]}", file=sys.stderr)
    out = lpp_cert_text(args.sense, x, ray, val if args.sense in ("opt", "encl") else None, y, bound)
    if args.output:
        with open(args.output, "w") as f:
            f.write(out)
    else:
        sys.stdout.write(out)
    return 0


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
        elif w[0] == "ys":
            y = parse_sparse_line(w[1:])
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
    if args.sense in POINT_SENSES:
        return main_point(args, d)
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



# --- in-process API (docs/LP.md "Python API"): no process start per LP --------------------------
#
#     import realfp_lp as R                     # lp/ on sys.path (or realfp.lp in the package)
#     d = R.read_data("leaf.lp")                # LPData (point or interval data)
#     y = R.farkas(d)                           # binary64 Farkas vector (as --sense inf)
#     b = R.check_inf(d, y)                     # its checked bound (< 0: a certificate)
#     y, b = R.certify_inf(d, my_dual)          # clean a caller's dual; solve only if needed
#     R.write_cert("leaf.cert", y)
#     ds = R.read_data_many("graph.lps")        # concatenated realfp-lp-data blocks
#     R.write_certs("graph.certs", [R.farkas(d) for d in ds])

def _text_of(src) -> str:
    if hasattr(src, "read"):
        return src.read()
    s = str(src)
    if "\n" in s or s.lstrip().startswith("realfp-lp"):
        return s
    with open(s) as f:
        return f.read()


def read_data(src) -> LPData:
    """LP data from a path, an open file or the text itself (`realfp-lp-data 1`, intervals
    allowed). Raises SystemExit with the line number on a parse error."""
    return parse_data(_text_of(src))


def split_blocks(txt: str, header: str = "realfp-lp-data 1"):
    """The blocks of a concatenation (each starts at a line equal to `header`), like Lean's
    `splitBlocks`."""
    out, cur = [], None
    for line in txt.splitlines():
        if line.strip() == header:
            if cur is not None:
                out.append("\n".join(cur) + "\n")
            cur = [line]
        elif cur is not None:
            cur.append(line)
    if cur is not None:
        out.append("\n".join(cur) + "\n")
    return out


def read_data_many(src):
    """The LPs of a concatenation of `realfp-lp-data 1` blocks (Lean `parseMany`)."""
    return [parse_data(b) for b in split_blocks(_text_of(src))]


def clean_dual(d: LPData, y):
    """A caller-supplied dual as a certificate candidate: one binary64 float per row (missing
    entries 0, extra entries dropped), non-finite entries 0, negative entries on `<=` rows 0."""
    y = [float(t) for t in list(y)[:len(d.rows)]] + [0.0] * max(0, len(d.rows) - len(y))
    return clean_y(d, y)


def check_inf(d: LPData, y) -> float:
    """The checked infeasibility bound of `y` (outward rounded, at least Lean's): negative means
    Lean's `checkInf` (or `IntLP.checkInf` for interval data) passes. `inf` when the size or a
    sign is wrong."""
    y = list(y)
    if len(y) != len(d.rows):
        return math.inf
    for (e, _, _), t in zip(d.rows, y):
        if not math.isfinite(t) or (not e and t < 0):
            return math.inf
    b = ns_bound(d, y, obj=[])
    return b if math.isfinite(b) else math.inf


_farkas_problem = farkas     # the exact Farkas search on a `Problem` (phase 1)


def farkas(d, solver: str = "auto"):
    """A binary64 Farkas vector proving the LP data `d` infeasible (as `--sense inf`); raises
    NoCertificate. (On a phase-1 `Problem`: the exact rational Farkas multipliers, as before.)"""
    if isinstance(d, Problem):
        return _farkas_problem(d)
    status, y, _ = float_certificate(d, "inf", solver)
    return y


@dataclass(frozen=True)
class CertInfo:
    """How `certify_inf` obtained a certificate (`certify_inf(..., return_info=True)`).

    `path` is one of
      * `"user"`: the caller's dual, after `clean_dual`, has a negative checked bound and was used;
      * `"farkas"`: no dual was given; the tool's own Farkas search ran;
      * `"farkas_fallback"`: a dual was given but its cleaned bound is not negative (`user_bound`),
        so the Farkas search ran instead.
    `bound` is the checked bound of the returned vector (negative). `user_bound` is the checked bound
    of the cleaned caller's dual (`inf`: wrong sign or size after cleaning; `None`: no dual given).
    `cleaned` counts the entries `clean_dual` changed (padded, dropped, non-finite or wrong-sign
    entries set to 0). `solver` is the solver requested for the Farkas search (`None` if it did not run).
    """
    path: str
    bound: float
    user_bound: Optional[float] = None
    cleaned: int = 0
    solver: Optional[str] = None

    @property
    def used_user_dual(self) -> bool:
        return self.path == "user"


def path_counts(infos) -> dict:
    """`{path: number of LPs}` for the `CertInfo` list of `batch_inf(..., return_info=True)`."""
    out: dict = {}
    for i in infos:
        out[i.path] = out.get(i.path, 0) + 1
    return out


def certify_inf(d: LPData, y=None, solver: str = "auto", return_info: bool = False):
    """`(y, bound)`: the caller's dual `y` cleaned (`clean_dual`) when its bound is negative,
    else the tool's own Farkas vector. Raises NoCertificate when neither works.

    With `return_info=True` the result is `(y, bound, info)`, `info` a `CertInfo` that says which path
    was taken (`"user"`, `"farkas"` or `"farkas_fallback"`), the checked bound of the caller's dual and
    how many of its entries `clean_dual` had to change. The default result is unchanged."""
    user_bound = None
    cleaned = 0
    if y is not None:
        raw = [float(t) for t in list(y)]
        yc = clean_dual(d, y)
        cleaned = (sum(1 for a, b in zip(raw, yc) if not a == b) + max(0, len(raw) - len(yc))
                   + max(0, len(yc) - len(raw)))
        b = check_inf(d, yc)
        user_bound = b
        if b < 0:
            return (yc, b, CertInfo("user", b, b, cleaned)) if return_info else (yc, b)
    yf = farkas(d, solver)
    b = check_inf(d, yf)
    if return_info:
        return yf, b, CertInfo("farkas" if y is None else "farkas_fallback", b, user_bound, cleaned, solver)
    return yf, b


def sparse_line(y) -> str:
    """The sparse certificate line `ys idx:hex ...` of `y`: only the entries whose bits are not
    +0.0 (so -0.0 is kept), as `index:bits` pairs in increasing index order. Lean's `certsOf`
    reads it as the same vector as the dense line `y ...` (entries not listed, and entries past
    the end, are 0)."""
    return "ys" + "".join(f" {i}:{float_hex(float(t))}" for i, t in enumerate(y)
                         if float_hex(float(t)) != "0" * 16)


def parse_sparse_line(ws):
    """The vector of the tokens after `ys` in a sparse line `ys idx:hex ...` (length
    max index + 1, other entries 0.0). Raises ValueError on a bad token or on indices that are
    not strictly increasing."""
    out, last = [], -1
    for w in ws:
        i, sep, h = w.partition(":")
        if not sep or not i.isdigit() or len(h) != 16:
            raise ValueError(f"bad sparse certificate token {w!r}")
        i = int(i)
        if i <= last:
            raise ValueError(f"sparse certificate indices not strictly increasing at {w!r}")
        last = i
        out.extend([0.0] * (i - len(out)))
        out.append(struct.unpack(">d", bytes.fromhex(h))[0])
    return out


def cert_text_inf(y, bound=None, sparse: bool = False) -> str:
    """A `realfp-lpf-cert 1` text for an infeasibility certificate (`sparse=True`: the sparse
    line `ys idx:hex ...` instead of the dense `y ...`)."""
    b = round_up_dec(bound) if bound is not None and math.isfinite(bound) and bound < 0 else None
    line = sparse_line(y) if sparse else "y " + " ".join(float_hex(float(t)) for t in y)
    return ("realfp-lpf-cert 1\nsense inf\n" + (f"bound {fmt(b)}\n" if b is not None else "")
            + line + "\n")


def write_cert(path, y, bound=None, sparse: bool = False) -> str:
    """Write one infeasibility certificate; returns the path."""
    with open(path, "w") as f:
        f.write(cert_text_inf(y, bound, sparse))
    return str(path)


def write_certs(path, ys, bounds=None, sparse: bool = False) -> str:
    """Write the concatenation of certificates (Lean `certsOf`, for a batch theorem).
    `sparse=True` writes sparse `ys idx:hex ...` lines."""
    bounds = bounds or [None] * len(ys)
    with open(path, "w") as f:
        for y, b in zip(ys, bounds):
            f.write(cert_text_inf(y, b, sparse))
    return str(path)


def read_certs(src):
    """The `y` vectors of one or more concatenated certificates (Lean `certsOf`): dense `y ...`
    lines and sparse `ys idx:hex ...` lines. A sparse vector has length max index + 1 (trailing
    zeros omitted); Lean's `checkInf` reads the missing trailing entries as 0."""
    out = []
    for line in _text_of(src).splitlines():
        w = line.split()
        if not w:
            continue
        if w[0] == "y":
            out.append([struct.unpack(">d", bytes.fromhex(h))[0] for h in w[1:]])
        elif w[0] == "ys":
            out.append(parse_sparse_line(w[1:]))
    return out


def read_cert(src):
    """The `y` vector of one certificate."""
    ys = read_certs(src)
    if len(ys) != 1:
        raise ValueError(f"{len(ys)} `y` lines")
    return ys[0]


def batch_inf(ds, duals=None, solver: str = "auto", log=None, return_info: bool = False):
    """Infeasibility certificates for a list of LPs: `(ys, bounds)`. `duals[i]` (optional) is the
    caller's dual for LP `i` (cleaned, used when its bound is negative). Raises NoCertificate
    naming the first LP without one. With `return_info=True`: `(ys, bounds, infos)`, one
    `CertInfo` per LP (`path_counts(infos)` summarizes them)."""
    ys, bs, infos = [], [], []
    for i, d in enumerate(ds):
        try:
            y, b, info = certify_inf(d, None if duals is None else duals[i], solver, return_info=True)
        except (NoCertificate, SimplexFail) as e:
            raise NoCertificate(f"LP {i}: {e}")
        ys.append(y)
        bs.append(b)
        infos.append(info)
        if log:
            log(i, b)
    return (ys, bs, infos) if return_info else (ys, bs)


def main_batch(args) -> int:
    """`--batch`: one certificate per LP (`--out-dir`), or the concatenation (`-o`)."""
    import os
    ds, names = [], []
    for p in args.problem:
        blocks = split_blocks(_text_of(p))
        for k, b in enumerate(blocks):
            ds.append(parse_data(b))
            base = os.path.splitext(os.path.basename(p))[0]
            names.append(base if len(blocks) == 1 else f"{base}_{k}")
    duals = None
    if args.duals:
        duals = read_certs(args.duals)
        if len(duals) != len(ds):
            print(f"realfp-lp: {len(duals)} duals for {len(ds)} LPs", file=sys.stderr)
            return 1
    try:
        ys, bs, infos = batch_inf(ds, duals, args.solver, return_info=True)
    except NoCertificate as e:
        print(f"realfp-lp: no certificate: {e}", file=sys.stderr)
        return 1
    sparse = getattr(args, "sparse", False)
    if args.out_dir:
        os.makedirs(args.out_dir, exist_ok=True)
        for n, y, b in zip(names, ys, bs):
            write_cert(os.path.join(args.out_dir, n + ".cert"), y, b, sparse)
    if args.output:
        write_certs(args.output, ys, bs, sparse)
    if not args.out_dir and not args.output:
        for y, b in zip(ys, bs):
            sys.stdout.write(cert_text_inf(y, b, sparse))
    paths = path_counts(infos)
    how = ("; certificates from: " + ", ".join(f"{k} {v}" for k, v in sorted(paths.items()))) if duals is not None else ""
    print(f"realfp-lp: {len(ds)} LPs infeasible; largest checked bound {max(bs):.6g}{how}",
          file=sys.stderr)
    return 0


POINT_SENSES = ["feas", "opt", "encl", "unb", "unb-min"]


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("problem", nargs="+", help="problem file ('-' for stdin); several with --batch")
    ap.add_argument("-o", "--output", help="write the certificate here (default stdout)")
    ap.add_argument("--sense", choices=["le", "ge", "inf", "point"] + POINT_SENSES, default="le",
                    help="LP data: upper bound (le), lower bound (ge), infeasibility (inf); "
                    "point certificates: feasible point (feas), optimal point (opt), point + "
                    "dual enclosure of the optimum (encl), ray of unboundedness (unb, unb-min); problem "
                    "files: a point satisfying the rows (point; the goal line is optional)")
    ap.add_argument("--with-dual", action="store_true",
                    help="--sense opt: also add the float dual (as encl)")
    ap.add_argument("--check", metavar="CERT", help="do not search: re-check this certificate file "
                    "(float: outward-rounded bound; exact: the Lean check in rationals)")
    ap.add_argument("--solver", choices=["auto", "highs", "simplex", "exact"], default="auto",
                    help="float mode: HiGHS via scipy (auto: when installed) or the built-in simplex")
    ap.add_argument("--batch", action="store_true",
                    help="infeasibility certificates for every LP of the files (each may be a "
                    "concatenation of realfp-lp-data blocks): -o FILE writes the concatenation, "
                    "--out-dir DIR one NAME.cert per LP")
    ap.add_argument("--out-dir", help="--batch: directory for one certificate per LP")
    ap.add_argument("--sparse", action="store_true",
                    help="write certificates with sparse lines `ys idx:hex ...` (only the nonzero "
                    "multipliers) instead of dense `y ...` lines; Lean `certsOf` reads both")
    ap.add_argument("--duals", help="--batch: caller-supplied duals (concatenated `y` lines, one per "
                    "LP), cleaned and used when their bound is negative")
    args = ap.parse_args(argv)
    if args.batch:
        return main_batch(args)
    if len(args.problem) != 1:
        ap.error("one problem file (or --batch)")
    args.problem = args.problem[0]
    if args.problem != "-":
        with open(args.problem) as f:
            first = f.readline().strip()
        if first == "realfp-lp-data 1":
            return main_float(args)
    txt = sys.stdin.read() if args.problem == "-" else open(args.problem).read()
    p = parse_problem(txt, need_goal=args.sense != "point")
    if args.sense == "point":
        try:
            x = find_point(p)
        except NoCertificate as e:
            print(f"realfp-lp: no point: {e}", file=sys.stderr)
            return 1
        out = "realfp-lp-point 1\nx " + " ".join(fmt(t) for t in x) + "\n"
        if args.output:
            with open(args.output, "w") as f:
                f.write(out)
        else:
            sys.stdout.write(out)
        return 0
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
