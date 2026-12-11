#!/usr/bin/env python3
"""realfp-qp: certified bounds for convex QPs and SOCPs (docs/Optimization.md).

Reads `realfp-qp-data 1` (the `realfp-lp-data 1` lines plus `quad i j v` objective terms
`v x_i x_j` and second-order cones `soc d j:a ...` / `socrow b j:a ...`), solves the problem with
Clarabel (through cvxpy), and prints a `realfp-qp-cert 1` certificate: binary64 dual multipliers
from which Lean (`RealFP.QP.checkQP`, by `native_decide`) re-derives a rigorous lower bound on
the minimum (weak duality, cone multipliers checked exactly, curvature of the quadratic form
checked by interval Cholesky), plus an exactly feasible rational point whose value is an upper
bound. Nothing here is trusted.

    python3 realfp_qp.py data.qp [--sense min|inf] [-o CERT]
    python3 realfp_qp.py data.qp --check CERT

--sense min (default): lower bound (and, when found, a feasible point: an enclosure of the
minimum); --sense inf: the problem is infeasible. Only minimization of a convex objective:
negate a concave objective to maximize it.
"""
from __future__ import annotations

import argparse
import math
import os
import sys
from fractions import Fraction as F

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "lp"))
import realfp_lp as L  # noqa: E402


class NoCertificate(Exception):
    pass


class SOC:
    def __init__(self, d, lin):
        self.d = d          # F
        self.lin = lin      # [(j, F)]
        self.rows = []      # [(b F, [(j, F)])]


class QPData:
    def __init__(self, d: L.LPData, quad, socs):
        self.d = d
        self.quad = quad    # [(i, j, F)]
        self.socs = socs    # [SOC]


def parse_qp(txt: str) -> QPData:
    lines, quad, socs, hdr = [], [], [], False
    for ln, line in enumerate(txt.splitlines(), 1):
        ws = line.split()
        try:
            if ws == ["realfp-qp-data", "1"]:
                hdr = True
                lines.append("realfp-lp-data 1")
            elif ws and ws[0] == "quad":
                quad.append((int(ws[1]), int(ws[2]), L.num(ws[3])))
            elif ws and ws[0] == "soc":
                socs.append(SOC(L.num(ws[1]), L.parse_entries(ws[2:])))
            elif ws and ws[0] == "socrow":
                if not socs:
                    raise ValueError("socrow before soc")
                socs[-1].rows.append((L.num(ws[1]), L.parse_entries(ws[2:])))
            else:
                lines.append(line)
        except (ValueError, IndexError) as e:
            raise SystemExit(f"realfp-qp: line {ln}: cannot parse {line!r} ({e})")
    if not hdr:
        raise SystemExit("realfp-qp: missing header 'realfp-qp-data 1'")
    d = L.parse_data("\n".join(lines))
    for i, j, _ in quad:
        if not (0 <= i < d.n and 0 <= j < d.n):
            raise SystemExit(f"realfp-qp: quad index out of range: {i} {j}")
    return QPData(d, quad, socs)


def qp_text(p: QPData) -> str:
    t = L.data_text(p.d).replace("realfp-lp-data 1", "realfp-qp-data 1", 1)
    out = [t.rstrip("\n")]
    for i, j, v in p.quad:
        out.append(f"quad {i} {j} {L.fmt(v)}")
    for s in p.socs:
        out.append(f"soc {L.fmt(s.d)} " + " ".join(f"{j}:{L.fmt(a)}" for j, a in s.lin))
        for b, r in s.rows:
            out.append(f"socrow {L.fmt(b)} " + " ".join(f"{j}:{L.fmt(a)}" for j, a in r))
    return "\n".join(out) + "\n"


# --- solving ----------------------------------------------------------------------------------

def _dense(n, entries):
    import numpy as np
    v = np.zeros(n)
    for j, a in entries:
        v[j] += float(a)
    return v


def qsym(p: QPData, idx=None):
    import numpy as np
    n = p.d.n
    Q = np.zeros((n, n))
    for i, j, v in p.quad:
        Q[i, j] += float(v) / 2
        Q[j, i] += float(v) / 2
    return Q


def solve(p: QPData, obj_lin, use_quad=True, tol=1e-10):
    """Returns (status, x, y, t, u) with Lagrangian f + Σ y (a x - b) - Σ (t ρ + u·w)."""
    import cvxpy as cp
    import numpy as np
    d = p.d
    n = d.n
    x = cp.Variable(n)
    cons, tags = [], []
    for i, (e, r, b) in enumerate(d.rows):
        a = _dense(n, r)
        if e:
            cons.append(a @ x == float(b))
        else:
            cons.append(a @ x <= float(b))
        tags.append(("row", i, e))
    for j in range(n):
        if d.lo[j] is not None:
            cons.append(x[j] >= float(d.lo[j]))
            tags.append(("lo", j, False))
        if d.hi[j] is not None:
            cons.append(x[j] <= float(d.hi[j]))
            tags.append(("hi", j, False))
    for k, s in enumerate(p.socs):
        rho = _dense(n, s.lin) @ x + float(s.d)
        if s.rows:
            A = np.array([_dense(n, r) for _, r in s.rows])
            bb = np.array([float(b) for b, _ in s.rows])
            cons.append(cp.SOC(rho, A @ x + bb))
        else:
            cons.append(rho >= 0)
        tags.append(("soc", k, bool(s.rows)))
    c = _dense(n, obj_lin)
    expr = c @ x
    if use_quad and p.quad:
        Q = qsym(p)
        expr = expr + cp.quad_form(x, cp.psd_wrap(Q))
    prob = cp.Problem(cp.Minimize(expr), cons)
    try:
        prob.solve(solver=cp.CLARABEL, tol_gap_abs=tol, tol_gap_rel=tol, tol_feas=tol,
                   tol_infeas_abs=tol, tol_infeas_rel=tol, max_iter=500)
    except cp.error.SolverError as e:
        raise NoCertificate(f"Clarabel failed: {e}")
    st = prob.status
    y = [0.0] * len(d.rows)
    t = [0.0] * len(p.socs)
    u = [[0.0] * len(s.rows) for s in p.socs]
    for con, (kind, i, flag) in zip(cons, tags):
        dv = con.dual_value
        if dv is None:
            continue
        if kind == "row":
            y[i] = float(np.ravel(dv)[0])
        elif kind == "soc":
            if flag:
                dv0 = np.ravel(dv[0]) if isinstance(dv, list) else np.ravel(dv)[:1]
                t[i] = float(dv0[0])
                uu = np.ravel(dv[1]) if isinstance(dv, list) else np.ravel(dv)[1:]
                u[i] = [float(q) for q in uu]
            else:
                t[i] = float(np.ravel(dv)[0])
    xv = None if x.value is None else [float(q) for q in x.value]
    return st, xv, y, t, u


# --- the bound, emulating Lean's interval evaluation (a superset of it) -----------------------

def pt(f):
    return (f, f)


ZI = (0.0, 0.0)


def iv_box(q_lo, q_hi):
    return (L.iv_rat(q_lo)[0], L.iv_rat(q_hi)[1])


def residual(p: QPData, c: dict, obj_lin):
    """Interval residual r = -c - Aᵀy + Σ (t c_k + A_kᵀ u_k) + (Q+Qᵀ) z (Lean `qresid`)."""
    d = p.d
    R = [ZI] * d.n
    for j, a in obj_lin:
        R[j] = L.iv_add(R[j], L.iv_rat(-a))
    for i, (e, r, b) in enumerate(d.rows):
        Y = pt(c["y"][i])
        for j, a in r:
            R[j] = L.iv_sub(R[j], L.iv_mul(Y, L.iv_rat(a)))
    for k, s in enumerate(p.socs):
        T = pt(c["t"][k])
        for j, a in s.lin:
            R[j] = L.iv_add(R[j], L.iv_mul(T, L.iv_rat(a)))
        for i, (b, r) in enumerate(s.rows):
            U = pt(c["u"][k][i])
            for j, a in r:
                R[j] = L.iv_add(R[j], L.iv_mul(U, L.iv_rat(a)))
    if c["use_quad"]:
        z = c["z"]
        for i, j, v in p.quad:
            R[i] = L.iv_add(R[i], L.iv_mul(pt(z[j]), L.iv_rat(v)))
            R[j] = L.iv_add(R[j], L.iv_mul(pt(z[i]), L.iv_rat(v)))
    return R


def zIv(d, j):
    lo, hi = d.lo[j], d.hi[j]
    if lo is not None and hi is not None:
        return iv_box(lo, hi)
    if lo is not None:
        return L.iv_rat(lo)
    if hi is not None:
        return L.iv_rat(hi)
    return ZI


def col_ok(d, Rj, j):
    lo, hi = d.lo[j], d.hi[j]
    if lo is not None and hi is not None:
        return True
    if lo is not None:
        return Rj[1] <= 0
    if hi is not None:
        return Rj[0] >= 0
    return Rj[0] >= 0 and Rj[1] <= 0


def g_term(d, c, Rj, j, route_sq):
    sq = F(c["s"])
    z = c["z"]
    if route_sq:
        c4 = L.iv_rat(1 / (4 * sq))
        return L.iv_mul(Rj, L.iv_sub(L.iv_mul(Rj, c4), pt(z[j])))
    g = L.iv_mul(Rj, zIv(d, j))
    if j in c["supset"] and sq < 0:
        w = L.iv_add(iv_box(d.lo[j], d.hi[j]), pt(z[j]))
        g = L.iv_add(g, L.iv_mul(L.iv_rat(-sq), L.iv_mul(w, w)))
    return g


def route_ok(d, c, Rj, j, route_sq):
    sq = F(c["s"])
    ins = j in c["supset"]
    if route_sq:
        return ins and sq > 0
    return col_ok(d, Rj, j) and (not ins or sq >= 0 or (d.lo[j] is not None and d.hi[j] is not None))


def bound_hi(p: QPData, c: dict, obj_lin, choose=True):
    """Upper end of Lean's `boundQP` (the lower bound is its negation); chooses the per-variable
    routes when `choose`. Returns inf when a side condition fails."""
    d = p.d
    R = residual(p, c, obj_lin)
    T = ZI
    for i, (e, r, b) in enumerate(d.rows):
        T = L.iv_add(T, L.iv_mul(pt(c["y"][i]), L.iv_rat(b)))
    for k, s in enumerate(p.socs):
        T = L.iv_add(T, L.iv_mul(pt(c["t"][k]), L.iv_rat(s.d)))
        for i, (b, r) in enumerate(s.rows):
            T = L.iv_add(T, L.iv_mul(pt(c["u"][k][i]), L.iv_rat(b)))
    if c["use_quad"]:
        z = c["z"]
        for i, j, v in p.quad:
            T = L.iv_add(T, L.iv_mul(L.iv_rat(v), L.iv_mul(pt(z[i]), pt(z[j]))))
    for j in range(d.n):
        if choose:
            best = None
            for rs in (False, True):
                if route_ok(d, c, R[j], j, rs):
                    g = g_term(d, c, R[j], j, rs)
                    if best is None or g[1] < best[1][1]:
                        best = (rs, g)
            if best is None:
                return math.inf, j
            c["sq"][j] = best[0]
            g = best[1]
        else:
            if not route_ok(d, c, R[j], j, c["sq"][j]):
                return math.inf, j
            g = g_term(d, c, R[j], j, c["sq"][j])
        T = L.iv_add(T, g)
    return T[1], None


# --- certificate construction -----------------------------------------------------------------

def fix_cone(t, u):
    """Floats (t', u) with 0 <= t' and Σ u² <= t'² exactly."""
    t = max(t, 0.0)
    uu = sum(F(q) * F(q) for q in u)
    tt = t
    k = 0
    while F(tt) * F(tt) < uu:
        tt = max(math.sqrt(float(uu)) * (1 + 2.0 ** -50), math.nextafter(tt, math.inf))
        k += 1
        if k > 60:
            tt = math.nextafter(tt * 2, math.inf)
    return tt


def curvature(p: QPData):
    """(support, s): support of the quadratic form, and a float s with q(w) >= s‖w_S‖² meant
    to pass Lean's interval Cholesky."""
    import numpy as np
    if not p.quad:
        return [], 0.0
    sup = sorted({i for i, _, _ in p.quad} | {j for _, j, _ in p.quad})
    Q = qsym(p)[np.ix_(sup, sup)]
    lam = float(np.linalg.eigvalsh(Q)[0])
    nrm = max(1.0, float(np.max(np.abs(Q))) * len(sup))
    if lam > 1e-7 * nrm:
        s = lam * (1 - 1e-6) - 1e-12 * nrm
    else:
        s = min(lam, 0.0) - 1e-9 * nrm
    return sup, s


def perturbed(d: L.LPData, obj_lin, eps):
    c = dict()
    for j, a in obj_lin:
        c[j] = c.get(j, F(0)) + a
    for j in range(d.n):
        if d.lo[j] is not None and d.hi[j] is None:
            c[j] = c.get(j, F(0)) - eps
        elif d.lo[j] is None and d.hi[j] is not None:
            c[j] = c.get(j, F(0)) + eps
    return [(j, a) for j, a in sorted(c.items()) if a]


def dec_up(q: F, digits=13) -> F:
    """A short decimal >= q."""
    if q == 0 or q.denominator == 1:
        return q
    e = max(0, digits - int(math.floor(math.log10(abs(float(q)) or 1e-300))))
    k = 10 ** e
    return F(math.ceil(q * k), k)


def round_down_dec(x: float) -> F:
    return -L.round_up_dec(-x)


def certify(p: QPData, sense="min", point=True):
    d = p.d
    if sense == "inf":
        return certify_inf(p)
    sup, s = curvature(p)
    infb = any(t is None for t in d.lo + d.hi)
    scale = max([abs(a) for _, a in d.obj] + [F(1)])
    tries = [F(0)] + ([scale * F(10) ** -k for k in (10, 8, 6, 4)] if infb else [])
    why = "no bound"
    xs = None
    for eps in tries:
        st, xv, y, t, u = solve(p, perturbed(d, d.obj, eps))
        if st in ("infeasible", "infeasible_inaccurate"):
            raise NoCertificate("the problem is infeasible (use --sense inf)")
        if st in ("unbounded", "unbounded_inaccurate"):
            raise NoCertificate("the problem is unbounded below")
        if xv is None:
            raise NoCertificate(f"solver status {st}")
        if xs is None:
            xs = xv
        y = [0.0 if (not e and q < 0) or not math.isfinite(q) else q
             for (e, _, _), q in zip(d.rows, y)]
        t = [fix_cone(tk, uk) for tk, uk in zip(t, u)]
        c = {"y": y, "z": [-q for q in xv], "t": t, "u": u, "s": s, "sup": sup,
             "supset": set(sup), "sq": [False] * d.n, "use_quad": True}
        hi, bad = bound_hi(p, c, d.obj)
        if math.isfinite(hi):
            c["bound"] = round_down_dec(-hi)
            c["solver_x"] = xv
            if point:
                pt_ = feasible_point(p, xs)
                if pt_ is not None:
                    c["point"] = pt_
                    c["value"] = dec_up(obj_q(p, pt_))
            return c
        why = (f"variable {bad}: its residual has the wrong sign for its one-sided or free bound"
               + (" and the quadratic form is not positive definite on it" if bad not in sup or s <= 0 else ""))
    raise NoCertificate(why + "; give free variables finite bounds or a positive definite quadratic term")


def certify_inf(p: QPData):
    d = p.d
    import cvxpy as cp  # noqa: F401
    st, xv, y, t, u = solve(p, [], use_quad=False)
    if st not in ("infeasible", "infeasible_inaccurate"):
        raise NoCertificate(f"the problem is not infeasible (status {st})")
    # cvxpy returns a Farkas ray in the duals; its scale is arbitrary.
    y = [0.0 if (not e and q < 0) or not math.isfinite(q) else q for (e, _, _), q in zip(d.rows, y)]
    t = [fix_cone(tk, uk) for tk, uk in zip(t, u)]
    best = None
    for sg in (1.0, -1.0):
        c = {"y": [sg * q if e else q for (e, _, _), q in zip(d.rows, y)], "z": [0.0] * d.n,
             "t": t, "u": u, "s": 0.0, "sup": [], "supset": set(), "sq": [False] * d.n,
             "use_quad": False}
        hi, _ = bound_hi(p, c, [])
        if hi < 0 and (best is None or hi < best[0]):
            best = (hi, c)
    if best is None:
        raise NoCertificate("the infeasibility ray from Clarabel does not give a negative bound")
    hi, c = best
    c["bound"] = round_down_dec(-hi)
    if c["bound"] <= 0:
        raise NoCertificate("bound not positive")
    return c


# --- exact feasible points --------------------------------------------------------------------

def obj_q(p: QPData, x):
    v = L.lin_q(p.d.obj, x)
    for i, j, a in p.quad:
        v += a * x[i] * x[j]
    return v


def soc_q(s: SOC, x):
    rho = L.lin_q(s.lin, x) + s.d
    if rho < 0:
        return False
    return sum(((L.lin_q(r, x) + b) ** 2 for b, r in s.rows), F(0)) <= rho * rho


def feas_q(p: QPData, x):
    d = p.d
    if not L.box_ok_q(d, x):
        return False
    for e, r, b in d.rows:
        v = L.lin_q(r, x)
        if (e and v != b) or (not e and v > b):
            return False
    return all(soc_q(s, x) for s in p.socs)


def _fix_eq(d: L.LPData, x):
    """Re-solve the equality rows exactly for a set of basic variables (others fixed)."""
    import numpy as np
    eqs = [(r, b) for e, r, b in d.rows if e]
    if not eqs:
        return x
    A = np.array([_dense(d.n, r) for r, _ in eqs])
    # columns: prefer variables strictly inside their box
    slack = []
    for j in range(d.n):
        lo, hi = d.lo[j], d.hi[j]
        m = min(abs(float(x[j] - lo)) if lo is not None else 1e9,
                abs(float(hi - x[j])) if hi is not None else 1e9)
        slack.append(m)
    order = sorted(range(d.n), key=lambda j: -slack[j])
    basis = []
    for j in order:
        cand = basis + [j]
        if np.linalg.matrix_rank(A[:, cand]) == len(cand):
            basis = cand
        if len(basis) == len(eqs):
            break
    if len(basis) < len(eqs):
        return x
    # exact Gaussian elimination
    m = len(eqs)
    M = [[a for a in [sum((a for jj, a in r if jj == j), F(0)) for j in basis]] for r, _ in eqs]
    rhs = []
    for r, b in eqs:
        rhs.append(b - sum((a * x[j] for j, a in r if j not in basis), F(0)))
    for col in range(m):
        piv = next((i for i in range(col, m) if M[i][col] != 0), None)
        if piv is None:
            return x
        M[col], M[piv] = M[piv], M[col]
        rhs[col], rhs[piv] = rhs[piv], rhs[col]
        for i in range(m):
            if i != col and M[i][col] != 0:
                f = M[i][col] / M[col][col]
                M[i] = [a - f * b for a, b in zip(M[i], M[col])]
                rhs[i] -= f * rhs[col]
    y = list(x)
    for k, j in enumerate(basis):
        y[j] = rhs[k] / M[k][k]
    return y


def feasible_point(p: QPData, xs):
    """An exactly feasible rational point near the solver's, or None."""
    d = p.d
    cands = [xs]
    for tau in (1e-9, 1e-7, 1e-5, 1e-3):
        q = shrunk(p, tau)
        try:
            st, xv, _, _, _ = solve(q, d.obj)
        except NoCertificate:
            continue
        if xv is not None:
            cands.append(xv)
    best = None
    f0 = None
    for xf in cands:
        xf = L.snap(d, xf)
        for den in (10 ** 6, 10 ** 9, 10 ** 12, None):
            x = [F(t) if den is None else F(t).limit_denominator(den) for t in xf]
            x = _fix_eq(d, x)
            if feas_q(p, x):
                v = obj_q(p, x)
                if f0 is None:
                    f0 = float(obj_q(p, [F(t) for t in xs]))
                if v <= F(f0) + F(1e-10) * (1 + abs(F(f0))):
                    return x
                if best is None or v < best[0]:
                    best = (v, x)
    return None if best is None else best[1]


def shrunk(p: QPData, tau):
    """Inequality rows and cones tightened by tau (1 + |b|), the box shrunk by tau·width."""
    d = p.d
    e = L.LPData(d.n)
    e.obj = d.obj
    e.lo, e.hi = list(d.lo), list(d.hi)
    e.rows = [(eq, r, b if eq else b - F(tau) * (1 + abs(b))) for eq, r, b in d.rows]
    socs = []
    for s in p.socs:
        t = SOC(s.d - F(tau) * (1 + abs(s.d)), s.lin)
        t.rows = s.rows
        socs.append(t)
    return QPData(e, p.quad, socs)


# --- text ---------------------------------------------------------------------------------------

def cert_text(c) -> str:
    out = ["realfp-qp-cert 1", f"bound {L.fmt(c['bound'])}", f"s {L.float_hex(c['s'])}"]
    out.append("y " + " ".join(L.float_hex(q) for q in c["y"]))
    out.append("z " + " ".join(L.float_hex(q) for q in c["z"]))
    out.append("t " + " ".join(L.float_hex(q) for q in c["t"]))
    for k, uk in enumerate(c["u"]):
        out.append(f"u {k} " + " ".join(L.float_hex(q) for q in uk))
    out.append("sq " + " ".join(str(j) for j, b in enumerate(c["sq"]) if b))
    out.append("sup " + " ".join(str(j) for j in c["sup"]))
    if "point" in c:
        out.append("point " + " ".join(L.fmt(q) for q in c["point"]))
        out.append(f"value {L.fmt(c['value'])}")
    return "\n".join(l.rstrip() for l in out) + "\n"


def parse_cert(txt: str):
    import struct
    c = {"u": {}, "sq": [], "sup": [], "y": [], "z": [], "t": []}
    for line in txt.splitlines():
        ws = line.split()
        if not ws:
            continue
        k = ws[0]
        h = lambda w: struct.unpack(">d", bytes.fromhex(w))[0]  # noqa: E731
        if k in ("y", "z", "t"):
            c[k] = [h(w) for w in ws[1:]]
        elif k == "s":
            c["s"] = h(ws[1])
        elif k == "u":
            c["u"][int(ws[1])] = [h(w) for w in ws[2:]]
        elif k in ("sq", "sup"):
            c[k] = [int(w) for w in ws[1:]]
        elif k in ("bound", "value"):
            c[k] = L.num(ws[1])
        elif k == "point":
            c["point"] = [L.num(w) for w in ws[1:]]
    return c


def verify(p: QPData, txt: str, sense="min"):
    """Independent re-check (Python emulation of Lean's check). Returns a message or raises."""
    c = parse_cert(txt)
    d = p.d
    n = d.n
    u = [c["u"].get(k, []) for k in range(len(p.socs))]
    for k, s in enumerate(p.socs):
        tk = c["t"][k] if k < len(c["t"]) else 0.0
        uk = (u[k] + [0.0] * len(s.rows))[:len(s.rows)]
        if tk < 0 or sum(F(q) ** 2 for q in uk) > F(tk) ** 2:
            raise NoCertificate(f"cone multiplier {k} not in the cone")
        u[k] = uk
    sq = [j in set(c["sq"]) for j in range(n)]
    cc = {"y": (c["y"] + [0.0] * len(d.rows))[:len(d.rows)], "z": (c["z"] + [0.0] * n)[:n],
          "t": (c["t"] + [0.0] * len(p.socs))[:len(p.socs)], "u": u, "s": c.get("s", 0.0),
          "sup": c["sup"], "supset": set(c["sup"]), "sq": sq, "use_quad": sense != "inf"}
    for (e, _, _), q in zip(d.rows, cc["y"]):
        if not e and q < 0:
            raise NoCertificate("negative multiplier on an inequality row")
    if sense != "inf":
        if not all(i in cc["supset"] and j in cc["supset"] for i, j, _ in p.quad):
            raise NoCertificate("support misses a quad index")
    obj = d.obj if sense != "inf" else []
    hi, bad = bound_hi(p if sense != "inf" else QPData(d, [], p.socs), cc, obj, choose=False)
    if not hi <= -c["bound"]:
        raise NoCertificate(f"bound check fails ({-hi} < {c['bound']}; variable {bad})")
    msg = f"lower bound {L.fmt(c['bound'])} ok (PSD part checked only in Lean)"
    if sense == "inf" and not c["bound"] > 0:
        raise NoCertificate("infeasibility needs bound > 0")
    if "point" in c:
        x = (c["point"] + [F(0)] * n)[:n]
        if not feas_q(p, x) or obj_q(p, x) > c["value"]:
            raise NoCertificate("point not feasible or value too small")
        msg += f"; feasible point with value <= {L.fmt(c['value'])}"
    return msg


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("data")
    ap.add_argument("--sense", choices=["min", "inf"], default="min")
    ap.add_argument("--no-point", action="store_true")
    ap.add_argument("-o", "--output")
    ap.add_argument("--check")
    a = ap.parse_args(argv)
    p = parse_qp(open(a.data).read())
    if a.check:
        try:
            print("ok:", verify(p, open(a.check).read(), a.sense))
        except NoCertificate as e:
            print("FAIL:", e)
            return 1
        return 0
    try:
        c = certify(p, a.sense, point=not a.no_point)
    except NoCertificate as e:
        print("realfp-qp: no certificate:", e, file=sys.stderr)
        return 2
    txt = cert_text(c)
    if a.sense == "inf":
        txt = txt.replace("realfp-qp-cert 1\n", "realfp-qp-cert 1\nsense inf\n", 1)
    if a.output:
        open(a.output, "w").write(txt)
    else:
        sys.stdout.write(txt)
    msg = f"bound {float(c['bound']):.12g}"
    if "value" in c:
        msg += f", feasible value {float(c['value']):.12g}"
    print("realfp-qp:", msg, file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
