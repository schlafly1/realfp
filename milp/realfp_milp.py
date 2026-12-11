#!/usr/bin/env python3
"""realfp-milp: branch-and-bound certificates for mixed-integer LPs (docs/Optimization.md).

Reads `realfp-milp-data 1` (the `realfp-lp-data 1` lines plus `int j ...` / `intall`), runs a
depth-first branch and bound over the LP relaxation (HiGHS via scipy when installed, else the
exact rational simplex of `lp/realfp_lp.py` for small problems), and prints a tree certificate
(`realfp-milp-cert 1`) that Lean re-checks (`RealFP.MILP.checkF` by `native_decide`, or
`RealFP.MILP.checkQT` by `decide +kernel` with --mode exact). Nothing here is trusted.

    python3 realfp_milp.py data.milp [--sense le|ge|inf] [--mode float|exact] [-o CERT]
    python3 realfp_milp.py data.milp --check CERT

--sense le: an upper bound on max c·x (with the incumbent point: an enclosure of the maximum);
--sense ge: a lower bound on min c·x (with an incumbent for the minimum); --sense inf: no
integral feasible point. With an integral objective (integer coefficients, integer variables)
the leaves only need `c·x < v + 1` and the certified bound is the exact optimum.
"""
from __future__ import annotations

import argparse
import math
import os
import sys
from fractions import Fraction as F

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "lp"))
import realfp_lp as L  # noqa: E402

sys.setrecursionlimit(100000)


class MILPData:
    def __init__(self, d: L.LPData, ints):
        self.d = d
        self.ints = [bool(t) for t in ints]


def parse_milp(txt: str) -> MILPData:
    lines, ints, allint, hdr = [], set(), False, False
    for line in txt.splitlines():
        ws = line.split()
        if ws == ["realfp-milp-data", "1"]:
            hdr = True
            lines.append("realfp-lp-data 1")
        elif ws == ["intall"]:
            allint = True
        elif ws and ws[0] == "int":
            ints.update(int(w) for w in ws[1:])
        else:
            lines.append(line)
    if not hdr:
        raise SystemExit("realfp-milp: missing header 'realfp-milp-data 1'")
    d = L.parse_data("\n".join(lines))
    return MILPData(d, [allint or j in ints for j in range(d.n)])


def milp_text(p: MILPData) -> str:
    t = L.data_text(p.d).replace("realfp-lp-data 1", "realfp-milp-data 1", 1)
    ints = [j for j in range(p.d.n) if p.ints[j]]
    return t + ("int " + " ".join(map(str, ints)) + "\n" if ints else "")


def obj_integral(p: MILPData, obj) -> bool:
    return all(p.ints[j] and F(a).denominator == 1 for j, a in obj)


def sub(d: L.LPData, lo, hi, obj) -> L.LPData:
    e = L.LPData(d.n)
    e.rows, e.obj, e.lo, e.hi = d.rows, obj, lo, hi
    return e


# --- exact Neumaier–Shcherbina bound (Lean `RealFP.MILP.checkQ`) ------------------------------

def exact_bound(d: L.LPData, y, obj):
    """Σ yᵢbᵢ + Σⱼ max over the box of rⱼxⱼ, exactly; None when a sign condition fails."""
    for (e, _, _), t in zip(d.rows, y):
        if not e and t < 0:
            return None
    r = [F(0)] * d.n
    for j, a in obj:
        r[j] += a
    T = F(0)
    for (e, row, b), t in zip(d.rows, y):
        if t:
            for j, a in row:
                r[j] -= t * a
            T += t * b
    for j in range(d.n):
        lo, hi, rj = d.lo[j], d.hi[j], r[j]
        if lo is not None and hi is not None:
            T += max(rj * lo, rj * hi)
        elif lo is not None:
            if rj > 0:
                return None
            T += rj * lo
        elif hi is not None:
            if rj < 0:
                return None
            T += rj * hi
        elif rj != 0:
            return None
    return T


# --- node LPs ---------------------------------------------------------------------------------

def node_cert(dn: L.LPData, obj):
    """('infeasible', y) | ('bound', y, b) with b the float NS bound for obj."""
    sense = "inf" if not obj else "le"
    e = sub(dn, dn.lo, dn.hi, obj)
    try:
        status, y, _ = L.float_certificate(e, sense if obj else "inf")
    except L.NoCertificate as ex:
        if not obj and "feasible" in str(ex):
            return None
        raise
    if status == "infeasible":
        return "infeasible", y
    return "bound", y, L.ns_bound(e, y, obj=obj)


def node_point(dn: L.LPData, obj):
    """('optimal', x floats) | ('infeasible',)."""
    res = L.highs_point(dn, obj)
    if res is None:
        if (len(dn.rows) + dn.n) ** 2 > L.EXACT_LIMIT:
            raise SystemExit("realfp-milp: needs scipy (HiGHS) for problems this large")
        r = L.exact_solve(dn, obj)
        if r[0] == "optimal":
            return "optimal", [float(t) for t in r[1]]
        if r[0] == "unbounded":
            raise L.NoCertificate("an LP relaxation is unbounded")
        return ("infeasible",)
    if res[0] == "unbounded":
        raise L.NoCertificate("an LP relaxation is unbounded")
    return res


def exact_point(p: MILPData, x_float, obj):
    """An exact integral feasible point near x_float (integers rounded, the continuous part
    re-solved exactly), with its objective value for `obj`; or None."""
    d = p.d
    lo, hi = list(d.lo), list(d.hi)
    xi = {}
    for j in range(d.n):
        if p.ints[j]:
            k = F(round(x_float[j]))
            if (lo[j] is not None and k < lo[j]) or (hi[j] is not None and k > hi[j]):
                return None
            lo[j] = hi[j] = k
            xi[j] = k
    if all(p.ints):
        x = [xi[j] for j in range(d.n)]
        return (x, sum(a * x[j] for j, a in obj)) if not L.feas_q(d, x) else None
    e = sub(d, lo, hi, obj)
    try:
        x, _, _ = L.point_certificate(e, "opt")
    except (L.NoCertificate, L.SimplexFail):
        return None
    if L.feas_q(d, x):
        return None
    return x, sum(a * x[j] for j, a in obj)


def milp_incumbent(p: MILPData, obj):
    """A start point from scipy's HiGHS MILP (None without scipy / when it finds nothing)."""
    try:
        import numpy as np
        from scipy.optimize import milp, LinearConstraint, Bounds
        from scipy.sparse import csr_matrix
    except ImportError:
        return None
    d = p.d
    if not d.rows:
        return None
    rr, cc, vv, lb, ub = [], [], [], [], []
    for i, (e, row, b) in enumerate(d.rows):
        for j, a in row:
            rr.append(i); cc.append(j); vv.append(float(a))
        lb.append(float(b) if e else -np.inf)
        ub.append(float(b))
    A = csr_matrix((vv, (rr, cc)), shape=(len(d.rows), d.n))
    c = np.zeros(d.n)
    for j, a in obj:
        c[j] -= float(a)
    bl = [-np.inf if t is None else float(t) for t in d.lo]
    bh = [np.inf if t is None else float(t) for t in d.hi]
    res = milp(c, constraints=LinearConstraint(A, lb, ub), integrality=np.array(p.ints, dtype=int),
               bounds=Bounds(bl, bh), options={"time_limit": 60})
    if res.x is None:
        return None
    return exact_point(p, list(res.x), obj)


# --- branch and bound -------------------------------------------------------------------------

class Search:
    def __init__(self, p: MILPData, obj, intobj, mode, gap, max_nodes, infeas=False):
        self.p, self.obj, self.intobj, self.mode = p, obj, intobj, mode
        self.gap, self.max_nodes, self.infeas = gap, max_nodes, infeas
        self.best = None            # (value, x)
        self.nodes = 0
        self.leaf_bounds = []

    def better(self, cand):
        if cand and (self.best is None or cand[1] > self.best[0]):
            self.best = (cand[1], cand[0])

    def prune(self, b):
        if self.best is None:
            return False
        z = self.best[0]
        if self.intobj:
            return b < float(z) + 1 - 1e-9 * (1 + abs(float(z)))
        return b <= float(z) + self.gap * (1 + abs(float(z)))

    def leaf(self, dn, y, kind):
        """('leaf', y) with y floats (float mode) or rationals (exact mode)."""
        if self.mode == "float":
            return ("leaf", y)
        ok = self.exact_ok(dn, kind)
        ys = None
        for den in (10 ** 3, 10 ** 6, 10 ** 9):
            cand = [F(t).limit_denominator(den) for t in y]
            if ok(cand):
                ys = cand
                break
        if ys is None:
            ys = [F(t) for t in y]
            if not ok(ys):
                raise L.NoCertificate("internal: an exact leaf check fails")
        return ("leaf", ys)

    def exact_ok(self, dn, kind):
        obj = self.obj

        def ok(ys):
            if kind == "inf":
                t = exact_bound(dn, ys, [])
                return t is not None and t < 0
            t = exact_bound(dn, ys, obj)
            if t is None:
                return False
            self._last = t
            return self.leaf_ok_value(t)
        return ok

    def leaf_ok_value(self, t):
        if self.infeas:
            return t < 0
        if self.best is None:
            return False
        z = self.best[0]
        return t < z + 1 if self.intobj else t <= F(z) + F(self.gap) * (1 + abs(F(z))) + F(1, 10 ** 30)

    def run(self, lo, hi):
        self.nodes += 1
        if self.nodes > self.max_nodes:
            raise L.NoCertificate(f"node limit {self.max_nodes} reached")
        d = self.p.d
        if any(l is not None and h is not None and l > h for l, h in zip(lo, hi)):
            return ("empty",)
        dn = sub(d, lo, hi, self.obj)
        nc = node_cert(dn, [] if self.infeas else self.obj)
        if nc is not None and nc[0] == "infeasible":
            return self.leaf(dn, nc[1], "inf")
        if not self.infeas and self.prune(nc[2]):
            self.leaf_bounds.append(nc[2])
            return self.leaf(dn, nc[1], "bound")
        pt = node_point(dn, [] if self.infeas else self.obj)
        if pt[0] == "infeasible":
            # HiGHS disagrees with the certificate search: fall back to Farkas
            nc2 = node_cert(dn, [])
            if nc2 and nc2[0] == "infeasible":
                return self.leaf(dn, nc2[1], "inf")
            raise L.NoCertificate("inconsistent LP status at a node")
        x = pt[1]
        # most fractional integer variable
        j, fr = -1, 0.0
        for k in range(d.n):
            if self.p.ints[k]:
                f = abs(x[k] - round(x[k]))
                if f > max(fr, 1e-7):
                    j, fr = k, f
        if j < 0:
            if self.infeas:
                raise L.NoCertificate("the problem has an integral feasible point "
                                      f"{[round(t) if self.p.ints[k] else t for k, t in enumerate(x)]}")
            self.better(exact_point(self.p, x, self.obj))
            nc = node_cert(dn, self.obj)
            if self.prune(nc[2]):
                self.leaf_bounds.append(nc[2])
                return self.leaf(dn, nc[1], "bound")
            # integral LP optimum not accepted as incumbent (rounding): branch on a variable
            # with room, at its value
            for k in range(d.n):
                if self.p.ints[k] and (lo[k] is None or hi[k] is None or lo[k] < hi[k]):
                    v = round(x[k])
                    j = k
                    kk = v if (hi[k] is None or v < hi[k]) else v - 1
                    return self._split(lo, hi, j, kk, x)
            raise L.NoCertificate("cannot certify an integral node (numerical trouble)")
        return self._split(lo, hi, j, math.floor(x[j]), x)

    def _split(self, lo, hi, j, k, x):
        lo1, hi1 = list(lo), list(hi)
        hi1[j] = F(k)
        lo2, hi2 = list(lo), list(hi)
        lo2[j] = F(k + 1)
        # explore the side nearer to x first (better incumbents earlier)
        if x[j] - k >= 0.5:
            r = self.run(lo2, hi2)
            l = self.run(lo1, hi1)
        else:
            l = self.run(lo1, hi1)
            r = self.run(lo2, hi2)
        return ("split", j, k, l, r)


def tree_lines(t, out, mode):
    if t[0] == "empty":
        out.append("empty")
    elif t[0] == "leaf":
        if mode == "float":
            out.append("leaf " + " ".join(L.float_hex(v) for v in t[1]))
        else:
            out.append("leaf " + " ".join(L.fmt(v) for v in t[1]))
    else:
        out.append(f"split {t[1]} {t[2]}")
        tree_lines(t[3], out, mode)
        tree_lines(t[4], out, mode)


def tree_stats(t):
    if t[0] != "split":
        return 1, 1, 0
    a, b = tree_stats(t[3]), tree_stats(t[4])
    return a[0] + b[0] + 1, a[1] + b[1], max(a[2], b[2]) + 1


def certify(p: MILPData, sense="le", mode="float", gap=1e-9, max_nodes=200000, intobj=None):
    """Returns a dict: tree, bound (Fraction, for c), intobj, point, value, stats."""
    d = p.d
    obj = [] if sense == "inf" else ([(j, -a) for j, a in d.obj] if sense == "ge" else list(d.obj))
    if intobj is None:
        intobj = sense != "inf" and obj_integral(p, obj)
    s = Search(p, obj, intobj, mode, gap, max_nodes, infeas=(sense == "inf"))
    if sense != "inf":
        s.better(milp_incumbent(p, obj))
    tree = s.run(list(d.lo), list(d.hi))
    if sense == "inf":
        bound = None
    elif intobj:
        if s.best is None:
            raise L.NoCertificate("no integral feasible point found (try --sense inf)")
        bound = F(s.best[0])
    else:
        if s.best is None:
            raise L.NoCertificate("no integral feasible point found (try --sense inf)")
        bmax = max(s.leaf_bounds + [float(s.best[0])])
        bound = L.round_up_dec(bmax)
        if bound < s.best[0]:
            bound = F(s.best[0])
        if mode == "exact":
            # every exact leaf must pass with this bound: recheck below in verify
            pass
    nn, nl, dep = tree_stats(tree)
    point = value = None
    if s.best is not None:
        point = s.best[1]
        value = sum(a * point[j] for j, a in d.obj)
    out_bound = None if bound is None else (-bound if sense == "ge" else bound)
    return dict(tree=tree, bound=out_bound, intobj=intobj, point=point, value=value,
                nodes=nn, leaves=nl, depth=dep, lp_nodes=s.nodes, sense=sense, mode=mode)


def cert_text(c) -> str:
    out = ["realfp-milp-cert 1", f"mode {c['mode']}", f"sense {c['sense']}",
           f"intobj {1 if c['intobj'] else 0}"]
    if c["bound"] is not None:
        out.append(f"bound {L.fmt(c['bound'])}")
    if c["point"] is not None:
        out.append("point " + " ".join(L.fmt(t) for t in c["point"]))
        out.append(f"value {L.fmt(c['value'])}")
    out.append(f"# nodes {c['nodes']} leaves {c['leaves']} depth {c['depth']}")
    out.append("tree")
    tree_lines(c["tree"], out, c["mode"])
    return "\n".join(out) + "\n"


# --- independent re-check (mirrors the Lean checker, in exact / outward-rounded arithmetic) ----

def parse_cert(txt):
    c = {"point": None, "bound": None, "intobj": False, "mode": "float", "sense": "le"}
    lines = [l.split() for l in txt.splitlines() if l.split() and not l.startswith("#")]
    k = 0
    while k < len(lines) and lines[k] != ["tree"]:
        w = lines[k]
        if w[0] == "mode":
            c["mode"] = w[1]
        elif w[0] == "sense":
            c["sense"] = w[1]
        elif w[0] == "intobj":
            c["intobj"] = w[1] == "1"
        elif w[0] == "bound":
            c["bound"] = L.num(w[1])
        elif w[0] == "point":
            c["point"] = [L.num(t) for t in w[1:]]
        elif w[0] == "value":
            c["value"] = L.num(w[1])
        k += 1
    rest = lines[k + 1:]
    pos = [0]

    def rd():
        w = rest[pos[0]]
        pos[0] += 1
        if w[0] == "empty":
            return ("empty",)
        if w[0] == "leaf":
            if c["mode"] == "float":
                import struct
                return ("leaf", [struct.unpack(">d", bytes.fromhex(h))[0] for h in w[1:]])
            return ("leaf", [L.num(t) for t in w[1:]])
        if w[0] == "split":
            j, kk = int(w[1]), int(w[2])
            a = rd()
            b = rd()
            return ("split", j, kk, a, b)
        raise ValueError(w)
    c["tree"] = rd()
    if pos[0] != len(rest):
        raise ValueError("trailing lines after the tree")
    return c


def verify(p: MILPData, txt):
    c = parse_cert(txt)
    d = p.d
    sense = c["sense"]
    obj = [] if sense == "inf" else ([(j, -a) for j, a in d.obj] if sense == "ge" else list(d.obj))
    if sense == "inf":
        w, strict = F(0), True
    else:
        v = -c["bound"] if sense == "ge" else c["bound"]
        if c["intobj"]:
            if v.denominator != 1 or not obj_integral(p, obj):
                return False, "intobj needs an integer bound and an integral objective"
            w, strict = v + 1, True
        else:
            w, strict = v, False

    def leaf_ok(dn, y):
        if c["mode"] == "float":
            yf = [float(t) for t in y]
            b = L.ns_bound(dn, yf, obj=obj) if obj else math.inf
            if obj and math.isfinite(b) and ((b < float(w) and F(b) < w) if strict else F(b) <= w):
                return True
            bi = L.ns_bound(dn, yf, obj=[])
            return math.isfinite(bi) and bi < 0
        t = exact_bound(dn, y, obj) if obj else None
        if t is not None and (t < w if strict else t <= w):
            return True
        t = exact_bound(dn, y, [])
        return t is not None and t < 0

    def go(t, lo, hi):
        dn = sub(d, lo, hi, obj)
        if t[0] == "empty":
            return any(l is not None and h is not None and h < l for l, h in zip(lo, hi))
        if t[0] == "leaf":
            return leaf_ok(dn, t[1])
        _, j, k, a, b = t
        if not (0 <= j < d.n and p.ints[j]):
            return False
        hi1 = list(hi); hi1[j] = F(k)
        lo2 = list(lo); lo2[j] = F(k + 1)
        return go(a, lo, hi1) and go(b, lo2, hi)
    if not go(c["tree"], list(d.lo), list(d.hi)):
        return False, "a tree leaf does not check"
    if c["point"] is not None:
        x = c["point"]
        why = L.feas_q(d, x)
        if why or any(p.ints[j] and x[j].denominator != 1 for j in range(d.n)):
            return False, "the point is not integral feasible"
    return True, c


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("problem", help="realfp-milp-data 1 file ('-' for stdin)")
    ap.add_argument("-o", "--output")
    ap.add_argument("--sense", choices=["le", "ge", "inf"], default="le",
                    help="le: bound max c·x; ge: bound min c·x; inf: no integral feasible point")
    ap.add_argument("--mode", choices=["float", "exact"], default="float",
                    help="float: binary64 duals (native_decide); exact: rational duals "
                         "(decide +kernel)")
    ap.add_argument("--gap", type=float, default=1e-9,
                    help="relative gap for pruning (non-integral objectives)")
    ap.add_argument("--max-nodes", type=int, default=200000)
    ap.add_argument("--no-intobj", action="store_true",
                    help="do not use the integrality of the objective")
    ap.add_argument("--check", metavar="CERT", help="re-check a certificate instead of searching")
    a = ap.parse_args(argv)
    txt = sys.stdin.read() if a.problem == "-" else open(a.problem).read()
    p = parse_milp(txt)
    if a.check:
        ok, c = verify(p, open(a.check).read())
        print("realfp-milp: ok" if ok else f"realfp-milp: REJECTED: {c}")
        return 0 if ok else 1
    try:
        c = certify(p, a.sense, a.mode, a.gap, a.max_nodes, False if a.no_intobj else None)
    except (L.NoCertificate, L.SimplexFail) as e:
        print(f"realfp-milp: no certificate: {e}", file=sys.stderr)
        return 1
    out = cert_text(c)
    ok, why = verify(p, out)
    if not ok:
        print(f"realfp-milp: internal: own certificate rejected: {why}", file=sys.stderr)
        return 1
    rel = {"le": "max c·x <=", "ge": "min c·x >=", "inf": "infeasible"}[a.sense]
    msg = rel if a.sense == "inf" else f"{rel} {L.fmt(c['bound'])}"
    if c["value"] is not None:
        msg += f"; incumbent value {L.fmt(c['value'])}"
    print(f"realfp-milp: {msg} ({c['nodes']} nodes, {c['leaves']} leaves, depth {c['depth']})",
          file=sys.stderr)
    if a.output:
        with open(a.output, "w") as f:
            f.write(out)
    else:
        sys.stdout.write(out)
    return 0


if __name__ == "__main__":
    sys.exit(main())
