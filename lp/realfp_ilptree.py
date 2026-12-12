#!/usr/bin/env python3
"""realfp-ilptree: interval split trees with extra rows (docs/LP.md "Split trees with extra rows").

A tree proves that a box-bounded interval LP (realfp-lp-data 1 with [lo,hi] tokens; Lean IntLP) has
no feasible point in the user's model. A split node on a rational linear form a and threshold t has
two children: the left one may assume a·x <= t, the right one a·x >= t. A *splitrows* node also gives
each child extra interval rows: case facts that hold in that case of the model (Lean asks the user
to prove them; this tool only uses them). A leaf carries a binary64 Farkas vector for the interval
LP at that node: the root rows, then for each node on the path its split row, then that child's
extra rows. Lean checks the tree (RealFP.LP.F.checkITree, IntLP.not_exists_of_checkITree_on).

    python3 lp/realfp_ilptree.py data.lp --tree spec.json -o name.cert
    python3 lp/realfp_ilptree.py data.lp --check name.cert

Tree spec (JSON): a node is "leaf" (or null, or {"y": [floats]} with a caller's dual), or
    {"a": {"0": "1"}, "t": "1/2", "left": NODE, "right": NODE,
     "rowsL": ["le 3/4 1:1"], "rowsR": ["le [0.39,0.4] 1:[1,1.01]"]}
Extra rows use the realfp-lp-data row syntax without the leading "row" ("le|eq RHS j:COEF ...",
numbers or [LO,HI] tokens). A node with "rowsL" or "rowsR" is a splitrows node.

Leaves: the caller's dual when it checks (clean_dual + check_inf, in outward-rounded interval
arithmetic), else a Farkas vector from the solver (HiGHS on the midpoint data when available) that
must pass check_inf; each leaf records which path it took (Leaf.how = "dual" or "farkas").

Certificate (realfp-ilpt-cert 1), nodes in preorder:
    split T j:a ...
    splitrows T j:a ...
    rowL le|eq RHS j:COEF ...
    rowR le|eq RHS j:COEF ...
    y HEX ...
Face splits that change the set of variables are not trees: keep them as separate LPs (a batch).
"""
from __future__ import annotations

import argparse
import copy
import json
import os
import struct
import sys
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
# loaded by the realfp package (realfp.lptree): share the package's copy of realfp_lp, so that its
# LPData objects are accepted here
rl = sys.modules.get("_realfp_lp_tool")
if rl is None:
    import realfp_lp as rl  # noqa: E402

__all__ = ["IRow", "Leaf", "Split", "SplitRows", "parse_row", "add_rows", "child_left",
           "child_right", "leaf_dual", "tree_certificate", "check_itree", "itree_text",
           "parse_itree", "write_itree", "leaves", "leaf_paths"]


class IRow:
    """An interval row sum_k [lo_k, hi_k] x_{j_k} <= [blo, bhi] (or = when eq)."""

    def __init__(self, es, blo, bhi=None, eq=False):
        self.es = [(int(j), F(lo), F(hi)) for j, lo, hi in es]
        self.blo = F(blo)
        self.bhi = F(blo if bhi is None else bhi)
        self.eq = bool(eq)

    @staticmethod
    def point(a, t):
        """The point row a·x <= t (a: [(j, coef)])."""
        return IRow([(j, c, c) for j, c in a], t)

    def __eq__(self, o):
        return isinstance(o, IRow) and (self.es, self.blo, self.bhi, self.eq) == \
            (o.es, o.blo, o.bhi, o.eq)

    def __repr__(self):
        return f"IRow({self.text()!r})"

    def text(self) -> str:
        def tok(a, b):
            return rl.fmt(a) if a == b else f"[{rl.fmt(a)},{rl.fmt(b)}]"
        return f"{'eq' if self.eq else 'le'} {tok(self.blo, self.bhi)} " + \
            " ".join(f"{j}:{tok(lo, hi)}" for j, lo, hi in self.es)


def parse_row(s) -> IRow:
    """An extra row from "le|eq RHS j:COEF ..." (an IRow is returned unchanged)."""
    if isinstance(s, IRow):
        return s
    ws = s.split()
    if ws and ws[0] == "row":
        ws = ws[1:]
    if len(ws) < 2 or ws[0] not in ("le", "eq"):
        raise ValueError(f"bad extra row {s!r}")
    bl, bh = rl.num_iv(ws[1])
    es = []
    for w in ws[2:]:
        j, c = w.split(":")
        lo, hi = rl.num_iv(c)
        es.append((int(j), lo, hi))
    return IRow(es, bl, bh, ws[0] == "eq")


class Leaf:
    def __init__(self, y=None, how=None, bound=None):
        self.y = y
        self.how = how        # "dual" or "farkas" once filled
        self.bound = bound


class Split:
    def __init__(self, a, t, left, right):
        self.a = [(int(j), F(c)) for j, c in a]
        self.t = F(t)
        self.left, self.right = left, right


class SplitRows(Split):
    def __init__(self, a, t, rows_l, left, rows_r, right):
        super().__init__(a, t, left, right)
        self.rows_l = [parse_row(r) for r in rows_l]
        self.rows_r = [parse_row(r) for r in rows_r]


def _iv(d: rl.LPData):
    if d.iv is not None:
        return list(d.iv)
    return [([(j, a, a) for j, a in r], (b, b)) for _, r, b in d.rows]


def add_rows(d: rl.LPData, rows) -> rl.LPData:
    """d with the interval rows appended (Lean IntLP.addRows); the solver sees midpoints."""
    e = copy.copy(d)
    e.iv = _iv(d)
    e.rows = list(d.rows)
    for r in rows:
        r = parse_row(r)
        e.iv.append((list(r.es), (r.blo, r.bhi)))
        e.rows.append((r.eq, [(j, rl._mid(lo, hi)) for j, lo, hi in r.es], rl._mid(r.blo, r.bhi)))
    return e


def neg(a):
    return [(j, -c) for j, c in a]


def child_left(d, a, t, rows=()):
    """The left child's LP: a·x <= t, then the extra rows (Lean IntLP.childL)."""
    return add_rows(d, [IRow.point(a, t)] + [parse_row(r) for r in rows])


def child_right(d, a, t, rows=()):
    """The right child's LP: -a·x <= -t, then the extra rows (Lean IntLP.childR)."""
    return add_rows(d, [IRow.point(neg(a), -F(t))] + [parse_row(r) for r in rows])


def leaf_dual(d: rl.LPData, y=None, solver="auto"):
    """(y, bound, how) for one leaf LP: the caller's dual y (cleaned) if its checked interval
    bound is negative ("dual"), else a solver Farkas vector that checks ("farkas"). Raises
    rl.NoCertificate."""
    if y is not None:
        yc = rl.clean_dual(d, y)
        b = rl.check_inf(d, yc)
        if b < 0:
            return yc, b, "dual"
    try:
        yf = rl.farkas(d, solver)
    except (rl.NoCertificate, rl.SimplexFail) as e:
        raise rl.NoCertificate(f"no Farkas vector ({len(d.rows)} rows): {e}")
    b = rl.check_inf(d, yf)
    if not b < 0:
        raise rl.NoCertificate(f"Farkas vector fails the interval check (bound {b:.6g})")
    return yf, b, "farkas"


def _spec_node(s):
    if s is None or s == "leaf":
        return Leaf()
    if isinstance(s, (Leaf, Split)):
        return s
    if "y" in s and "a" not in s:
        return Leaf(list(s["y"]))
    a = [(int(j), F(str(c))) for j, c in s["a"].items()]
    t = F(str(s["t"]))
    left, right = _spec_node(s.get("left")), _spec_node(s.get("right"))
    if "rowsL" in s or "rowsR" in s:
        return SplitRows(a, t, s.get("rowsL", []), left, s.get("rowsR", []), right)
    return Split(a, t, left, right)


def tree_certificate(d: rl.LPData, spec, duals=None, solver="auto"):
    """Fill the leaves of a tree (Leaf/Split/SplitRows, or a JSON-like spec). duals (optional):
    a list of caller duals in leaf preorder, or a dict from the leaf path ("" root, "L", "R",
    "LR", ...) to a dual; a leaf's own y is used too. Raises rl.NoCertificate naming the leaf."""
    T = _spec_node(spec)
    k = [0]

    def given(path, node):
        if isinstance(duals, dict):
            return duals.get(path, node.y)
        if duals is not None and k[0] < len(duals):
            return duals[k[0]]
        return node.y

    def go(d, T, path):
        if isinstance(T, Leaf):
            try:
                y, b, how = leaf_dual(d, given(path, T), solver)
            except rl.NoCertificate as e:
                raise rl.NoCertificate(f"leaf {k[0]} (path {path or 'root'}): {e}")
            k[0] += 1
            return Leaf(y, how, b)
        rl_, rr_ = (T.rows_l, T.rows_r) if isinstance(T, SplitRows) else ([], [])
        left = go(child_left(d, T.a, T.t, rl_), T.left, path + "L")
        right = go(child_right(d, T.a, T.t, rr_), T.right, path + "R")
        if isinstance(T, SplitRows):
            return SplitRows(T.a, T.t, rl_, left, rr_, right)
        return Split(T.a, T.t, left, right)
    return go(d, T, "")


def check_itree(d: rl.LPData, T):
    """Python pre-check (outward rounded, at least Lean's bound). Returns (ok, leaf bounds in
    preorder)."""
    out = []

    def go(d, T):
        if isinstance(T, Leaf):
            b = rl.check_inf(d, T.y or [])
            out.append(b)
            return b < 0
        rl_, rr_ = (T.rows_l, T.rows_r) if isinstance(T, SplitRows) else ([], [])
        ok1 = go(child_left(d, T.a, T.t, rl_), T.left)
        ok2 = go(child_right(d, T.a, T.t, rr_), T.right)
        return ok1 and ok2
    ok = go(d, T)
    return ok, out


def itree_text(T) -> str:
    """The realfp-ilpt-cert 1 text."""
    out = ["realfp-ilpt-cert 1"]

    def go(T):
        if isinstance(T, Leaf):
            out.append("y " + " ".join(rl.float_hex(float(t)) for t in T.y))
            return
        form = " ".join(f"{j}:{rl.fmt(c)}" for j, c in T.a)
        if isinstance(T, SplitRows):
            out.append(f"splitrows {rl.fmt(T.t)} {form}".rstrip())
            out.extend("rowL " + r.text() for r in T.rows_l)
            out.extend("rowR " + r.text() for r in T.rows_r)
        else:
            out.append(f"split {rl.fmt(T.t)} {form}".rstrip())
        go(T.left)
        go(T.right)
    go(T)
    return "\n".join(out) + "\n"


def write_itree(path, T) -> str:
    with open(path, "w") as f:
        f.write(itree_text(T))
    return str(path)


def parse_itree(txt: str):
    """Read a realfp-ilpt-cert 1 text, a path or an open file (also accepts realfp-lpt-cert 1
    trees)."""
    keep = ("y", "split", "splitrows", "rowL", "rowR")
    lines = [w for w in (ln.split() for ln in rl._text_of(txt).splitlines()) if w and w[0] in keep]
    pos = 0

    def go():
        nonlocal pos
        if pos >= len(lines):
            raise ValueError("truncated tree certificate")
        w = lines[pos]
        pos += 1
        if w[0] == "y":
            return Leaf([struct.unpack(">d", bytes.fromhex(h))[0] for h in w[1:]])
        if w[0] not in ("split", "splitrows"):
            raise ValueError(f"unexpected line {' '.join(w)!r}")
        a = [(int(e.split(":")[0]), F(e.split(":")[1])) for e in w[2:]]
        t = F(w[1])
        if w[0] == "split":
            left = go()
            return Split(a, t, left, go())
        rows_l, rows_r = [], []
        while pos < len(lines) and lines[pos][0] in ("rowL", "rowR"):
            r = parse_row(" ".join(lines[pos][1:]))
            (rows_l if lines[pos][0] == "rowL" else rows_r).append(r)
            pos += 1
        left = go()
        return SplitRows(a, t, rows_l, left, rows_r, go())
    T = go()
    if pos != len(lines):
        raise ValueError("trailing lines in the tree certificate")
    return T


def leaves(T):
    return 1 if isinstance(T, Leaf) else leaves(T.left) + leaves(T.right)


def leaf_paths(T, path=""):
    """[(path, Leaf)] in preorder."""
    if isinstance(T, Leaf):
        return [(path, T)]
    return leaf_paths(T.left, path + "L") + leaf_paths(T.right, path + "R")


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("data", help="realfp-lp-data 1 file (interval tokens allowed)")
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--tree", metavar="SPEC", help="JSON tree spec (splits and extra rows)")
    g.add_argument("--check", metavar="CERT", help="re-check a realfp-ilpt-cert 1 file")
    ap.add_argument("--solver", choices=["auto", "highs", "simplex"], default="auto")
    ap.add_argument("-o", "--output")
    a = ap.parse_args(argv)
    d = rl.read_data(a.data)
    if a.check:
        ok, bs = check_itree(d, parse_itree(open(a.check).read()))
        print(f"realfp-ilptree: {'ok' if ok else 'REJECTED'}: {len(bs)} leaves, largest bound "
              f"{max(bs):.6g}")
        return 0 if ok else 1
    try:
        T = tree_certificate(d, json.load(open(a.tree)), solver=a.solver)
    except rl.NoCertificate as e:
        print(f"realfp-ilptree: no certificate: {e}", file=sys.stderr)
        return 1
    ok, bs = check_itree(d, T)
    if not ok:
        print(f"realfp-ilptree: a leaf fails the pre-check (bounds {bs})", file=sys.stderr)
        return 1
    hows = [lf.how for _, lf in leaf_paths(T)]
    print(f"realfp-ilptree: {leaves(T)} leaves ({hows.count('dual')} caller duals, "
          f"{hows.count('farkas')} Farkas), largest bound {max(bs):.6g}", file=sys.stderr)
    txt = itree_text(T)
    if a.output:
        open(a.output, "w").write(txt)
    else:
        sys.stdout.write(txt)
    return 0


if __name__ == "__main__":
    sys.exit(main())
