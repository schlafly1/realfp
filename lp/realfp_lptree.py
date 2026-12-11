#!/usr/bin/env python3
"""realfp-lptree: linear case-split trees for LP infeasibility (docs/LP.md "Split trees").

A tree proves that a box-bounded LP (`realfp-lp-data 1`) is infeasible. A split node on a sparse
linear form a and a rational t has two children: the left one may assume a·x <= t, the right one
a·x >= t (the row -a·x <= -t). A leaf carries a binary64 Farkas vector for the LP with the rows of
its path appended (rows of the LP first, then the path rows from the root down). Lean checks the
tree (`RealFP.LP.F.checkTree`, `not_exists_of_checkTree`); this tool only finds the leaves.

    python3 lp/realfp_lptree.py data.lp --tree spec.json -o name.cert   # given splits
    python3 lp/realfp_lptree.py data.lp --auto [--max-depth 8] -o name.cert
    python3 lp/realfp_lptree.py data.lp --check name.cert

Tree spec (JSON): a node is "leaf" (or null), or
    {"a": {"0": "1", "3": "-1/2"}, "t": "0", "left": NODE, "right": NODE}
`--auto` tries a Farkas certificate at each node and otherwise bisects the variable with the widest
box (as tightened by single-variable path rows) at its midpoint.

Certificate (`realfp-lpt-cert 1`), nodes in preorder:
    split T j:a j:a ...
    y HEX ...
Note: for a plain LP a tree never proves more than one Farkas vector does (LP duality); trees
mirror a case analysis, and keep each leaf certificate small and well conditioned.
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
import realfp_lp as rl  # noqa: E402

__all__ = ["Leaf", "Split", "tree_certificate", "auto_tree", "check_tree", "tree_text",
           "parse_tree", "add_row"]


class Leaf:
    def __init__(self, y=None):
        self.y = y


class Split:
    def __init__(self, a, t, left, right):
        self.a = [(int(j), F(c)) for j, c in a]   # sparse form [(j, coef)]
        self.t = F(t)
        self.left, self.right = left, right


def add_row(d: rl.LPData, a, t) -> rl.LPData:
    """`d` with the row a·x <= t appended (like Lean's `RatLP.addLe`)."""
    e = copy.copy(d)
    e.rows = d.rows + [(False, list(a), F(t))]
    if d.iv is not None:
        e.iv = d.iv + [([(j, c, c) for j, c in a], (F(t), F(t)))]
    return e


def neg(a):
    return [(j, -c) for j, c in a]


def leaf_y(d: rl.LPData, solver="auto"):
    status, y, _ = rl.float_certificate(d, "inf", solver)
    return y


def _spec_node(s):
    if s is None or s == "leaf":
        return Leaf()
    a = [(int(j), F(str(c))) for j, c in s["a"].items()]
    return Split(a, F(str(s["t"])), _spec_node(s.get("left")), _spec_node(s.get("right")))


def tree_certificate(d: rl.LPData, spec, solver="auto"):
    """Fill the leaves of a given tree (a `Split`/`Leaf` structure or a JSON-like spec)."""
    T = spec if isinstance(spec, (Leaf, Split)) else _spec_node(spec)

    def go(d, T):
        if isinstance(T, Leaf):
            try:
                return Leaf(leaf_y(d, solver))
            except (rl.NoCertificate, rl.SimplexFail) as e:
                raise rl.NoCertificate(f"leaf with {len(d.rows)} rows: {e}")
        return Split(T.a, T.t, go(add_row(d, T.a, T.t), T.left),
                     go(add_row(d, neg(T.a), -T.t), T.right))
    return go(d, T)


def _box(d: rl.LPData, base_rows: int):
    lo, hi = list(d.lo), list(d.hi)
    for e, r, b in d.rows[base_rows:]:
        if len(r) == 1:
            j, c = r[0]
            if c > 0:
                hi[j] = b / c if hi[j] is None else min(hi[j], b / c)
            elif c < 0:
                lo[j] = b / c if lo[j] is None else max(lo[j], b / c)
    return lo, hi


def auto_tree(d: rl.LPData, max_depth=8, solver="auto"):
    """Farkas at each node, else bisect the widest variable (depth at most `max_depth`)."""
    m0 = len(d.rows)

    def go(d, depth):
        try:
            return Leaf(leaf_y(d, solver))
        except (rl.NoCertificate, rl.SimplexFail) as e:
            if depth >= max_depth:
                raise rl.NoCertificate(f"no certificate at depth {depth}: {e}")
        lo, hi = _box(d, m0)
        w = [(hi[j] - lo[j]) if lo[j] is not None and hi[j] is not None else F(-1)
             for j in range(d.n)]
        j = max(range(d.n), key=lambda k: w[k])
        if w[j] <= 0:
            raise rl.NoCertificate("nothing left to split")
        t = (lo[j] + hi[j]) / 2
        a = [(j, F(1))]
        return Split(a, t, go(add_row(d, a, t), depth + 1), go(add_row(d, neg(a), -t), depth + 1))
    return go(d, 0)


def check_tree(d: rl.LPData, T):
    """Python pre-check (outward-rounded, a superset of Lean's enclosure). Returns
    (ok, list of leaf bounds in preorder)."""
    out = []

    def go(d, T):
        if isinstance(T, Leaf):
            y = T.y or []
            ok = len(y) == len(d.rows) and all(
                rl.math.isfinite(t) and (e or t >= 0) for (e, _, _), t in zip(d.rows, y))
            b = rl.ns_bound(d, y, obj=[]) if ok else float("inf")
            out.append(b)
            return ok and b < 0
        ok1 = go(add_row(d, T.a, T.t), T.left)
        ok2 = go(add_row(d, neg(T.a), -T.t), T.right)
        return ok1 and ok2
    ok = go(d, T)
    return ok, out


def tree_text(T) -> str:
    out = ["realfp-lpt-cert 1"]

    def go(T):
        if isinstance(T, Leaf):
            out.append("y " + " ".join(rl.float_hex(t) for t in T.y))
        else:
            out.append(f"split {rl.fmt(T.t)} " + " ".join(f"{j}:{rl.fmt(c)}" for j, c in T.a))
            go(T.left)
            go(T.right)
    go(T)
    return "\n".join(out) + "\n"


def parse_tree(txt: str):
    lines = [ln.split() for ln in txt.splitlines()]
    lines = [w for w in lines if w and w[0] in ("y", "split")]
    pos = 0

    def go():
        nonlocal pos
        w = lines[pos]
        pos += 1
        if w[0] == "y":
            return Leaf([struct.unpack(">d", bytes.fromhex(h))[0] for h in w[1:]])
        a = [(int(e.split(":")[0]), F(e.split(":")[1])) for e in w[2:]]
        left = go()
        right = go()
        return Split(a, F(w[1]), left, right)
    T = go()
    if pos != len(lines):
        raise ValueError("trailing lines in the tree certificate")
    return T


def leaves(T):
    return 1 if isinstance(T, Leaf) else leaves(T.left) + leaves(T.right)


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("data", help="realfp-lp-data 1 file")
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--tree", metavar="SPEC", help="JSON tree spec (splits); leaves are found")
    g.add_argument("--auto", action="store_true", help="bisect variables until each leaf has a certificate")
    g.add_argument("--check", metavar="CERT", help="re-check a realfp-lpt-cert 1 file")
    ap.add_argument("--max-depth", type=int, default=8)
    ap.add_argument("--solver", choices=["auto", "highs", "simplex"], default="auto")
    ap.add_argument("-o", "--output")
    a = ap.parse_args(argv)
    d = rl.parse_data(open(a.data).read())
    if a.check:
        ok, bs = check_tree(d, parse_tree(open(a.check).read()))
        print(f"realfp-lptree: {'ok' if ok else 'REJECTED'}: {len(bs)} leaves, largest bound "
              f"{max(bs):.6g}")
        return 0 if ok else 1
    try:
        T = tree_certificate(d, json.load(open(a.tree)), a.solver) if a.tree else \
            auto_tree(d, a.max_depth, a.solver)
    except rl.NoCertificate as e:
        print(f"realfp-lptree: no certificate: {e}", file=sys.stderr)
        return 1
    ok, bs = check_tree(d, T)
    if not ok:
        print(f"realfp-lptree: a leaf certificate fails the pre-check (bounds {bs})", file=sys.stderr)
        return 1
    print(f"realfp-lptree: {leaves(T)} leaves, largest bound {max(bs):.6g}", file=sys.stderr)
    txt = tree_text(T)
    if a.output:
        open(a.output, "w").write(txt)
    else:
        sys.stdout.write(txt)
    return 0


if __name__ == "__main__":
    sys.exit(main())
