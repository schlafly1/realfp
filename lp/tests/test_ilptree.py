"""Tests for interval split trees with extra rows (lp/realfp_ilptree.py, docs/LP.md "Split trees
with extra rows"). Standard library only (the built-in simplex is used when scipy is missing).

Run: python3 -m unittest discover -s lp/tests   (from the repo root)"""
import io
import json
import os
import sys
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from fractions import Fraction as F

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))
import realfp_lp as L  # noqa: E402
import realfp_ilptree as I  # noqa: E402
import gen_ilptree_bench as G  # noqa: E402

SQ = """realfp-lp-data 1
vars 2
boxall 0 1
row le -3/2 0:-1 1:-1
"""

SPEC = {"a": {"0": "1"}, "t": "1/2", "rowsL": ["le 3/4 1:1"], "rowsR": ["le 2/5 1:1"],
        "left": "leaf", "right": "leaf"}

CERT = """realfp-ilpt-cert 1
splitrows 1/2 0:1
rowL le 3/4 1:1
rowR le 2/5 1:1
y 3ff0000000000000 3ff0000000000000 3ff0000000000000
y 3ff0000000000000 0000000000000000 3ff0000000000000
"""


class TestITree(unittest.TestCase):
    def test_example(self):
        d = L.parse_data(SQ)
        T = I.tree_certificate(d, SPEC)
        ok, bs = I.check_itree(d, T)
        self.assertTrue(ok)
        self.assertEqual(len(bs), 2)
        for _, lf in I.leaf_paths(T):
            self.assertEqual(len(lf.y), 3)           # root row, split row, extra row
            self.assertEqual(lf.how, "farkas")
        # the Lean example's certificate checks too, and parses back to the same text
        T2 = I.parse_itree(CERT)
        self.assertTrue(I.check_itree(d, T2)[0])
        self.assertEqual(I.itree_text(T2), CERT)
        self.assertEqual(I.itree_text(I.parse_itree(I.itree_text(T))), I.itree_text(T))

    def test_needs_extra_rows(self):
        d = L.parse_data(SQ)
        with self.assertRaises(L.NoCertificate):
            I.tree_certificate(d, {"a": {"0": "1"}, "t": "1/2"})          # plain split
        with self.assertRaises(L.NoCertificate):                           # too weak a row
            I.tree_certificate(d, dict(SPEC, rowsR=["le 3/5 1:1"]))

    def test_rejects_bad_dual(self):
        d = L.parse_data(SQ)
        T = I.parse_itree(CERT.replace(
            "y 3ff0000000000000 0000000000000000 3ff0000000000000",
            "y 3ff0000000000000 0000000000000000 0000000000000000"))
        ok, bs = I.check_itree(d, T)
        self.assertFalse(ok)
        self.assertTrue(bs[0] < 0 and not bs[1] < 0)
        # wrong length
        T = I.parse_itree(CERT.replace("y 3ff0000000000000 0000000000000000 3ff0000000000000",
                                       "y 3ff0000000000000 0000000000000000"))
        self.assertFalse(I.check_itree(d, T)[0])

    def test_caller_duals(self):
        d = L.parse_data(SQ)
        good = [[1.0, 1.0, 1.0], [1.0, 0.0, 1.0]]
        T = I.tree_certificate(d, SPEC, duals=good)
        self.assertEqual([lf.how for _, lf in I.leaf_paths(T)], ["dual", "dual"])
        T = I.tree_certificate(d, SPEC, duals={"L": [1, 1, 1], "R": [1, 0, 0]})   # R is bad
        self.assertEqual([lf.how for _, lf in I.leaf_paths(T)], ["dual", "farkas"])
        self.assertTrue(I.check_itree(d, T)[0])
        T = I.tree_certificate(d, dict(SPEC, right={"y": [1, 0, 1]}))
        self.assertEqual(I.leaf_paths(T)[1][1].how, "dual")

    def test_interval_rows(self):
        d = L.parse_data(SQ)
        spec = dict(SPEC, rowsR=["le [0.39,0.4] 1:[1,1.01]"])
        T = I.tree_certificate(d, spec)
        self.assertTrue(I.check_itree(d, T)[0])
        txt = I.itree_text(T)
        self.assertIn("rowR le [39/100,2/5] 1:[1,101/100]", txt)
        self.assertEqual(I.parse_itree(txt).rows_r[0],
                         I.IRow([(1, 1, F(101, 100))], F(39, 100), F(2, 5)))
        # interval rows are checked with their worst case: [0.39,0.45] fails
        with self.assertRaises(L.NoCertificate):
            I.tree_certificate(d, dict(SPEC, rowsR=["le [0.39,0.6] 1:1"]))

    def test_plain_lpt_tree(self):
        # a realfp-lpt-cert 1 tree reads as plain splits
        tri = "realfp-lp-data 1\nvars 2\nboxall 0 1\nrow le 1 0:1 1:2\nrow le 1 0:2 1:1\n" \
              "row le -0.9 0:-1 1:-1\n"
        T = I.tree_certificate(L.parse_data(tri), {"a": {"0": "1", "1": "-1"}, "t": "0"})
        self.assertTrue(I.itree_text(T).splitlines()[1].startswith("split 0 0:1 1:-1"))
        self.assertTrue(I.check_itree(L.parse_data(tri), T)[0])

    def test_synthetic_depth3(self):
        data, spec = G.gen(n=24, m=20, depth=3, k=2, seed=3)
        d = L.parse_data(data)
        T = I.tree_certificate(d, spec)
        ok, bs = I.check_itree(d, T)
        self.assertTrue(ok)
        self.assertEqual(len(bs), 8)
        # without the extra rows of the last level, a leaf fails
        def strip(s, depth):
            if s == "leaf":
                return s
            s = dict(s)
            if depth == 2:
                s["rowsL"], s["rowsR"] = [], []
            s["left"], s["right"] = strip(s["left"], depth + 1), strip(s["right"], depth + 1)
            return s
        with self.assertRaises(L.NoCertificate):
            I.tree_certificate(d, strip(spec, 0))

    def test_cli(self):
        with tempfile.TemporaryDirectory() as t:
            lp, sp, ce = (os.path.join(t, n) for n in ("sq.lp", "sq.json", "sq.ilpt"))
            open(lp, "w").write(SQ)
            json.dump(SPEC, open(sp, "w"))
            with redirect_stderr(io.StringIO()):
                self.assertEqual(I.main([lp, "--tree", sp, "-o", ce]), 0)
            self.assertTrue(open(ce).read().startswith("realfp-ilpt-cert 1\nsplitrows 1/2 0:1\n"))
            with redirect_stdout(io.StringIO()) as out:
                self.assertEqual(I.main([lp, "--check", ce]), 0)
            self.assertIn("ok: 2 leaves", out.getvalue())
            json.dump(dict(SPEC, rowsR=[]), open(sp, "w"))
            with redirect_stderr(io.StringIO()):
                self.assertEqual(I.main([lp, "--tree", sp, "-o", ce]), 1)


if __name__ == "__main__":
    unittest.main()
