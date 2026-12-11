"""Tests for interval LP data, split trees and the in-process API of realfp-lp
(docs/LP.md "Interval data, batches and split trees"). Standard library only (the built-in
simplex is used when scipy is missing).

Run: python3 -m unittest discover -s lp/tests   (from the repo root)"""
import os
import sys
import tempfile
import unittest
from fractions import Fraction as F

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))
import realfp_lp as L  # noqa: E402
import realfp_lptree as T  # noqa: E402
import widen_lp as W  # noqa: E402

PI_IV = """realfp-lp-data 1
vars 1
box 0 [0,1/2] [9,10]
row le -7 0:[-3.141593,-3.141592]
row le [2,2] 0:1
"""

TRI = """realfp-lp-data 1
vars 2
boxall 0 1
row le 1 0:1 1:2
row le 1 0:2 1:1
row le -0.9 0:-1 1:-1
"""


class TestInterval(unittest.TestCase):
    def test_parse(self):
        d = L.parse_data(PI_IV)
        self.assertEqual(d.lo[0], 0)
        self.assertEqual(d.hi[0], 10)
        self.assertEqual(d.iv[0], ([(0, F(-3141593, 10**6), F(-3141592, 10**6))], (F(-7), F(-7))))
        self.assertEqual(d.rows[0][1][0][1], F(-31415925, 10**7))   # midpoint for the solver

    def test_certificate_and_check(self):
        d = L.parse_data(PI_IV)
        status, y, b = L.float_certificate(d, "inf")
        self.assertEqual(status, "infeasible")
        self.assertLess(L.ns_bound(d, y, obj=[]), 0)
        # too wide: [-3.6, -3.4] makes x = 2 feasible for pi' = 3.6
        e = L.parse_data(PI_IV.replace("[-3.141593,-3.141592]", "[-3.6,-3.4]"))
        self.assertFalse(L.ns_bound(e, y, obj=[]) < 0)

    def test_widen_same_cert(self):
        d = L.parse_data(TRI)
        _, y, _ = L.float_certificate(d, "inf")
        w = L.parse_data(W.widen(TRI, F(1, 10**12)))
        self.assertIsNotNone(w.iv)
        self.assertIn("[", W.widen(TRI, F(1, 10**12)))
        self.assertLess(L.ns_bound(w, y, obj=[]), 0)

    def test_point_data_unchanged(self):
        d = L.parse_data(TRI)
        self.assertIsNone(d.iv)


class TestTree(unittest.TestCase):
    def test_given_split(self):
        d = L.parse_data(TRI)
        tr = T.tree_certificate(d, {"a": {"0": "1", "1": "-1"}, "t": "0", "left": "leaf", "right": "leaf"})
        ok, bs = T.check_tree(d, tr)
        self.assertTrue(ok)
        self.assertEqual(len(bs), 2)
        txt = T.tree_text(tr)
        self.assertTrue(txt.startswith("realfp-lpt-cert 1\nsplit 0 0:1 1:-1\n"))
        self.assertTrue(T.check_tree(d, T.parse_tree(txt))[0])

    def test_hand_leaves_use_split_row(self):
        d = L.parse_data(TRI)
        tr = T.Split([(0, 1), (1, -1)], 0, T.Leaf([2 / 3, 0, 1, 1 / 3]), T.Leaf([0, 2 / 3, 1, 1 / 3]))
        self.assertTrue(T.check_tree(d, tr)[0])
        bad = T.Split([(0, 1), (1, -1)], 0, T.Leaf([0, 2 / 3, 1, 1 / 3]), T.Leaf([2 / 3, 0, 1, 1 / 3]))
        self.assertFalse(T.check_tree(d, bad)[0])

    def test_auto_and_cli(self):
        with tempfile.TemporaryDirectory() as td:
            p = os.path.join(td, "tri.lp")
            open(p, "w").write(TRI)
            c = os.path.join(td, "tri.cert")
            self.assertEqual(T.main([p, "--auto", "-o", c]), 0)
            self.assertEqual(T.main([p, "--check", c]), 0)

    def test_feasible_has_no_tree(self):
        d = L.parse_data(TRI.replace("-0.9", "-0.5"))
        with self.assertRaises(L.NoCertificate):
            T.auto_tree(d, max_depth=2)


class TestAPI(unittest.TestCase):
    def test_api_and_batch_cli(self):
        d = L.read_data(TRI)
        y = L.farkas(d)
        self.assertLess(L.check_inf(d, y), 0)
        y2, b = L.certify_inf(d, [1 / 3, 1 / 3, 1.0])
        self.assertEqual(y2, [1 / 3, 1 / 3, 1.0])
        with tempfile.TemporaryDirectory() as td:
            p = os.path.join(td, "two.lps")
            open(p, "w").write(TRI + PI_IV)
            c = os.path.join(td, "two.certs")
            self.assertEqual(L.main(["--batch", p, "-o", c]), 0)
            ys = L.read_certs(c)
            self.assertEqual(len(ys), 2)
            for dd, yy in zip(L.read_data_many(p), ys):
                self.assertLess(L.check_inf(dd, yy), 0)


if __name__ == "__main__":
    unittest.main()
