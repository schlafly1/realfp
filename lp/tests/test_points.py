"""lp2 tests of realfp-lp: infinite bounds in the Neumaier–Shcherbina bound, point and ray
certificates (exact rationals), and rejected certificates. Standard library only.

Run: python3 -m unittest discover -s lp/tests   (from the repo root)"""
import os
import random
import sys
import unittest
from fractions import Fraction as F

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))
import realfp_lp as L  # noqa: E402


def data(n, rows, obj, lo, hi):
    d = L.LPData(n)
    d.rows = [(e, [(j, F(a)) for j, a in r], F(b)) for e, r, b in rows]
    d.obj = [(j, F(a)) for j, a in obj]
    d.lo = [None if t is None else F(t) for t in lo]
    d.hi = [None if t is None else F(t) for t in hi]
    return d


U1 = lambda: data(2, [(False, [(0, 1), (1, -1)], 4), (False, [(0, -1), (1, 2)], 6)], [(0, 1), (1, 1)],
                  [0, 0], [None, None])
U3 = lambda: data(3, [(False, [(0, -1), (1, 2)], 6), (True, [(2, 1), (0, -1)], 1)],
                  [(0, 1), (1, 1), (2, 1)], [0, None, None], [None, 5, None])


class TestInfiniteBounds(unittest.TestCase):
    def test_text_roundtrip(self):
        t = L.data_text(U3())
        self.assertIn("box 1 -inf 5", t)
        self.assertEqual(L.data_text(L.parse_data(t)), t)
        self.assertEqual(L.data_text(L.parse_data(t.replace("box 2 -inf inf", "free 2"))), t)
        with self.assertRaises(SystemExit):
            L.parse_data("realfp-lp-data 1\nvars 1\nbox 0 0 -inf\n")
        with self.assertRaises(SystemExit):
            L.parse_data("realfp-lp-data 1\nvars 1\nbox 0 inf 1\n")

    def test_sign_condition(self):
        d = U1()
        # y = (2, 3/2): r = (1 - 2 + 3/2 ... ) exact duals: r = 0 -> bound 24 when exact
        st, y, b = L.float_certificate(d, "le", "simplex")
        self.assertTrue(24 <= b < F(24000001, 1000000))
        self.assertEqual(L.ns_bound(d, [0.0, 0.0]), float("inf"))   # r = c > 0, no upper bound
        ok, _, why = L.verify_float(d, L.lpf_cert_text("le", [0.0, 0.0], F(100)), "le", F(100))
        self.assertFalse(ok)

    def test_free_variable_needs_exact_zero(self):
        # max x0 s.t. x0 - x1 <= 1, x1 <= 2 (row), x1 free: y = (1, 1) gives r = (0, 0) exactly
        d = data(2, [(False, [(0, 1), (1, -1)], 1), (False, [(1, 1)], 2)], [(0, 1)], [0, None], [None, None])
        self.assertEqual(L.ns_bound(d, [1.0, 1.0]), 3.0)
        self.assertEqual(L.ns_bound(d, [1.0, 0.9]), float("inf"))

    def test_random_bound_vs_exact(self):
        rnd = random.Random(7)
        for _ in range(20):
            n, m = rnd.randint(1, 5), rnd.randint(1, 6)
            rows = [(False, [(j, rnd.randint(1, 5)) for j in range(n)], rnd.randint(5, 20))
                    for _ in range(m)]
            d = data(n, rows, [(j, rnd.randint(1, 4)) for j in range(n)], [0] * n, [None] * n)
            st, y, b = L.float_certificate(d, "le", "simplex")
            res = L.exact_solve(d, d.obj)
            self.assertEqual(res[0], "optimal")
            val = L.lin_q(d.obj, res[1])
            self.assertTrue(val <= b <= val + F(1, 10 ** 4), (val, b))


class TestPoints(unittest.TestCase):
    def test_feasible_optimal(self):
        d = U1()
        x, ray, v = L.point_certificate(d, "opt")
        self.assertEqual((x, ray, v), ([14, 10], None, 24))
        self.assertIsNone(L.feas_q(d, x))
        x, _, _ = L.point_certificate(d, "feas")
        self.assertIsNone(L.feas_q(d, x))

    def test_ray(self):
        d = U3()
        x, ray, _ = L.point_certificate(d, "unb")
        self.assertIsNone(L.feas_q(d, x))
        self.assertIsNone(L.ray_q(d, ray, d.obj))
        with self.assertRaises(L.NoCertificate):
            L.point_certificate(U1(), "unb")
        with self.assertRaises(L.NoCertificate):
            L.point_certificate(U3(), "opt")

    def test_unbounded_below(self):
        d = data(1, [], [(0, -1)], [0], [None])
        x, ray, _ = L.point_certificate(d, "unb-min")
        self.assertIsNone(L.ray_q(d, ray, [(0, 1)]))

    def test_rejected(self):
        d = U3()
        txt = "realfp-lpp-cert 1\nsense unb\nx 4 5 5\nd %s\n"
        self.assertTrue(L.verify_point(d, txt % "1 0 1")[0])
        for bad, why in [("1 0 -1", "row 1"), ("-1 0 -1", "row"), ("0 1 0", "row"), ("0 0 0", "objective")]:
            ok, reason = L.verify_point(d, txt % bad)
            self.assertFalse(ok)
            self.assertIn(why, reason)
        ok, reason = L.verify_point(data(1, [], [(0, 1)], [0], [None]), "x 0\nd -1\n", "unb")
        self.assertFalse(ok)
        self.assertIn("lower bound", reason)
        ok, reason = L.verify_point(d, "x -1 3 0\n", "feas")
        self.assertFalse(ok)
        with self.assertRaises(SystemExit):
            L.verify_point(d, "x inf 3 1\n", "feas")
        with self.assertRaises(SystemExit):
            L.verify_point(d, "x nan 3 1\n", "feas")

    def test_random_points(self):
        rnd = random.Random(11)
        for _ in range(30):
            n, m = rnd.randint(1, 4), rnd.randint(1, 5)
            rows = [(rnd.random() < 0.2, [(j, rnd.randint(-3, 3)) for j in range(n)], rnd.randint(-2, 6))
                    for _ in range(m)]
            lo = [rnd.choice([None, 0, -1]) for _ in range(n)]
            hi = [rnd.choice([None, 3]) for _ in range(n)]
            d = data(n, rows, [(j, rnd.randint(-2, 2)) for j in range(n)], lo, hi)
            res = L.exact_solve(d, d.obj)
            if res[0] == "infeasible":
                continue
            self.assertIsNone(L.feas_q(d, res[1]))
            if res[0] == "unbounded":
                self.assertIsNone(L.ray_q(d, res[2], d.obj))

    def test_problem_point(self):
        p = L.parse_problem("vars 2\nrow lt 4 0:1 1:1\nrow le 0 0:-1\nrow lt 0 1:-1\nrow eq 1 0:1 1:-1\n",
                            need_goal=False)
        x = L.find_point(p)
        self.assertTrue(x[0] + x[1] < 4 and x[0] >= 0 and x[1] > 0 and x[0] - x[1] == 1)
        p = L.parse_problem("vars 1\nrow lt 0 0:1\nrow lt 0 0:-1\n", need_goal=False)
        with self.assertRaises(L.NoCertificate):
            L.find_point(p)


if __name__ == "__main__":
    unittest.main()
