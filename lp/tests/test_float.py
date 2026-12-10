"""Tests of the float (phase 2) path of realfp-lp: the bounded simplex, the outward-rounded
Neumaier–Shcherbina bound, infeasibility certificates, and the data format. Standard library
only; the HiGHS comparison runs when scipy is installed.

Run: python3 -m unittest discover -s lp/tests   (from the repo root)"""
import os
import random
import sys
import unittest
from fractions import Fraction as F

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))
import realfp_lp as L  # noqa: E402
import gen_float_bench as G  # noqa: E402

try:
    import scipy  # noqa: F401
    HAVE_SCIPY = True
except ImportError:
    HAVE_SCIPY = False


def exact_ns(d, y, obj):
    """The exact rational value of Σ yᵢ bᵢ + Σⱼ max over the box of (c - Aᵀy)ⱼ xⱼ."""
    r = [F(0)] * d.n
    for j, a in obj:
        r[j] += a
    t = F(0)
    for (e, row, b), yi in zip(d.rows, y):
        yq = F(yi)
        t += yq * b
        for j, a in row:
            r[j] -= yq * a
    return t + sum(max(rj * l, rj * u) for rj, l, u in zip(r, d.lo, d.hi))


def exact_opt(d, obj):
    """Exact max of obj·x by the phase-1 simplex (box as rows); None if infeasible."""
    rows = [("eq" if e else "le", dict(_acc(r)), b) for e, r, b in d.rows]
    for j in range(d.n):
        rows.append(("le", {j: F(1)}, d.hi[j]))
        rows.append(("le", {j: F(-1)}, -d.lo[j]))
    c = dict(_acc(obj))
    p = L.Problem(d.n, rows, ("le", c, F(10**9)))
    res, *_ = L.run_dual(p, c, lambda i: rows[i][2])
    if res[0] != "optimal":
        return None
    return res[2]


def _acc(entries):
    out = {}
    for j, a in entries:
        out[j] = out.get(j, F(0)) + a
    return {j: a for j, a in out.items() if a != 0}.items()


def small_mixed(rng, m, n):
    d = G.random_mixed(m, n, 2, rng.randrange(10**6))
    return d


class TestFloat(unittest.TestCase):
    def test_roundtrip(self):
        d = G.random_mixed(7, 5, 2, 3)
        self.assertEqual(L.data_text(L.parse_data(L.data_text(d))), L.data_text(d))

    def test_small_packing(self):
        d = G.random_lp(4, 5, 2, 1)
        st, y, v = L.float_certificate(d, "le", "simplex")
        self.assertEqual(st, "bound")
        self.assertTrue(F(275) <= v <= F(275) + F(1, 10**6))
        self.assertEqual(y[0], 0.75)

    def test_random_bounds(self):
        rng = random.Random(7)
        for _ in range(40):
            m, n = rng.randint(1, 7), rng.randint(1, 5)
            d = small_mixed(rng, m, n)
            for sense in ("le", "ge"):
                obj = d.obj if sense == "le" else [(j, -a) for j, a in d.obj]
                opt = exact_opt(d, obj)
                self.assertIsNotNone(opt)  # random_mixed is feasible by construction
                st, y, v = L.float_certificate(d, sense, "simplex")
                ex = exact_ns(d, y, obj)
                fl = L.ns_bound(d, y, obj)
                self.assertGreaterEqual(F(fl), ex)           # outward rounding is outward
                w = v if sense == "le" else -v
                self.assertGreaterEqual(w, ex)
                self.assertGreaterEqual(ex, opt)             # weak duality
                self.assertLessEqual(w - opt, F(1, 10**6) * (1 + abs(opt)))   # and tight

    def test_random_infeasible(self):
        rng = random.Random(11)
        for _ in range(20):
            m, n = rng.randint(1, 7), rng.randint(1, 5)
            d = small_mixed(rng, m, n)
            opt = exact_opt(d, d.obj)
            d.rows.append((False, [(j, -a) for j, a in d.obj], -(opt + 1)))
            st, y, v = L.float_certificate(d, "inf", "simplex")
            self.assertEqual(st, "infeasible")
            self.assertLess(exact_ns(d, y, []), 0)

    def test_feasible_has_no_farkas(self):
        d = G.random_mixed(5, 4, 2, 5)
        with self.assertRaises(L.NoCertificate):
            L.float_certificate(d, "inf", "simplex")

    @unittest.skipUnless(HAVE_SCIPY, "scipy not installed")
    def test_highs_agrees(self):
        for seed in range(5):
            d = G.random_mixed(30, 20, 3, seed)
            for sense in ("le", "ge"):
                _, _, v1 = L.float_certificate(d, sense, "simplex")
                _, _, v2 = L.float_certificate(d, sense, "highs")
                self.assertLess(abs(float(v1 - v2)), 1e-6 * (1 + abs(float(v1))))
            dd = G.random_mixed(30, 20, 3, seed)
            _, _, v = L.float_certificate(dd, "le", "highs")
            dd.rows.append((False, [(j, -a) for j, a in dd.obj], -(v.__ceil__() + 1)))
            st, y, _ = L.float_certificate(dd, "inf", "highs")
            self.assertEqual(st, "infeasible")
            self.assertLess(exact_ns(dd, y, []), 0)


if __name__ == "__main__":
    unittest.main()
