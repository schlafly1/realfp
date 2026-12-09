"""Randomized tests of the exact simplex and certificates (standard library only).

Run: python3 -m unittest discover -s lp/tests   (from the repo root)"""
import os
import random
import sys
import unittest
from fractions import Fraction as F

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))
import realfp_lp as L  # noqa: E402

HERE = os.path.dirname(__file__)


def read(path):
    with open(path) as f:
        return f.read()


def rand_problem(rng, m, n, box=10, kinds=("le",)):
    rows = []
    for _ in range(m):
        a = {j: F(rng.randint(-5, 5)) for j in range(n)}
        a = {j: c for j, c in a.items() if c != 0}
        rows.append((rng.choice(kinds), a, F(rng.randint(-3, 20))))
    for j in range(n):  # |x_j| <= box keeps the LP bounded
        rows.append(("le", {j: F(1)}, F(box)))
        rows.append(("le", {j: F(-1)}, F(box)))
    c = {j: F(rng.randint(-5, 5)) for j in range(n)}
    return rows, {j: v for j, v in c.items() if v != 0}


def optimum(rows, c, n):
    p = L.Problem(n, rows, ("le", c, F(10**9)))
    res, *_ = L.run_dual(p, c, lambda i: rows[i][2])
    return res


class TestFiles(unittest.TestCase):
    def test_problem_files(self):
        for f in sorted(os.listdir(HERE)):
            path = os.path.join(HERE, f)
            if f.endswith(".problem"):
                p = L.parse_problem(read(path))
                self.assertTrue(L.check(p, L.find_certificate(p)), f)
            elif f.endswith(".fail"):
                p = L.parse_problem(read(path))
                with self.assertRaises(L.NoCertificate):
                    L.find_certificate(p)


class TestRandom(unittest.TestCase):
    def test_tight_bounds(self):
        rng = random.Random(1)
        n_feasible = 0
        for _ in range(150):
            m, n = rng.randint(1, 6), rng.randint(1, 4)
            rows, c = rand_problem(rng, m, n, kinds=("le", "le", "eq"))
            res = optimum(rows, c, n)
            if res[0] != "optimal":
                # infeasible rows: every goal must get a Farkas certificate
                p = L.Problem(n, rows, ("le", c, F(-10**6)))
                self.assertTrue(L.check(p, L.find_certificate(p)))
                continue
            n_feasible += 1
            s = res[2]
            p = L.Problem(n, rows, ("le", c, s))
            self.assertTrue(L.check(p, L.find_certificate(p)))
            p = L.Problem(n, rows, ("le", c, s - F(1, 1000)))
            with self.assertRaises(L.NoCertificate) as e:
                L.find_certificate(p)
            self.assertIn("attained", str(e.exception))
            p = L.Problem(n, rows, ("lt", c, s + F(1, 1000)))
            self.assertTrue(L.check(p, L.find_certificate(p)))
        self.assertGreater(n_feasible, 50)

    def test_strict_rows(self):
        rng = random.Random(2)
        for _ in range(100):
            m, n = rng.randint(1, 5), rng.randint(1, 3)
            rows, c = rand_problem(rng, m, n, kinds=("le", "lt"))
            res = optimum(rows, c, n)
            if res[0] != "optimal":
                continue
            s = res[2]
            p = L.Problem(n, rows, ("lt", c, s))
            try:
                y = L.find_certificate(p)
                self.assertTrue(L.check(p, y))
            except L.NoCertificate:
                pass  # the sup s may be attained on the closed rows

    def test_checker_rejects(self):
        p = L.parse_problem(read(os.path.join(HERE, "box.problem")))
        self.assertTrue(L.check(p, [F(1, 2), 0, F(1, 2)]))
        self.assertFalse(L.check(p, [F(1, 2), 0, F(1, 3)]))
        self.assertFalse(L.check(p, [F(1), F(1), 0]))   # bound 5 > 9/2
        self.assertFalse(L.check(p, [F(-1, 2), 0, F(3, 4)]))  # sign

    def test_50x50(self):
        rng = random.Random(3)
        n = 50
        rows, c = rand_problem(rng, 50, n)
        res = optimum(rows, c, n)
        self.assertEqual(res[0], "optimal")
        p = L.Problem(n, rows, ("le", c, res[2]))
        self.assertTrue(L.check(p, L.find_certificate(p)))


if __name__ == "__main__":
    unittest.main()
