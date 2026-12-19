"""Sparse certificate lines `ys idx:hex ...` (docs/LP.md, "Sparse certificates").

Run: python3 -m unittest discover -s lp/tests   (from the repo root)"""
import math
import os
import struct
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))
import realfp_lp as L  # noqa: E402

DATA = os.path.join(os.path.dirname(__file__), "..", "..", "RealFPMathlib", "RealFPMathlib",
                    "Examples", "lpdata", "infeas60.lp")


def bits(v):
    return struct.pack(">d", v)


class TestSparse(unittest.TestCase):
    def setUp(self):
        self.d = L.read_data(DATA)
        self.y = list(L.certify_inf(self.d)[0])
        self.m = len(self.d.rows)

    def roundtrip(self, y):
        with tempfile.TemporaryDirectory() as td:
            dense = os.path.join(td, "dense.certs")
            sparse = os.path.join(td, "sparse.certs")
            L.write_certs(dense, [y])
            L.write_certs(sparse, [y], sparse=True)
            yd, ys = L.read_certs(dense)[0], L.read_certs(sparse)[0]
            txt = open(sparse).read()
        pad = lambda v: v + [0.0] * (self.m - len(v))
        self.assertEqual([bits(t) for t in pad(yd)], [bits(t) for t in pad(ys)])
        self.assertEqual(L.check_inf(self.d, pad(yd)), L.check_inf(self.d, pad(ys)))
        return txt, ys

    def test_sparse_equals_dense(self):
        txt, ys = self.roundtrip(self.y)
        self.assertIn("\nys ", txt)
        self.assertNotIn("\ny ", txt)
        self.assertLess(len(txt), len(L.cert_text_inf(self.y)))
        self.assertLess(L.check_inf(self.d, ys + [0.0] * (self.m - len(ys))), 0)

    def test_trailing_zeros(self):
        y = list(self.y)
        last = max(i for i, t in enumerate(y) if t != 0.0)
        self.assertGreater(last, 0)
        y[last] = 0.0                      # a trailing zero (after the last nonzero entry)
        _, ys = self.roundtrip(y)
        prev = max([i for i, t in enumerate(y) if t != 0.0], default=-1)
        self.assertEqual(len(ys), prev + 1)
        self.assertLess(len(ys), self.m)

    def test_all_zero(self):
        txt, ys = self.roundtrip([0.0] * self.m)
        self.assertIn("\nys\n", txt)
        self.assertEqual(ys, [])

    def test_negative_zero_kept(self):
        y = list(self.y)
        k = next(i for i, t in enumerate(y) if t == 0.0)
        y[k] = -0.0
        txt, ys = self.roundtrip(y)
        self.assertIn(f"{k}:8000000000000000", txt)
        self.assertEqual(bits(ys[k]), bits(-0.0))

    def test_parse_errors(self):
        for bad in (["1:3ff0000000000000", "1:3ff0000000000000"],
                    ["2:3ff0000000000000", "1:3ff0000000000000"],
                    ["1:xyz"], ["a:3ff0000000000000"], ["3ff0000000000000"]):
            with self.assertRaises(ValueError):
                L.parse_sparse_line(bad)

    def test_batch_cli_sparse(self):
        with tempfile.TemporaryDirectory() as td:
            c = os.path.join(td, "out.certs")
            self.assertEqual(L.main(["--batch", "--sparse", DATA, "-o", c]), 0)
            self.assertIn("\nys", open(c).read())
            ys = L.read_certs(c)
            self.assertEqual(len(ys), 1)
            ys = [v + [0.0] * (self.m - len(v)) for v in ys]
            self.assertLess(L.check_inf(self.d, ys[0]), 0)
            # --duals reads sparse lines too
            c2 = os.path.join(td, "out2.certs")
            self.assertEqual(L.main(["--batch", DATA, "--duals", c, "-o", c2]), 0)


if __name__ == "__main__":
    unittest.main()
