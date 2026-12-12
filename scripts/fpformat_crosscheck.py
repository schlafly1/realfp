#!/usr/bin/env python3
"""Cross-check Lean's double output formats (`Interval64/FloatFormat.lean`) against Python.

Generates random doubles (random bit patterns, plus random "nice" decimals and edge cases), prints
them with Lean (`lake env lean` on a generated file) and compares every line with
`python/src/realfp/fpformat.py` and with Python itself (`float.hex`, `repr`, `float()`,
`float.fromhex`, `decimal.Decimal`).

    python3 scripts/fpformat_crosscheck.py [N] [--seed S]      # from the repo root; N defaults to 3000
"""

from __future__ import annotations

import argparse
import os
import random
import struct
import subprocess
import sys
import tempfile
from decimal import Decimal
from fractions import Fraction

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "python", "src"))
from realfp import fpformat as F  # noqa: E402


def f2b(x: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def b2f(b: int) -> float:
    return struct.unpack("<d", struct.pack("<Q", b))[0]


def sample(n: int, seed: int) -> list[int]:
    rng = random.Random(seed)
    out = [0, 1, 2, 0xFFFFFFFFFFFFF, 0x10000000000000, 0x7FEFFFFFFFFFFFFF, 0x7FF0000000000000,
           0x7FF8000000000000, 0x8000000000000000, 0xFFF0000000000000, f2b(0.1), f2b(1e23),
           f2b(5e-324), f2b(1.0), f2b(1.25), f2b(100.0), f2b(0.1 + 0.2), f2b(9007199254740993.0)]
    out += [f2b(2.0 ** k) for k in range(-1074, 1024, 7)]
    while len(out) < n:
        r = rng.random()
        if r < 0.6:
            out.append(rng.getrandbits(64))
        elif r < 0.8:  # short decimals: 1-6 digits, random exponent
            d = rng.randint(1, 999999)
            e = rng.randint(-30, 30)
            out.append(f2b(float(f"{d}e{e}")))
        else:  # small integers and halves
            out.append(f2b(rng.randint(-10**6, 10**6) / rng.choice([1, 2, 4, 8, 10, 100])))
    return out[:n]


LEAN = r'''import Interval64.FloatFormat
open Interval64
#eval show IO Unit from do
  let txt ← IO.FS.readFile "@PATH@"
  for ln in txt.splitOn "\n" do
    match ln.toNat? with
    | none => pure ()
    | some n =>
      let f := Float.ofBits (UInt64.ofNat n)
      let e17 := (exactDecimal? f).getD "none"
      let e800 := (exactDecimal? f 800).getD "none"
      IO.println s!"{n}|{hexOfFloat f}|{hexOfFloat f true}|{shortestOfFloat f}|{e17}|{decimalOfFloat f}|{e800}"
'''


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("n", nargs="?", type=int, default=3000)
    ap.add_argument("--seed", type=int, default=20261211)
    a = ap.parse_args()
    bits = sample(a.n, a.seed)
    with tempfile.TemporaryDirectory() as td:
        path = os.path.join(td, "FPFormatDump.lean")
        data = os.path.join(td, "bits.txt")
        with open(data, "w") as fh:
            fh.write("\n".join(str(b) for b in bits) + "\n")
        with open(path, "w") as fh:
            fh.write(LEAN.replace("@PATH@", data))
        res = subprocess.run(["lake", "env", "lean", path], cwd=ROOT, capture_output=True, text=True)
    if res.returncode != 0:
        print(res.stdout[-2000:], res.stderr[-2000:])
        return 2
    lines = [ln for ln in res.stdout.splitlines() if "|" in ln]
    bad = 0
    for ln in lines:
        b, hexc, hexp, sh, ex17, d17, ex800 = ln.split("|")
        x = b2f(int(b))
        nan = x != x
        exp = {
            "hexc": F.hex_of_float(x), "hexp": F.hex_of_float(x, pad=True), "shortest": F.shortest(x),
            "exact17": F.exact_decimal(x) or "none", "dec17": F.dec17(x),
            "exact800": F.exact_decimal(x, 800) or "none",
        }
        got = {"hexc": hexc, "hexp": hexp, "shortest": sh, "exact17": ex17, "dec17": d17, "exact800": ex800}
        errs = [k for k in exp if exp[k] != got[k]]
        # independent checks against Python itself
        if not nan:
            if f2b(F.parse_float(sh)) != f2b(x):
                errs.append("shortest-readback")
            if f2b(float.fromhex(hexc)) != f2b(x) or f2b(float.fromhex(hexp)) != f2b(x):
                errs.append("hex-readback")
            if hexp != x.hex() and x == x and abs(x) != float("inf"):
                errs.append("python-float.hex")
            if f2b(float(d17)) != f2b(x):
                errs.append("dec17-readback")
            if abs(x) != float("inf") and ex800 != "none" and Fraction(Decimal(ex800)) != Fraction(x):
                errs.append("exact-value")
            if abs(x) != float("inf") and x != 0:
                py = Decimal(repr(x))
                if Fraction(Decimal(sh)) != Fraction(py):
                    errs.append("repr-value")
        if errs:
            bad += 1
            if bad <= 20:
                print("MISMATCH", hex(int(b)), repr(x), errs, {k: (got[k], exp[k]) for k in errs if k in exp})
    print(f"{len(lines)} doubles checked, {bad} mismatches")
    return 0 if bad == 0 and len(lines) == len(bits) else 1


if __name__ == "__main__":
    sys.exit(main())
