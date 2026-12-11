#!/usr/bin/env python3
"""Widen LP data into interval data (`IntLP`, docs/LP.md "Interval data").

Every non-integer row coefficient and right-hand side q of a `realfp-lp-data 1` file becomes
the interval token [q - eps|q|, q + eps|q|] (integers stay points; box and obj lines are
copied). Used to test that one certificate covers all real LPs near the decimal data:

    python3 lp/widen_lp.py data.lp --rel 1e-12 -o data_iv.lp
"""
from __future__ import annotations

import argparse
import sys
from fractions import Fraction as F


def fmt(q: F) -> str:
    return str(q.numerator) if q.denominator == 1 else f"{q.numerator}/{q.denominator}"


def widen_tok(w: str, rel: F) -> str:
    if w.startswith("["):
        return w
    q = F(w)
    if q.denominator == 1:
        return w
    d = abs(q) * rel
    return f"[{fmt(q - d)},{fmt(q + d)}]"


def widen(txt: str, rel: F) -> str:
    out = []
    for line in txt.splitlines():
        ws = line.split()
        if ws and ws[0] == "row":
            es = []
            for e in ws[3:]:
                j, a = e.split(":", 1)
                es.append(f"{j}:{widen_tok(a, rel)}")
            line = " ".join(["row", ws[1], widen_tok(ws[2], rel)] + es)
        out.append(line)
    return "\n".join(out) + "\n"


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("data")
    ap.add_argument("--rel", default="1e-12", help="relative half-width (default 1e-12)")
    ap.add_argument("-o", "--output")
    a = ap.parse_args(argv)
    txt = sys.stdin.read() if a.data == "-" else open(a.data).read()
    res = widen(txt, F(a.rel))
    if a.output:
        open(a.output, "w").write(res)
    else:
        sys.stdout.write(res)
    return 0


if __name__ == "__main__":
    sys.exit(main())
