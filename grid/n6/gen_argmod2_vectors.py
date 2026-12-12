#!/usr/bin/env python3
"""Inputs for the argMod2 cross-check (DRAFT 2, issue E4): writes 'ylo yhi xlo xhi' bit lines.
Lean adds the expected results (grid/n6/GenArgMod2.lean, run with 'lake lean'), giving
grid/n6/argmod2_vectors.txt; RealFPGridN6Tests/ArgMod2Vec.lean and grid/n6/test_argmod2.sh check it."""
import math, random, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from n6ref import bits

def main(out, n=3000, seed=20261213):
    rng = random.Random(seed); L = []
    sp = [0.0, -0.0, 5e-324, -5e-324, 1e-300, -1e-300, 1.0, -1.0, 1e300, -1e300, math.inf, -math.inf, math.nan]
    def iv(c, w): lo, hi = c - w, c + w; return (lo, hi)
    for k in range(n):
        u = rng.random()
        if u < 0.45: y = iv(rng.uniform(-2, 2), abs(rng.gauss(0, 0.05))); x = iv(rng.uniform(-2, 2), abs(rng.gauss(0, 0.05)))
        elif u < 0.65:  # near the axes
            y = iv(rng.choice([-1, 1]) * abs(rng.gauss(0, 1e-3)), abs(rng.gauss(0, 1e-3))); x = iv(rng.uniform(-1, 1), abs(rng.gauss(0, 1e-3)))
            if rng.random() < 0.5: x, y = y, x
        elif u < 0.8:  # tiny / huge magnitudes
            s = 10.0 ** rng.uniform(-300, 300); y = iv(rng.uniform(-1, 1) * s, rng.random() * s * 0.1); x = iv(rng.uniform(-1, 1) * s, rng.random() * s * 0.1)
        else:  # special endpoints
            a, b, c, d = (rng.choice(sp) for _ in range(4)); y = (min(a, b), max(a, b)) if not (math.isnan(a) or math.isnan(b)) else (a, b)
            x = (min(c, d), max(c, d)) if not (math.isnan(c) or math.isnan(d)) else (c, d)
        L.append('%s %s %s %s' % (bits(y[0]), bits(y[1]), bits(x[0]), bits(x[1])))
    open(out, 'w').write('\n'.join(L) + '\n'); print(out, len(L))

if __name__ == '__main__': main(sys.argv[1])
