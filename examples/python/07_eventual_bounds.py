"""Eventual bounds with `eventually_bound`: a claim for all large n : ℕ or x : ℝ.

`least_cutoff` wraps `#realfp_eventually` and parses the least certified N for
display only; call `eventually(..., cutoff=N)` for a judged proof.
"""
import realfp
from _common import project, show

project()

# n^3 <= 2^n for every natural n >= 10 (the least such cut-off)
r = realfp.eventually("n**3 <= 2**n", cutoff=10)
show("n**3 <= 2**n for n >= 10", r)

# log x <= sqrt(x) for every real x >= 1
show("log(x) <= sqrt(x) for x >= 1",
     realfp.eventually("log(x) <= sqrt(x)", cutoff=1))

# Display only: the least certified N, and evidence that n = 9 fails
c = realfp.least_cutoff("n**3 <= 2**n")
print("--- least cut-off for n**3 <= 2**n")
print(c)
print("    parsed N =", c.cutoff, " evidence:", c.evidence)

# A false cut-off is refused (n = 1 is too small)
show("false claim: n**3 <= 2**n for n >= 1",
     realfp.eventually("n**3 <= 2**n", cutoff=1))
