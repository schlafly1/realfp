"""Roots and the 128-bit path.

Python (mpmath) *searches* for a root and picks a tiny decimal box; Lean's `root_unique` /
`root_exists` tactics prove that the box contains exactly one root (or at least one).  Boxes
narrower than about 1e-15 need `precision=128` (128-bit dyadic endpoints, about 38 digits), which
`digits > 12` selects automatically.  Needs realfp from `main` (not v0.1.1): `init(rev="main")`.
"""
import time

import realfp
from _common import project, show

project()


def timed(title, call):
    t = time.time()
    r = call()
    show(title, r)
    print(f"    box: {r.extra['box']}" if "box" in r.extra else "", f"({time.time() - t:.1f} s)")
    return r


# One variable, an explicit interval (binary64 endpoints): sqrt 2 is the only root in [1, 2].
timed("x**2 = 2 has exactly one root in [1, 2]", lambda: realfp.root("x**2 - 2", (1, 2)))

# 25 digits: the search finds the root, Lean proves it in a box of width 1e-25 (128-bit path).
timed("sqrt 2 to 25 digits", lambda: realfp.root("x**2 - 2", (1, 2), digits=25))
timed("the Dottie number cos x = x to 19 digits", lambda: realfp.root("cos(x) == x", (0, 1), digits=19))
timed("exp x = 3 has a root (existence only)", lambda: realfp.root("exp(x) == 3", (0, 2), unique=False, digits=22))

# "Exactly one" is checked, not assumed: x**2 = 1/4 has two roots in [-1, 1].
show("two roots, so not 'exactly one'", realfp.root("x**2 - 1/4", (-1, 1)))

# A system (Krawczyk): the circle x^2 + y^2 = 4 meets the hyperbola x y = 1 once in this box.
timed("circle and hyperbola, 28 digits",
      lambda: realfp.root_system(["x**2 + y**2 == 4", "x*y == 1"],
                                 {"x": (1, 2), "y": (0.2, 1)}, digits=28))

# No root at all: exp x != 2 x on [0, 1]; and a margin of 5e-30 that needs 128 bits.
show("exp(x) != 2 x on [0, 1]", realfp.no_root("exp(x) - 2*x", {"x": (0, 1)}))
show("sin x != 0 just below pi (precision 128)",
     realfp.no_root("sin(x)", {"x": ("3.1415926535897932384626433833", "3.1415926535897932384626433834")},
                    precision=128))

# Any bound can use the 128-bit path.  Decimal literals are exact: 1.4142135623730950488 is kept
# to all its digits (a Python float would round it to 17).
show("1.4142135623730950488 <= sqrt 2 <= 1.4142135623730950489 (precision 128)",
     realfp.bound("sqrt(2)", lo="1.4142135623730950488", hi="1.4142135623730950489",
                  domain={"x": (0, 1)}, precision=128))

# minimize / maximize: a 128-bit estimate, then proved outward-rounded bounds to 25 digits.
e = realfp.minimize("x**4 - x", {"x": (0, 1)}, digits=25, precision=128)
print("--- min of x**4 - x on [0, 1]\n" + str(e), "\n    proved:", e.proved)
