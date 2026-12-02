"""Bounds on functions over a box: Lean's `realfp` tactic proves them (kernel-checked)."""
import realfp
from _common import project, show

project()

# A true claim: proved, standard axioms only.
show("exp(x) <= 1 + x + x^2 on [0, 1]",
     realfp.bound("exp(x)", lo="1 + x", hi="1 + x + x**2", domain={"x": (0, 1)}))

# Several variables, the six-hump camel function: estimate the minimum (untrusted), then PROVE
# a rounded-outward lower bound and an upper bound (witness) with Lean.
camel = "4*x**2 - 2.1*x**4 + x**6/3 + x*y - 4*y**2 + 4*y**4"
e = realfp.minimize(camel, {"x": (-2, 2), "y": (-1, 1)}, digits=5)
print("--- six-hump camel:", e)

# A false claim is rejected by Lean (nothing is "proved" because Python believes it).
r = realfp.bound("sin(x)", hi="x - 1/1000", domain={"x": (0, 1)})
show("false claim", r)

# The Python pre-check evaluates at sample points and can only REFUSE; it is not a proof.
r = realfp.bound("exp(x)", hi="1 + x", domain={"x": (0, 1)}, precheck=True)
print("--- pre-check:", r.reason)
