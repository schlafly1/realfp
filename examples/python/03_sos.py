"""Sum-of-squares certificates: the SDP is solved in Python (cvxpy), Lean checks an exact rational
identity with `decide +kernel`.  Needs scipy, cvxpy, clarabel (see docs/SOS.md) and the realfp
checkout's sos/realfp_sos.py (found via the project or $REALFP_REPO / $REALFP_SOS)."""
import realfp
from _common import project

project()
for goal, hyps in [
    ("2*x*y <= x**2 + y**2", []),
    ("x**4*y**2 + x**2*y**4 - 3*x**2*y**2 + 1 >= 0", []),         # Motzkin: not an SOS, multiplier found
    ("3*x*y*z <= x**3 + y**3 + z**3", ["x >= 0", "y >= 0", "z >= 0"]),
]:
    r = realfp.prove_sos(goal, hyps, name="demo")
    print(f"{goal}  given {hyps}\n  -> {r.summary()}")
    print("  certificate:", r.extra.get("certificate", "").splitlines()[:3], "...")
