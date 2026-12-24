# realfp (Python)

Do the search in Python, let **Lean check it**. A pure-Python (numpy; optional scipy, cvxpy, mpmath,
sympy) front end for the [realfp](https://github.com/schlafly1/realfp) Lean 4 interval library.

**Current release: 0.3.0** (tag `v0.3.0`). It reaches PyPI when the v0.3.0 GitHub Release is published;
until then PyPI still has 0.2.0, and 0.3.0 installs from the tag:

```bash
pip install realfp                       # PyPI
pip install "git+https://github.com/schlafly1/realfp.git@v0.3.0#subdirectory=python"   # the v0.3.0 tag
```

For unreleased changes on `main`, install from a GitHub checkout:

```bash
git clone https://github.com/schlafly1/realfp.git
cd realfp
pip install "./python[mpmath]"             # numpy; add ,scipy or "./python[sos]" for SOS, "./python[lp]" / "./python[sdp]" for LP / SDP
python -c "import realfp; realfp.init('myproject')"
cd myproject && lake update && lake exe cache get
```

Or install the Python side directly from GitHub (you still need [elan](https://github.com/leanprover/elan)
and a Lean project from `realfp.init`):

```bash
pip install "git+https://github.com/schlafly1/realfp.git#subdirectory=python"


# or pin the release tag:
pip install "git+https://github.com/schlafly1/realfp.git@v0.3.0#subdirectory=python"
```

### Interval arithmetic in Python (since v0.3.0)

`realfp.Interval64` is binary64 interval arithmetic with the same directed kernels as Lean's
backend (no Lean needed), plus buffer-protocol batch functions (numpy optional). On `main` it also
has trig/arc functions and `hypot`, exact export helpers, the centered (mean-value) form, 2D/3D
geometry distance and intersection kernels, and 2x2 / 3x3 interval linear solves:

```python
from realfp import Interval64 as I
I("0.1") + I(1.0, 2.0)                 # outward rounded; "0.1" means exactly 1/10
I(1.0, 2.0) / I(0.0, 4.0)              # Interval64(0.25, inf)
realfp.batch_mul(a_lo, a_hi, b_lo, b_hi)
realfp.backend()                       # "rn+err", "avx512", "ctypes:...", or "python"
```

A source install builds the optional C extension when a C compiler is available; otherwise an
exact pure-Python fallback is used. See [docs/PYTHON_INTERVAL64.md](../docs/PYTHON_INTERVAL64.md).

Python is untrusted: it finds an approximate inverse, eigenvectors, an SOS Gram matrix or a rounded
bound and writes a Lean file; Lean's proved checkers decide. `Result.proved` is true only if Lean
exited 0, the declarations compiled and `#print axioms` shows only `propext`, `Classical.choice`,
`Quot.sound` (plus the `native_decide` axiom if native mode was used; then `Result.trust == "native"`).

```python
import realfp
realfp.set_default_project(realfp.Project("myproject"))

realfp.bound("exp(x)", hi="1 + x + x**2", domain={"x": (0, 1)})   # Lean's `realfp` tactic
realfp.solve([[4, 1], [2, 3]], [1, 2])               # numpy certificate, Lean's linCheck
realfp.eigenvalues(A, pd=True)                       # eigCheck + positive definiteness
realfp.prove_sos("2*x*y <= x**2 + y**2")             # cvxpy SDP, exact rational certificate, kernel check
realfp.LP(c, A_ub, b_ub, bounds=(0, 10)).prove()     # LP bound from binary64 duals (HiGHS), Lean checks it
realfp.SDP.maxcut(5, edges).prove()                  # SDP bound by weak duality (cvxpy + Clarabel), Lean checks it
realfp.prove_linear("3*x + 5*y <= 36", ["x <= 4", "2*y <= 12", "3*x + 2*y <= 18"])   # exact LP duality
realfp.finite_sum("1/i**2", "i", 1, 100, lo="pi**2/6 - 1/100")
realfp.eventually("n**3 <= 2**n", cutoff=10)
realfp.root("cos(x) == x", (0, 1), digits=19)         # mpmath finds it, Lean proves exactly one root in a 1e-19 box
realfp.root_system(["x**2 + y**2 == 4", "x*y == 1"], {"x": (1, 2), "y": (0.2, 1)}, digits=28)
realfp.bound("sqrt(2)", lo="1.4142135623730950488", hi="1.4142135623730950489",
             domain={"x": (0, 1)}, precision=128)     # 128-bit interval path (about 38 digits)
```

```bash
python -m realfp check Foo.lean          # judge any Lean file (axioms of every theorem)
python -m realfp check --replay Foo.lean # stronger: replay the .olean with leanchecker (see docs/PYTHON.md)
python -m realfp bound "exp(x)" --hi "1 + x + x**2" --var x=0:1
python -m realfp eventually "n**3 <= 2**n" --cutoff 10
python -m realfp lp problem.lp --lean                # LP / SDP: search, re-check in Python, print the Lean theorem
python -m realfp sdp problem.sdp --exact --prove
python -m realfp root "cos(x) == x" --in=0:1 --digits 19      # 128-bit path chosen for digits > 12
python -m realfp bound "sqrt(2)" --lo 1.4142135623730950488 --var x=0:1 --precision 128
```

You need `lake` ([elan](https://github.com/leanprover/elan)) and Lean 4.37 / Mathlib (a project from `realfp.init`).
Full documentation: [docs/PYTHON.md](../docs/PYTHON.md) (Quickstart, what `proved` means, finite sums, eventual bounds, roots and the 128-bit path).
Examples: [examples/python](../examples/python). A future PyPI release: [docs/PYPI.md](../docs/PYPI.md).
Tests: `python -m pip install -e ".[test,mpmath,scipy]" && python -m pytest` (the Lean tests are skipped without a runnable `lake`). CI: `.github/workflows/python.yml` (Linux offline + Lean tests, Windows offline + doctor).
On native Windows with Smart App Control, use `python -m pip`, `python -m pytest` and `python -m realfp`: venv `Scripts\\*.exe` entry points are unsigned and may be blocked. The pinned Lean v4.36.0 toolchain may also be blocked; WSL is the fast path. See [docs/PYTHON.md](../docs/PYTHON.md#windows-and-the-pure-lean-backend).
Status: 0.1.x alpha, not on PyPI.
