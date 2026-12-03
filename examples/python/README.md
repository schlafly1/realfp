# Python examples

Each script searches for something in Python and has Lean check it. They need a Lean project
that depends on realfp (`realfp.init("myproject")` creates one; see [docs/PYTHON.md](../../docs/PYTHON.md))
and `REALFP_PROJECT=/path/to/myproject` (or run them from inside it). To use this checkout's own
`RealFPMathlib` directory: `export REALFP_PROJECT=$PWD/RealFPMathlib`.

    pip install -e python[test,mpmath]
    python examples/python/01_bounds.py

| script | what it shows |
|---|---|
| `01_bounds.py` | `bound`, `prove`, `minimize`, a refused (false) claim, the Python pre-check |
| `02_linear_algebra.py` | `solve` (certificate from numpy), `eigenvalues`, `pos_def`, `singular_values`, `least_squares`, `stability` |
| `03_sos.py` | polynomial inequalities with an SOS certificate (needs scipy, cvxpy, clarabel) |
| `04_sums_integrals.py` | `finite_sum` and `integral` |
| `05_check_file.py` | judge an existing `.lean` file: axioms of every theorem |
| `06_finite_sums.py` | `finite_sum`: harmonic, Basel partial sum with a tail bound, 10^5-term native sum |
| `07_eventual_bounds.py` | `eventually` / `least_cutoff`: n³ ≤ 2ⁿ, log x ≤ √x, least cut-off, a refused false claim |
| `08_roots_and_128bit.py` | `root` / `root_system` (search in Python, Lean proves a box of width 1e-19 to 1e-28 on the 128-bit path), `no_root`, `precision=128` bounds, 25-digit `minimize` |

Every script prints `r.proved`, the trust level (`kernel`: standard axioms only; `native`: also the
`native_decide` axiom, which trusts the Lean compiler) and the axioms Lean reported.
