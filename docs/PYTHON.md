# Python package (`realfp` on Python)

> **Two Python interfaces.** realfp has **two** Python interfaces:
>
> 1. **Standalone interval arithmetic, no Lean needed:** `realfp.Interval64` and the
>    `realfp.batch_*` functions compute binary64 intervals with outward directed rounding
>    directly in Python (optional C extension, ctypes and pure-Python fallbacks). On `main` it also
>    includes trig/arc functions (`sin`, `cos`, `acos`, `atan2`), `hypot`, exact rational / scaled-integer
>    export, the centered (mean-value) form, 2D/3D geometry distance and intersection kernels
>    (point-segment, point-triangle and segment-segment distances; segment/ray-triangle,
>    triangle-triangle and 2D segment-segment intersection), and 2x2 / 3x3 interval linear solves.
>    It is documented in [PYTHON_INTERVAL64.md](PYTHON_INTERVAL64.md) (since v0.3.0).
> 2. **Lean proof helper:** the package documented on this page lets Python (numpy, cvxpy, …) search for a
>    certificate and has **Lean check it**; a result counts as proved only when Lean accepts it.

A pure-Python package (numpy only; scipy, cvxpy, mpmath, sympy optional) that lets you do the
*search* in Python and have **Lean check it**. It lives in [`python/`](../python/).
**The current release is 0.3.2** (tag `v0.3.2`); it is on PyPI once the v0.3.2 GitHub Release has
been published (`pip install realfp`; until then PyPI still has 0.3.1, and 0.3.2 installs from the
tag or a checkout, see the Quickstart). The `main`
branch of the repository may be ahead of the release; install from GitHub or a checkout
(Quickstart below) for unreleased changes. See [PYPI.md](PYPI.md) for how releases are made.

## Quickstart

You need [elan](https://github.com/leanprover/elan) (`lake` on `PATH`) and Python 3.9+.

```bash
git clone https://github.com/schlafly1/realfp.git
cd realfp
pip install "./python[mpmath]"          # numpy; add ,scipy or use "./python[sos]" for SOS, "./python[lp]" / "./python[sdp]" for LP / SDP
python -c "import realfp; realfp.init('myproject')"
cd myproject && lake update && lake exe cache get
```

`realfp.init` writes a Lean 4.37 project that depends on realfp v0.3.2. `lake update` fetches
Mathlib; `lake exe cache get` downloads the prebuilt oleans (several minutes the first time).

The default scaffold has everything this package wraps: `sum_bound`, `eventually_bound`, the
linear-algebra checks, `realfp_sos`, the roots and 128-bit tactics and the pure-Lean backend.
(Releases before v0.2.0 lack most of it; pass `rev="main"` or a commit to follow development, or use a
local checkout with `realfp_path=` (below).)
You can also install the Python side directly from GitHub, without a prior clone of the
repository (you still need elan, and you still run `realfp.init` to make a Lean project):

```bash
pip install "git+https://github.com/schlafly1/realfp.git#subdirectory=python"

# or pin the release:
pip install "git+https://github.com/schlafly1/realfp.git@v0.3.2#subdirectory=python"
```

Then, from the directory that contains `myproject` (or with `REALFP_PROJECT` set to it):

```python
import realfp
realfp.set_default_project(realfp.Project("myproject"))
r = realfp.bound("exp(x)", hi="1 + x + x**2", domain={"x": (0, 1)})
print(r.proved, r.trust)
# True kernel
print(r)
# PROVED (standard axioms only); 1 declaration(s), 4.5s
#   RealfpGen.bound.upper: axioms [propext, Classical.choice, Quot.sound]
```

`Result.proved` is True only when Lean accepted the file and `#print axioms` shows the
standard three axioms (`propext`, `Classical.choice`, `Quot.sound`). `trust == "native"`
means the proof also uses `native_decide` and trusts the Lean compiler; that is reported,
never hidden. The exact statement is in `r.statement` and `r.source`. More on the rule:
[Soundness](#soundness-what-proved-means).

A local checkout can be passed to `init` so the Lean project uses that tree instead of the
GitHub tag: `realfp.init("myproject", realfp_path="~/realfp")`.

Contents: [Soundness](#soundness-what-proved-means) · [Install](#install) · [Project](#projects-and-running-lean) ·
[API](#api) · [Finite sums](#finite-sums-finite_sums) · [Eventual bounds](#eventual-bounds-eventual_bounds) ·
[LP / SDP](#linear-and-semidefinite-programs-lp-sdp) · [Expressions](#expression-translator) · [Pre-checks](#python-pre-checks-not-proofs) ·
[CLI](#command-line) · [Windows](#windows-and-the-pure-lean-backend) · [Tests](#tests-and-verified-runs) ·
[Limits](#limits) · [Examples](#examples)

Interval arithmetic computed directly in Python, without Lean, is `realfp.Interval64`
([PYTHON_INTERVAL64.md](PYTHON_INTERVAL64.md); since v0.3.0).

## Soundness: what `proved` means

Python has **no trusted role**. It searches (an approximate inverse, eigenvectors, a Gram matrix, a
rounded bound) and writes a Lean file. Lean's checkers (`linCheck`, `eigCheck`,
the `realfp` / `sum_bound` / `integral_bound` / `eventually_bound` tactics) decide, and their soundness is the
theorems of this repository (`linCheck_sound`, `eigCheck_sound`, `realfp_sos`'s certificate check, …).

`Result.proved` is `True` only if **all** of these hold, computed from Lean's own output
(`lake lean file -- --json`) and nothing else:

1. Lean exited with status 0 and reported no error message for the file;
2. no `sorry` warning, and the source does not set a `debug.` option (such as `debug.skipKernelTC`);
3. every declaration the run was supposed to prove (the theorems the emitter wrote, or all
   top-level theorems/examples of a file you check) has a `#print axioms` line that **the runner
   itself appended after your source** (plain text that the checked file prints earlier is
   ignored; for files you did not write, see [Checking any Lean file](#checking-any-lean-file),
   since a file can also redefine `#print axioms` itself);
4. the axioms are among `propext`, `Classical.choice`, `Quot.sound`. In addition, **only when
   native mode is allowed** (`trust="native"`, or the emitter needs `native_decide`: linear
   algebra), the `native_decide` axiom (`<decl>._native.native_decide.ax_*`, `Lean.ofReduceBool`) is
   accepted and then `Result.trust == "native"`: the proof trusts the Lean compiler and the realfp
   kernels exactly as the examples in `RealFP.Examples` do. Any other axiom, including `sorryAx`
   and an `axiom` you declared, makes `proved` false.

Numbers Python parses back from Lean's output (`Result.enclosures`, the estimate of `minimize`) are
for display and for choosing the *claim*; the claim is then a Lean statement that is itself
checked. Python's own `precheck_*` functions can only *refuse* to run Lean; "no counterexample
found" is never evidence ([below](#python-pre-checks-not-proofs)).

The statement being proved is in the generated file (`Result.source`, `Result.statement`):
matrices are exact rationals (a Python `float` is converted to its exact binary value, a
`Fraction`/`int`/decimal string stays exact), certificates are IEEE bit patterns.
Read the Lean `theorem` to see exactly what was proved; the file is also kept under
`<project>/RealfpGen/`.

## Install

```bash
pip install ./python                 # from a checkout; numpy only
pip install "./python[mpmath,scipy]" # pre-checks, scipy
pip install "./python[sos]"          # scipy cvxpy clarabel sympy: the SOS search tool
pip install "./python[lp]"           # scipy (HiGHS) for large LPs; "[sdp]": cvxpy clarabel for SDP certificates
```

The current release is 0.3.2; from PyPI: `pip install realfp==0.3.2` (or `pip install "realfp[mpmath,scipy]==0.3.2"`)
once the v0.3.2 GitHub Release has been published, and before that from the tag
(`pip install "git+https://github.com/schlafly1/realfp.git@v0.3.2#subdirectory=python"`).
For unreleased changes, install from a checkout (`pip install ./python`) or from
GitHub (`pip install "git+https://github.com/schlafly1/realfp.git#subdirectory=python"`).
See [PYPI.md](PYPI.md) for how releases are made. You also need
[elan](https://github.com/leanprover/elan) (`lake` on `PATH`, or `$REALFP_LAKE`, or `~/.elan/bin`)
and a Lean project that depends on realfp (the [Quickstart](#quickstart) scaffolds one).

**Scaffold a project** (same toolchain and snippet as the README / GETTING_STARTED):

```python
realfp.init("myproject")                                   # realfp v0.3.2 from GitHub
realfp.init("myproject", realfp_path="~/realfp")           # a local checkout instead
```

`realfp init DIR` on the command line does the same. It writes `lean-toolchain`
(`leanprover/lean4:v4.37.1`), `lakefile.toml` (`realfp_mathlib` at the tag, which brings Mathlib
`v4.37.1`) and `RealfpGen/`; it never overwrites existing files. Then, once:

```bash
cd myproject && lake update && lake exe cache get      # `init(..., fetch=True)` runs these
```

## Projects and running Lean

```python
p = realfp.Project("myproject")        # or Project.find(), $REALFP_PROJECT, search upwards
p.info()                               # lake, toolchain, platform
r = p.check(lean_source, ["MyThm"])    # write + run + judge
r = p.check_file("Foo.lean", allow_native=False)    # every theorem/example of a file, file untouched
job = p.submit("Long", source, ["T"]); job.wait()   # background run, output in RealfpGen/Long.log
```

`Project` runs `lake lean <file> -- --json` with an argument list (no shell), so it behaves the same
on Linux, macOS, WSL and native Windows. (`lake lean`, not `lake env lean`: the latter does not load
any compiled realfp code in the C-backend build and `realfp` then cannot search; see
[REFERENCE.md](REFERENCE.md#build-and-run) for plain `lean`.) `Session` is an
alias. Generated files go to `<project>/RealfpGen/` (gitignore it). Set `Project(env={"IV64_BACKEND": "pure"})`
or the environment variable to force the pure-Lean backend.

## API

All functions take `project=` (default: `set_default_project` / `$REALFP_PROJECT` / search upwards)
and `timeout=`, and return a [`Result`](../python/src/realfp/result.py): `proved`, `reason`, `trust`
(`"kernel"`/`"native"`), `axioms`, `errors`, `enclosures`, `statement`, `source`, `seconds`, `stdout`.

### Bounds, minima, integrals ([REFERENCE](REFERENCE.md))

```python
realfp.bound("exp(x)", lo="1 + x", hi="1 + x + x**2", domain={"x": (0, 1)})
realfp.prove("sin(x) <= x + 1/1000", {"x": (0, 1)})                 # any single comparison
realfp.bound("x*y", hi=1, domain={"x": (0, 1), "y": (0, 1)}, trust="native", depth=30)
e = realfp.minimize("4*x**2 - 2.1*x**4 + x**6/3 + x*y - 4*y**2 + 4*y**4",
                    {"x": (-2, 2), "y": (-1, 1)}, digits=5)        # estimate (untrusted) + PROVED bounds
e.lower_claim, e.upper_claim, e.proved, e.proved_lower.axioms
realfp.integral("exp(-x**2)", 0, 1, lo=0.74, hi=0.75)               # integral_bound
```

`minimize` / `maximize` run Lean's untrusted `#realfp_min`, then prove `min ≥ lower` (a `realfp`
bound) and `min ≤ upper` (a witness point), with the estimate rounded outward to `digits`
decimals. Options (`trust`, `depth`, `maxBoxes`, `order`, `chunk`, `precision`, `deriv`) are
passed to the tactic.

`enclose_min` / `enclose_max` prove the two sides as **one** Mathlib theorem
`sInf (f '' box) ∈ Set.Icc lo hi` (any number of variables; `method="sos"` for polynomial inner
bounds); `MILP`, `QP` and `lyapunov` are described in [Optimization](Optimization.md).

### Roots, exclusion and the 128-bit path ([REFERENCE](REFERENCE.md#precision-128-precision--128))

Python searches (`mpmath`, untrusted) and writes the claim; Lean's `root_unique` / `root_exists`
tactics prove it. For one variable they use a certified sign change plus a strict sign of `f'`
(`∃!`); for a square system they use a Krawczyk test (128-bit interval arithmetic inside). A box
that misses the root, or that holds two roots when `unique=True`, is simply **not proved**.

```python
realfp.root("x**2 - 2", (1, 2))                        # ∃! x ∈ [1, 2], x² - 2 = 0   (binary64 endpoints)
r = realfp.root("cos(x) == x", (0, 1), digits=19)      # search, then prove a box of width 1e-19
r.extra["box_text"]                                    # [0.7390851332151606416, 0.7390851332151606417]
realfp.root("exp(x) == 3", (0, 2), unique=False, digits=22)    # existence only
realfp.root_system(["x**2 + y**2 == 4", "x*y == 1"], {"x": (1, 2), "y": (0.2, 1)}, digits=28)
realfp.no_root("exp(x) - 2*x", {"x": (0, 1)})          # ∀ x ∈ [0, 1], exp x - 2x ≠ 0
```

* `root(f, interval, var=None, unique=True, digits=None, precision=None, trust="kernel", **opts)`:
  `f` is `"x**2 - 2"` (meaning `= 0`) or `"lhs == rhs"`. Without `digits` the claim is about
  exactly `interval`. With `digits=d`, `interval` is where to look: `find_root` (mpmath, untrusted)
  returns a decimal box of width `10**-d` around a root, and *that box* is what Lean proves
  (`Result.extra["box"]` as exact `Fraction`s, `["box_text"]` as decimals).
* `root_system(equations, box, unique=True, digits=None, start=None, ...)`: as many equations as
  variables (`box = {"x": (lo, hi), ...}`); the unknowns are `p.1`, `p.2` (two variables) or `p 0`,
  `p 1`, ... (`Fin n → ℝ`), as in `Examples/Roots.lean`. `start={"x": 0.9, ...}` seeds the
  Newton search when `digits` is given (default: the box centre).
* `no_root(expr, domain, value=0, **opts)`: `∀ x ∈ box, expr ≠ value`.
* `find_root`, `find_root_system`: the search alone; they return boxes and prove nothing.

**128-bit path.** `precision=128` (an option of `bound`, `prove`, `minimize`, `maximize`,
`integral`, `pos_def`, `root`, `root_system`, `no_root`; CLI `--precision 128`) selects Lean's
128-bit dyadic intervals (about 38 digits; [REFERENCE](REFERENCE.md)). Binary64 endpoints cannot
certify a box narrower than about `1e-15`, so `root(..., digits=d)` and `root_system(..., digits=d)`
switch to 128 bits by themselves when `d > 12` (override with `precision=64`). Kernel mode is the
default; `trust="native"` is labelled `trust == "native"` as everywhere.

```python
realfp.bound("sqrt(2)", lo="1.4142135623730950488", hi="1.4142135623730950489",
             domain={"x": (0, 1)}, precision=128)       # out of reach at precision 64
realfp.no_root("sin(x)", {"x": ("3.1415926535897932384626433833", "3.1415926535897932384626433834")},
               precision=128)
e = realfp.minimize("x**4 - x", {"x": (0, 1)}, digits=25, precision=128)
```

With `precision=128`, `minimize` / `maximize` run `#realfp_min (precision := 128)` for the
estimate (36 digits, untrusted) and use `depth := 60` for the proofs unless you pass `depth=`
(a smooth minimum needs deep bisection for margins near `1e-25`).

**Decimal literals are exact.** `translate` reads `1.4142135623730950488` as that decimal, with all
its digits. (Earlier it went through a Python `float` and silently kept 17 digits, which is
harmless below 17 digits and wrong for 128-bit claims.) Strings are the safe way to pass
long decimals; a Python `float` argument is its exact binary value, as before.

`realfp.root` and the 128-bit options need realfp v0.1.1 or later; they work with the default
`realfp.init` scaffold (v0.3.2).

### Finite sums ([FINITE_SUMS](FINITE_SUMS.md))

`finite_sum` proves `lo <= ∑ expr <= hi` with Lean's `sum_bound`. `kind` is the index set:
`Icc` (default, inclusive), `Ico`, `Ioc`, `Ioo`, or `range` (`Finset.range stop`; `start` is
ignored). `block` is the leaf size of the pairwise summation tree (default 4). `trust="kernel"`
(default) uses `decide +kernel`; `trust="native"` uses compiled evaluation for large `N`.
`lo` / `hi` may be numbers or constant expressions such as `"pi**2/6 - 1/100"`.

```python
realfp.finite_sum("1/i**2", "i", 1, 100, lo="pi**2/6 - 1/100")      # Icc, kernel
realfp.finite_sum("1/(i+1)", "i", 0, 10**5, lo="12.0901", hi="12.0902",
                  kind="range", trust="native", block=4)
```

### Eventual bounds ([EVENTUAL_BOUNDS](EVENTUAL_BOUNDS.md))

`eventually` proves that a comparison holds for all sufficiently large `n : ℕ` or `x : ℝ`,
with Lean's `eventually_bound`. `kind` is `"nat"` (default when the variable is called
`n`, `i`, `k`, `m`) or `"real"` (default for `x`, `t`, `y`, `u`, `z`). With `cutoff=N` the
goal is `∀ n, N ≤ n → P` (or the real analogue). With `cutoff=None` the goal is
`∃ N, ∀ n ≥ N, P`, or `∀ᶠ n in Filter.atTop, P` if `form="atTop"`.
Tactic options: `strategy` (`poly`, `plain`, `log`, `exp`, `inv`, `all`), `points`,
`steps`, `budget`, `depth`, `order`, `tactic_timeout` (Lean's `(timeout := …)`). The
Python argument `timeout=` is the Lean *process* wall clock.

`least_cutoff` runs `#realfp_eventually` and parses the least certified `N` **for display
only** (the command produces no declaration that `#print axioms` can judge). Call
`eventually(..., cutoff=N)` for a `Result` under the usual `proved` rule. The command
accepts natural-number claims only.

```python
r = realfp.eventually("n**3 <= 2**n", cutoff=10)          # ∀ n : ℕ, 10 ≤ n → n^3 ≤ 2^n
r = realfp.eventually("log(x) <= sqrt(x)", cutoff=1)      # ∀ x : ℝ, 1 ≤ x → log x ≤ √x
r = realfp.eventually("100*n <= n**2")                    # ∃ N, ∀ n ≥ N, …
c = realfp.least_cutoff("n**3 <= 2**n")                   # display: c.cutoff == 10
r = realfp.eventually("n**3 <= 2**n", cutoff=c.cutoff)    # judged proof at that N
```

### Linear algebra ([LINALG](LINALG.md))

| function | search (numpy, untrusted) | Lean check | claim |
|---|---|---|---|
| `solve(A, b=None, bounds="auto", tol=None, digits=6)` | `R ≈ A⁻¹` (Newton–Schulz), `Xt` (2 refinements), radius `D` | `linCheck`, `certWithin`; theorems `lin_check`, `within_check`, `invertible`, `solution` | `A` invertible, every solution of `A X = B` in the bounds (`b=None`: bounds on `A⁻¹`) |
| `eigenvalues(A, pd=False, digits=6)` | `X` from `eigh`, certificate for `X C = A X` | `eigCheck`, `eigEnclOK`, `ivsWithin`; theorems `eig_check`, `ivs_check`, `range_check`, `eigenvalue_range`, `eigenvalue_intervals`, `posDef` | every real eigenvalue in the listed intervals (`A` symmetric rational); with `pd=True`, `Matrix.PosDef` |
| `pos_def(A)` | exact `LDLᵀ` pre-check | the `pos_def` tactic (exact rational congruence; **kernel**, no `native_decide`) | `A.PosDef` |
| `singular_values(A, upper=None, lower=None)` | numpy SVD → thresholds (first margin Lean accepts) | `svMaxLt` / `svMinGt` (Lean builds its certificate) | `‖A v‖ ≤ upper‖v‖`, `lower‖v‖ ≤ ‖A v‖`, `A` invertible |
| `least_squares(A, b, eps=None)` | `lstsq` solution | `lsqWithin`, `lsq_ratFit` (Lean builds its certificate) | full column rank; every least-squares solution within `eps` of the numpy one |
| `stability(A, kind)` (`hurwitz`, `schur`, `rho`, `re`) | numpy `eigvals` → bound for `rho`/`re` | `hurwitzCheck`, `schurCheck`, `rhoLe`, `reLe` (Lean builds its certificate) | all complex eigenvalues have `Re<0`, `|λ|<1`, `|λ|≤s`, `Re≤s` |
| `expm(A, digits=6, A_hi=None)` (since v0.3.0) | none (Lean picks scaling `s`, degree, norm bound; pass 1 prints the enclosure) | `expmWithin`, `bounds_of_expmWithin` | outward-rounded bounds on every entry of `NormedSpace.exp A` (or of `exp A'` for every `A'` in the box `[A, A_hi]`) |
| `sparse_solve(A, b, method="lin", digits=6)` (since v0.3.0) | none (`A` stored as CSR; for `"lin"` Lean builds the certificate; pass 1 prints the enclosure) | `spSolveWithin` / `lowerWithin` / `upperWithin`, `bounds_of_spSolveWithin` …; theorems `csr_eq_dense` (`n ≤ 20`), `solution` | the sparse `A` invertible, every solution of `A X = B` in the bounds |

For `solve` and `eigenvalues` the **certificate really comes from numpy**: the matrices `R`, `X`,
`Xt`, `D` are written as bit patterns into the file and passed to `linCheck` / `eigCheck`; a tampered
or wrong certificate makes Lean's check fail (this is tested). Where the Lean API computes the
certificate itself (singular values, least squares, nonsymmetric), Python's job is to choose the
*claim* (thresholds, a centre and a tolerance) and Lean searches and verifies the rest. With
`bounds="auto"` Python first runs Lean once to print the enclosures, rounds them outward to `digits`
decimals and proves those rational bounds. The linear-algebra checks use `native_decide`
(`trust == "native"`); `pos_def` and the bound tactics are kernel-checked.

If numpy's inverse is too poor for binary64 (`‖I − R A‖∞ ≥ 1`, e.g. `H₁₄`), `solve` says so and does
not claim anything: use the double-double checks of [LINALG](LINALG.md) directly in Lean.

### Sum-of-squares ([SOS](SOS.md))

```python
r = realfp.prove_sos("x**4*y**2 + x**2*y**4 - 3*x**2*y**2 + 1 >= 0")          # Motzkin
r = realfp.prove_sos("3*x*y*z <= x**3 + y**3 + z**3", ["x >= 0", "y >= 0", "z >= 0"])
r.extra["certificate"]       # the exact rational certificate text (plain text, committable)
```

Two Lean runs around the search: (1) `realfp_sos (problem := "file")` makes Lean write the problem
(so variable and constraint numbering are the tactic's own), (2) the search tool
(`sos/realfp_sos.py`: cvxpy/Clarabel Gram SDP, facial reduction, exact rational rounding and `LDLᵀ`)
turns it into a certificate, (3) Lean checks it with `realfp_sos (cert := "…")` and `decide +kernel`.
The tool is found via `$REALFP_SOS`, `realfp-sos` on `PATH`, or `sos/realfp_sos.py` of a checkout
(`$REALFP_REPO`, or around the project); the Python used is `$REALFP_SOS_PYTHON` or the current one.
`native=True` checks with `native_decide`; `args="--mult 1 --products 3"` passes options to the tool.
Only polynomials are accepted (the translator refuses `sin`, `sqrt`, … here).

```python
r = realfp.SOS("2*x*y < x**2 + y**2 + 1", gram=True).prove()    # Gram certificate, native_decide
r = realfp.SOS.lower_bound("x**4 - 3*x**2 + 1")                 # proves -125001/100000 <= p
r.extra["lower"]                                                # Fraction(-125001, 100000)
r = realfp.SOS.lower_bound("x**3 - 3*x", ["x >= 0", "x <= 2"], digits=4)   # on a box
```

`gram=True` asks the tool for a Gram-matrix certificate (`realfp-sos-gram 1`: Lean checks the
identity exactly and `Q ≻ 0` by interval Cholesky, by `native_decide`, `trust == "native"`).
`lower_bound` maximises `γ` with `p − γ` SOS, rounds it down to `digits` significant digits and
proves `γ ≤ p`. CLI: `realfp sos GOAL --gram`, `realfp sos EXPR --lower [--digits 6]`.

### Linear and semidefinite programs ([LP](LP.md), [SDP](SDP.md))

```python
import realfp
# an LP from arrays (lists, numpy, scipy.sparse, dicts); box-bounded: the certificate bounds c·x
lp = realfp.LP(c=[3, 5], A_ub=[[1, 0], [0, 2], [3, 2]], b_ub=[4, 12, 18], bounds=(0, 10))
cert = lp.certificate()           # float duals (HiGHS if scipy is installed, else the stdlib simplex)
cert.bound                        # Fraction: a decimal just above the optimum 36
lp.verify(cert).ok                # Python re-check, outward-rounded arithmetic (a pre-check)
print(lp.lean(cert))              # a complete Lean file: data + theorem + realfp_lp (cert := …)
lp.prove(cert).proved             # Lean checks it (native_decide: r.trust == "native")
lp.prove(sense="ge")              # lower bound of c·x;  sense="inf": the LP is infeasible
# lp2: one-sided / free bounds (None or ±inf), point and ray certificates (exact rationals)
lp = realfp.LP(c=[1, 1], A_ub=[[1, -1], [-1, 2]], b_ub=[4, 6], bounds=(0, None))
lp.certificate("le")              # dual bound; reduced costs of x ≥ 0 are rigorously ≤ 0
lp.prove(sense="encl")            # optVal ∈ [a, b]: feasible point (exact) + dual (float)
r = realfp.lp_solve(c, A_ub, b_ub, bounds=bounds, sense="max")   # float solve in this process: r.status, r.value, r.x, r.y_ub, r.y_eq (docs/LP.md)
lp2 = realfp.LP(c=[1, 0], A_ub=[[-1, 1]], b_ub=[1], bounds=(0, None))
cert = lp2.certificate("unb")     # LPPointCertificate: point x and ray d
lp2.prove(cert).proved            # ∀ M, ∃ x feasible, M < c·x  (sense "unb-min": below)

# LP infeasibility: data files (intervals allowed), Farkas vectors, batches (docs/LP.md)
from realfp import lp as rlp
d = rlp.read_data("leaf0.lp"); ds = rlp.read_data_many("leaves.lps")
y = rlp.farkas(d); rlp.check_inf(d, y)          # checked bound; < 0 means Lean's check passes
y, b = rlp.certify_inf(d, my_dual)              # caller's dual (clean_dual) if it works, else farkas
y, b, info = rlp.certify_inf(d, my_dual, return_info=True)   # info.path: "user" | "farkas" | "farkas_fallback"
ys, bs = rlp.batch_inf(ds, duals=my_duals)      # RealfpError names the first LP without one
ys, bs, infos = rlp.batch_inf(ds, duals=my_duals, return_info=True); rlp.path_counts(infos)   # {"user": 97, "farkas_fallback": 3}
rlp.write_certs("leaves.certs", ys, bs)         # for one batch theorem; write_cert for one LP
rlp.read_certs("leaves.certs"); rlp.read_cert("leaf0.cert")

# split trees with extra rows (interval data, case facts per child; docs/LP.md)
from realfp import lptree
T = lptree.itree_certificate(d, {"a": {"0": "1"}, "t": "1/2", "rowsL": ["le 3/4 1:1"],
                                 "rowsR": ["le [0.39,0.4] 1:[1,1.01]"]}, duals={"L": my_y})
[lf.how for _, lf in lptree.leaf_paths(T)]      # per leaf: "dual" (yours) or "farkas"
lptree.check_itree(d, T); lptree.write_itree("t.ilpt", T); lptree.read_itree("t.ilpt")

# an SDP: max-cut / Lovász theta, or any symmetric matrices
sdp = realfp.SDP.maxcut(5, [(i, (i + 1) % 5) for i in range(5)])
sdp = realfp.SDP.from_matrices(C, [A1, A2], [1.0, 0.5], kinds=["eq", "ge"])   # numpy / scipy.sparse
cert = sdp.certificate()          # binary64 certificate (cvxpy + Clarabel); exact=True for rationals
sdp.verify(cert).ok               # exact rational re-check (Z − λI ≻ 0 by exact LDLᵀ)
sdp.prove(cert).proved            # float: native_decide; exact: decide +kernel (trust == "kernel")

# exact LP duality for hypothesis-style goals (like linarith, with a kernel-checked certificate)
realfp.prove_linear("3*x + 5*y <= 36", ["x <= 4", "2*y <= 12", "3*x + 2*y <= 18"])
```

`LP` / `SDP` also have `to_text()`, `write(path)`, `from_text` / `from_file`, `statement(...)` and
`lean(..., data="inline" | "file" | "literal")` (`"file"` uses `include_str`). Floats in the data
keep their exact binary value; pass strings / `Fraction`s, or `limit_denominator=`, for decimals.
**Python is untrusted** here as everywhere: `verify` is a pre-check (an LP bound with one-ulp
outward rounding, an SDP re-check in exact rationals, skipped above `max_n = 80`), and `proved`
comes only from Lean. The search tools are `lp/realfp_lp.py` and `sdp/realfp_sdp.py` of a
checkout (one copy of the code: the package imports them); they are found via `$REALFP_LP` /
`$REALFP_SDP`, `realfp-lp` / `realfp-sdp` on `PATH`, `$REALFP_REPO`, the project, or the
checkout this package lives in, and run with `$REALFP_LP_PYTHON` / `$REALFP_SDP_PYTHON` (SDP falls
back to `$REALFP_SOS_PYTHON`, then the current interpreter). Extras: `pip install "./python[lp]"`
(scipy), `"./python[sdp]"` (cvxpy, clarabel); without them the LP search uses the stdlib simplex
and SDP certificates must come from elsewhere (hand-written ones still re-check and prove). CLI:
`realfp lp data.lp [--sense le|ge|inf] [--solver …] [-o cert] [--check cert] [--lean] [--prove]`,
`realfp lp-batch a.lp b.lps … [-o all.certs | --out-dir DIR] [--duals FILE]`, `realfp sdp data.sdp [--exact] …`.

### Double output formats ([REFERENCE](REFERENCE.md#output-formats-hex-shortest-exact-interval64floatformatlean))

`realfp.fpformat` prints doubles exactly as Lean's `Interval64/FloatFormat.lean` does: `dec17(x)`,
`shortest(x)`, `exact_decimal(x, max_digits=17)`, `exact_or(x, max_digits, fallback)`,
`hex_of_float(x, pad=False)`, `format_float(x, fmt)`, and `parse_float(s)` to read any of them back.

```python
from realfp import fpformat as F
F.hex_of_float(0.1)      # '0x1.999999999999ap-4'
F.shortest(1e23)         # '1e23'
F.exact_decimal(1.25)    # '1.25'
```

### Checking any Lean file

`Project.check_file(path)` / `realfp check FILE`: a copy with `#print axioms` appended for every
top-level theorem/lemma (and every `example`, renamed in the copy) is run; `proved` follows the
rules above. This is how you check certificates produced by any other tool.

**The file is treated as untrusted.** A Lean file can run code while it is elaborated, so
judging it by what Lean prints is only safe if the file cannot change what is printed or what
the kernel sees. These were tested and, before the guard below, all three gave `proved=True`
for a false `1 = 2`:

* `elab_rules` / `macro_rules` on `#print axioms` (the file prints its own "standard axioms"
  line for a theorem built from a user `axiom`);
* `#eval` / `run_cmd` adding the theorem with `Environment.addDeclCore … (doCheck := false)`
  (no kernel check, and `#print axioms` shows no axioms at all);
* with `allow_native=True`, `@[implemented_by]` on the checked Boolean, so `native_decide`
  evaluates a different function.

So `check_file` refuses, before running Lean, any file that contains a syntax / macro /
elaborator extension (`syntax`, `macro`, `macro_rules`, `elab`, `elab_rules`, `notation`, `infix`,
…), code run at elaboration time (`#eval`, `run_cmd`, `run_elab`, `run_meta`, `run_tac`,
`by_elab`, `initialize`), `implemented_by`, `extern`, `unsafe`, `@[export]` / `@[init]` /
`@[csimp]`, an `axiom` declaration, a `debug.` option, or an `import` outside Lean, Mathlib (and
its dependencies) and realfp. The guard matches the raw text, comments included, so a file that
only mentions one of these words in a comment is refused too (`Result.extra["guard_issues"]`
lists every hit). It is a deny-list, so it is a hardening, not a proof of safety.

**`replay=True`** (`realfp check --replay FILE`) is the stronger mode. The verdict then does not
come from printed text: the file is compiled to an `.olean`, `leanchecker` (shipped with the Lean
toolchain) re-checks every declaration of that `.olean` in the kernel, and a separate small Lean
program, which runs none of the file's code, reads the axioms of each declaration from the
`.olean`. The tests run the spoofing files above through this layer alone (guard skipped): the
`#print axioms` override is caught (the real axiom shows), and the unchecked declaration is
rejected by `leanchecker`. It costs about 10–15 s extra with Mathlib imports.

Remaining limits: `check_file` is **not a sandbox**. Lean runs the file (and Lake builds its
imports) with your permissions, so do not run files you do not trust outside a container or VM.
The guard does not look at what imported Mathlib/realfp modules contain (they are trusted, as in
every realfp proof). Native mode still trusts the compiler and the kernels of the imported
libraries; `replay` does not change that.

## Expression translator

`realfp.translate("exp(-x**2) + 0.1*sin(y)")` returns `(lean_text, variables)`, the Lean `ℝ` term and the names it uses. Accepted: exact numbers (`0.1`
means 1/10), names, `+ - * /`, `**` with a non-negative integer literal, unary `-`, `exp log sqrt sin cos
tan atan asin acos sinh cosh tanh gamma lgamma zeta besselJ0 (j0) besselJ1 (j1) abs log2 log10`, `pi`, with an optional `math.`/`np.` prefix, and
comparisons `<= < >= >` for goals. In sums also `q**i` (constant `q`) and `factorial(i)`.
Anything else (`x**y`, `x**-1`, `x**0.5`, other functions, `e`, subscripts, conditionals) raises
`TranslationError`; it never guesses. sympy expressions are accepted via `str(expr)` (same grammar).
A translation mistake could only change *which* statement is proved, and the statement is always
visible in the file and in `Result.statement`.

## Python pre-checks (NOT proofs)

`precheck_bound`, `precheck_sum`, `precheck_integral` (mpmath, sampling/quadrature),
`precheck_linear` (exact `Fraction` elimination), `precheck_posdef` (exact `LDLᵀ`) answer "does this
claim even look true?" in Python. A counterexample is real information; a pass proves nothing and is
not used by any `proved` computation. `bound(..., precheck=True)`, `integral(..., precheck=True)`
and `finite_sum(..., precheck=True)` skip the Lean run when the pre-check finds a violation
(they can only refuse).

## Command line

```
python -m realfp [--project DIR] [--json] [--show-source] [--timeout S] COMMAND
  check FILE [--allow-native] [--decl NAME] [--no-examples]
  bound EXPR [--lo L] [--hi H] --var x=0:1 [--native] [--precheck] [--precision 128]
  prove RELATION --var x=0:1 [--precision 128]
  minimize EXPR --var x=0:1 [--max] [--digits 6] [--precision 128]
  sum EXPR --index i --from 1 --to 100 --kind Icc --lo … --hi … [--native] [--block B] [--precheck]
  integral EXPR A B --lo … --hi … [--precision 128]
  root EQUATION --in=LO:HI [--var x] [--exists] [--digits D] [--precision 128] [--native]
  system EQ1 EQ2 … --var x=LO:HI --var y=LO:HI [--exists] [--digits D] [--start x=V] [--precision 128]
  exclude EXPR --var x=LO:HI [--value V] [--precision 128]
  eventually "n**3 <= 2**n" [--var n] [--kind nat|real] [--cutoff N] [--exists] [--at-top]
             [--least] [--native] [--strategy poly|plain|log|exp|inv|all]
  sos GOAL [--hyp "x >= 0"]...      doctor      init DIR [--realfp-path P]
  lp DATA [--sense le|ge|inf] [--solver auto|highs|simplex] [-o CERT] [--check CERT] [--lean] [--prove]
  sdp DATA [--sense le|ge|inf] [--exact] [-o CERT] [--check CERT] [--lean] [--prove]
```

Exit status 0 = proved by Lean, 1 = not proved, 2 = setup/usage error. Write a negative lower end
as `--in=-1:1` (argparse otherwise reads `-1:1` as an option).

## Windows and the pure-Lean backend

Nothing assumes WSL: `lake` is found in `PATH` or `%USERPROFILE%\.elan\bin`, paths are handled with
`pathlib`, processes are started with argument lists. On native Windows the realfp lakefile selects the
[pure-Lean backend](PURE_LEAN.md) by itself (no C compiler, no DLL, so Smart App Control does not
interfere with the kernels); the Python package does not care which backend is active. The linear-algebra
proofs use `native_decide`, which in the pure backend is the slower interpreted evaluation
([PURE_LEAN](PURE_LEAN.md): `linCheck` about 90× slower than C; `n = 100` about 40 s). Large `n` or many
terms are better on WSL/Linux.

Native Windows notes, from a machine with Smart App Control enforced (Python 3.13):

* Use `python -m pip`, `python -m pytest` and `python -m realfp`. The unsigned
  `Scripts\\pip.exe`, `Scripts\\pytest.exe` and `Scripts\\realfp.exe` that pip writes into a
  venv were blocked (os error 4551). The venv's `python.exe` ran.
* `Project.available()` and `realfp doctor` require a working `lake --version`. If the elan shim is
  found but the pinned toolchain is blocked, doctor exits 2 and prints the error; Lean-backed tests
  are skipped rather than failed.
* The pinned Lean **v4.36.0** `lake.exe` / `lean.exe` were blocked by Smart App Control. **v4.35.0**
  ran (`REALFP_LAKE` pointing at that toolchain's `lake.exe`). A `solve` through the pure backend was
  not run with 4.35: the sources and existing Mathlib oleans are pinned to / built with 4.36, and a
  rebuild with a different Lean in the checkout was not started. WSL (or a signed 4.36 toolchain) is
  the way to run Lean-backed proofs on this kind of machine.
* Offline tests (including UTF-8 reads of Lean sources) passed in well under a second after
  fixing `Path.read_text()` in the tests to use `encoding="utf-8"` (the Windows locale default is
  cp1252, and `lakefile.lean` is not ASCII).

GitHub Actions (`python.yml`) runs the offline tests on `windows-latest` (no Smart App Control; the
pinned 4.36 toolchain is installed only for `realfp doctor`, not a Mathlib `solve`) and the Lean-backed
tests on Linux.

## Tests and verified runs

`python/tests/test_offline.py` (no Lean: translator, literals, result judging including spoofed or
missing axioms, scaffold consistency with the repository's pinned versions, emitted text, pre-checks)
and `python/tests/test_lean.py` (marker `lean`: really runs Lean; skipped without a *runnable* `lake`
or a realfp project with Mathlib; uses `$REALFP_PROJECT` or this checkout's `RealFPMathlib/`).
CI is `.github/workflows/python.yml` (Linux offline + Lean tests, Windows offline + doctor):

```bash
cd python && python -m pip install -e ".[test,mpmath,scipy]" && python -m pytest
```

The integration tests cover: good/`sorry`/extra-axiom/error/`native_decide` files, kernel-bypass
refusal, true and false bounds, `minimize`, sums, integrals, eventual bounds (`n³ ≤ 2ⁿ`,
`1/x² ≤ 1/100`, a false cut-off, `least_cutoff`), `solve` (including a tampered certificate,
a singular and an ill-conditioned matrix), `eigenvalues`, `pos_def`, singular values, least squares,
stability, and SOS (needs scipy, cvxpy, clarabel).

## Limits

* Python never extends what can be proved: it can only emit statements the Lean checkers handle.
* Exact rational matrices only (an `ndarray` of floats is read as its exact binary values).
  Interval/box matrices and the double-double (`Interval128`) matrix checks have no Python emitter
  yet; use the Lean API directly. (The 128-bit *scalar* path is available: `precision=128`, see
  [Roots, exclusion and the 128-bit path](#roots-exclusion-and-the-128-bit-path-reference).)
* `solve` / `eigenvalues` need numpy's binary64 certificate to be good enough
  (`‖I − R A‖∞ < 1`); `eigenvalues` needs a symmetric matrix (exactly).
* `solve` uses one Lean run to pick bounds (`bounds="auto"`), so two runs of about 4 s plus start-up.
* The SOS driver reuses `sos/realfp_sos.py` (cvxpy needed, same limits as [SOS](SOS.md)); the Gram matrix
  search is not reimplemented in Python.
* `LP` / `SDP` reuse the scripts `lp/realfp_lp.py` and `sdp/realfp_sdp.py` of a checkout (a plain
  `pip install realfp` has no copy of them: set `$REALFP_REPO`); limits as in [LP](LP.md#limitations) and
  [SDP](SDP.md#limitations). Data must be box-bounded (LP) and real symmetric (SDP).
* The expression translator is deliberately small (see above); `integral` needs one variable.
* Not yet: Python wrappers for `interval_grid` and Taylor models. Roots and the 128-bit path:
  one variable or a square system (no under- or over-determined systems), box-wise claims, and
  no Python wrapper for the argmin/argmax localisation (`∃ x ∈ [a', b'], ∀ y, f x ≤ f y`),
  interval-valued `Interval128` linear-algebra checks, or `#realfp_min` on its own (use `minimize`).
* **PyPI has only published releases** (currently 0.3.1; 0.3.2 after its GitHub Release is published). Changes on `main` are not on PyPI until the next release; install from GitHub or a checkout for them (see the [Quickstart](#quickstart) and [PYPI.md](PYPI.md)).
  Native Windows is tested for the offline suite and `realfp doctor` (see [Windows](#windows-and-the-pure-lean-backend)); not tested on macOS.

## Examples

[`examples/python/`](../examples/python/): bounds, linear algebra, SOS, sums and integrals, checking a file,
finite sums (`06_finite_sums.py`), eventual bounds (`07_eventual_bounds.py`), roots and 128-bit
intervals (`08_roots_and_128bit.py`).

Timed on Linux x86-64 with the C backend (2 December 2026): `06_finite_sums.py` 21.6 s
(harmonic 100 terms 7.4 s, Basel 9.3 s, 10^5-term native harmonic 4.7 s);
`07_eventual_bounds.py` 29.9 s (`n³ ≤ 2ⁿ` 6.2 s, `log x ≤ √x` 9.4 s, least cut-off 6.3 s,
false claim refused); `08_roots_and_128bit.py` 46.8 s (each Lean run 3.4–4.6 s; the 25-digit
minimum 13 s). All kernel proofs used only the standard three axioms; the 10^5-term
sum is `trust == "native"`.
