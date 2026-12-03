# Python package (`realfp` on Python)

A pure-Python package (numpy only; scipy, cvxpy, mpmath, sympy optional) that lets you do the
*search* in Python and have **Lean check it**. It lives in [`python/`](../python/).
**It is not on PyPI.** Install it from a GitHub checkout, as in the Quickstart below
(see [PYPI.md](PYPI.md) for how a future release would work).

## Quickstart

You need [elan](https://github.com/leanprover/elan) (`lake` on `PATH`) and Python 3.9+.

```bash
git clone https://github.com/schlafly1/realfp.git
cd realfp
pip install "./python[mpmath]"          # numpy; add ,scipy or use "./python[sos]" for SOS
python -c "import realfp; realfp.init('myproject')"
cd myproject && lake update && lake exe cache get
```

`realfp.init` writes a Lean 4.36 project that depends on realfp v0.1.1. `lake update` fetches
Mathlib; `lake exe cache get` downloads the prebuilt oleans (several minutes the first time).

**v0.1.1 predates much of what this package wraps.** The release does not contain `sum_bound`,
`eventually_bound`, the linear-algebra checks (`solve`, `eigenvalues`, `singular_values`,
`least_squares`, …), `realfp_sos`, nor the pure-Lean backend; with the default scaffold only the
bound, `prove`, `minimize` and `integral` functions of that release are available. For the
rest, scaffold against `main` (or a commit): `realfp.init("myproject", rev="main")`, or use a
local checkout with `realfp_path=` (below).
You can also install the Python side directly from GitHub, without a prior clone of the
repository (you still need elan, and you still run `realfp.init` to make a Lean project):

```bash
pip install "git+https://github.com/schlafly1/realfp.git#subdirectory=python"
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
[API](#api) · [Finite sums](#finite-sums) · [Eventual bounds](#eventual-bounds) ·
[Expressions](#expression-translator) · [Pre-checks](#python-pre-checks-not-proofs) ·
[CLI](#command-line) · [Windows](#windows-and-the-pure-lean-backend) · [Tests](#tests-and-verified-runs) ·
[Limits](#limits) · [Examples](#examples)

## Soundness: what `proved` means

Python has **no trusted role**. It searches (an approximate inverse, eigenvectors, a Gram matrix, a
rounded bound) and writes a Lean file. Lean's checkers (`linCheck`, `eigCheck`,
the `realfp` / `sum_bound` / `integral_bound` / `eventually_bound` tactics) decide, and their soundness is the
theorems of this repository (`linCheck_sound`, `eigCheck_sound`, `realfp_sos`'s certificate check, …).

`Result.proved` is `True` only if **all** of these hold, computed from Lean's own output
(`lake lean file -- --json`) and nothing else:

1. Lean exited with status 0 and reported no error message for the file;
2. no `sorry` warning, and the source does not contain `skipKernelTC`;
3. every declaration the run was supposed to prove (the theorems the emitter wrote, or all
   top-level theorems/examples of a file you check) has a `#print axioms` line that **the runner
   itself appended after your source** (output printed by the checked file cannot spoof it);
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
```

The package is **not on PyPI**. Install from a checkout (`pip install ./python`) or from
GitHub (`pip install "git+https://github.com/schlafly1/realfp.git#subdirectory=python"`).
See [PYPI.md](PYPI.md) for what a PyPI release would involve. You also need
[elan](https://github.com/leanprover/elan) (`lake` on `PATH`, or `$REALFP_LAKE`, or `~/.elan/bin`)
and a Lean project that depends on realfp (the [Quickstart](#quickstart) scaffolds one).

**Scaffold a project** (same toolchain and snippet as the README / GETTING_STARTED):

```python
realfp.init("myproject")                                   # realfp v0.1.1 from GitHub
realfp.init("myproject", realfp_path="~/realfp")           # a local checkout instead
```

`realfp init DIR` on the command line does the same. It writes `lean-toolchain`
(`leanprover/lean4:v4.36.0`), `lakefile.toml` (`realfp_mathlib` at the tag, which brings Mathlib
`v4.36.0`) and `RealfpGen/`; it never overwrites existing files. Then, once:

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
the compiled realfp kernels in the C-backend build and `realfp` then cannot search.) `Session` is an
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

### Checking any Lean file

`Project.check_file(path)` / `realfp check FILE`: a copy with `#print axioms` appended for every
top-level theorem/lemma (and every `example`, renamed in the copy) is run; `proved` follows the
rules above. This is how you check certificates produced by any other tool.

## Expression translator

`realfp.translate("exp(-x**2) + 0.1*sin(y)")` returns `(lean_text, variables)`, the Lean `ℝ` term and the names it uses. Accepted: exact numbers (`0.1`
means 1/10), names, `+ - * /`, `**` with a non-negative integer literal, unary `-`, `exp log sqrt sin cos
tan atan asin acos sinh cosh tanh abs log2 log10`, `pi`, with an optional `math.`/`np.` prefix, and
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
  bound EXPR [--lo L] [--hi H] --var x=0:1 [--native] [--precheck]
  prove RELATION --var x=0:1        minimize EXPR --var x=0:1 [--max] [--digits 6]
  sum EXPR --index i --from 1 --to 100 --kind Icc --lo … --hi … [--native] [--block B] [--precheck]
  integral EXPR A B --lo … --hi …
  eventually "n**3 <= 2**n" [--var n] [--kind nat|real] [--cutoff N] [--exists] [--at-top]
             [--least] [--native] [--strategy poly|plain|log|exp|inv|all]
  sos GOAL [--hyp "x >= 0"]...      doctor      init DIR [--realfp-path P]
```

Exit status 0 = proved by Lean, 1 = not proved, 2 = setup/usage error.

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
  Interval/box matrices and the double-double (`Interval128`) checks have no Python emitter yet; use
  the Lean API directly.
* `solve` / `eigenvalues` need numpy's binary64 certificate to be good enough
  (`‖I − R A‖∞ < 1`); `eigenvalues` needs a symmetric matrix (exactly).
* `solve` uses one Lean run to pick bounds (`bounds="auto"`), so two runs of about 4 s plus start-up.
* The SOS driver reuses `sos/realfp_sos.py` (cvxpy needed, same limits as [SOS](SOS.md)); the Gram matrix
  search is not reimplemented in Python.
* The expression translator is deliberately small (see above); `integral` needs one variable.
* Not yet: Python wrappers for `interval_grid`, root finding (`root_exists`/`root_unique`),
  Taylor models.
* **Not on PyPI** (install from GitHub; see the [Quickstart](#quickstart) and [PYPI.md](PYPI.md)).
  Native Windows is tested for the offline suite and `realfp doctor` (see [Windows](#windows-and-the-pure-lean-backend)); not tested on macOS.

## Examples

[`examples/python/`](../examples/python/): bounds, linear algebra, SOS, sums and integrals, checking a file,
finite sums (`06_finite_sums.py`), eventual bounds (`07_eventual_bounds.py`).

Timed on Linux x86-64 with the C backend (2 December 2026): `06_finite_sums.py` 21.6 s
(harmonic 100 terms 7.4 s, Basel 9.3 s, 10^5-term native harmonic 4.7 s);
`07_eventual_bounds.py` 29.9 s (`n³ ≤ 2ⁿ` 6.2 s, `log x ≤ √x` 9.4 s, least cut-off 6.3 s,
false claim refused). All kernel proofs used only the standard three axioms; the 10^5-term
sum is `trust == "native"`.
