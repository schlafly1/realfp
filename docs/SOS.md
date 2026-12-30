# Sum-of-squares certificates (`realfp_sos`)

`realfp_sos` proves polynomial inequalities over `ℝ`, `ℚ`, `ℤ`, or `ℕ`, globally or under
polynomial hypotheses (boxes, orthants, semialgebraic sets), with an **exact** certificate:
rational numbers only, no floating point in the proof. A built-in pure-Lean SDP solver
(`RealFPSOSSolve`, with symmetry reduction and rational rounding) finds the certificate inside
Lean — with an optional external Python tool (`sos/realfp_sos.py`) as fallback for larger
problems — and Lean checks it with `decide +kernel`.

```lean
import RealFPMathlib

example (x y : ℝ) : 2 * x * y ≤ x ^ 2 + y ^ 2 := by realfp_sos
example : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 8 * x ^ 4 - 8 * x ^ 2 + 1 ≤ 1 := by realfp_sos
example (x y : ℝ) : 0 ≤ x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 - 3 * x ^ 2 * y ^ 2 + 1 := by
  realfp_sos   -- Motzkin: not a sum of squares; solved in Lean with multiplier 1 + x² + y²
example (a b : ℕ) : a ^ 2 * b + a * b ^ 2 ≤ a ^ 3 + b ^ 3 := by
  realfp_sos?  -- lifted to ℝ with a, b ≥ 0; prints Try this: realfp_sos (cert := "…")
```

Contents: [When to use it](#when-to-use-it) · [Certificates](#what-a-certificate-is) ·
[Trust](#trust) · [Install the tool](#install-the-tool) · [Usage](#usage) ·
[Examples and timings](#examples-and-timings) · [Gram certificates](#gram-certificates) ·
[Lower bounds](#lower-bounds) · [How the tool works](#how-the-tool-works) ·
[Limitations](#limitations) · [Related work](#related-work)

## When to use it

| | `interval` / `realfp` | `interval_grid` | `realfp_sos` |
|---|---|---|---|
| functions | polynomials, `exp`, `log`, trig, … | same | polynomials only |
| domain | a box | a box | all of `ℝⁿ`, or any set given by polynomial hypotheses `g ≥ 0` |
| bounds that are attained | only at isolated points, with `touch` | no (needs a margin) | yes, exactly |
| proof | many boxes, binary64 enclosures | 10⁵–10¹⁰ boxes, `native_decide` | one polynomial identity over `ℚ`, `decide +kernel` |
| needs | nothing | optionally a GPU | nothing (built-in Lean solver; optional Python tool for large problems) |

Use `realfp_sos` for polynomial inequalities that are tight (equality is attained, possibly on
curves), that hold on unbounded sets, or that have many variables but a small degree (Nesbitt,
AM–GM, Schur, Cauchy–Schwarz, Chebyshev bounds). Use `interval` / `interval_grid` for
non-polynomial functions and for polynomials of high degree in few variables on a box.

### Hybrid interval grid + local SOS (`interval (touch := sos)` / `realfp_hybrid`)

For polynomial bounds on a box that have **degenerate/flat zeros**, **singular Hessians**, or
**curves of zeros** (where `interval (touch := auto)`'s positive-definite Hessian check fails)
or wide domains where global SOS is expensive, `interval (touch := sos)` (alias
`realfp_hybrid`, and automatic fallback from `interval (touch := auto)` on polynomial goals)
combines interval bisection with local Putinar SOS leaves inside `TCert`:

* Subboxes away from the zero set are cleared quickly by ordinary interval leaves (`MCert`).
* Remaining subboxes straddling zeros are discharged by local `TCert.sos` leaves using
  `RealFPSOSSolve` on that subbox's exact rational bounds `xᵢ - lᵢ ≥ 0` and `uᵢ - xᵢ ≥ 0`.
* Everything is kernel-checked (`decide +kernel`, standard axioms only).

```lean
example : ∀ x ∈ Set.Icc (-1 / 2 : ℝ) 2, 0 ≤ x ^ 4 + x ^ 5 := by realfp_hybrid
example : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
    0 ≤ (x ^ 2 - 2 * x * y + y ^ 2) * (2 + x + y) := by interval (touch := sos)
example : ∀ x ∈ Set.Icc (-2 : ℝ) 2, ∀ y ∈ Set.Icc (-2 : ℝ) 2,
    0 ≤ (x ^ 4 - 2 * x ^ 2 + 1) * (3 - x) + y ^ 4 := by realfp (touch := auto)
```

See `RealFPMathlib/RealFPMathlib/Examples/HybridSOS.lean` for 11 examples (flat 1D/2D zeros,
line and circle zero curves, multiple degenerate zeros, and local-only positivity).

## What a certificate is

For a goal `a ≤ b` (or `a < b`) put `p = b - a`, and let `g₁, …, gₘ` be the hypotheses
`gᵢ ≥ 0` (from `x ∈ Set.Icc l u`, `l ≤ x`, `0 ≤ x ∧ x ≤ 1`, `u = v`, …). A certificate is

* a multiplier `q = qc + Σ cⱼ g_{kⱼ} + Σ dᵢ lᵢ²` with all `cⱼ > 0`, `dᵢ ≥ 0`, and either
  `qc > 0` (usually `q = 1`) or — for a non-strict goal — `qc = 0` with a non-empty `qlin`
  list where each `g_{kⱼ}` is a positive multiple of a variable and `p` vanishes whenever
  those variables are zero (for example `q = x + y + z` on degree-1 Schur),
* for some products `g_K = Π_{k ∈ K} g_k` (`K = ∅` gives `1`) a weighted sum of squares
  `σ_K = Σ dᵢ lᵢ²` with `dᵢ ≥ 0`,
* a constant `eps ≥ 0` (`eps > 0` for a strict goal),

such that the polynomial identity

    q · p = eps + Σ_K g_K · σ_K

holds exactly. Then, at every point where all `gᵢ ≥ 0`, the right side is `≥ eps`; where
`q > 0` this gives `p ≥ 0` (and `p > 0` if `eps > 0`), and in the `qc = 0` `qlin` case
`q = 0` forces every listed variable to `0`, where the checker verifies `p = 0`. With one
multiplier per constraint this is Putinar's form; with products of constraints, Schmüdgen's;
with `q ≠ 1`, Artin's (a nonnegative polynomial is a quotient of sums of squares), which is
how the Motzkin polynomial is done.

Certificates are plain text:

    realfp-sos-cert 1
    qc 1                    # q = 1 + x² + y² (optional `qlin c k` adds c · g_k to q)
    qsq 1 1@1
    qsq 1 1@0,1
    eps 0
    block -                 # σ for K = ∅ (multiplied by 1)
    sq 1 -1@0,1 1@2,1       # 1 · (x²y - y)²
    sq 3/4 -1@1,1 1@1,3     # 3/4 · (xy³ - xy)²
    block 0,1               # σ multiplied by g₀ · g₁
    sq 8 1@1                # 8 · x²

A polynomial is a list of terms `coef@e₀,e₁,…` meaning `coef · x₀^e₀ x₁^e₁ ⋯` (`1@` is the
constant 1). Variable `i` is the `i`-th distinct variable (non-numeral subterm) met when
reading the goal `a ≤ b`, first `a`, then `b`, left to right. Constraints are numbered in
context order (or list order with `realfp_sos [h₁, …]`), each `Set.Icc` membership giving two
(`x - l`, `u - x`) and each equation two; hypotheses about other variables are skipped. The
tool and the tactic agree on this numbering because the tactic writes the problem file.

## Trust

* **Checked by the kernel.** `realfp_sos` reifies the goal into a `RealFP.SOS.PExpr`, proves
  `PExpr.eval env p = b - a` with `simp`/`push_cast`/`ring`, and checks the certificate with
  `RealFP.SOS.Cert.check` by `decide +kernel`. The theorems `Cert.nonneg` and `Cert.pos`
  (`RealFPMathlib/SOS/Basic.lean`) say a checked certificate gives `0 ≤ p` resp. `0 < p` under
  the hypotheses. Axioms: `propext`, `Classical.choice`, `Quot.sound` only.
* **`(native := true)`** uses `native_decide` instead: faster for big certificates, but trusts
  the compiler (`Lean.ofReduceBool`), like `interval_grid`.
* **Soundness does not depend on canonical forms.** Polynomials are sorted term lists over `ℚ`.
  Every operation (merge, product, power, insertion) is proved to preserve the value, and the
  final test only asks that all coefficients of `q·p - (eps + Σ g_K σ_K)` are zero. A bug in
  the sorting or merging (or a wrong recursion bound) could only make a true certificate fail,
  never a false one pass.
* **The tool is untrusted.** It can only produce text that Lean then checks; a wrong
  certificate is rejected ("the certificate does not check").

The definitions live in `RealFPSOSNative.lean`, a small Mathlib-free library compiled to
native code (so `native_decide` and the tactic's own pre-check are fast); the proofs and the
tactic are `RealFPMathlib/SOS/Basic.lean` and `RealFPMathlib/SOS/Tactic.lean`.

## Install the tool

Only needed to *find* certificates. Checking committed certificates needs nothing.

    python3 -m venv ~/sosenv
    ~/sosenv/bin/pip install numpy scipy cvxpy clarabel python-flint   # python-flint optional
    export REALFP_SOS_PYTHON=~/sosenv/bin/python     # if not the default python3

The tactic looks for the tool in this order: `$REALFP_SOS` (a program, or a `.py` file run
with `$REALFP_SOS_PYTHON` or `python3`), `realfp-sos` on `PATH`, and `sos/realfp_sos.py` in the
realfp checkout. Command line:

    sos/realfp_sos.py problem.txt [-o cert.txt] [--mult k] [--degree D] [--products k]
                      [--qlin] [--squares] [--zeros "1,1;-1,1"] [--no-zeros] [--no-newton] [--box B]

Problem files are written by `realfp_sos (problem := "file")`:

    realfp-sos-problem 1
    vars 2
    goal nonneg              # or: pos
    p 1@4,2 1@2,4 -3@2,2 1@
    g 1@1 1@                 # a constraint g ≥ 0 (any number of lines)

## Usage

* `realfp_sos` — find a certificate with the built-in pure-Lean SDP solver (falling back to the
  external Python tool if available) and check it with `decide +kernel`.
* `realfp_sos?` — same, and emits a `Try this: realfp_sos (cert := "…")` suggestion so future
  builds check the certificate directly without re-running numerical search.
* `realfp_sos (cert := "realfp-sos-cert 1 …")` — inline certificate.
* `realfp_sos (cert := "file.cert")` — certificate file, relative to the Lean file. If it is
  missing, the solver is run and the file written (commit it).
* `realfp_sos [h₁, h₂]` — use exactly these proofs as constraints (any proofs of `a ≤ b`,
  `a < b`, `a = b`, conjunctions, `Set` interval memberships, over `ℝ`, `ℚ`, `ℤ`, or `ℕ`).
  Without a list, every such hypothesis in the context that mentions only the goal's variables
  is used.
* `(symmetry := false)` — disable automatic symmetry reduction (sign flips `ℤ₂ᵏ`, transpositions
  `S₂`, and 3-variable `S₃` isotypic block-diagonalization are enabled by default in the
  in-Lean solver).
* `(mult := 1)` — force the Artin multiplier `1 + Σ xᵢ²` in the in-Lean solver (tried
  automatically as a fallback on small unconstrained goals).
* `(tool := false)` / `(tool := true)` — restrict to the pure-Lean solver (never call Python),
  or force the external Python tool.
* `(args := "--mult 1 --products 3")` — options for the external Python tool (implies external tool).
* `(native := true)` — check with `native_decide`.
* `(problem := "file")` — write the problem file and stop (for the command line).
* `(timing := true)` — report solve time, symmetry reduction, check time, and polynomial-identity time.
* `(float := true)` — produce/check a Gram-matrix certificate (`realfp-sos-gram 1`, see
  [Gram certificates](#gram-certificates)); checked by `native_decide`.

Goals: `a ≤ b`, `a < b`, `a ≥ b`, `a > b` over `ℝ`, `ℚ`, `ℤ`, or `ℕ`, after `intros` (so
`∀ x ∈ Set.Icc l u, …` works). Goals over `ℕ`, `ℤ`, and `ℚ` are lifted to `ℝ`; `ℕ` atoms
automatically contribute `0 ≤ (x : ℝ)` constraints. `a`, `b` are built from `+ - * ^` (natural
exponents), rational numerals and division by numerals; any other subterm (`x⁻¹`, `Real.sqrt x`,
`f x`) is treated as a variable.

By default the built-in Lean solver (`RealFPSOSSolve`, with facial reduction at rational
zeros) and the Python tool (`sos/realfp_sos.py`) escalate automatically: plain SOS (with
products of up to two constraints for 2–6 constraints), degree + 2 on constrained problems,
Artin multipliers `q = (1 + Σ xᵢ²)^k`, products of up to three constraints (for 3–6
constraints, handling `box3`), and the constraint-sum multiplier `qlin` (`q = Σ gᵢ` over
variable-nonnegativity constraints, handling degree-1 Schur on `x, y, z ≥ 0`). Giving
`--mult` or `--degree` to the Python tool runs a single attempt.

## Examples and timings

`RealFPMathlib/Examples/SOS.lean` (certificates inline or in `Examples/sos_certs/`; the file
builds without the tool) and `RealFPMathlib/Tests/SOSTest.lean` (goal shapes, wrong
certificates rejected, parser). Box (8 cores); "tool" is the search, "check" the Lean proof
of that theorem (kernel unless noted).

| theorem | statement | vars | constraints | tool | squares | Lean check |
|---|---|---|---|---|---|---|
| `two_mul_le` | `2xy ≤ x² + y²` | 2 | 0 | 0.8 s | 1 | < 0.1 s |
| `motzkin` | Motzkin `M(x, y) ≥ 0` on `ℝ²` (multiplier `1 + x² + y²`) | 2 | 0 | 1.2 s | 5 + 2 | < 0.1 s |
| `amgm4` | `4abcd ≤ a⁴ + b⁴ + c⁴ + d⁴` | 4 | 0 | 1.1 s | 6 | < 0.1 s |
| `amgm3` | `3xyz ≤ x³ + y³ + z³` for `x, y, z ≥ 0` | 3 | 3 | 1.5 s | 6 | < 0.1 s |
| `schur4` | Schur, degree 4, on `ℝ³` | 3 | 0 | 1.2 s | 2 | < 0.1 s |
| `nesbitt_poly` | Nesbitt with denominators cleared, `a, b, c ≥ 0` | 3 | 3 | 1.9 s | 6 | 0.1 s |
| `saddle` | `xy - x² ≤ 1/4` on `[-1, 1]²` (attained) | 2 | 4 | 1.5 s | 2 | < 0.1 s |
| `cheb4` | `T₄(x) ≤ 1` on `[-1, 1]` (attained at 0, ±1) | 1 | 2 | 1.0 s | 1 | < 0.1 s |
| `strict` | `0 < x⁴ - x + 1` (`eps = 1/4`) | 1 | 0 | 0.7 s | 3 | < 0.1 s |
| `box3` | `x + y + z - xy - yz - zx ≤ 1` on `[0, 1]³` (triple products) | 3 | 6 | 3.3 s | 2 | 0.2 s |
| `cauchy_schwarz4` | Cauchy–Schwarz in `ℝ⁴` | 8 | 0 | 1.9 s | 6 | 0.2 s |
| `hurwitz6` | `6abcdef ≤ a⁶ + ⋯ + f⁶` | 6 | 0 | 2.1 s | 40 | 2.3 s kernel; < 0.1 s native |

`nesbitt` then derives Nesbitt's inequality itself, `3/2 ≤ a/(b+c) + b/(c+a) + c/(a+b)` for all
positive reals and with no margin, from `nesbitt_poly` (clearing denominators, `nlinarith`).
"Lean check" is the extra time of the theorem over an empty file (about 1.7 s to load the
imports), measured one theorem at a time.

All theorems use only `propext`, `Classical.choice`, `Quot.sound`, except `hurwitz6`, which
adds its `native_decide` axiom. For scale: a dense 6-variable degree-4 problem (28 monomials,
27 squares, a 15 kB certificate) takes about 16 s with `decide +kernel` and 0.2 s with
`(native := true)`.

Robustness of the tool: on 80 random problems (2–4 variables; sums of 1–15 squares of
random sparse integer polynomials of degree ≤ 2, 30% made strict by adding 1) the tool found
a certificate for all 80, each in 0.6–3 s. Without hints, Mathlib's `nlinarith` proves none
of the twelve theorems in the table.

## Gram certificates

For big Gram matrices the exact `L D Lᵀ` factorisation makes the rationals (and the
certificate) blow up, and `decide +kernel` gets slow. A **Gram certificate** keeps the Gram
matrix instead:

    realfp-sos-gram 1
    qc 1                    # as in realfp-sos-cert 1: qc, qsq, eps, block / sq are allowed
    eps 0
    gram -                  # a Gram block over g_K (- = 1; else 0,2 …)
    b 1@                    # basis element 0 (any polynomial; usually a monomial)
    b 1@1                   # basis element 1
    q 0 0 2                 # Q[0][0] = 2
    q 0 1 -1/2              # Q[0][1] = Q[1][0] = -1/2 (each off-diagonal entry once)
    q 1 1 1

The block stands for `σ_K = bᵀ Q b = Σᵢⱼ Qᵢⱼ bᵢ bⱼ`. Lean checks

* the identity `q · p = eps + Σ g_K σ_K` **exactly** over `ℚ`, as before (the Gram blocks are
  expanded as `Σᵢⱼ Qᵢⱼ bᵢ bⱼ`), and
* `Q ≻ 0` for every Gram block: `Q` is exactly symmetric and the interval enclosure of `Q`
  (binary64, outward rounded) passes realfp's interval Cholesky test `Interval64.Mat.isPD`
  ([LINALG](LINALG.md)), proved sound in `RealFP.Mat.posDef_of_isPD`.

Both run under `native_decide` (the certificate is passed as a string and parsed inside the
check, `RealFP.SOS.GCert.checkText`, so the compiled term stays small). Soundness:
`GramBlock.eval_nonneg`, `GCert.nonneg_text`, `GCert.pos_text` in
`RealFPMathlib/SOS/Gram.lean` (standard axioms; the uses pay `Lean.ofReduceBool` like every
`native_decide`). Use it with `realfp_sos (float := true)` (the tool is run with `--gram`), or
give a `realfp-sos-gram 1` certificate with `(cert := …)`.

The price: `Q` must be positive **definite** with some margin, not just semidefinite. The
tool's facial reduction (zeros, kernels) already removes the exact kernel, so in practice
attained bounds (Motzkin, Cauchy–Schwarz, AM–GM) work; a hand-written singular `Q` is rejected
("Gram block k is not proved positive definite").

`Examples/SOSGram.lean` (8 + 2 theorems; `cd RealFPMathlib && lake lean …`, check times):

| theorem | Gram blocks | Gram check | exact certificate |
|---|---|---|---|
| `lower_quartic`: `-1.25001 ≤ x⁴ - 3x² + 1` | 3 | 36 ms | |
| `box_lower`: `-1.00001 ≤ x³ + y³ - 3xy` on `[0,2]²` | 11 blocks of 3–6 | 0.1 s | |
| `motzkin` (multiplier `1 + x² + y²`) | 5 (polynomial basis) | 0.2 s | |
| `hurwitz6` (AM–GM, 6 variables) | 40 | 0.2 s | 2.7 kB, kernel |
| `dense4`: `1 + Σ xᵢ⁶ +` 6 random squares, 4 variables | 35 (dense) | 40 ms, 5.5 kB | 44 kB; `native_decide` 0.5 s, `decide +kernel` out of heartbeats |

## Lower bounds

`sos/realfp_sos.py --lower` ignores the goal line and maximises `γ` such that
`p - γ = σ₀ + Σ g_K σ_K` (multiplier `1`), rounds `γ` down to `--digits` (default 6)
significant digits, and writes a certificate for `p - γ ≥ 0` (exact, or Gram with `--gram`),
with a comment line `# lower γ`. From Python, `realfp.SOS.lower_bound("x**4 - 3*x**2 + 1")`
(or `realfp.sos_lower_bound`, or `realfp sos --lower "x**4 - 3*x**2 + 1"`) runs the search and
proves `γ ≤ p` in Lean; `Result.extra["lower"]` is `γ`. On a box, pass the box as hypotheses:
`realfp.SOS.lower_bound("x**3 - 3*x", ["x >= 0", "x <= 2"])`. The bound is the SOS bound of
the chosen degree, which can be below the true minimum (it is exact for univariate and for
quadratic problems, and often in practice).

## How the tool works

1. **Monomial bases.** For each block `K`, all monomials of degree ≤ `(D - deg g_K)/2`. For
   unconstrained goals, only monomials `m` with `2m` in the Newton polytope of `q·p`
   (a linear program per monomial), then diagonal pruning.
2. **Facial reduction at zeros.** A local search finds points where `p = 0` (and all `g ≥ 0`),
   rounds them to small rationals and keeps those where `p` is exactly `0`. At such a point
   `z`, every `σ_K` with `g_K(z) > 0` must vanish, so its Gram matrix must kill the vector of
   monomials at `z`: the basis is restricted, exactly, to the orthogonal complement. This is
   what makes bounds that are attained (Motzkin at `(±1, ±1)`, Cauchy–Schwarz on `a ∥ b`)
   work. If rounding still fails, the numerical kernel of the Gram matrix is rationalised and
   used the same way (zeros at infinity).
3. **SDP.** Gram matrices `Q_K ⪰ t·I`, with the coefficient equations of the identity, maximise
   `t` (cvxpy + Clarabel, SCS as fallback). For strict goals first maximise `eps`, fix a simple
   rational below half of it, then maximise `t`.
4. **Exact rounding.** Round the entries to `k/den` for `den = 1, 2, …, 12, 16, …, 2⁶⁰`, project
   exactly onto the coefficient equations (least-norm correction, `python-flint` rationals),
   and factor each `Q_K = L D Lᵀ` over `ℚ`. If all `D ≥ 0`, the rows of `L` give the squares.
   The certificate is re-checked with exact arithmetic before it is printed.
   With `--gram` (Peyrl–Parrilo): after the exact projection, keep `Q` itself if its smallest
   eigenvalue is safely positive (no `L D Lᵀ`; Lean checks `Q ≻ 0` by interval Cholesky).

## Limitations

* **Polynomials only.** For `exp`, `sin`, … use `interval` or `interval_grid`.
* **Not every nonnegative polynomial has a certificate of this shape at a given degree.**
  The default search covers degree + 2, products of up to 3 constraints, `qlin` constraint
  sums (so homogeneous non-negative-orthant forms such as degree-1 Schur work automatically),
  and Artin multipliers up to `(1 + |x|²)²`; use `--degree`, `--products`, `--mult`, or
  `--qlin` for larger searches. Unconstrained homogeneous non-SOS forms (Robinson, Choi–Lam)
  still need a homogeneous multiplier `(Σ xᵢ²)^k`, which vanishes at 0 and is not allowed;
  dehomogenise first (set one variable to 1).
* **Rational certificates only.** If the only certificates need irrational coefficients the
  rounding fails.
* **Numerics.** The SDP is solved in floating point; badly scaled problems, high degrees or
  zeros the tool does not find can make the exact rounding fail. The tool says so; it never
  produces a wrong proof.
* **Size.** Kernel checking is quadratic-ish in the number of terms: up to ~20 basis
  monomials per block a few seconds; beyond, use `(native := true)` or Gram certificates
  (`(float := true)`), which avoid the `L D Lᵀ` rationals. The SDP grows with
  `C(n + d, d)²`; problems with more than ~100 basis monomials per block are slow on a laptop.
* **Non-polynomial hybrid with the interval grid**: polynomial goals are supported via
  `realfp_hybrid` / `interval (touch := sos)`; combining local SOS with Taylor remainders
  for transcendental functions is not yet implemented.
* The in-Lean solver (`RealFPSOSSolve`) uses sign-flip, `S₂`, and `S₃` symmetry reduction,
  whereas the external Python tool (`sos/realfp_sos.py`) does not use symmetry reduction.
  Neither uses correlative/term sparsity.

## Related work

* [`leanprover/sos`](https://github.com/leanprover/sos) (leanprover organization, 2026;
  Apache-2.0): Harrison's SOS procedure for Lean 4 + Mathlib. As of December 2026 it is
  **pure Lean**: earlier versions called CSDP through FFI, but `by sos` now does the search,
  the rounding and the check inside Lean, with no external solver and no system libraries. It
  reifies the goal, writes the Gram matrices as a linear matrix inequality (LMI), solves it by a
  primal–dual interior-point method written in Lean, rounds the solution to rationals from a
  strictly interior point, decomposes by rational `L D Lᵀ` and checks the certificate with
  `decide +kernel`. It handles Putinar-form certificates under hypotheses (with products of
  hypotheses), strict inequalities, infeasibility, and equality constraints, and uses a
  kernel-decidable polynomial library (`Hex.MvPoly`), variable-permutation symmetry
  reduction, facial reduction and Positivstellensatz power refutations for non-SOS goals
  (`maxRefutationPower`), `by sos?` (prints the witness, so the proof can be frozen with
  `sos_witness`), and lifting of goals over ℕ, ℤ and ℚ. It is a larger system, and it tracks
  Lean 4.37.1 (as does realfp). Where realfp differs: realfp now includes both a pure-Lean precompiled HKM interior-point
  solver (`RealFPSOSSolve`, with sign-flip, `S₂`, and `S₃` symmetry reduction, `realfp_sos?`,
  and `ℕ`/`ℤ`/`ℚ` lifting) and the external Python fallback (`sos/realfp_sos.py`, Clarabel)
  for larger SDPs; its checker is self-contained (one small file of definitions plus the
  proofs); it adds Artin multipliers (`q · p = ε + Σ g_K σ_K`; see
  [What a certificate is](#what-a-certificate-is)), and Gram certificates that Lean checks by
  interval Cholesky (`(float := true)`) and so avoid the `L D Lᵀ` rationals; and certificates
  are plain text that can be committed. Both tools
  have rational certificates only. We have not compared the speed of the two searches.
* [`sostactic`](https://github.com/mmaaz-git/sostactic) (M. Maaz): Python (cvxpy) backend,
  certificates checked by `ring_nf` + `positivity`.
* Mathlib's `nlinarith` / `polyrith` / `positivity`: `nlinarith` multiplies pairs of hypotheses
  and hint terms and looks for a linear certificate; it does not do SDP. Without hints it
  proves none of the examples above (checked on this Mathlib version).
* Peyrl and Parrilo, *Computing sum of squares decompositions with rational coefficients*
  (2008), for the exact rounding; Harrison, *Verifying nonlinear real formulas via sums of
  squares* (TPHOLs 2007).
