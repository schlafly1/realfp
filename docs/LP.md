# Linear programming certificates (`realfp_lp`)

`realfp_lp` proves linear inequalities over `ℝ` from linear hypotheses, and bounds large
box-constrained LPs, by **weak duality**: a vector `y` of multipliers (found by an untrusted
solver) is *checked* by Lean. A wrong `y` is rejected; it can never produce a wrong theorem.
Semidefinite programs work the same way: see [SDP.md](SDP.md).

## Quick start

```lean
import RealFPMathlib

-- exact: rational multipliers, checked by the kernel (no `native_decide`)
example (x y : ℝ) (h₁ : x ≤ 4) (h₂ : 2 * y ≤ 12) (h₃ : 3 * x + 2 * y ≤ 18)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 3 * x + 5 * y ≤ 36 := by realfp_lp   -- tight: (2, 6)
example (x y : ℝ) (h₁ : x + y ≤ 1) (h₂ : 1 ≤ x) (h₃ : 1 ≤ y) : False := by realfp_lp
example (x y : ℝ) (h₁ : x < 1) (h₂ : y ≤ 2) : x + y < 3 := by realfp_lp
```

With no certificate the tactic runs the search tool and logs the certificate so that you can paste
it in (`realfp_lp (cert := "y 0 3/2 1 0 0")`); afterwards the proof no longer needs Python.
For a big LP with data in a file, use the float path:

```lean
open RealFP.LP.F in
def lp1 : RatLP := parse "realfp-lp-data 1
vars 2
boxall 0 10
row le 4 0:1
row le 12 1:2
row le 18 0:3 1:2
obj 0:3 1:5
"

open RealFP.LP.F in
theorem lp1_max : ∀ x, lp1.inBox x → lp1.feasible x → lp1.objVal x ≤ 36.0000001 := by
  realfp_lp (cert := "realfp-lpf-cert 1
y 0000000000000000 3ff8000000000000 3ff0000000000000")
```

From Python: `realfp.LP(c, A_ub, b_ub, bounds=(0, 10)).prove()` builds the data, finds the
certificate and has Lean check it ([PYTHON.md](PYTHON.md#linear-and-semidefinite-programs-lp-sdp)).

## Which mode?

| | **exact** (phase 1) | **float** (phases 2, 2b) |
|---|---|---|
| goal | linear inequality from hypotheses (`≤ < ≥ > = ≠`, `False`) | `∀ x, D.inBox x → D.feasible x → D.objVal x ≤ v` for `D : RatLP`, or hypothesis goals with many variables |
| certificate | rational `y` (`realfp-lp-cert 1`) | binary64 `y` as hex (`realfp-lpf-cert 1`) |
| check | `decide +kernel`: standard axioms only | `native_decide`: adds the compiler-trust axiom |
| size | up to a few hundred rows and variables | thousands (5000 × 5000 with 5·10⁵ nonzeros: about 1 s) |
| tool | exact simplex, stdlib only | HiGHS (scipy) or a built-in float simplex |
| needs | nothing | bounds: finite box, or one-sided / free variables with a sign condition (lp2) |

Use exact when the problem is small enough: the proof is then kernel-checked. Use float when
you need size, or are happy to trust the compiler like the other `native_decide` certificates
(grid, linear algebra). In the float mode the bound is slightly loose (≈10⁻¹⁰ relative); the
exact mode proves the true optimum.

## Certificate workflow

1. **No certificate** (`realfp_lp`): the tool runs at every elaboration and the tactic logs the
   inline certificate to paste.
2. **Certificate file** (`realfp_lp (cert := "name.cert")`): the path is relative to the Lean
   file; if the file does not exist the tool runs once and writes it, later runs only check.
   Commit the file.
3. **Inline** (`realfp_lp (cert := "y …")`): self-contained, no tool.
4. **Offline tool** (`python3 lp/realfp_lp.py data.lp --sense le|ge|inf|feas|opt|encl|unb|unb-min -o name.cert`;
   `(problem := "file")` makes the tactic write the problem file for the tool).
   `--check CERT` re-checks a certificate without Lean.
5. **Python**: `realfp.LP(...)`, `realfp.prove_linear(...)`.

Environment variables: `REALFP_LP` (the tool: `lp/realfp_lp.py` or a program; default: `realfp-lp`
on `PATH`, then `lp/realfp_lp.py` of the checkout), `REALFP_LP_PYTHON` (the Python that runs it,
default `python3`; point it at one with scipy to use HiGHS from the tactic). When the tool is
missing or cannot start, the error message names these variables.

## Trust and axioms in one place

* The **exact** theorems and checks use only `propext`, `Classical.choice`, `Quot.sound`.
* The **float** soundness theorems (`le_of_check`, `lt_of_checkLt`, `ge_of_checkGe`,
  `infeasible_of_checkInf`, `not_exists_of_checkInf`, `le_of_checkLF`, …) also use only the
  standard axioms; an *application* that closes `check … = true` by `native_decide` additionally
  depends on that proof's compiler-trust axiom. The axiom audits allow it only under
  `RealFP.Examples`. See [SOUNDNESS.md](SOUNDNESS.md).
* The point certificates (lp2: `exists_of_checkFeas`, `unbounded_of_checkUnb`, …) are exact
  rational checks: by `decide +kernel` (standard axioms only) when the data is a small structure
  literal, else `native_decide`. The enclosure `optVal_mem_of_checks` combines a point with a
  float dual, so it always uses `native_decide`.
* The tool, the Python wrappers and the tactic's pre-check are never trusted.

Contents: [Certificates](#what-a-certificate-is) · [Usage](#usage) ·
[Matrix statements](#matrix-statements) · [Trust](#trust) · [The tool](#the-tool) ·
[Examples and timings](#examples-and-timings) · [Compared with `linarith`](#compared-with-linarith) ·
[Phase 2: float duals](#phase-2-large-lps-with-floating-point-duals) ·
[Phase 2b: hypotheses](#phase-2b-float-mode-for-hypothesis-style-goals) ·
[lp2: infinite bounds, points, rays](#lp2-infinite-bounds-feasibility-unboundedness-enclosures) ·
[Limitations](#limitations) · [SDP](SDP.md) · [Python](PYTHON.md#linear-and-semidefinite-programs-lp-sdp)

## What a certificate is

The hypotheses are rows `aᵢ · x  ≤ | < | =  bᵢ`, the goal is `c · x ≤ v` (or `< v`). A
certificate is one rational multiplier `yᵢ` per row, `yᵢ ≥ 0` for `≤` and `<` rows (any sign
for `=` rows), such that either

* **weak duality:** `Σ yᵢ aᵢ = c` and `Σ yᵢ bᵢ ≤ v`; for a strict goal `Σ yᵢ bᵢ < v`, or
  `Σ yᵢ bᵢ ≤ v` with `yᵢ > 0` on some strict row; or
* **Farkas:** `Σ yᵢ aᵢ = 0` and `Σ yᵢ bᵢ < 0` (or `≤ 0` with a strict row used): the
  hypotheses are contradictory, so every goal (in particular `False`) holds.

Then at every point satisfying the rows, `c · x = Σ yᵢ (aᵢ · x) ≤ Σ yᵢ bᵢ ≤ v`. By LP duality a
certificate exists whenever the bound follows from the hypotheses (for non-strict rows; with
strict rows, whenever the closed relaxation implies it or the strictness is used as above).

Certificates are one line of multipliers, in the order of the rows:

    realfp-lp-cert 1
    y 0 3/2 1 0 0

Rows are the hypotheses in context order (or the order of `realfp_lp [h₁, …]`); a conjunction
or an interval membership `x ∈ Set.Icc l u` gives two rows (`l ≤ x`, `x ≤ u`), an equation one
(`=` row). An `=` goal is split into `≤` and `≥` and needs two `y` lines.

## Usage

Goal shapes (after `intros`): `a ≤ b`, `a < b`, `a ≥ b`, `a > b`, `a = b`, `False`, `¬ P` and
`a ≠ b` (the negated statement becomes a hypothesis). `a`, `b` are linear: `+`, `-`, rational
numerals, multiplication by a numeral on either side, division by a numeral. Any other subterm
(`x * y`, `x ^ 2`, `Real.sqrt 2`, `f x`) is an atom, i.e. a variable of the LP, matched up to
reducible definitional equality.

| option | meaning |
|---|---|
| `(cert := "y 1/2 0 1/2")` | inline certificate (also `"realfp-lp-cert 1\ny …"`); an `=` goal takes two lines |
| `(cert := "file")` | certificate file, relative to the Lean file; if missing, the tool is run and the file written |
| `[h₁, h₂]` | use exactly these hypotheses (default: all linear hypotheses over `ℝ` in the context) |
| `(problem := "file")` | write the problem file for the tool and stop |
| `(timing := true)` | report search, kernel check and reification times |
| `(quiet := true)` | no "certificate from realfp-lp" message |

Without `(cert := …)` the tactic runs the tool and prints the certificate so it can be pasted
in, after which the proof no longer needs the tool:

    realfp_lp: certificate from realfp-lp (5 constraints, 2 variable(s)). To check it without the tool:
      realfp_lp (cert := "y 0 3/2 1 0 0")

When the bound does not follow, the tool says why, with the best bound and a point attaining it
(a counterexample when the goal is too strong):

    realfp_lp: no certificate: the best bound is 9/2, attained at x = 2, y = 5/2

Only the rows with a nonzero multiplier go into the proof term, so unused hypotheses are not
referenced (as with `linarith`, the unused-variables linter then flags them).

## Matrix statements

`RealFPMathlib/LP/Duality.lean` states LP duality in Mathlib's matrix language
(`A : Matrix m n ℝ`, `A *ᵥ x ≤ b` componentwise, `c ⬝ᵥ x`):

| theorem | statement |
|---|---|
| `RealFP.LP.le_of_dual` | `0 ≤ y`, `Aᵀ *ᵥ y = c`, `b ⬝ᵥ y ≤ v`, `A *ᵥ x ≤ b` ⇒ `c ⬝ᵥ x ≤ v` |
| `RealFP.LP.lt_of_dual` | the same with `b ⬝ᵥ y < v` ⇒ `c ⬝ᵥ x < v` |
| `RealFP.LP.le_of_dual_nonneg` | `x ≥ 0`, `c ≤ Aᵀ *ᵥ y` (instead of `=`) |
| `RealFP.LP.le_of_dual_eq` | equality constraints `A *ᵥ x = b`, `y` of any sign |
| `RealFP.LP.not_feasible_of_farkas` | `0 ≤ y`, `Aᵀ *ᵥ y = 0`, `b ⬝ᵥ y < 0` ⇒ `¬ ∃ x, A *ᵥ x ≤ b` |
| `RealFP.LP.isGreatest_of_dual` | a dual bound attained by a feasible `x₀` is the maximum (`IsGreatest`) |

For concrete rational data, `matOf m n A` and `vecOf n b` build the real matrix and vector from
lists, and one `decide +kernel` proves the matrix statement:

```lean
open RealFP.LP Matrix in
example (x : Fin 2 → ℝ)
    (hx : matOf 5 2 [[1, 0], [0, 2], [3, 2], [-1, 0], [0, -1]] *ᵥ x ≤ vecOf 5 [4, 12, 18, 0, 0]) :
    vecOf 2 [3, 5] ⬝ᵥ x ≤ (36 : ℚ) :=
  le_of_checkM (ys := [0, 3/2, 1, 0, 0]) (by decide +kernel) x hx
```

`le_of_checkM_nonneg` adds `0 ≤ x` (its multipliers follow those of `A`), `lt_of_checkM` is the
strict version and `infeasible_of_checkM` the Farkas one. `lp/gen_bench.py` writes such files.

## Trust

* **Checked by the kernel.** The data and the check `RealFP.LP.check` (rows, multipliers,
  `Σ yᵢ aᵢ = c`, the bound, signs, the Farkas case) are in the Mathlib-free module
  `RealFPLPNative.lean`; `check_sound` / `checkL_sound` (`RealFPMathlib/LP/Basic.lean`) prove
  that a passing check implies the goal at every real point satisfying the rows. The tactic
  reifies each hypothesis into a `RealFP.LP.LExpr` with a proof, node by node, that its value is
  the original term (`norm_num` only for the numerals), and closes `checkL … = true` by
  `decide +kernel`.
* **Axioms:** `propext`, `Classical.choice`, `Quot.sound` only. All LP theorems, examples and
  tests are in the axiom audits (`RealFPMathlib.AxiomAudit`, `AxiomAuditCore`).
* Phase 2 (float duals) is different: its check runs by `native_decide`; see
  [Phase 2](#phase-2-large-lps-with-floating-point-duals). Its soundness theorems use standard
  axioms; the applications (`Examples/LPFloat.lean`, `Tests/LPFloatTest.lean`, under
  `RealFP.Examples`) add the compiler-trust axiom that `native_decide` creates for each use.
* **Not trusted:** the tool and the tactic's own pre-check. A wrong certificate is rejected by
  the check (see `Tests/LPTest.lean`).
* All loops in the check are structural and linear, and coefficient vectors are accumulated
  term by term, so the kernel evaluates each piece once.

## The tool

`lp/realfp_lp.py` (Python 3, standard library only; no numpy, scipy or LP solver) reads a problem
file (written by the tactic, or by hand):

    realfp-lp-problem 1
    vars 2
    row le 2 0:1               # x₀ ≤ 2
    row le 3 1:1               # x₁ ≤ 3
    row le 7 0:1 1:2           # x₀ + 2x₁ ≤ 7
    goal le 9/2 0:1 1:1        # prove x₀ + x₁ ≤ 9/2
    name 0 x                   # optional, for messages

and solves the dual LP `min b·y` s.t. `Aᵀy = c`, `yᵢ ≥ 0` on `≤`/`<` rows (free `=` rows are
split as `y⁺ − y⁻`):

* exact two-phase simplex on an **integer-preserving (Edmonds–Bareiss) tableau**: rows are
  scaled to integers and every pivot divides exactly by the previous pivot, so no fractions are
  reduced while pivoting; Dantzig's rule, switching to Bland's rule (which cannot cycle) after
  50 degenerate pivots;
* if the dual is unbounded, its ray is a Farkas certificate; if the optimum equals the bound of a
  strict goal, a second LP looks for multipliers that use a strict row; if the bound does not
  follow, a normalized Farkas LP (and its strict version) is tried before giving up;
* the final basis gives the primal maximizer (the dual multipliers of `Aᵀy = c`), reported when
  the goal is too strong;
* every certificate is re-checked exactly (the same test as Lean's) before it is printed.

```bash
python3 lp/realfp_lp.py lp/tests/box.problem      # prints realfp-lp-cert 1 / y 1/2 0 1/2
lp/test_tool.sh                                   # problem files + randomized unit tests
```

The tactic finds the tool through `$REALFP_LP` (a `.py` file is run with `$REALFP_LP_PYTHON`,
default `python3`), then `realfp-lp` on `PATH`, then `lp/realfp_lp.py` in the realfp checkout.

## Examples and timings

`RealFPMathlib/Examples/LP.lean` (textbook LP with its optimum, `IsGreatest` in matrix form, a
diet-style `≥` bound, Farkas, strict-only infeasibility, a strict bound attained only in the
closure, equalities, Beale's degenerate cycling example, atoms, boxes, matrix-form checks) and
`Tests/LPTest.lean` (all goal and hypothesis shapes, rejected certificates, the parser).

`RealFPMathlib/Examples/LP50.lean` (generated by `lp/gen_bench.py 50 50 lp50`): a random packing
LP `max c·x`, `A x ≤ b`, `x ≥ 0`, 50 × 50 with small integer data, at its exact optimum
`556590967/451319` (tight), proved both ways. Box (x86-64, one core), Lean v4.36.0:

| proof | rows × vars | search (tool) | kernel check |
|---|---|---|---|
| `lp50_data` (matrix form, one `decide +kernel`) | 100 × 50 | < 1 s | ≈ 2 s |
| `lp50_tactic` (`realfp_lp`, 100 hypotheses, certificate given) | 100 × 50 | < 1 s | 0.9 s (+ 0.1 s reification proofs) |
| both, 100 × 100 (not committed) | 200 × 100 | ≈ 8 s | ≈ 6 s each |

The whole `LP50.lean` file takes 6.2 s (including about 1.5 s to load the imports), the
100 × 100 version 31 s. The tactic's kernel check covers only the rows with a nonzero multiplier (50 of 100 here). The
tool's randomized tests (`lp/tests/test_realfp_lp.py`: 250 random LPs at their optimum, just
below it, strict and equality rows, a 50 × 50 case) run in about 1 s.

## Compared with `linarith`

Mathlib's `linarith` proves the same goals (it also runs an exact simplex, in Lean) and needs
no tool. Its final step is a `ring_nf` normalization of the whole linear combination, which
grows with the problem: on `lp50_tactic` it takes about 14 s, against 1 s for `realfp_lp` with
the certificate given. `realfp_lp` adds stored certificates (re-checking costs no search), the
matrix-form theorems, counterexamples when the bound fails, and the large floating-point
problems of phase 2. For a handful of hypotheses, use whichever is handy.

## Phase 2: large LPs with floating-point duals

For an LP with **box bounds** `l ≤ x ≤ u`, rows `aᵢ·x ≤ bᵢ` (or `= bᵢ`) and objective `c·x`,
any vector `y` (`yᵢ ≥ 0` on `≤` rows) gives, for every feasible `x` in the box,

    c·x = Σᵢ yᵢ (aᵢ·x) + r·x ≤ Σᵢ yᵢ bᵢ + Σⱼ max(rⱼ lⱼ, rⱼ uⱼ),     r = c − Aᵀy

(Neumaier–Shcherbina). `y` is an approximate binary64 dual from a float LP solver; the right
side is evaluated in realfp's outward-rounded `Interval64` arithmetic, so rounding errors in
`y`, in `r` and in the sum only loosen the bound a little (about 10⁻¹⁰ relative on the
examples). With `c = 0` and a negative bound the same check proves **infeasibility**.

```lean
import RealFPMathlib
open RealFP.LP.F

def big : RatLP := parse (include_str "big.lp")          -- or randomLP 500 500 10 5, …

theorem big_max : ∀ x, big.inBox x → big.feasible x → big.objVal x ≤ 403.6159471681 := by
  realfp_lp (cert := "big.cert")       -- runs the tool and writes big.cert when it is missing
theorem big_min : ∀ x, big.inBox x → big.feasible x → -12.5 ≤ big.objVal x := by
  realfp_lp (cert := "big_ge.cert")
theorem empty : ¬ ∃ x, other.inBox x ∧ other.feasible x := by realfp_lp (cert := "other.cert")
```

* **Data** `RealFP.LP.F.RatLP` (`RealFPMathlib/RealFPLPFloat.lean`, Mathlib-free and
  precompiled): `n` variables, sparse rows `List (ℕ × ℚ)` with right sides and `≤`/`=` flags,
  a sparse objective, and rational boxes. `parse` reads the text format
  ```
  realfp-lp-data 1
  vars 3
  box 0 0 10              # 0 ≤ x₀ ≤ 10   (or: boxall LO HI)
  box 1 -1/2 2.5
  box 2 -5 5
  row le 7 0:1 1:2.5      # x₀ + 2.5 x₁ ≤ 7
  row eq 1 1:1 2:-1       # x₁ − x₂ = 1
  obj 0:3 2:-1.25         # objective 3x₀ − 1.25 x₂
  ```
  (integers, `p/q`, decimals and `1e-3` forms; numbers are exact rationals, not floats).
  Duplicate entries add up. The statement is about the real semantics `RatLP.inBox`,
  `RatLP.feasible`, `RatLP.objVal` (`RealFPMathlib/LP/Float.lean`).
* **Certificate** (`realfp-lpf-cert 1`): `y` as IEEE-754 bit patterns, 16 hex digits per float
  (exact, no decimal round trip), plus an informational bound. Inline:
  `(cert := "y 3fe8000000000000 0000000000000000 …")`.
* **Check** `check D y v` (`checkLt`, `checkGe`, `checkInf`): indices in range; every `yᵢ`
  finite, and `≥ 0` on `≤` rows (exact test of its rational value); then
  `r = c − Aᵀy` by a scatter over the nonzeros (`Array.modify`, in place),
  `T = Σ yᵢ bᵢ + Σ rⱼ [lⱼ, uⱼ]`, and `T.hi ≤ v` compared exactly. Coefficients that are exact
  binary64 numbers (integers, dyadic rationals up to 2⁵³) become point intervals; others become
  the two adjacent floats around them (the same enclosure as `Interval64.ofRat`), found by the
  fast verified conversion `civ` (see "Timings and profile"). Linear in the number of nonzeros:
  about 1 µs per nonzero for the conversion.
* **Soundness** (standard axioms only): `RealFP.LP.F.le_of_check`, `lt_of_checkLt`,
  `ge_of_checkGe`, `infeasible_of_checkInf`, `not_exists_of_checkInf`. The applications close
  `check … = true` by `native_decide`, which trusts the compiled checker and realfp's C interval
  kernels (each use adds a compiler-trust axiom), as for the grid and linear-algebra certificates.
* **Tactic:** `realfp_lp` on a goal of the four shapes above (with a closed `D`) uses this path;
  `realfp_lpf` is the same entry under its own name. The bound may be `((v : ℚ) : ℝ)` or any
  real numeral `norm_num` evaluates. Options: `(cert := "file" | "y …")`, `(timing := true)`,
  `(quiet := true)`. Without a certificate the tool runs on every elaboration; with
  `(cert := "file")` it runs once and the file is reused. A failing certificate reports the
  bound it does give.
* **Tool:** `lp/realfp_lp.py` switches to float mode when the file starts with
  `realfp-lp-data 1`: `--sense le` (upper bound, default), `ge` (lower bound), `inf`
  (infeasibility). It solves the LP with **HiGHS** through scipy when scipy is installed
  (`--solver highs`), else with a built-in **bounded-variable primal simplex** in floats
  (dense tableau, standard library only; `--solver simplex`). For infeasible LPs the duals of
  the phase-1 (minimum total violation) problem are the Farkas vector. It then rounds `y` to
  binary64, clamps negative entries on `≤` rows, evaluates the bound with one-ulp-widened
  round-to-nearest intervals (a superset of Lean's directed rounding, so Lean's bound is never
  larger) and prints the bound rounded up to a short decimal. Set `$REALFP_LP_PYTHON` to a
  Python with scipy to use HiGHS from the tactic.

```bash
python3 lp/gen_float_bench.py 500 500 10 5 > lp500.lp     # same LP as randomLP 500 500 10 5
python3 lp/realfp_lp.py lp500.lp -o lp500.cert            # realfp-lp: objective <= 403.6159471681
python3 lp/realfp_lp.py data.lp --sense inf -o data.cert   # infeasibility
```

### Phase 2 examples and timings

`RealFPMathlib/Examples/LPFloat.lean`: random packing LPs `randomLP m n dens seed` (generated
inside Lean, coefficients 1–9, box `[0, 10]`) of 500 × 500 up to 5000 × 5000; `mixed150`
(signed decimals, every fifth row an equality, box `[-5, 5]`, from `lpdata/mixed150.lp`) with
upper and lower bounds; `infeas60` (infeasibility). `Tests/LPFloatTest.lean`: goal shapes,
equality rows with negative multipliers, duplicates, rejected certificates (bound, sign, NaN,
∞, index, non-Farkas), the parsers. The whole examples file (seven theorems, up to
5000 × 5000) builds in about 15 s.

Same random packing LPs (`randomLP k k 10 5` = `gen_bench`-style data plus the box), box
(x86-64), Lean v4.36.0. "Check" is the compiled `check` alone; the tactic adds the data
evaluation and `native_decide` overhead (≈ 0.13 s in all for 500 × 500).

| LP | nonzeros | tool: HiGHS | tool: stdlib simplex | float check | phase 1: tool | phase 1: kernel check |
|---|---|---|---|---|---|---|
| 100 × 100 | 995 | 0.4 s | 0.13 s | 3 ms | 10 s | 6.6 s (file 18 s) |
| 200 × 200 | 3 949 | 0.4 s | 1.2 s | 9 ms | 435 s | 55 s (file 111 s) |
| 500 × 500 | 24 628 | 0.5 s | 42 s | 51 ms | no result in 20 min (stopped) | — |
| 1000 × 1000 (`dens` 10) | 100 735 | 0.9 s | 807 s | 0.21 s | — | — |
| 2000 × 2000 (`dens` 20) | 200 015 | 2.5 s | — | 0.37 s | — | — |
| 5000 × 5000 (`dens` 50) | 500 559 | 25 s | — | 1.0 s | — | — |

(The phase-1 rows include the 2n box rows; its certificates are exact rationals with 25–47
digit denominators. The float bounds are within 10⁻¹⁰ of the exact optima.)

### Phase 2b: float mode for hypothesis-style goals

`realfp_lp` uses the float certificates on ordinary goals too: real variables, linear
hypotheses in the context, goal `≤`, `<`, `≥`, `>` or `False`.

```lean
example (x y : ℝ) (h₁ : x ≤ 4) (h₂ : 2 * y ≤ 12) (h₃ : 3 * x + 2 * y ≤ 18)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 3 * x + 5 * y ≤ 36 := by
  realfp_lp (float := true)           -- runs the tool, prints the inline float certificate
theorem big (x0 … x199 : ℝ) (h0 : …) … : … ≤ 473.81781463 := by
  realfp_lp (cert := "big.cert")      -- 600 hypotheses × 200 variables: float mode automatically
```

* **When.** `(float := true)` forces float mode, `(float := false)` exact mode. Without the
  option, float mode is used when the certificate is a float one (`realfp-lpf-cert 1`, or a
  `y` line of 16-hex-digit floats), or when there is no exact certificate and
  (hypotheses × variables) ≥ 20000 (`RealFP.LP.Tac.floatThreshold`). Smaller problems stay
  exact by default. `=` goals are exact only (`(float := true)` on one is an error).
* **Box.** Float mode needs `l ≤ xⱼ ≤ u` for every variable. The box is read from the
  hypotheses with a single variable (`a·xⱼ ≤ b`, `≥`, `=`, after moving constants; the
  tightest bound wins), inside the checked function `RealFP.LP.F.boxOf`, so the proof covers
  it. If a bound is missing, the tactic logs `float mode needs finite bounds … (missing for
  [y]); using exact mode` and continues in exact mode (with an exact certificate, or the tool);
  with a float certificate it stops with that error. Bounds are not derived from the other rows
  (an LP per variable would do it; not implemented).
* **Rows.** All linear hypotheses (or `realfp_lp [h₁, …]`), in context order, conjunctions split;
  the single-variable rows stay rows as well (their multipliers may be nonzero). Strict
  hypotheses are read as `≤` in float mode, so a strict goal needs a bound strictly below the
  goal's right side (exact mode can use the strictness).
* **Certificates.** As for `RatLP` goals: `(cert := "file")` reads the file, or runs the tool
  (`lp/realfp_lp.py --sense le|inf` on the generated `realfp-lp-data` text) and writes it;
  without `cert` the tool runs on every elaboration and, for up to 12 rows, prints an inline
  `(cert := "y …")`. `(problem := "file")` writes the float LP and stops. A certificate that
  does not check reports the bound it gives. The tactic finds the tool as in phase 1; set
  `$REALFP_LP_PYTHON` to a Python with scipy for HiGHS (the stdlib simplex took 103 s on the
  400-variable instance below).
* **Proof.** The tactic reifies the rows, drops those with a zero multiplier (keeping the box
  rows), closes `checkLF n hs g y = true` (or `checkLFInf`) by `native_decide` and applies
  `RealFP.LP.F.le_of_checkLF`, `lt_of_checkLF` or `false_of_checkLFInf`
  (`RealFPMathlib/LP/FloatRows.lean`; standard axioms only): if `checkLF` accepts `y`, every `x`
  satisfying the hypotheses satisfies the goal. `checkLF` builds the `RatLP` (`ofRows`: sparse
  rows, objective, `boxOf`), requires every box entry to be finite (`boxOk`) and runs `check` /
  `checkLt`.

`RealFPMathlib/Examples/LPFloatHyps.lean`: `hyp200` (200 variables, the 200 rows of
`randomLP 200 200 10 5` plus 400 box hypotheses, goal `c·x ≤ v`), and the 20-variable instance
in both modes (`hyp20`, `hyp20_exact`). `lp/gen_float_hyps.py M N DENS SEED NAME [CERT]` writes
such theorems. `Tests/LPFloatHypsTest.lean`: `≤`, `<`, `≥`, `>`, `False`, equality and
conjunction hypotheses, inexact multipliers, signed boxes, both certificate formats, the
missing-box fallback, `=` goals, and rejected certificates (bound, strict at the bound, sign,
non-Farkas, no box, exact certificate with `(float := true)`, `=` with `(float := true)`).

Timings (`randomLP k k 10 5` as 3k hypotheses over k variables, box; whole file with
`lake lean`, minus the 4.6 s import; tool HiGHS unless noted):

| k | hypotheses × vars | float: tactic (tool + `native_decide` + reification) | float: file | exact: tool / kernel | exact: file | `linarith`: file |
|---|---|---|---|---|---|---|
| 20 | 60 × 20 | 0.53 + 0.03 + 0.05 s | 0.9 s | 0.13 / 0.16 s | 0.3 s | 0.2 s |
| 50 | 150 × 50 | 0.60 + 0.06 + 0.09 s | 0.6 s | 0.4 / 1.0 s | 1.4 s | 5.1 s |
| 100 | 300 × 100 | 0.67 + 0.17 + 0.18 s | 1.9 s | 9.9 / 4.1 s | 14.7 s | > 15 min (stopped) |
| 200 | 600 × 200 | 1.26 + 0.35 + 0.47 s | 6.3 s | 435 / 55 s (phase 2 table) | 111 s | — |
| 400 | 1200 × 400 | 3.1 + 1.1 + 1.8 s | 26 s | — | — | — |

The "tool" column includes reifying the hypotheses; the rest of the file time is elaborating
the long statement and the kernel's check of the final proof term. The committed `hyp200`
(certificate file given) builds in about 12 s.

## lp2: infinite bounds, feasibility, unboundedness, enclosures

**Infinite bounds.** `RatLP` has two optional flag arrays, `noLo` and `noHi` (missing entries
are `false`, so existing data and certificates keep their meaning). In the text format a bound
may be `-inf` (lower) or `inf` (upper), and `free j` is `box j -inf inf`; certificates never
contain infinities (hex `y` must be finite, points are rationals). The Neumaier–Shcherbina bound
then uses, for each variable,

| bounds of `xⱼ` | condition on the reduced-cost enclosure `Rⱼ ∋ (c − Aᵀy)ⱼ` | term in the bound |
|---|---|---|
| `[lⱼ, uⱼ]` | none | `Rⱼ · [lⱼ, uⱼ]` |
| `[lⱼ, ∞)` | `Rⱼ ≤ 0` (`hiLe 0`) | `Rⱼ · lⱼ` |
| `(−∞, uⱼ]` | `Rⱼ ≥ 0` (`loGe 0`) | `Rⱼ · uⱼ` |
| free | `Rⱼ = [0, 0]` | `0` |

(`colOk`, `colsOk` in `RealFPLPFloat`; `term_le`, `objVal_le_mem` in `LP/Float.lean`). The
soundness theorems `le_of_check`, `lt_of_checkLt`, `ge_of_checkGe`, `infeasible_of_checkInf`
are unchanged in statement; `inBox` now only asks for the finite ends. For hypothesis-style
float goals (`checkLF`) a variable with no bound among the hypotheses gets the flag instead of
forcing exact mode; in automatic mode, if the float certificate cannot meet the sign condition
the tactic falls back to exact mode.

```lean
open RealFP.LP.F in
def U1 : RatLP := parse "realfp-lp-data 1
vars 2
box 0 0 inf
box 1 0 inf
row le 4 0:1 1:-1
row le 6 0:-1 1:2
obj 0:1 1:1
"
open RealFP.LP.F in
theorem u1_le : ∀ x, U1.inBox x → U1.feasible x → U1.objVal x ≤ 24.000001 := by
  realfp_lp (cert := "y 4008000000001a64 4000000000001198")
```

**Point certificates** (`realfp-lpp-cert 1`, exact rationals, `RealFPMathlib/LP/Point.lean`):

| goal | certificate | check | theorem |
|---|---|---|---|
| `∃ x, D.inBox x ∧ D.feasible x` | `x …` | `checkFeas` | `exists_of_checkFeas` |
| `∃ x, D.inBox x ∧ D.feasible x ∧ v ≤ D.objVal x` (or `<`) | `x …` | `checkFeasGe` / `Gt` | `exists_ge_of_checkFeasGe` / `exists_gt_of_checkFeasGt` |
| `∀ M : ℝ, ∃ x, D.inBox x ∧ D.feasible x ∧ M < D.objVal x` | `x …`, `d …` | `checkUnb` | `unbounded_of_checkUnb` |
| `¬ ∃ B : ℝ, ∀ x, D.inBox x → D.feasible x → D.objVal x ≤ B` | `x …`, `d …` | `checkUnb` | `not_bdd_of_checkUnb` |
| `∀ M : ℝ, ∃ x, … ∧ D.objVal x < M` | `x …`, `d …` | `checkUnbBelow` | `unbounded_below_of_checkUnbBelow` |
| `D.optVal ∈ Set.Icc a b` | `x …`, `y HEX…` | `checkFeasGe` and `check` | `optVal_mem_of_checks` |

A ray `d` must satisfy `A d ≤ 0` (`= 0` on equality rows), `dⱼ ≥ 0` where `xⱼ` has a lower
bound and `dⱼ ≤ 0` where it has an upper bound (so `dⱼ = 0` in a finite box), and `c·d > 0`;
then `x + t d` is feasible for every `t ≥ 0` and its objective grows without bound.
`RatLP.optVal D = sSup {c·x | x feasible}`; with a feasible point of value `≥ a` and a dual
certificate for `≤ b` it lies in `[a, b]`. The checks are exact rational arithmetic: the tactic
uses `decide +kernel` (standard axioms only) when `D` unfolds to a `RatLP` structure literal of
moderate size, else `native_decide`.

```lean
open RealFP.LP.F in
def U3 : RatLP :=
  { n := 3, rows := #[[(0, -1), (1, 2)], [(2, 1), (0, -1)]], rhs := #[6, 1],
    isEq := #[false, true], obj := [(0, 1), (1, 1), (2, 1)], lo := #[0, 0, 0], hi := #[0, 5, 0],
    noLo := #[false, true, true], noHi := #[true, false, true] }
open RealFP.LP.F in
theorem u3_unb : ∀ M : ℝ, ∃ x, U3.inBox x ∧ U3.feasible x ∧ M < U3.objVal x := by
  realfp_lp (cert := "x 4 5 5\nd 1 0 1")            -- decide +kernel
open RealFP.LP.F in
theorem u1_opt : U1.optVal ∈ Set.Icc (24 : ℝ) 24.000001 := by
  realfp_lp (cert := "x 14 10\ny 4008000000001a64 4000000000001198")
```

**`∃` goals over ℝ.** `realfp_lp` on a closed goal `∃ x₁ … xₖ : ℝ, P` (a conjunction of linear
(in)equalities in the `xᵢ`, intervals `x ∈ Set.Icc a b` allowed) asks the tool for a rational
point (`--sense point` on the problem file; strict rows strictly, by maximizing the margin),
supplies it and checks `P` with `norm_num`:

```lean
example : ∃ x y : ℝ, x + y < 4 ∧ 0 ≤ x ∧ 0 < y ∧ x - y = 1 := by
  realfp_lp (cert := "x 2 1")
```

**Tool.** `lp/realfp_lp.py data.lp --sense feas|opt|encl|unb|unb-min` (exact rational simplex up
to (rows + variables)² ≈ 60000; above that HiGHS and exact rounding of its point / ray, with a
tightened re-solve). `--sense opt --with-dual` adds the dual; `--check CERT` re-checks a point or
ray exactly. Dual bounds with infinite bounds use HiGHS with `None` bounds, or the built-in
float simplex over a large artificial box (the certificate is still checked against the true
bounds). Python: `LP(..., bounds=(0, None))`, `LP.certificate("unb")` → `LPPointCertificate`,
`LP.verify`, `LP.lean`, `LP.prove` ([PYTHON.md](PYTHON.md#linear-and-semidefinite-programs-lp-sdp)).

**Timings** (box, this machine, HiGHS): `randomLP 1000 1000 10 7` with every upper bound removed
(`x ≥ 0` only): dual bound 1.5 s search + 0.8 s `native_decide`; optimal point (`∃ x, … ∧ 1 ≤
c·x`) 2.5 s search (rounding and one tightened re-solve) + 0.15 s check; enclosure
`optVal ∈ [344.7, 344.75]` 3.4 s + 0.9 s. The small examples in `Tests/LP2Test.lean` take a few
milliseconds each.

## Interval data, batches and split trees

Infeasibility only (`sense inf`); box-bounded LPs (finite `lo`/`hi` on every variable). New
modules: `RealFPLPNative` roots `RealFPIntLP`, `RealFPLPBatch`, `RealFPLPTree` (checkers) and
`RealFPMathlib.LP.Interval`, `LP.Batch`, `LP.Tree`, `LP.BatchTactic` (soundness, tactic). All
main theorems use the standard axioms only; the `native_decide` step adds `Lean.ofReduceBool`
as for every float certificate. The certificate formats `realfp-lpf-cert 1` are unchanged; the
data format gains one token, and trees have their own format `realfp-lpt-cert 1`.

### Interval data (`IntLP`)

Any number in a `row`, `eq`, `box`/`boxall` line of `realfp-lp-data 1` may be an interval
`[lo,hi]` (no spaces, rationals or decimals, `lo ≤ hi`):

```
realfp-lp-data 1
vars 2
boxall 0 10
row le [-7.0000001,-6.9999999] 0:[-3.141593,-3.141592]
row le 2 0:1
```

`IntLP.parse` reads it (a point number is the interval `[v,v]`; an interval box bound uses the
outer ends; `obj` lines are ignored; `inf`/`free` bounds are rejected). Existing files parse to
the same LPs as before (`IntLP.ofRatLP`). The statement quantifies over **all** real data in the
enclosure — `a i k ∈ [aLo, aHi]` for the `k`-th listed entry `(j, [aLo, aHi])` of row `i`
(positional; unlisted variables have coefficient 0), `b i ∈ [bLo, bHi]` — with equality rows
taking multipliers of either sign:

```lean
theorem RealFP.LP.F.IntLP.not_exists_of_checkInf {D : IntLP} {y : FloatArray}
    (h : D.checkInf y = true) :
    ∀ a b, D.Encl a b → ¬ ∃ x, D.inBox x ∧ D.feasibleWith a b x
```

(`feasibleWith a b x`: `∑ₖ a i k * x jₖ ≤ b i`, `= b i` on `eq` rows; `linA`.) The check is the
Neumaier–Shcherbina bound with interval coefficients: residual `yᵀA` as an interval, then
`sup(yᵀb) - inf over the box of (yᵀA)x` must be `< 0`. One certificate (for the midpoint LP,
e.g. the usual one) usually covers a narrow enclosure: `lp/widen_lp.py data.lp --rel 1e-12 -o wide.lp` widens
every decimal by a relative amount, and `Examples/LPInterval.lean` checks `intlp20` widened by
`1e-12` with the certificate of the point LP. The tactic accepts the same goal:

```lean
theorem intlp20_tac : ∀ a b, intlp20.Encl a b → ¬ ∃ x, intlp20.inBox x ∧ intlp20.feasibleWith a b x := by
  realfp_lp (cert := "lpdata/intlp20.cert")       -- or no cert: the tool runs on the midpoint LP
```

A real coefficient such as `π` is handled by instantiating `a`: `Examples/LPInterval.no_x_pi :
¬ ∃ x : ℝ, 0 ≤ x ∧ x ≤ 10 ∧ 7 ≤ Real.pi * x ∧ x ≤ 2` uses `piLP_inf` with `a 0 0 = -π` and
`realfp` for `3.141592 ≤ π ≤ 3.141593`.

### Batches

Concatenate the data files (each block starts with `realfp-lp-data 1`) and the certificates
(each `realfp-lpf-cert 1` block; only its `y` line is read), in the same order:

```lean
def batch4 : Array RatLP := parseMany (include_str "lpdata/batch4.lps")
theorem batch4_check : checkInfAll batch4 (certsOf (include_str "lpdata/batch4.certs")) = true := by
  native_decide
theorem batch4_inf : ∀ D ∈ batch4, ¬ ∃ x, D.inBox x ∧ D.feasible x :=
  not_exists_of_checkInfAll batch4_check
-- or: by realfp_lp (cert := "lpdata/batch4.certs")
-- indexed: not_exists_of_checkInfAll_idx : ∀ i (hi : i < Ds.size), ¬ ∃ x, Ds[i].inBox x ∧ …
-- interval data: IntLP.parseMany, IntLP.checkInfAll, IntLP.not_exists_of_checkInfAll
--   : ∀ D ∈ Ds, ∀ a b, D.Encl a b → ¬ ∃ x, D.inBox x ∧ D.feasibleWith a b x
```

When the check fails the tactic names the first failing LP (`firstFail`): "LP i (0-based) …;
LPs 0 … i-1 pass", or the size mismatch between LPs and `y` lines. `#eval infBounds Ds ys`
(`IntLP.boundsAll`) lists the checked bounds.

**Running batch files.** Use `lake lean File.lean` (or the editor, or `lake build`). Plain `lean` and
`lake env lean` load none of the compiled libraries unless you give them every flag that `lake lean`
uses (four `--load-dynlib`, three `--plugin`). Two flags (`libleaninterval64.so` and
`librealfp__core_Interval64.so`) are not enough: the certificate checkers of the LP layer (the
`RealFPLPNative` library) then run in Lean's interpreter, 3–4 times slower with about twice the
heartbeats, and a big batch dies with "(deterministic) timeout at `whnf`". The tactics now say so
("runs interpreted: …"), and with no library at all they stop with an error that lists the flags.
`lake exe realfp-lean-args File.lean` prints exactly the flags of `lake lean`
([REFERENCE.md](REFERENCE.md), "Which command"):

```
lake env lean $(lake -q exe realfp-lean-args File.lean) File.lean    # = lake lean File.lean, without Lake's 1.6 s start-up
```

Measured (CPU seconds of the `lean` process, synthetic IntLP batches of 1575 × 865 leaves, 4.4 MB
for 50 leaves and 13 MB for 150, default heartbeats; `gen.py`-style data, not real data):

| command | 50 leaves | 150 leaves |
|---|---|---|
| `lake lean` | 4.8–5.4 | 7.0–7.5 |
| `lake env lean` + the 2 old flags | 10.3–10.9 | 28.2, heartbeat timeout at 60 000 (passes at 120 000) |
| `lake env lean $(realfp-lean-args …)` | 2.7 | 5.5–5.8 |

**Chunking.** One `native_decide` per batch compiles the whole data literal once; for thousands
of leaves split the files into chunks of a few hundred LPs (a few MB of data each), prove one
theorem per chunk, and combine them with `forall_mem_append hA hB` (a function of two proofs, in
`RealFP.LP.F`; it needs no `.2`):

```lean
theorem all : ∀ D ∈ chunk0 ++ chunk1, ¬ ∃ x, D.inBox x ∧ D.feasible x :=
  forall_mem_append chunk0_inf chunk1_inf
```

**Chunks as modules in a downstream project.** For a project of your own that `require`s realfp,
make each chunk its own module, so `lake build` checks the chunks in parallel and only rebuilds the
changed ones (no hand-made `.olean`, no `lake env` tricks). A chunk module is

```lean
import RealFPMathlib.LP.BatchTactic
namespace Chunks.C000
open RealFP.LP.F
def D : Array IntLP := IntLP.parseMany (include_str "../data/C000.lps")
theorem inf : ∀ D' ∈ D, ∀ a b, D'.Encl a b → ¬ ∃ x, D'.inBox x ∧ D'.feasibleWith a b x := by
  realfp_lp (cert := "../data/C000.certs")      -- paths are relative to the .lean file
end Chunks.C000
```

and the combining module imports them and states
`forall_mem_append C000.inf C001.inf` (`Chunks.all_inf`; a list of several chunks nests it). It checks nothing again; see
`#print axioms Chunks.all_inf` (the standard axioms plus one `native_decide` axiom per chunk).
[examples/downstream-chunks/](../examples/downstream-chunks/README.md) has the lakefile and
`split_chunks.py`, which writes the chunk modules and the combining module from one `all.lps` and `all.certs`.
Tested on 150 synthetic leaves in 6 chunks: `lake build` 8 s wall; the combining module needs about the
memory of a plain import (3.3 GB peak against 3.1 GB for the import alone).
**Memory of a batch** (measured 2026-12-11 on a synthetic 200-LP batch: 865 variables,
~1,500 rows, ~5,300 nonzeros and 135 KB of `[lo,hi]` data per LP; `lp/gen_batch_bench.py`; one
`lake lean` process, `RssAnon` = private memory, `RssFile` = mapped `.olean`/library pages).
Most of the resident size of a `lake lean` process is *not* the batch:

| | before (main 4be994f) | after (wip-kepler2-mem) |
|---|---|---|
| file that only imports `RealFPMathlib.LP.BatchTactic` | 3.26–3.38 GB (anon 0.17 + file 3.09) | 2.55 GB (anon 0.14 + file 2.41) |
| 50 LPs (6.9 MB text) | 3.32 GB, anon 214 MB | 2.58 GB, anon 164 MB |
| 100 LPs | 3.37 GB, anon 264 MB | 2.59 GB, anon 177 MB |
| 200 LPs (27 MB text) | 3.47 GB, anon 363 MB | 2.64 GB, anon 220 MB |
| `native_decide` check, 200 LPs | 7.0 s | 6.8 s (same work) |

* **About 90 % is the import baseline**: the `.olean` files of Lean and the Mathlib part that
  `realfp_lp` needs (they are mapped read-only, so ten parallel `lean` processes share them in
  the page cache; `RssAnon` in `/proc/PID/status`, or PSS, is the per-process cost). The
  import list was trimmed: `RealFPMathlib.LP.*` no longer imports `RealFPMathlib.Conv`/`Ops`
  (transcendental functions) and `LP.Tactic` no longer imports `SOS.Tactic` (its five small
  helpers moved to `RealFPMathlib/TacUtil.lean`, same names): −0.7 GB mapped per process.
* **Per LP**: 1.0 MB private memory before (about 0.27 MB for the two copies of the data text that
  `include_str` and the compiler keep, 0.65 MB for the parsed `Array IntLP`, which stayed
  alive until the whole batch was checked), 0.35 MB after. The tactic now proves `∀ D ∈ parseMany s, …`
  (`s` a string literal, directly or behind a `def`) with `checkInfAllText s ys`
  (`IntLP.checkInfAllText`, soundness `not_exists_of_checkInfAllText`, equal to `checkInfAll
  (parseMany s) ys` by `checkInfAllText_eq`), which parses and checks one LP at a time. Statements,
  data and certificate formats are unchanged; other `Ds` expressions use the array check as before.
  `splitBlocks` is now one lazy pass over the text (the old one built a list of all lines; same
  blocks, tested; old code in `experimental/lp-split-old/`).
* **Importing chunk modules costs their `.olean` size in private memory**: a 200-LP chunk module is
  32.7 MB (the data text once, the certificates once: ~164 KB per LP), and loading six of them
  added 157 MB. A file that imports 45 chunk modules to combine them with `forall_mem_append`
  therefore holds about 1.5 GB for the data, on top of the baseline. That is the cost of
  combining, not of checking. To keep it down: combine in a separate small run (it takes 1.5 s),
  do not import the chunk modules into files that also check data, and prefer fewer, larger chunks
  only if the baseline matters more than the combine (chunk size itself costs ~0.35 MB per LP).
* Not reproduced: 20 MB per LP. A chunk of 200 LPs added 0.22 GB (before 0.36 GB) to the empty-file
  baseline; the 3.6–4.6 GB peak is the baseline plus, for the combining file, the chunk modules.

**Timings and profile** (Flyspeck-style leaves, ~1575 rows, ~4700 nonzeros, 2026-12-11).
*Before the fast conversion*: five leaves in one batch theorem, `native_decide` 0.34–0.47 s
total (the same five as five theorems: about the same). Per leaf: parse 16 ms, `checkInf` 51–57 ms
of which ~42 ms was converting rational coefficients to intervals (6.5 µs per entry; matrix 28 ms,
rhs 11 ms, box 12 ms), `yOk` 1.5 ms, certificate parse 1.3 ms. The widened interval batch took
0.56 s.

*Fast conversion* (`civ`, `RealFPLPFloat.lean`; soundness `mem_civ` in
`RealFPMathlib/LP/Civ.lean`, standard axioms only). The general `Interval64.ofRat` runs the full
rounding specification (about 9–10 µs per call; most coefficients of the sample are decimals such
as `0.152`, which are not binary64 numbers, so an integer-only shortcut would have covered
about half of the matrix entries and saved little). Instead `civ` makes an *untrusted candidate*
with the hardware (`intF num / natF den`, correctly rounded when `|num|, den ≤ 2⁵³`), decodes its
bits with a few integer operations (`decBits`), and compares the float with `q = num/den`
exactly by cross-multiplication (`scaledCmp`, bignum integers; no rational arithmetic, no
`gcd`). If the candidate equals `q` the result is the point interval (exact integers and dyadic
rationals, no rounding work); otherwise it walks to the adjacent bit patterns (at most 4 steps,
`climb`) until `q` is bracketed, again by exact comparison. If any check fails (infinity, NaN,
more than 4 steps) the result is `ofRat q`. So the soundness proof (`mem_civ`, via `decBits_eq`,
`bitsToRat?_eq_decBits`, `scaledCmp_spec`, `decBits_spec`, `climb_spec`) never depends on the
candidate being good, and the result is *identical* to `ofRat q` in practice (checked on 200 000
random and all sample rationals; `RealFP.Examples.LPCiv.civ_eq_ofRat`). The Lean library's own
`Float.ofNat` is slow beyond `2⁶³` (10–20 µs), which hurts data with 25-digit rationals such as
widened `π` bounds, so the candidate uses a shift and `scaleB` (`natF`) there.

*After* (re-measured on an idle box): conversion of all entries 28.6 → 4.5 ms, rhs 10.6 → 1.3 ms,
box 12.0 → 1.2 ms (about 1 µs per value, including the timing loop), `checkInf` 7.3 ms per leaf
(7.2–7.4 ms across the five leaves; 8.7–9.5 ms with other jobs on the box before), about 7×.
Five leaves in one batch theorem, `native_decide`: 0.34–0.47 → 0.134 s. The widened interval data
(25-digit endpoints): `checkInf` 42 → 11.4 ms per leaf, and the interval batch theorem
0.56 → 0.24 s. What dominates now: parsing the data text (`parse`, about 15 ms per leaf: the
decimals become `Rat`s with `gcd` normalisation), which is about twice the check; then the check
(≈ 7 ms, nearly all of it still the conversion of coefficients, which is exact integer arithmetic
on bignum `Rat` numerators and denominators), `yOk` 1.4 ms and certificate parse 1.1 ms; the
interval arithmetic itself is under 1 ms. A parser that avoids `Rat` normalisation would be the
next speedup.

### Split trees (linear case splits)

A tree splits on a linear form `a·x ≤ t | a·x ≥ t`; every leaf carries a Farkas vector for the
LP with the rows of its path appended (LP rows first, then path rows from the root; the right
child's row is `-a·x ≤ -t`). Format, nodes in preorder:

```
realfp-lpt-cert 1
split 0 0:1 1:-1
y 3fe5555555555555 0000000000000000 3ff0000000000000 3fd5555555555555
y 0000000000000000 3fe5555555555555 3ff0000000000000 3fd5555555555555
```

```lean
theorem not_exists_of_checkTree {D : RatLP} {T : LTree} (h : checkTree D T = true) :
    ¬ ∃ x, D.inBox x ∧ D.feasible x
theorem tri_tac : ¬ ∃ x, tri.inBox x ∧ tri.feasible x := by
  realfp_lp (cert := "realfp-lpt-cert 1\nsplit 0 0:1 1:-1\ny …\ny …\n")  -- or a .lpt file path
```

`#eval treeBounds D T` lists the leaf bounds; a failing tree is reported by its preorder leaf
index. Tool: `python3 lp/realfp_lptree.py data.lp --tree spec.json -o t.lpt` (given splits, JSON
`{"a": {"0": "1", "1": "-1"}, "t": "0", "left": "leaf", "right": "leaf"}`), `--auto
[--max-depth 8]` (bisect the widest variable until each leaf has a certificate), `--check t.lpt`.
Only linear splits; there are no `cases` nodes (disjunctions of other row sets). For a plain LP
a tree never proves more than one Farkas vector (LP duality); trees mirror a case analysis and
keep leaf certificates small.

### Split trees with extra rows (interval data, case facts)

For case analyses where a split also brings in **facts that hold only in that case** (Flyspeck:
splitting an edge at 2.25 puts it into a different model set, which adds inequality families).
Interval data (`IntLP`), and a third node kind:

```
ITree := leaf y | split a t l r | splitRows a t rowsL l rowsR r
```

`splitRows` is `split` plus interval rows (`IRow`: entries `(j, aLo, aHi)`, right side
`[lo, hi]`, `≤` or `=`) appended to the left child (`rowsL`) and the right child (`rowsR`), after
the child's split row. A leaf vector has one multiplier per row of its LP: the root rows, then
for each node on the path its split row followed by that child's extra rows. The checker
(`checkITree`, native code, `RealFPLPITree`) checks every leaf with `IntLP.checkInf`; it does not
know why the extra rows hold. That is the user's part: the theorem takes one hypothesis per
`splitRows` side.

**The model predicate.** A linear fact that holds on the whole LP polytope is already implied by
the LP (duality), so extra rows help only when the points come from somewhere the LP does not
fully describe. The main theorem therefore has a predicate `S : (ℕ → ℝ) → Prop` (the model:
packings, a geometric configuration, a nonlinear constraint …):

```lean
theorem IntLP.not_exists_of_checkITree_on {D : IntLP} {T : ITree} (h : checkITree D T = true)
    (S : (ℕ → ℝ) → Prop) :
    ∀ (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ), D.Encl a b →
      T.Oblig (fun x => S x ∧ D.inBox x ∧ D.feasibleWith a b x) →
      ¬ ∃ x, S x ∧ D.inBox x ∧ D.feasibleWith a b x
```

`T.Oblig P` (`RealFPMathlib/LP/IntTree.lean`) is, at each `splitRows a t rowsL l rowsR r` node,

```lean
(∀ x, P x → lin a x ≤ t → RowsHold rowsL x) ∧ (∀ x, P x → t ≤ lin a x → RowsHold rowsR x) ∧
Oblig (fun x => P x ∧ lin a x ≤ t ∧ RowsHold rowsL x) l ∧
Oblig (fun x => P x ∧ t ≤ lin a x ∧ RowsHold rowsR x) r
```

(`split` nodes add only the split side to the case; leaves ask nothing). So each obligation may
use the model, the box, the root rows, every split side and every extra row above it. The rows
are about the **true real rows**: `r.Holds x` means that `x` satisfies some real row whose
coefficients and right side lie in `r`'s intervals, and the user proves it by naming theirs
(`IRow.holds_of f β hEncl h₁ h₂ hle hx`, or `IRow.holds_ofRat_iff : (IRow.ofRat a t).Holds x ↔ lin a x ≤ t`
for a point row). `IntLP.holds_irow` gives the root rows at a feasible point, `IntLP.mem_box`
the box bounds. The tree's split form `a` and threshold `t` are rationals.

Other forms: `IntLP.not_exists_of_checkITree` (no `S`), `IntLP.not_exists_of_checkITree_root`
(`T.ObligRoot P`: each extra row valid under the root case and its own split side, ignoring the
path), and the **rule form** for large trees, where writing obligations per node is impractical:

```lean
theorem IntLP.not_exists_of_checkITree_rules {D : IntLP} {T : ITree} (h : checkITree D T = true)
    {V : List IRow → IRow → Bool} (hr : rulesOk V [] T = true) (S : (ℕ → ℝ) → Prop) :
    ∀ (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ), D.Encl a b →
      (∀ ctx r, V ctx r = true → ∀ x, S x → D.inBox x → D.feasibleWith a b x →
        RowsHold ctx x → r.Holds x) →
      ¬ ∃ x, S x ∧ D.inBox x ∧ D.feasibleWith a b x
```

`V ctx r` is the user's Boolean test (for example "`r` is family F for edge e and `ctx` contains the
split row of e"), `ctx` the path rows above `r` (split rows and earlier extra rows, then its own
node's split row); `native_decide` checks `rulesOk` like the tree, and one lemma proves `V` sound.

Format `realfp-ilpt-cert 1` (new; `realfp-lpt-cert 1` is unchanged), nodes in preorder:

```
realfp-ilpt-cert 1
splitrows 1/2 0:1            # split on x0 ≤ 1/2 | x0 ≥ 1/2, followed by its extra rows
rowL le 3/4 1:1              # left child: x1 ≤ 3/4         (numbers or [lo,hi] tokens)
rowR le 2/5 1:1              # right child: x1 ≤ 2/5
y 3ff0000000000000 3ff0000000000000 3ff0000000000000
y 3ff0000000000000 0000000000000000 3ff0000000000000
```

`split T j:a …` lines (plain splits) and `y` lines are as in `realfp-lpt-cert 1`; `rowL` / `rowR`
lines follow their `splitrows` line (`le|eq RHS j:COEF …`, the `realfp-lp-data 1` row syntax).
`parseITree?` / `ITree.toText` read and print it.

Worked example (`RealFPMathlib/Examples/LPITree.lean`): `sq` is `x₀ + x₁ ≥ 3/2` on `[0, 1]²`
(feasible), the model `S x := x₀ x₁ ≤ 1/5 ∧ x₁ ≤ 1/2 + x₀²`. The split on `x₀ ≤ 1/2` adds
`x₁ ≤ 3/4` on the left (`x₁ ≤ 1/2 + x₀² ≤ 3/4`) and `x₁ ≤ 2/5` on the right (`x₁/2 ≤ x₀x₁ ≤ 1/5`);
each child is infeasible only with its row.

```lean
theorem sq_tac2 : ∀ a b, sq.Encl a b → ¬ ∃ x, S x ∧ sq.inBox x ∧ sq.feasibleWith a b x := by
  realfp_lp (cert := "realfp-ilpt-cert 1 …")   -- or a file; checks the tree, leaves 2 goals:
  · exact oblL fun _ hx => ⟨hx.1, hx.2.1⟩      -- ∀ x, S x ∧ … → lin [(0, 1)] x ≤ ↑(1/2) →
  · exact oblR fun _ hx => ⟨hx.1, hx.2.1⟩      --   RowsHold [IRow.ofRat [(1, 1)] (3/4)] x, …
```

With the certificate, `realfp_lp` turns it into an explicit `ITree` term (point rows as
`IRow.ofRat a t`), checks it by `native_decide`, introduces `a b henc` and leaves the obligations as
goals in preorder (cases `left`, `right.left`, …). With the tree in the goal
(`∀ a b, D.Encl a b → T.Oblig … → ¬ ∃ …`, also `ObligRoot` or without `S`), it just checks and
applies the theorem. `(bound := true)` logs the leaf bounds (`#eval itreeBounds D T`), and a
failing tree names its first failing leaf (preorder). The example file also proves the statement
about reals (`no_point`) and shows rejections: a too-weak extra row, a bad dual, the plain split
without the rows, a failing rule test.

Tool: `python3 lp/realfp_ilptree.py data.lp --tree spec.json -o t.ilpt` (and `--check t.ilpt`);
JSON spec `{"a": {"0": "1"}, "t": "1/2", "rowsL": ["le 3/4 1:1"], "rowsR": ["le 2/5 1:1"], "left":
"leaf", "right": "leaf"}` (a node with `rowsL`/`rowsR` is a `splitrows` node). Leaves use the
caller's dual when it checks (`clean_dual` + `check_inf`), else a Farkas vector (HiGHS on the
midpoint data, re-checked in intervals); each leaf records which. Python API in
[PYTHON](PYTHON.md#linear-and-semidefinite-programs-lp-sdp) (`realfp.lptree`).

Timing (synthetic, `lp/gen_ilptree_bench.py` defaults: 60 variables, 201 root rows, about 3,640
interval nonzeros, depth 6, 64 leaves, 252 extra rows): the tool takes 1.7 s; the `native_decide`
check 0.59 s (about 9 ms per leaf, parsing included); the whole file 4.4 s against 3.7 s for the
imports and definitions alone.

Limits: splits are on linear forms over the same variables. Face splits that change the set of
variables (Flyspeck quad/pent/hex) are not tree nodes: keep them as separate LPs in a batch
(`IntLP.not_exists_of_checkInfAll`).

### LPs built in Lean from rows (`IntLP.ofRows`)

A downstream proof sometimes builds its LP itself, as a Lean function that returns the rows
(an `Array IRow`) and the box, instead of parsing a text file. `IntLP.addRows` appends rows one
by one and rebuilds `rhs` and `isEq` for every row (quadratic time). `IntLP.ofRows`
(`RealFPLPITree`, Mathlib-free, compiled in `RealFPLPNative`) builds the LP in linear time:

```lean
def IntLP.ofRows (n : Nat) (lo hi : Array Rat) (rs : Array IRow) : IntLP :=
  { n := n, rows := rs.map (·.es), rhs := rs.map (fun r => (r.lo, r.hi)),
    isEq := rs.map (·.eq), lo := lo, hi := hi }
```

Soundness (`RealFPMathlib/LP/IntTree.lean`, standard axioms only). `IntLP.Sat D x` means that `x`
is in the box of `D` and satisfies some real LP enclosed by `D`:

```lean
theorem IntLP.sat_ofRows {n : ℕ} {lo hi : Array ℚ} {rs : Array IRow} {x : ℕ → ℝ}
    (hbox : ∀ j < n, ((lo.getD j 0 : ℚ) : ℝ) ≤ x j ∧ x j ≤ ((hi.getD j 0 : ℚ) : ℝ))
    (hrows : ∀ r ∈ rs, r.Holds x) :
    (IntLP.ofRows n lo hi rs).Sat x

theorem IntLP.not_sat_of_checkInf {D : IntLP} {y : FloatArray}
    (h : D.checkInf y = true) (x : ℕ → ℝ) : ¬ D.Sat x

theorem IntLP.false_of_checkInf_ofRows {n : ℕ} {lo hi : Array ℚ} {rs : Array IRow}
    {y : FloatArray} (h : (IntLP.ofRows n lo hi rs).checkInf y = true) (x : ℕ → ℝ)
    (hbox : ∀ j < n, ((lo.getD j 0 : ℚ) : ℝ) ≤ x j ∧ x j ≤ ((hi.getD j 0 : ℚ) : ℝ))
    (hrows : ∀ r ∈ rs, r.Holds x) : False
```

So a leaf is closed by proving that every generated row holds at the point `x` (and the box),
and checking `(mkLP …).checkInf y = true` by `native_decide`. Each row may have its own real
coefficients inside its intervals.

**Rows from a list of real coefficients.** `IRow.holds_of` takes the real coefficients as a
function `f : ℕ → ℝ` of the position of an entry. `IRow.holds_of_list` takes a list `c` in the
order of `r.es`:

```lean
theorem IRow.holds_of_list {r : IRow} {x : ℕ → ℝ} (c : List ℝ) (β : ℝ)
    (hlen : c.length = r.es.length)
    (hc : ∀ k (hk : k < r.es.length), ((r.es[k]).2.1 : ℝ) ≤ c[k]'(hlen ▸ hk) ∧
      c[k]'(hlen ▸ hk) ≤ ((r.es[k]).2.2 : ℝ))
    (h1 : (r.lo : ℝ) ≤ β) (h2 : β ≤ (r.hi : ℝ)) (he : r.eq = false)
    (hx : (List.zipWith (fun p ck => ck * x p.1) r.es c).sum ≤ β) : r.Holds x
```

`IRow.holds_of_list_eq` is the same for `r.eq = true`, with `… = β`. Entries are positional
(`linA` and `EnclRow` index the coefficients by position), so a column index may appear more than
once in `r.es`; no distinctness hypothesis is needed.

**Precompiled downstream generators.**
[examples/downstream-lp-precompiled/](../examples/downstream-lp-precompiled/README.md) is a small
downstream project with a Mathlib-free library `LPPre` (`precompileModules := true`) that imports
`RealFPIntLP`, `RealFPLPITree` and `RealFPLPBatch`, builds an `IntLP` with `IntLP.ofRows` and
proves `mkLP.checkInf y = true` by `native_decide` from a sparse certificate, and a Mathlib
library `LPPreSound` that derives `False` with `IntLP.false_of_checkInf_ofRows` and
`IRow.holds_of_list`.

### Sparse certificates (`ys idx:hex ...`)

`certsOf` also reads sparse certificate lines

```
ys 4:3fc79ad10b43cfc7 5:3fc49356fdd51d5b 9:3fdde0b125ff9d52
```

which list only the nonzero multipliers as `index:bits` pairs (decimal row index, 16 hex digits
of the binary64 bits), with strictly increasing indices; every other entry is `0`. The vector has
length `max index + 1`. Trailing zeros may be left out, because `checkInf` reads `yᵢ` with
`fget`, which returns `0` past the end of the array. So a sparse line gives exactly the same
vector (after zero padding) and the same check as the dense `y ...` line. A bare `ys` is the
all-zero vector. A bad token, or indices that are not strictly increasing, gives the empty
vector, which fails the check. Dense and sparse lines may be mixed in one file. `-0.0` is
nonzero in bits and is listed.

`lp/realfp_lp.py --batch --sparse …` (and `write_certs(path, ys, bs, sparse=True)`,
`write_cert(..., sparse=True)`, `cert_text_inf(y, b, sparse=True)`) writes sparse lines.
`read_certs` and `parse_lpf_cert` read both kinds of line; a sparse vector is returned with
length `max index + 1`, so pad it with zeros to the number of rows before calling the Python
`check_inf`, which requires one entry per row.

### Showing the checked bound

`realfp_lp (bound := true)` logs the bound the checker accepted (single float LPs, interval,
batch and tree goals), e.g. `realfp_lp: checked upper bound of the objective 36.000000 (3 rows,
2 variables)`. The same numbers by `#eval`: `leBound D y`, `geBound D y`, `infBound D y`,
`infBounds Ds ys`, `IntLP.boundHi D y`, `IntLP.boundsAll Ds ys`, `treeBounds D T`.

### Python API (`lp/realfp_lp.py`, `realfp.lp`)

```python
import realfp_lp as rl                    # or: from realfp import lp (same names, RealfpError)
d  = rl.read_data("leaf0.lp")             # path, file or text; intervals allowed
ds = rl.read_data_many("leaves.lps")      # concatenated blocks (Lean parseMany)
rl.split_blocks(txt)                      # the block texts of a concatenation
y  = rl.farkas(d)                         # binary64 Farkas vector (HiGHS or simplex)
rl.check_inf(d, y)                        # checked bound (< 0: Lean's checkInf passes)
yc = rl.clean_dual(d, my_y)               # caller's dual: pad/trim, non-finite → 0, ≤-row signs
y, b = rl.certify_inf(d, my_y)            # caller's dual if it works, else farkas
y, b, info = rl.certify_inf(d, my_y, return_info=True)   # + which path: info.path is "user", "farkas" or "farkas_fallback"
rl.write_cert("leaf0.cert", y, b)         # one realfp-lpf-cert 1 file
ys, bs = rl.batch_inf(ds, duals=my_ys)    # all LPs; NoCertificate names the first failure
rl.write_certs("leaves.certs", ys, bs)    # concatenated, for a batch theorem
ys, bs, infos = rl.batch_inf(ds, duals=my_ys, return_info=True); rl.path_counts(infos)   # {"user": 97, "farkas_fallback": 3, …}
rl.cert_text_inf(y, b)                    # the certificate as text (a `bound` line rounded up)
rl.read_certs("leaves.certs"); rl.read_cert("leaf0.cert")
```

`certify_inf` and `batch_inf` return `(y, bound)` / `(ys, bounds)` as before; with `return_info=True` they add
a `CertInfo` (one per LP for a batch): `path` is `"user"` (the cleaned `my_y` gave a negative bound and is
used), `"farkas"` (no dual was given, the solver ran) or `"farkas_fallback"` (a dual was given but its bound
was not negative, so the solver ran instead); also `bound`, `user_bound` (the checked bound of the cleaned
caller's dual; `None` if none was given), `cleaned` (how many entries cleaning changed) and `solver`. `path_counts(infos)` counts the paths.
The CLI `--batch --duals` prints the same counts ("certificates from: …").

CLI: `python3 lp/realfp_lp.py --batch a.lp b.lps … [-o all.certs | --out-dir certs/] [--duals
duals.txt] [--sparse]` (one process; `--duals` is concatenated `y` lines, used after cleaning when their
bound is negative, else the solver runs), or `realfp lp-batch …`. `lp/widen_lp.py data.lp --rel 1e-12 -o wide.lp`
writes interval data.

### In-process float solve (`realfp.lp_solve`)

Search loops (branch-and-bound, case splits) often solve many LPs in floating point and certify only
some of them (the leaves). `LP.certificate()` is not meant for that inner loop: it converts the data to
exact rationals and returns a certificate. `realfp.lp_solve` solves one LP in floating point in the
current process and returns the primal point and the duals:

```python
import realfp
r = realfp.lp_solve(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds,
                   sense="min", solver="auto")
r.status      # "optimal", "infeasible", "unbounded" or "error"
r.value, r.x  # optimal value of c·x (in the requested sense) and optimal point, lists of floats
r.y_ub, r.y_eq  # dual multipliers of the <= rows and of the equality rows
r.solver      # "highs" or "simplex"
```

* Inputs are the same forms as for `LP` (dense lists / arrays, scipy sparse matrices, rows as dicts
  `{j: a}` or lists of `(j, a)`), but kept as floats: no `Fraction` conversion, no text format, no
  subprocess.
* `sense="min"` (default, as `scipy.optimize.linprog`) or `"max"`. Default bounds `(0, None)`
  (`x >= 0`, as scipy).
* `solver="auto"` uses HiGHS through scipy when scipy is installed, otherwise the built-in bounded
  simplex of `lp/realfp_lp.py`; `"highs"` and `"simplex"` select one. The built-in simplex is a dense
  pure-Python tableau and replaces missing bounds by a large finite box, so it does not report
  `"unbounded"`.
* **Dual signs:** `y_ub` and `y_eq` are the Neumaier–Shcherbina multipliers used by
  `LP.certificate` (`y_ub >= 0`): for `sense="max"` they certify an upper bound of `c·x` (as
  `certificate("le")`), for `sense="min"` a lower bound (as `certificate("ge")`). They are the
  negatives of the marginals that `scipy.optimize.linprog` reports for the minimization it solves
  (`-c` when `sense="max"`).
* Nothing is certified by `lp_solve`; certify with `LP.certificate` / `LP.verify` and Lean.

`LP.solve_float(sense="max", solver="auto")` is the same solve for an existing `LP` (its stored
rationals are converted to floats).

`LP.certificate()` now runs the `realfp-lp` search in the current process instead of starting a
subprocess for every call; the certificate text, messages and errors are unchanged. It still uses the
subprocess when `$REALFP_LP` names an executable, or when `$REALFP_LP_PYTHON` names another
interpreter. The `timeout` argument is only enforced on that subprocess path.

## Limitations

* Linear arithmetic over `ℝ` only (`ℚ`, `ℤ`, `ℕ` goals are not handled; cast them first).
* Phase 1 is exact: the dense rational tableau of the tool and the kernel check are fine up to a
  few hundred rows and variables, not for 10⁴–10⁵ constraints (use phase 2).
* Phase 2 with infinite bounds (lp2) needs the reduced cost of a one-sided variable to have a
  rigorous sign, and of a **free** variable to be exactly `0` in interval arithmetic: that
  happens when the products are exact (integer data and short binary duals), otherwise split
  `x = x⁺ − x⁻` or give a finite bound (no exact correction step is implemented). The tool gets
  the sign by re-solving with slightly perturbed costs, so such bounds are a little looser
  (≈10⁻¹² relative). On hypothesis-style goals bounds come only from single-variable hypotheses
  (no derived bounds), strict hypotheses count as `≤`, and `=` goals are exact only. It trusts
  the compiler (`native_decide`). The built-in float simplex is dense and slow beyond a few
  hundred rows (42 s at 500 × 500, 13.5 min at 1000 × 1000); use HiGHS for large problems.
  Strict rows (`<`) are not in the data format (a `≤` row gives the same bound).
* Point certificates must be exactly feasible rationals. Above the exact-simplex limit the tool
  rounds a HiGHS point (re-solving with rows tightened by 10⁻⁶ relative when rounding breaks a
  row), which fails on equality rows without a short rational solution; rays are rounded the
  same way (`limit_denominator`). Without scipy, point and ray certificates are limited to the
  exact simplex (about (rows + variables)² ≤ 60000).
* `∃` goals over ℝ (`realfp_lp` on `∃ x y : ℝ, …`) are closed goals only: the body may mention
  only the bound variables, and the point is checked by `norm_num` (fine for small systems).
* Coefficients are dense lists in the check; very sparse problems with many variables pay for
  the zeros.
* The tool is a plain simplex: no presolve, no warm start, no sparse LU.
* Interval data, batches and trees: infeasibility only, finite boxes only; interval coefficients
  are positional (`a i k` for the `k`-th listed entry of row `i`), and trees are linear splits of a pure LP (no
  `cases` nodes, no MILP or nonlinear leaves).
* No CI step runs the tool yet (the examples and tests carry inline certificates and do not
  need it); the drafted CI patch is pending.

## Phase 3: SDP

Implemented: see [SDP.md](SDP.md) (`realfp_sdp`, weak-duality bounds with float and exact
checkers).
