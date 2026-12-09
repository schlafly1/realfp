# Linear programming certificates (`realfp_lp`)

`realfp_lp` proves linear inequalities over `ℝ` from linear hypotheses with an **exact** LP
certificate: rational multipliers `y`, checked by weak duality (or Farkas' lemma when the
hypotheses are infeasible). The certificate is found by an untrusted exact simplex
(`lp/realfp_lp.py`, Python standard library only) and checked by `decide +kernel`, so only
Lean's kernel is trusted: standard axioms, no `native_decide`, no floating point.

```lean
import RealFPMathlib

example (x y : ℝ) (h₁ : x ≤ 4) (h₂ : 2 * y ≤ 12) (h₃ : 3 * x + 2 * y ≤ 18)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 3 * x + 5 * y ≤ 36 := by realfp_lp   -- tight: (2, 6)
example (x y : ℝ) (h₁ : x + y ≤ 1) (h₂ : 1 ≤ x) (h₃ : 1 ≤ y) : False := by realfp_lp
example (x y : ℝ) (h₁ : x < 1) (h₂ : y ≤ 2) : x + y < 3 := by realfp_lp
```

This is **phase 1** of LP/SDP support (exact certificates, small and medium problems).
Phases 2 (large LPs, binary64 duals with rigorous Neumaier–Shcherbina bounds) and 3 (SDP
bounds) are [planned](#planned-phases-2-and-3).

Contents: [Certificates](#what-a-certificate-is) · [Usage](#usage) ·
[Matrix statements](#matrix-statements) · [Trust](#trust) · [The tool](#the-tool) ·
[Examples and timings](#examples-and-timings) · [Compared with `linarith`](#compared-with-linarith) ·
[Limitations](#limitations) · [Planned: phases 2 and 3](#planned-phases-2-and-3)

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
matrix-form theorems, counterexamples when the bound fails, and the path to the large and
floating-point problems of phase 2. For a handful of hypotheses, use whichever is handy.

## Limitations

* Linear arithmetic over `ℝ` only (`ℚ`, `ℤ`, `ℕ` goals are not handled; cast them first).
* Phase 1 is exact: the dense rational tableau of the tool and the kernel check are fine up to a
  few hundred rows and variables, not for 10⁴–10⁵ constraints (that is phase 2).
* Coefficients are dense lists in the check; very sparse problems with many variables pay for
  the zeros.
* The tool is a plain simplex: no presolve, no warm start, no sparse LU.
* No CI step runs the tool yet (the examples and tests carry inline certificates and do not
  need it).

## Planned: phases 2 and 3

**Phase 2 — large LPs with floating-point duals (Neumaier–Shcherbina).** For
`max c·x`, `A x ≤ b` with known box bounds `l ≤ x ≤ u`, take an approximate `y ≥ 0` from any
solver (binary64), and bound the residual `r = c − Aᵀy` with interval arithmetic. Then
`c·x = y·(A x) + r·x ≤ y·b + Σⱼ max(rⱼ lⱼ, rⱼ uⱼ)`, a rigorous bound computed with realfp's
binary64 interval kernels and checked by `native_decide` (as the grid and linear-algebra
proofs are). This needs no exact rational solve and scales to the 10⁴–10⁵ LPs of Hales's Flyspeck
linear programs. The phase-1 design is ready for it: `RealFPLPNative` is already a precompiled
library, the row format carries over (with interval coefficients), and the tool would emit
binary64 multipliers (with HiGHS as an optional backend).

**Phase 3 — SDP weak-duality bounds.** For `max ⟨C, X⟩` s.t. `⟨Aᵢ, X⟩ = bᵢ`, `X ⪰ 0`, a
certificate is `y` with `Σ yᵢ Aᵢ − C ⪰ 0` and `Σ yᵢ bᵢ ≤ v`; the semidefiniteness is proved with
the existing exact `pos_def` (rational LDLᵀ) or, for approximate `y`, Jansson's bound from the
smallest-eigenvalue enclosure (`LinEig`) and a bound on `trace X`. Certificates would come from
Clarabel (as for `realfp_sos`), with an optional built-in solver later; Mathlib's
`Matrix.PosSemidef` gives the statement.
