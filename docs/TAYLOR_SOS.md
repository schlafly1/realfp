# Taylor-Model + SOS Hybrid (`realfp_taylor_sos`)

## Motivation

Two existing tactics in `realfp` cover complementary regimes:

* `interval` / `realfp` (and `interval_grid`) handle non-polynomial functions (`exp`, `log`,
  `sin`, `cos`, `atan`, `sqrt`, …) on a box via interval bisection, but suffer from
  exponential box blowup in dimension `d` when an inequality has a small margin `δ` near an
  interior minimum or a curve of near-zeros.
* `realfp_sos` (and the polynomial hybrid `realfp_hybrid` / `interval (touch := sos)`) prove
  tight polynomial inequalities in one exact Putinar SOS certificate over `ℚ`, without
  bisecting around minima, but apply only to polynomials.

`realfp_taylor_sos` bridges the two for **non-polynomial inequalities on boxes**: it computes a
multivariate polynomial **Taylor model** `f(x) ∈ P(x − m) + R` on a box (or subbox) and proves
the resulting shifted polynomial inequality `P(t) + r_lo − c ≥ 0` (or `c − r_hi − P(t) ≥ 0`)
using `realfp`'s existing exact Putinar SOS machinery (`RealFP.SOS.Cert`).

## Mathematical Formulation

On a box `B = ∏ᵢ [lᵢ, uᵢ]` with exact rational endpoints `lᵢ, uᵢ ∈ ℚ` (from `Spec.bitsToRat?`
on the `KI` box), set the midpoint `mᵢ = (lᵢ + uᵢ) / 2` and half-width `hᵢ = (uᵢ − lᵢ) / 2 ≥ 0`.
In shifted coordinates `tᵢ = xᵢ − mᵢ ∈ [−hᵢ, hᵢ]`:

1. **Multivariate Taylor model (`MTM`).**
   An `MTM` is a pair `⟨P, R⟩` where:
   * `P : RealFP.SOS.Poly` is a sparse exact-rational polynomial in the shifted variables `tᵢ`,
   * `R : Interval64.KF.KI` is a kernel binary64 interval remainder.

   Soundness (`MTMok ms hs f A`) states that `WF A.R` and for every `x ∈ B`,
   ```
   f(x) − P(x − m) ∈ (toI A.R).toSet.
   ```

2. **Operations and truncation.**
   * Constants (`rat`, `pi`), variables (`xᵢ = mᵢ + tᵢ`), `+`, `−`, unary `−`.
   * Multiplication (`*`) and integer powers (`^n`): multiply sparse polynomials, accumulate
     interval products `P_A·R_B + P_B·R_A + R_A·R_B`, drop terms of total degree `> ord` into
     `R` using tight monomial range enclosures (`[0, ∏ hᵢ^{αᵢ}]` for even exponents,
     `[−∏ hᵢ^{αᵢ}, ∏ hᵢ^{αᵢ}]` otherwise), and optionally round kept coefficients to dyadic
     rationals `k / 2^prec` while absorbing the rounding error into `R`. Coefficient rounding
     prevents rational denominator blowup in `decide +kernel`.
   * Transcendental compositions: split `A` into its rational constant term `c₀` and zero-constant
     tail `G = A − c₀`, enclose `δ = G(t)` on `[−h, h]` to get `|δ| ≤ r`, and expand around `c₀`
     by Horner evaluation of the degree-`ord` Taylor series plus a proved remainder:
     * `exp`: `Real.exp_bound` (`r ≤ 1`),
     * `sin`, `cos`: angle-addition formulas + `Complex.exp_bound` (`r ≤ 1`),
     * `sinh`, `cosh`: `(exp(A) ± exp(−A)) / 2`,
     * `inv`, `div`: geometric series on `u = δ / c₀` (`c₀ ≠ 0`, `r < 1`),
     * `log`: `Real.abs_log_sub_add_sum_range_le` on `u = δ / c₀` (`c₀ > 0`, `r < 1`),
     * `sqrt`: generalized binomial series for `√(1 + u)` with MVT remainder (`c₀ > 0`, `r < 1`),
     * `atan`: `atan(c₀ + δ) = atan(c₀) + atan(δ / (1 + c₀(c₀ + δ)))` + alternating series with
       MVT remainder (`1 + c₀(c₀ + δ) > 0`).

3. **Putinar SOS leaf (`TSOSCert.tsos`) and box subdivision.**
   A certificate tree `TSOSCert` has three constructors:
   * `m (c : MCert)`: ordinary interval leaf (clears subboxes away from tight regions cheaply),
   * `split (i m : Nat) (l r : TSOSCert)`: binary64 midpoint split on variable `i`,
   * `tsos (ord prec : Nat) (c : ℚ) (cert : RealFP.SOS.Cert)`: computes `⟨P, R⟩ = mtmEval ord prec ms hs e`,
     extracts exact rational bounds `rLo ≤ R ≤ rHi`, forms
     `pTarget = P + (rLo − c)` (lower bound) or `(c − rHi) − P` (upper bound),
     and checks `cert.checkPoly pTarget gs = true` against the shifted box constraints
     `tᵢ + hᵢ ≥ 0` and `hᵢ − tᵢ ≥ 0`.

   Because the remainder shrinks as `O(h^{ord+1})` under bisection, even a single split reduces
   the remainder by `2^{ord+1}` (e.g. `32×` for `ord = 4`, `64×` for `ord = 5`), so a handful
   of Taylor-SOS leaves can replace thousands or hundreds of thousands of interval leaves.

## Trust Tier

* **Default: kernel tier (`decide +kernel`).** The entire checker `checkTSOS` — both the
  multivariate Taylor-model arithmetic and the exact rational Putinar SOS identity check — runs
  inside Lean's kernel. Proved theorems use only the standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`).
* Optional `(trust := native)` switches the final check to `native_decide` for very large trees
  or high-degree certificates.

## Usage

```lean
import RealFPMathlib

example : ∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
    ∀ y ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      -1 / 10000 ≤ Real.exp (x - y) - 1 - (x - y) - (x - y) ^ 2 / 2 := by
  realfp_taylor_sos (order := 4)
```

Options: `(order := N)` (default `4`), `(prec := P)` (dyadic coefficient rounding bits, default
`24`), `(depth := D)`, `(maxBoxes := M)`, `(trust := kernel | native)`.

## Current Limitations and Next Steps

* **Uniform remainder requires a positive margin on strict-equality zeros.** When `f(x) ≥ 0`
  attains exact equality `f(x₀) = 0`, a non-zero constant remainder `−r < 0` makes
  `P(x) − r < 0` at `x₀`. Handling exact non-polynomial zeros requires either a monomial-scaled
  remainder (e.g. `|R(t)| ≤ C ‖t‖^{2k}`) or combining with `interval (touch := auto)` when the
  Hessian is positive definite.
* **Domain / radius conditions.** `exp`, `sin`, `cos` require tail radius `r ≤ 1`, and `inv`,
  `log`, `sqrt` require `r < 1`; on wide boxes, subdivision automatically splits until the
  condition holds.
* **External SOS fallback.** The current tactic uses the built-in pure-Lean solver
  `RealFPSOSSolve`; wiring `sos/realfp_sos.py` for higher-degree / many-variable problems is a
  straightforward follow-up.

## Examples and measured timings

All four examples in `RealFPMathlib/Examples/TaylorSOS.lean` are proved in the default
**kernel** trust tier (`decide +kernel`, standard Lean axioms only: `propext`,
`Classical.choice`, `Quot.sound`). Plain `realfp_sos` cannot apply to any of them because
they are non-polynomial. Measured on the Linux box (`LEAN_NUM_THREADS=2`, Lean 4.37.1):

| Example | Goal & Box | `realfp_taylor_sos` (kernel) | `interval (maxBoxes := 2000)` |
|---|---|---|---|
| `exp_valley_2d` | `exp(x-y) + exp(y-x) ≥ 2 - 10⁻⁵` on `[-1/4, 1/4]²` | 1 leaf, 0 splits (~10.9 s: 2.4 s search + 8.5 s check) | > 25 s timeout |
| `exp_cos_cancel_2d` | `exp(x-y) - cos(x+y) - (x-y) ≥ -10⁻⁵` on `[-1/4, 1/4]²` | 1 leaf, 0 splits (~8.5 s: 0.15 s search + 8.3 s check) | > 25 s timeout |
| `atan_sqrt_2d` | `arctan(x+y) + √(1+(x+y)²) - 1 - (x+y) ≥ -1/2000` on `[-1/5, 1/5]²` | 1 leaf, 0 splits (~9.1 s: 2.1 s search + 7.0 s check) | > 25 s timeout |
| `exp_amgm_3d` | `exp(x-y) + exp(y-z) + exp(z-x) ≥ 3 - 10⁻⁴` on `[-1/8, 1/8]³` | 1 leaf, 0 splits (~7.6 s: 1.5 s search + 6.2 s check) | Failed after 14.1 s (> 2000 boxes, 8018 evals) |

Building the full `RealFPMathlib.Examples.TaylorSOS` file (all 4 kernel-checked theorems)
takes ~31 s total.
