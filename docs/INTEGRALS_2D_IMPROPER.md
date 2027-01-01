# 2D and improper integrals

realfp extends its 1D kernel-checked `integral_bound` tactic with:

1. **2D rectangle integrals (`integral2_bound`)** — `RealFPMathlib/Integral2D.lean` and
   `RealFPMathlib/Integral2DTactic.lean`.
2. **Improper integrals (`improper_integral_bound` and lemmas)** —
   `RealFPMathlib/ImproperIntegral.lean` and `RealFPMathlib/ImproperIntegralTactic.lean`.

Every theorem in both modules is **kernel-checked** (`decide +kernel`) and depends only on
Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## 2D integrals over rectangles (`integral2_bound`)

`integral2_bound` proves bounds (`≤`, `<`, `∈ Set.Icc`, and conjunctions) on both:

- Iterated integrals: `∫ x in a..b, ∫ y in c..d, f x y`
- Product-rectangle Bochner integrals: `∫ p in Set.Icc a b ×ˢ Set.Icc c d, f p` (reduced to
  the iterated integral by Fubini, `RealFP.Quad2.setIntegral_rect_eq`).

### Method

On each cell `[xl, xh] × [yl, yh]` of an adaptive binary split tree (`RectCert`), the tactic
evaluates a bivariate Taylor model `RealFP.TaylorSOS.mtmEval` of `f` in shifted variables
`(x - mx, y - my) ∈ [-hx, hx] × [-hy, hy]`. The polynomial part is integrated **exactly** in
`ℚ` (odd powers integrate to `0`, even powers to `(2 h^(e+1))/(e+1)`), and the interval
remainder is multiplied by the cell area `(xh - xl)(yh - yl)`.

Supported operations match `mtmEval`: `+ - * / ^n`, rationals, `π`, `exp`, `log`, `sin`,
`cos`, `sinh`, `cosh`, `sqrt`, `atan`. Options: `(order := K)`, `(maxBoxes := n)`,
`(trust := kernel|native)`.

### Example

```lean
import RealFPMathlib.Integral2DTactic

theorem gauss2_icc :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, Real.exp (-(x ^ 2 + y ^ 2))) ∈
      Set.Icc (0.557 : ℝ) 0.5585 := by
  integral2_bound (order := 4)

theorem gauss2_rect_icc :
    (∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, Real.exp (-(p.1 ^ 2 + p.2 ^ 2))) ∈
      Set.Icc (0.557 : ℝ) 0.5585 := by
  integral2_bound (order := 4)
```

### Measured timings (kernel mode, `RealFPMathlib/Examples/Integral2D.lean`)

| Example | Domain | Enclosure | Kernel time |
|---|---|---|---|
| `∫∫ sin(x * y)` | `[0, 1]²` | `[0.239, 0.241]` | 10.9 s |
| `∫∫ exp(-(x² + y²))` (iterated) | `[0, 1]²` | `[0.557, 0.5585]` | 23.2 s |
| `∫_{[0,1]²} exp(-(x² + y²))` (product) | `[0, 1]²` | `[0.557, 0.5585]` | 22.0 s |
| `∫∫ log(1 + x + y)` | `[0, 1]²` | `[0.670, 0.6725]` | 8.4 s |

## Improper integrals (`improper_integral_bound`)

`RealFPMathlib/ImproperIntegral.lean` provides splitting, dominating-tail, and
endpoint-singularity lemmas, and `improper_integral_bound` automates splitting at a cutoff
`T` (or endpoint cut `δ`), bounding the smooth finite subinterval with `integral_bound`,
and closing the final inequality (including non-rational targets such as `√π / 2 + ε`) with
`interval`.

### Infinite domains (`Set.Ioi`, `Set.Ici`, `Set.Iio`, `Set.Iic`, `ℝ`)

- Splitting: `integral_Ioi_eq_add`, `integral_Ici_eq_add`, `integral_Iio_eq_add`,
  `integral_Iic_eq_add`, `integral_univ_eq_add`.
- Ready-to-use dominating tails:
  - Exponential: `integral_Ioi_exp_neg_mul`, `integral_Ioi_tail_of_le_exp`
  - Gaussian: `integral_exp_neg_sq_Ioi_le`, `integral_gauss_Ioi_le`
  - Power law (`p > 1`): `integral_Ioi_tail_of_le_rpow`

```lean
import RealFPMathlib.ImproperIntegralTactic
open RealFP.ImproperIntegral

theorem gauss_Ioi_le :
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2)) ≤ Real.sqrt Real.pi / 2 + 1 / 1000 := by
  improper_integral_bound (cutoff := 4) (tail := integral_gauss_Ioi_le (T := 4) (by norm_num))
```

### Integrable endpoint singularities

- Logarithmic: `intervalIntegrable_log_zero`, `integral_log_zero`,
  `integral_zero_bounds_of_log_sing`
- Power (`x^(-α)`, `α < 1`) and `1/√x`: `integral_rpow_neg_zero`,
  `integral_inv_sqrt_zero`, `integral_zero_bounds_of_rpow_sing`
- Square-root desingularization (`x = u²`): `integral_div_sqrt_eq` and
  `integral_mul_rpow_neg_half_eq`, which turn `∫₀^{r²} g(x)/√x dx` into the smooth integral
  `∫₀^r 2 g(u²) du` for 12–16 digit bounds via `integral_bound`.

### Measured timings (kernel mode, `RealFPMathlib/Examples/ImproperIntegral.lean`)

| Example | Method | Enclosure / bound | Kernel time |
|---|---|---|---|
| `∫₀^∞ exp(-x²)` | Gaussian tail (`T = 4`) | `≤ √π/2 + 1/1000` | 7.3 s |
| `∫₀^∞ exp(-x²)` | Gaussian tail (`T = 5`) | `[0.886226, 0.886228]` (6 d) | 16.4 s |
| `∫₀^∞ 1/(1 + x⁴)` | Power-law tail `x⁻⁴` (`T = 10`) | `[1.109, 1.112]` | 2.7 s |
| `∫₀¹ log x` | Exact log cut (`δ = 1/100`) | `[-1.002, -0.998]` | 7.2 s |
| `∫₀¹ log x * cos x` | Dominating log cut (`δ = 1/100`) | `[-1.01, -0.83]` | 7.3 s |
| `∫₀¹ 1 / √x` | Exact `1/√x` cut (`δ = 1/16`) | `[1.999, 2.001]` | 1.2 s |
| `∫₀¹ exp(-x) / √x` | `x = u²` desingularization | `[1.493648265624, 1.493648265626]` (12 d) | 0.83 s |

## Limitations

- `integral2_bound` uses `mtmEval` (rational polynomial arithmetic in the kernel), so tight
  bounds needing many cells or high order (> 6) are slow in kernel mode; use
  `(trust := native)` if high precision in 2D is needed. Non-rectangular 2D domains and
  registered (`IExpr.ext`) functions are not yet supported.
- `improper_integral_bound` currently requires an explicit `(cutoff := T) (tail := htail)`
  for `Set.Ioi` / `Set.Ici` or `(cut := δ) (head := hhead)` for left-endpoint singularities;
  right-endpoint singularities, `Set.Iio`, and full-line `ℝ` integrals use the lemmas in
  `RealFP.ImproperIntegral` directly together with `integral_bound`.
