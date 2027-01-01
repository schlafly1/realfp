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

### 2D worked examples

From [Integral2D.lean](../RealFPMathlib/RealFPMathlib/Examples/Integral2D.lean). Use these imports and namespaces before the theorems:

```lean
import RealFPMathlib.Integral2DTactic
open Set MeasureTheory
```

#### Sine of `x * y`

True value: `0.2398117420005647…`. Kernel-mode time: **10.9 s**.

```lean
theorem sin_xy_icc :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, Real.sin (x * y)) ∈
      Set.Icc (0.239 : ℝ) 0.241 := by
  integral2_bound (order := 4)
```

#### 2D Gaussian, iterated

True value: `0.5577462853510336…`. Kernel-mode time: **23.2 s**.

```lean
theorem gauss2_icc :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, Real.exp (-(x ^ 2 + y ^ 2))) ∈
      Set.Icc (0.557 : ℝ) 0.5585 := by
  integral2_bound (order := 4)
```

#### 2D Gaussian, product measure

True value: `0.5577462853510336…`. Kernel-mode time: **22.0 s**.

```lean
theorem gauss2_rect_icc :
    (∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, Real.exp (-(p.1 ^ 2 + p.2 ^ 2))) ∈
      Set.Icc (0.557 : ℝ) 0.5585 := by
  integral2_bound (order := 4)
```

#### Logarithm of `1 + x + y`

True value: `(9/2) ln 3 − 4 ln 2 − 3/2 ≈ 0.6711665767667124`. Kernel-mode time: **8.4 s**.

```lean
theorem log_2d_icc :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, Real.log (1 + x + y)) ∈
      Set.Icc (0.670 : ℝ) 0.6725 := by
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

### Infinite-domain worked examples

From [ImproperIntegral.lean](../RealFPMathlib/RealFPMathlib/Examples/ImproperIntegral.lean). Use these imports and namespaces before the theorems:

```lean
import RealFPMathlib.ImproperIntegralTactic
open Set MeasureTheory RealFP.ImproperIntegral
```

#### Gaussian on `[0, ∞)`: comparison with `√π / 2`

True value: `√π / 2 ≈ 0.8862269254527580`. Kernel-mode time: **7.3 s**.

```lean
theorem gauss_Ioi_le :
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2)) ≤ Real.sqrt Real.pi / 2 + 1 / 1000 := by
  improper_integral_bound (cutoff := 4) (tail := integral_gauss_Ioi_le (T := 4) (by norm_num))
```

#### Gaussian on `[0, ∞)`: 6 digits

True value: `√π / 2 ≈ 0.8862269254527580`. Kernel-mode time: **16.4 s**.

```lean
theorem gauss_Ioi_icc :
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2)) ∈ Set.Icc (0.886226 : ℝ) 0.886228 := by
  improper_integral_bound (cutoff := 5) (tail := integral_gauss_Ioi_le (T := 5) (by norm_num))
```

#### Power-law tail

True value: `π / (2√2) ≈ 1.1107207345395916`. Kernel-mode time: **2.7 s**.

```lean
theorem inv_one_add_x4_Ioi :
    (∫ x in Set.Ioi (0 : ℝ), 1 / (1 + x ^ 4)) ∈ Set.Icc (1.109 : ℝ) 1.112 := by
  have hcont : Continuous (fun x : ℝ => 1 / (1 + x ^ 4)) := by
    refine Continuous.div continuous_const (continuous_const.add (continuous_pow 4)) fun x => ?_
    change (1 : ℝ) + x ^ 4 ≠ 0
    positivity
  have htail := integral_Ioi_tail_of_le_rpow (f := fun x : ℝ => 1 / (1 + x ^ 4))
    (T := 10) (p := 4) (M := 1) (by norm_num) (by norm_num)
    hcont.aestronglyMeasurable
    (fun x _ => by positivity)
    (fun x hx => by
      have hx0 : 0 < x := lt_trans (by norm_num : (0 : ℝ) < 10) hx
      rw [one_mul, Real.rpow_neg hx0.le, ← one_div]
      norm_cast
      exact one_div_le_one_div_of_le (by positivity) (by linarith))
  improper_integral_bound (cutoff := 10) (tail := htail) (precision := 128) (order := 8)
```

### Integrable endpoint singularities

- Logarithmic: `intervalIntegrable_log_zero`, `integral_log_zero`,
  `integral_zero_bounds_of_log_sing`
- Power (`x^(-α)`, `α < 1`) and `1/√x`: `integral_rpow_neg_zero`,
  `integral_inv_sqrt_zero`, `integral_zero_bounds_of_rpow_sing`
- Square-root desingularization (`x = u²`): `integral_div_sqrt_eq` and
  `integral_mul_rpow_neg_half_eq`, which turn `∫₀^{r²} g(x)/√x dx` into the smooth integral
  `∫₀^r 2 g(u²) du` for 12–16 digit bounds via `integral_bound`.

### Endpoint-singularity worked examples

From [ImproperIntegral.lean](../RealFPMathlib/RealFPMathlib/Examples/ImproperIntegral.lean). Use these imports and namespaces before the theorems:

```lean
import RealFPMathlib.ImproperIntegralTactic
open Set MeasureTheory RealFP.ImproperIntegral
```

#### `log x`

True value: `−1`. Kernel-mode time: **7.2 s**.

```lean
theorem log_zero_one_icc :
    (∫ x in (0 : ℝ)..1, Real.log x) ∈ Set.Icc (-1.002 : ℝ) (-0.998) := by
  have hhead : IntervalIntegrable Real.log volume 0 (1 / 100 : ℝ) ∧
      ((1 / 100 : ℝ) * Real.log (1 / 100) - 1 / 100) ≤
        (∫ x in (0 : ℝ)..(1 / 100 : ℝ), Real.log x) ∧
      (∫ x in (0 : ℝ)..(1 / 100 : ℝ), Real.log x) ≤
        ((1 / 100 : ℝ) * Real.log (1 / 100) - 1 / 100) := by
    refine ⟨intervalIntegrable_log_zero _, ?_, ?_⟩ <;> rw [integral_log_zero]
  improper_integral_bound (cut := 1 / 100) (head := hhead)
```

#### `log x * cos x`

True value: `−0.9460830703671830…`. Kernel-mode time: **7.3 s**.

```lean
theorem log_cos_icc :
    (∫ x in (0 : ℝ)..1, Real.log x * Real.cos x) ∈ Set.Icc (-1.01 : ℝ) (-0.83) := by
  have hcont : ContinuousOn (fun x : ℝ => Real.log x * Real.cos x) (Ioc 0 (1 / 100)) :=
    (Real.continuousOn_log.mono fun x (hx : x ∈ Ioc 0 (1 / 100)) => ne_of_gt hx.1).mul
      Real.continuous_cos.continuousOn
  have hhead := integral_zero_bounds_of_log_sing (f := fun x => Real.log x * Real.cos x)
    (δ := 1 / 100) (M := 1) (by norm_num)
    (hcont.aestronglyMeasurable measurableSet_Ioc)
    (fun x hx => by
      have hlog : Real.log x ≤ 0 := Real.log_nonpos hx.1.le (le_trans hx.2 (by norm_num))
      have hneg : 0 ≤ -Real.log x := neg_nonneg.2 hlog
      rw [abs_mul, abs_of_nonpos hlog, one_mul]
      exact mul_le_of_le_one_right hneg (Real.abs_cos_le_one x))
  improper_integral_bound (cut := 1 / 100) (head := hhead) (precision := 128) (order := 8)
```

#### `1 / √x`

True value: `2`. Kernel-mode time: **1.2 s**.

```lean
theorem inv_sqrt_icc :
    (∫ x in (0 : ℝ)..1, 1 / Real.sqrt x) ∈ Set.Icc (1.999 : ℝ) 2.001 := by
  have hcont : ContinuousOn (fun x : ℝ => 1 / Real.sqrt x) (Ioc 0 (1 / 16)) :=
    continuousOn_const.div Real.continuous_sqrt.continuousOn
      (fun x (hx : x ∈ Ioc 0 (1 / 16)) => (Real.sqrt_pos.2 hx.1).ne')
  have hhead : IntervalIntegrable (fun x : ℝ => 1 / Real.sqrt x) volume 0 (1 / 16 : ℝ) ∧
      2 * Real.sqrt (1 / 16 : ℝ) ≤ (∫ x in (0 : ℝ)..(1 / 16 : ℝ), 1 / Real.sqrt x) ∧
      (∫ x in (0 : ℝ)..(1 / 16 : ℝ), 1 / Real.sqrt x) ≤ 2 * Real.sqrt (1 / 16 : ℝ) := by
    refine ⟨?_, ?_, ?_⟩
    · exact (integral_zero_bounds_of_rpow_sing (f := fun x => 1 / Real.sqrt x)
        (δ := 1 / 16) (α := 1 / 2) (M := 1) (by norm_num) (by norm_num)
        (hcont.aestronglyMeasurable measurableSet_Ioc)
        (fun x _ => by positivity)
        (fun x hx => by
          rw [one_mul, Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hx.1.le])).1
    · rw [integral_inv_sqrt_zero (by norm_num)]
    · rw [integral_inv_sqrt_zero (by norm_num)]
  improper_integral_bound (cut := 1 / 16) (head := hhead) (precision := 128) (order := 8)
```

#### `exp (−x) / √x` to 12 digits

True value: `√π · erf(1) ≈ 1.4936482656248540`. Kernel-mode time: **0.83 s**.

```lean
theorem exp_div_sqrt_12d :
    (∫ x in (0 : ℝ)..1, Real.exp (-x) / Real.sqrt x) ∈
      Set.Icc (1.493648265624 : ℝ) 1.493648265626 := by
  have hsub := integral_div_sqrt_eq (g := fun x => Real.exp (-x)) (r := 1) (by norm_num)
    (by fun_prop : Continuous fun x : ℝ => Real.exp (-x)).continuousOn
  rw [show (1 : ℝ) ^ 2 = 1 by norm_num] at hsub
  rw [hsub]
  integral_bound
```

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

## 1D arctangent integrals (`integral_bound`)

From [IntegralTactic.lean](../RealFPMathlib/RealFPMathlib/Examples/IntegralTactic.lean). Use these imports and namespaces before the theorems:

```lean
import RealFPMathlib.IntegralTactic
```

#### `arctan x` to 12 digits

True value: `π/4 − (ln 2)/2 ≈ 0.43882457311747565`. Kernel-mode time: **6.8 s (previously about 170 s)**.

```lean
theorem arctan_icc_12d :
    (∫ x in (0:ℝ)..1, Real.arctan x) ∈ Set.Icc (0.438824573117 : ℝ) 0.438824573118 := by
  integral_bound
```

#### `arctan x` to 16 digits

True value: `π/4 − (ln 2)/2 ≈ 0.43882457311747565`. Kernel-mode time: **18.5 s** when this support was added. This variant was checked separately and is not in the example file above.

```lean
theorem arctan_icc_16d :
    (∫ x in (0:ℝ)..1, Real.arctan x) ∈ Set.Icc (0.4388245731174756 : ℝ) 0.4388245731174757 := by
  integral_bound
#print axioms arctan_icc_16d
```

## Limitations

- `integral2_bound` uses `mtmEval` (rational polynomial arithmetic in the kernel), so tight
  bounds needing many cells or high order (> 6) are slow in kernel mode; use
  `(trust := native)` if high precision in 2D is needed. Non-rectangular 2D domains and
  registered (`IExpr.ext`) functions are not yet supported.
- `improper_integral_bound` currently requires an explicit `(cutoff := T) (tail := htail)`
  for `Set.Ioi` / `Set.Ici` or `(cut := δ) (head := hhead)` for left-endpoint singularities;
  right-endpoint singularities, `Set.Iio`, and full-line `ℝ` integrals use the lemmas in
  `RealFP.ImproperIntegral` directly together with `integral_bound`.

- `integral2_bound` requires ordered rational endpoints (`a ≤ b`, `c ≤ d`) and rational target
  bounds. The optional `trust := native` mode uses `native_decide`; all examples above use
  kernel mode. Timings vary by machine.
