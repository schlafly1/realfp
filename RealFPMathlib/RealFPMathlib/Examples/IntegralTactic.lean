/-
`integral_bound` examples (kernel Taylor quadrature, standard axioms only).
-/
import RealFPMathlib.IntegralTactic

namespace RealFP.Examples.IntegralTactic

theorem gauss_lower : (0.7468 : ℝ) ≤ ∫ x in (0:ℝ)..1, Real.exp (-x ^ 2) := by integral_bound

theorem gauss_icc : (∫ x in (0:ℝ)..1, Real.exp (-x ^ 2)) ∈ Set.Icc (0.7468 : ℝ) 0.7469 := by
  integral_bound

/-- `log 2 = ∫₁² 1/x` to four digits (adaptive cells, power-denominator quotient rule). -/
theorem inv_icc : (∫ x in (1:ℝ)..2, 1 / x) ∈ Set.Icc (0.6931 : ℝ) 0.6932 := by integral_bound

/-- `1 - cos 1 = ∫₀¹ sin x`. -/
theorem sin_icc : (∫ x in (0:ℝ)..1, Real.sin x) ∈ Set.Icc (0.4596 : ℝ) 0.4598 := by integral_bound

/-- `π/4 = ∫₀¹ 1/(1+x²)`. -/
theorem atan_icc : (∫ x in (0:ℝ)..1, 1 / (1 + x ^ 2)) ∈ Set.Icc (0.7853 : ℝ) 0.7854 := by
  integral_bound

/-- `∫₀¹ arctan x = π/4 - (ln 2)/2 ≈ 0.43882457311747564 > 0.43882`
(shows the LeanCert benchmark `p17` upper bound `≤ 0.43882` is false). -/
theorem arctan_gt : (0.43882 : ℝ) < ∫ x in (0:ℝ)..1, Real.arctan x := by integral_bound

/-- 12-digit enclosure of `∫₀¹ arctan x = π/4 - (ln 2)/2`. -/
theorem arctan_icc_12d :
    (∫ x in (0:ℝ)..1, Real.arctan x) ∈ Set.Icc (0.438824573117 : ℝ) 0.438824573118 := by
  integral_bound

/-- Composed `arctan`: 10-digit enclosure of `∫₀¹ arctan (x²)`. -/
theorem arctan_sq_icc :
    (∫ x in (0:ℝ)..1, Real.arctan (x ^ 2)) ∈ Set.Icc (0.2979026689 : ℝ) 0.2979026690 := by
  integral_bound

/-- `∫₀¹ √(1 + x) = (2/3)(2√2 - 1)` to 12 digits. -/
theorem sqrt_icc_12d :
    (∫ x in (0:ℝ)..1, Real.sqrt (1 + x)) ∈ Set.Icc (1.218951416497 : ℝ) 1.218951416498 := by
  integral_bound

/-- `∫₁² log x = 2 ln 2 - 1` to 16 digits. -/
theorem log_icc_16d :
    (∫ x in (1:ℝ)..2, Real.log x) ∈ Set.Icc (0.3862943611198906 : ℝ) 0.3862943611198907 := by
  integral_bound

/-- `∫₀¹ exp (-x²)` to 16 digits. -/
theorem gauss_icc_16d :
    (∫ x in (0:ℝ)..1, Real.exp (-x ^ 2)) ∈ Set.Icc (0.7468241328124270 : ℝ) 0.7468241328124271 := by
  integral_bound

/-- `Si 2 - Si 1 = ∫₁² sin x / x` to 8 digits. -/
theorem sinx_x_icc_8d :
    (∫ x in (1:ℝ)..2, Real.sin x / x) ∈ Set.Icc (0.65932990 : ℝ) 0.65932991 := by
  integral_bound

/-- `∫₀¹ tanh x = ln (cosh 1)` to 10 digits. -/
theorem tanh_icc_10d :
    (∫ x in (0:ℝ)..1, Real.tanh x) ∈ Set.Icc (0.4337808304 : ℝ) 0.4337808305 := by
  integral_bound

end RealFP.Examples.IntegralTactic
