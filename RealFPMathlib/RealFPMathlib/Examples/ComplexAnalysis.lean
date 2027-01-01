/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Examples for certified complex analysis (item 5.3):
1. Certified polynomial zero counting in disks and rectangles (`complex_zero_count`).
2. Certified contour integral enclosures on circles (`circleIntegral`) and rectangles
   (`rectIntegral`), reusing `integral_bound`.
3. Sound enclosures across the negative real axis branch cut for `Complex.arg`,
   `z ^ (1 / 2 : ℂ)`, and `Complex.log`.

Every theorem below is kernel-checked and uses only standard Lean axioms.
-/
import RealFPMathlib.ComplexZeroCountTactic
import RealFPMathlib.ContourIntegral
import RealFPMathlib.ComplexTactic

open Complex MeasureTheory RealFP.ContourIntegral RealFP.ComplexZeroCount

namespace RealFP.Examples.ComplexAnalysis

/-! ## 1. Certified polynomial zero counting -/

/-- Degree 6 polynomial `p₆(z) = z⁶ - 5 z² + 1` has exactly 2 roots (with multiplicity)
in the open unit disk `‖z‖ < 1`. -/
def poly6Coeffs : List (ℚ × ℚ) :=
  [(1, 0), (0, 0), (-5, 0), (0, 0), (0, 0), (0, 0), (1, 0)]

theorem poly6_unit_disk_roots :
    ((polyOfCoeffs poly6Coeffs).roots.filter (fun r => ‖r‖ < (1 : ℝ))).card = 2 := by
  complex_zero_count

/-- Degree 7 polynomial with complex-rational coefficients:
`p₇(z) = z⁷ + (1/2) z⁴ - 4 z³ + (1/2) i z + 1` has exactly 3 roots in `‖z‖ < 1`. -/
def poly7Coeffs : List (ℚ × ℚ) :=
  [(1, 0), (0, 1/2), (0, 0), (-4, 0), (1/2, 0), (0, 0), (0, 0), (1, 0)]

theorem poly7_unit_disk_roots :
    ((polyOfCoeffs poly7Coeffs).roots.filter (fun r => ‖r‖ < (1 : ℝ))).card = 3 := by
  complex_zero_count

/-- Degree 5 polynomial `p₅(z) = z⁵ - 3 z² + 1` has exactly 2 roots in the open
rectangle `(-1, 1) × (-1, 1)`. -/
def poly5Coeffs : List (ℚ × ℚ) :=
  [(1, 0), (0, 0), (-3, 0), (0, 0), (0, 0), (1, 0)]

theorem poly5_rect_roots :
    ((polyOfCoeffs poly5Coeffs).roots.filter
      (fun r => (-1 : ℝ) < r.re ∧ r.re < 1 ∧ (-1 : ℝ) < r.im ∧ r.im < 1)).card = 2 := by
  complex_zero_count

/-- Multiplicity example: `(z - 1/4)² (z + 1/2) (z² + 4)` has a double root at `1/4`,
a simple root at `-1/2`, and two roots at `±2i`, so 3 roots (counting multiplicity)
in the open unit disk `‖z‖ < 1`.
Expanded: `z⁵ + (61/16) z³ + (1/32) z² - (1/4) z + 1/8`. -/
def polyMultCoeffs : List (ℚ × ℚ) :=
  [(1/8, 0), (-1/4, 0), (1/32, 0), (61/16, 0), (0, 0), (1, 0)]

theorem polyMult_unit_disk_roots :
    ((polyOfCoeffs polyMultCoeffs).roots.filter (fun r => ‖r‖ < (1 : ℝ))).card = 3 := by
  complex_zero_count

/-! ## 2. Certified contour integral enclosures -/

/-- Circle integral `∮ z in C(0, 1), exp(z / 2) / z = 2π i`:
enclose the imaginary part inside `[6.283, 6.284]` via `circleIntegral_im_eq` + `integral_bound`. -/
theorem circleIntegral_exp_div_z_im :
    (6.283 : ℝ) ≤ (∮ z in C(0, 1), Complex.exp (z / 2) / z).im ∧
    (∮ z in C(0, 1), Complex.exp (z / 2) / z).im ≤ (6.284 : ℝ) := by
  have hc : CircleIntegrable (fun z : ℂ => Complex.exp (z / 2) / z) 0 1 := by
    apply circleIntegrable_of_continuousOn
    refine (Complex.continuous_exp.comp (continuous_id.div_const 2)).continuousOn.div
      continuousOn_id fun z hz => ?_
    simp only [Metric.mem_sphere, dist_zero_right, abs_one] at hz
    intro h0; simp [h0] at hz
  rw [circleIntegral_im_eq _ 0 1 hc]
  have hrew : (∫ t in (0 : ℝ)..1,
      (2 * Real.pi * 1) *
        ((Complex.exp (circlePt 0 1 t / 2) / circlePt 0 1 t).re * Real.cos (2 * Real.pi * t) -
         (Complex.exp (circlePt 0 1 t / 2) / circlePt 0 1 t).im * Real.sin (2 * Real.pi * t))) =
      ∫ t in (0 : ℝ)..1,
        (2 * Real.pi) * Real.exp (Real.cos (2 * Real.pi * t) / 2) *
          Real.cos (Real.sin (2 * Real.pi * t) / 2) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hnorm : Real.cos (2 * Real.pi * t) ^ 2 + Real.sin (2 * Real.pi * t) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    have hsq : Real.cos (2 * Real.pi * t) * Real.cos (2 * Real.pi * t) +
        Real.sin (2 * Real.pi * t) * Real.sin (2 * Real.pi * t) = 1 := by
      simpa [sq] using hnorm
    have hpt : (circlePt 0 1 t / 2).re = Real.cos (2 * Real.pi * t) / 2 ∧
        (circlePt 0 1 t / 2).im = Real.sin (2 * Real.pi * t) / 2 := by
      simp only [circlePt, zero_add, one_mul, Complex.div_ofNat_re, Complex.div_ofNat_im,
        Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, sub_zero, add_zero, zero_add, and_self]
    simp only [Complex.div_re, Complex.div_im, Complex.exp_re, Complex.exp_im,
      Complex.normSq_apply, hpt.1, hpt.2]
    simp only [circlePt, zero_add, one_mul, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
    simp only [hsq, div_one]
    calc (2 * Real.pi) *
          ((Real.exp (Real.cos (2 * Real.pi * t) / 2) * Real.cos (Real.sin (2 * Real.pi * t) / 2) *
              Real.cos (2 * Real.pi * t) +
            Real.exp (Real.cos (2 * Real.pi * t) / 2) * Real.sin (Real.sin (2 * Real.pi * t) / 2) *
              Real.sin (2 * Real.pi * t)) * Real.cos (2 * Real.pi * t) -
           (Real.exp (Real.cos (2 * Real.pi * t) / 2) * Real.sin (Real.sin (2 * Real.pi * t) / 2) *
              Real.cos (2 * Real.pi * t) -
            Real.exp (Real.cos (2 * Real.pi * t) / 2) * Real.cos (Real.sin (2 * Real.pi * t) / 2) *
              Real.sin (2 * Real.pi * t)) * Real.sin (2 * Real.pi * t))
        = (2 * Real.pi) * Real.exp (Real.cos (2 * Real.pi * t) / 2) *
            Real.cos (Real.sin (2 * Real.pi * t) / 2) *
            (Real.cos (2 * Real.pi * t) ^ 2 + Real.sin (2 * Real.pi * t) ^ 2) := by ring
      _ = (2 * Real.pi) * Real.exp (Real.cos (2 * Real.pi * t) / 2) *
            Real.cos (Real.sin (2 * Real.pi * t) / 2) := by rw [hnorm, mul_one]
  rw [hrew]
  integral_bound

/-- Rectangle contour integral `rectIntegral (fun z => 1 / z) (-1) 1 (-1) 1 = 2π i`:
enclose the imaginary part inside `[6.283, 6.284]`. -/
theorem rectIntegral_inv_im :
    (6.283 : ℝ) ≤ (rectIntegral (fun z : ℂ => 1 / z) (-1) 1 (-1) 1).im ∧
    (rectIntegral (fun z : ℂ => 1 / z) (-1) 1 (-1) 1).im ≤ (6.284 : ℝ) := by
  have hne_bot : ∀ x : ℝ, ((x : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I) ≠ 0 := fun x h => by
    have := congr_arg Complex.im h; simp at this
  have hne_top : ∀ x : ℝ, ((x : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) ≠ 0 := fun x h => by
    have := congr_arg Complex.im h; simp at this
  have hne_rt : ∀ y : ℝ, (((1 : ℝ) : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := fun y h => by
    have := congr_arg Complex.re h; simp at this
  have hne_lft : ∀ y : ℝ, (((-1 : ℝ) : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := fun y h => by
    have := congr_arg Complex.re h; simp at this
  have hbot : IntervalIntegrable (fun x : ℝ => (1 : ℂ) / ((x : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I)) volume (-1) 1 :=
    (continuous_const.div (by fun_prop) hne_bot).intervalIntegrable _ _
  have hrt : IntervalIntegrable (fun y : ℝ => (1 : ℂ) / (((1 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) volume (-1) 1 :=
    (continuous_const.div (by fun_prop) hne_rt).intervalIntegrable _ _
  have htop : IntervalIntegrable (fun x : ℝ => (1 : ℂ) / ((x : ℂ) + ((1 : ℝ) : ℂ) * Complex.I)) volume (-1) 1 :=
    (continuous_const.div (by fun_prop) hne_top).intervalIntegrable _ _
  have hlft : IntervalIntegrable (fun y : ℝ => (1 : ℂ) / (((-1 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) volume (-1) 1 :=
    (continuous_const.div (by fun_prop) hne_lft).intervalIntegrable _ _
  rw [rectIntegral_im_eq _ (-1) 1 (-1) 1 hbot hrt htop hlft]
  have hx : (∫ x in (-1 : ℝ)..1,
      ((1 : ℂ) / ((x : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I)).im -
      ((1 : ℂ) / ((x : ℂ) + ((1 : ℝ) : ℂ) * Complex.I)).im) =
      ∫ x in (-1 : ℝ)..1, 2 / (x ^ 2 + 1) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [one_div, Complex.inv_im, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, add_zero, zero_add]
    ring
  have hy : (∫ y in (-1 : ℝ)..1,
      ((1 : ℂ) / (((1 : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re -
      ((1 : ℂ) / (((-1 : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re) =
      ∫ y in (-1 : ℝ)..1, 2 / (y ^ 2 + 1) := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [one_div, Complex.inv_re, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, add_zero, zero_add]
    ring
  rw [hx, hy]
  have h1 : (3.1415 : ℝ) ≤ ∫ x in (-1 : ℝ)..1, 2 / (x ^ 2 + 1) ∧
      ∫ x in (-1 : ℝ)..1, 2 / (x ^ 2 + 1) ≤ (3.142 : ℝ) := by
    integral_bound
  constructor <;> linarith

/-! ## 3. Branch-cut enclosures (`arg`, `sqrt`, `log`) -/

/-- Tight principal-branch `Complex.arg` on a box touching `(-∞, 0)` from the upper half-plane. -/
theorem arg_touching_neg_real_upper (z : ℂ)
    (hre : z.re ∈ Set.Icc (-2 : ℝ) (-1)) (him : z.im ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    (2.6 : ℝ) ≤ Complex.arg z ∧ Complex.arg z ≤ (3.15 : ℝ) := by
  realfp_complex

/-- Sound principal-branch `Complex.arg` on a box strictly straddling `(-∞, 0)`. -/
theorem arg_straddling_branch_cut (z : ℂ)
    (hre : z.re ∈ Set.Icc (-2 : ℝ) (-1)) (him : z.im ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    (-3.15 : ℝ) ≤ Complex.arg z ∧ Complex.arg z ≤ (3.15 : ℝ) := by
  realfp_complex

/-- Sound principal-branch `z ^ (1 / 2 : ℂ)` on a box strictly straddling `(-∞, 0)`,
with a tight non-negative real-part enclosure via the half-angle formula. -/
theorem csqrt_straddling_branch_cut (z : ℂ)
    (hre : z.re ∈ Set.Icc (-2 : ℝ) (-1)) (him : z.im ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    (0 : ℝ) ≤ (z ^ (1 / 2 : ℂ)).re ∧ (z ^ (1 / 2 : ℂ)).re ≤ (0.3 : ℝ) := by
  realfp_complex

/-- Sound `z ^ (1 / 2 : ℂ)` on a box containing `0`. -/
theorem csqrt_containing_zero (z : ℂ)
    (hre : z.re ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4)) (him : z.im ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4)) :
    (0 : ℝ) ≤ (z ^ (1 / 2 : ℂ)).re ∧ (z ^ (1 / 2 : ℂ)).re ≤ (0.65 : ℝ) := by
  realfp_complex

/-- Sound principal-branch `Complex.log` on a box straddling `(-∞, 0)` away from `0`. -/
theorem clog_straddling_branch_cut (z : ℂ)
    (hre : z.re ∈ Set.Icc (-2 : ℝ) (-1)) (him : z.im ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    (0 : ℝ) ≤ (Complex.log z).re ∧ (Complex.log z).re ≤ (0.75 : ℝ) ∧
    (-3.15 : ℝ) ≤ (Complex.log z).im ∧ (Complex.log z).im ≤ (3.15 : ℝ) := by
  realfp_complex

end RealFP.Examples.ComplexAnalysis
