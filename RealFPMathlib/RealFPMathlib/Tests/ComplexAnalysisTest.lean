/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Tests for certified complex zero counting, contour integral reductions, and branch-cut
enclosures (item 5.3).
-/
import RealFPMathlib.ComplexZeroCountTactic
import RealFPMathlib.ContourIntegral
import RealFPMathlib.ComplexTactic

open Complex RealFP RealFP.ContourIntegral RealFP.ComplexZeroCount Interval64 Interval64.KF

namespace RealFP.Tests.ComplexAnalysisTest

/-! ## Zero counting tests -/

/-- `z² + 1/4` has 2 roots (`± i/2`) in the open unit disk. -/
theorem test_quad_unit_disk :
    ((polyOfCoeffs [(1/4, 0), (0, 0), (1, 0)]).roots.filter (fun r => ‖r‖ < (1 : ℝ))).card = 2 := by
  complex_zero_count

/-- `z² - 4` has 0 roots in the open unit disk. -/
theorem test_zero_roots_in_disk :
    ((polyOfCoeffs [(-4, 0), (0, 0), (1, 0)]).roots.filter (fun r => ‖r‖ < (1 : ℝ))).card = 0 := by
  complex_zero_count

/-- Off-center disk: `(z - (2 + i))²` has 2 roots (counting multiplicity) in `‖z - (2 + i)‖ < 1/2`. -/
theorem test_offcenter_disk_mult :
    ((polyOfCoeffs [(3, 4), (-4, -2), (1, 0)]).roots.filter
      (fun r => ‖r - ((2 : ℂ) + (1 : ℂ) * Complex.I)‖ < (1 / 2 : ℝ))).card = 2 := by
  complex_zero_count

/-- Rectangle containing only the right-half-plane root of `z² - 1/4`. -/
theorem test_rect_single_root :
    ((polyOfCoeffs [(-1/4, 0), (0, 0), (1, 0)]).roots.filter
      (fun r => (0 : ℝ) < r.re ∧ r.re < 1 ∧ (-1 : ℝ) < r.im ∧ r.im < 1)).card = 1 := by
  complex_zero_count

/-- Boundary-root rejection: `z - 1` vanishes at `z = 1` on `‖z‖ = 1`, so a single leaf
cannot certify any half-plane containing the arc `[0, 1/2]`. -/
theorem test_boundary_root_leaf_rejected :
    (WindTree.leaf 0).checkLoop (fun a b => evalPolyK [(-1, 0), (1, 0)] (circleSegK 0 0 1 a b)) 1 = false := by
  decide +kernel

/-! ## Branch-cut tests -/

/-- Exact negative real point `z = -1`: `arg(-1) = π` is enclosed tightly, not `[-π, π]`. -/
theorem test_arg_neg_one :
    (3.14 : ℝ) ≤ Complex.arg (-1 : ℂ) ∧ Complex.arg (-1 : ℂ) ≤ (3.15 : ℝ) := by
  realfp_complex

/-- Exact negative real point `z = -4`: `(-4)^(1/2) = 2i`. -/
theorem test_csqrt_neg_four :
    (0 : ℝ) ≤ ((-4 : ℂ) ^ (1 / 2 : ℂ)).re ∧ ((-4 : ℂ) ^ (1 / 2 : ℂ)).re ≤ (1 / 100 : ℝ) ∧
    (1.99 : ℝ) ≤ ((-4 : ℂ) ^ (1 / 2 : ℂ)).im ∧ ((-4 : ℂ) ^ (1 / 2 : ℂ)).im ≤ (2.01 : ℝ) := by
  realfp_complex

/-- `KCBox.clog` clean failure on a box containing `0`: `clogS` returns `KCBox.whole`. -/
theorem test_clog_zero_returns_whole :
    let b := KCBox.ofRatRect (-1) 1 (-1) 1
    b.clogS.re.lo = KI.whole.lo ∧ b.clogS.re.hi = KI.whole.hi := by
  decide +kernel

/-- Contour integral: `∮ z in C(0, 1), (1 : ℂ) = 0` enclosed near 0. -/
theorem test_circleIntegral_const :
    (-1 / 1000 : ℝ) ≤ (∮ _z in C(0, 1), (1 : ℂ)).re ∧
    (∮ _z in C(0, 1), (1 : ℂ)).re ≤ (1 / 1000 : ℝ) := by
  have hc : CircleIntegrable (fun _z : ℂ => (1 : ℂ)) 0 1 :=
    circleIntegrable_of_continuousOn continuousOn_const
  rw [circleIntegral_re_eq _ 0 1 hc]
  simp only [Complex.one_re, Complex.one_im, one_mul, zero_mul, add_zero, mul_one]
  integral_bound

end RealFP.Tests.ComplexAnalysisTest
