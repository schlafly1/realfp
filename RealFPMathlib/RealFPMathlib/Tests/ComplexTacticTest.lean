/-
Tests for the `realfp_complex` tactic (kernel-checked bounds over Mathlib's `ℂ`).

Covers point enclosures of the elementary complex functions, universal bounds over boxes given
by endpoint hypotheses, `z ∈ CBox.ofRatRect …` and `Set.Icc` / `Set.Ioo` / `Set.Ico` / `Set.Ioc`
membership, real variables coerced to `ℂ`, `Complex.normSq`, comparisons between two expressions,
conjunctions, zero-free and non-equality goals `e₁ ≠ e₂`, bisection (goals that fail at
`depth := 0` and succeed with bisection), and one `(native := true)` check.

All theorems except the `(native := true)` one use `decide +kernel`: zero `sorry`, standard
axioms only.

Copyright Roger Schlafly.  Apache-2.0.
-/
import RealFPMathlib

open Complex RealFP

namespace RealFP.ComplexTacticTests

/-! ### Point enclosures -/

theorem pt_exp_re_lt : (Complex.exp (1 + I)).re < 3 := by realfp_complex
theorem pt_exp_re_gt : 1 < (Complex.exp (1 + I)).re := by realfp_complex
theorem pt_sin_im : (Complex.sin (1 + I)).im < 2 := by realfp_complex
theorem pt_cos : ‖Complex.cos (1 + I)‖ < 2 := by realfp_complex
theorem pt_tan : ‖Complex.tan (1 + I)‖ < 2 := by realfp_complex
theorem pt_sinh : ‖Complex.sinh (1 + I)‖ < 2 := by realfp_complex
theorem pt_cosh : ‖Complex.cosh (1 + I)‖ < 2 := by realfp_complex
theorem pt_tanh : ‖Complex.tanh (1 + I)‖ < 2 := by realfp_complex
theorem pt_log_re : (Complex.log (1 + I)).re < 1 := by realfp_complex
theorem pt_sqrt : ‖(1 + I) ^ (1 / 2 : ℂ)‖ < 2 := by realfp_complex
theorem pt_cpow : ‖(1 + I) ^ (2 + I)‖ < 3 := by realfp_complex
theorem pt_I_pow_I : ‖Complex.I ^ Complex.I‖ < 1 := by realfp_complex
theorem pt_euler : ‖Complex.exp (I * Real.pi) + 1‖ < 1 / 10 ^ 14 := by realfp_complex
theorem pt_exp_ne_zero : Complex.exp (1 + I) ≠ 0 := by realfp_complex
theorem pt_conj : ‖starRingEnd ℂ (1 + I)‖ < 2 := by realfp_complex

/-! ### Universal bounds over boxes -/

theorem box_exp : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → -1 ≤ z.im → z.im ≤ 1 →
    ‖Complex.exp z‖ < 19 / 10 * 2 := by realfp_complex
theorem box_sin_ne_zero : ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 2 → -1 ≤ z.im → z.im ≤ 1 →
    Complex.sin z ≠ 0 := by realfp_complex
theorem box_and : ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 2 → -1 ≤ z.im → z.im ≤ 1 →
    1 ≤ z.re ∧ z.im ≤ 1 := by realfp_complex
theorem box_arg : ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 2 → 1 ≤ z.im → z.im ≤ 2 →
    0 < Complex.arg z := by realfp_complex
theorem box_normSq : ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 2 → 1 ≤ z.im → z.im ≤ 2 →
    1 < Complex.normSq z := by realfp_complex
theorem box_normSq_ub : ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 2 → 1 ≤ z.im → z.im ≤ 2 →
    Complex.normSq z ≤ 8 := by realfp_complex
theorem box_re_im : ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 2 → 1 ≤ z.im → z.im ≤ 2 →
    z.re + z.im ≤ 4 := by realfp_complex
theorem box_compare : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → -1 ≤ z.im → z.im ≤ 1 →
    z.re ≤ ‖Complex.exp z‖ + 1 := by realfp_complex
theorem box_strict_hyps : ∀ z : ℂ, 0 < z.re → z.re < 1 → -1 < z.im → z.im < 1 →
    ‖Complex.exp z‖ < 19 / 10 * 2 := by realfp_complex

/-! ### Box membership hypotheses and goals -/

theorem mem_hyp : ∀ z : ℂ, z ∈ CBox.ofRatRect 0 1 (-1) 1 → z.re ≤ 1 := by realfp_complex
theorem mem_goal : ∀ z : ℂ, z ∈ CBox.ofRatRect 0 1 (-1) 1 →
    z ∈ CBox.ofRatRect (-1) 2 (-2) 2 := by realfp_complex

/-! ### `Set.Icc`, `Set.Ioo`, `Set.Ico`, `Set.Ioc` hypotheses -/

theorem icc_ioo : ∀ z : ℂ, z.re ∈ Set.Icc (0:ℝ) 1 → z.im ∈ Set.Ioo (-1:ℝ) 1 →
    ‖Complex.exp z‖ < 19 / 10 * 2 := by realfp_complex
theorem ico_ioc : ∀ z : ℂ, z.re ∈ Set.Ico (0:ℝ) 1 → z.im ∈ Set.Ioc (-1:ℝ) 1 →
    ‖Complex.exp z‖ < 19 / 10 * 2 := by realfp_complex
theorem ioo_icc : ∀ z : ℂ, z.re ∈ Set.Ioo (0:ℝ) 1 → z.im ∈ Set.Icc (-1:ℝ) 1 →
    ‖Complex.exp z‖ < 19 / 10 * 2 := by realfp_complex

/-! ### Real variables coerced to `ℂ` -/

theorem real_icc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖Complex.exp (Complex.I * t)‖ < 11 / 10 := by
  realfp_complex
theorem real_icc_re : ∀ t ∈ Set.Icc (0 : ℝ) 1,
    1 / 2 < (Complex.exp (Complex.I * t)).re + 1 / 2 := by realfp_complex
theorem real_bounds : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (Complex.exp (Complex.I * t)).re ≤ 1 := by
  realfp_complex
theorem real_ioo : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (Complex.exp (Complex.I * t)).im ≤ 1 := by
  realfp_complex

/-! ### Non-equality goals -/

theorem ne_exp_two : Complex.exp 1 ≠ 2 := by realfp_complex
theorem ne_not_eq : ¬ (Complex.exp 1 = 2) := by realfp_complex
theorem ne_zero_left : (2 : ℂ) ≠ 0 := by realfp_complex
theorem ne_exp_one_box : ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 1 → 1 ≤ z.im → z.im ≤ 5 →
    Complex.exp z ≠ 1 := by realfp_complex

/-! ### Bisection -/

example : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → -1 ≤ z.im → z.im ≤ 1 →
    ‖z ^ 2 - z‖ < 3 := by
  fail_if_success realfp_complex (depth := 0)
  realfp_complex
theorem bisect_poly : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → -1 ≤ z.im → z.im ≤ 1 →
    ‖z ^ 2 - z‖ < 3 := by realfp_complex

example : ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 1 → 1 ≤ z.im → z.im ≤ 5 →
    Complex.exp z ≠ 1 := by
  fail_if_success realfp_complex (depth := 0)
  realfp_complex
theorem bisect_exp_ne_one : ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 1 → 1 ≤ z.im → z.im ≤ 5 →
    Complex.exp z ≠ 1 := by realfp_complex

/-! ### `native := true` (trusts the compiler; see `#print axioms`) -/

theorem native_exp : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → -1 ≤ z.im → z.im ≤ 1 →
    ‖Complex.exp z‖ < 3 := by realfp_complex (native := true)

end RealFP.ComplexTacticTests
