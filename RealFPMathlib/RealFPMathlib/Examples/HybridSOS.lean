/-
Examples of the hybrid interval-grid + local Putinar SOS tactic (`interval (touch := sos)`,
`realfp_hybrid`, `realfp (touch := sos)`, and automatic fallback from `interval (touch := auto)`).

Away from zeros, interval bisection (`MCert` leaves) clears the bulk of the box quickly.
Near zeros — including degenerate/flat zeros, singular Hessians, curves of zeros, and
local-only positivity where global unconstrained SOS is impossible — local Putinar SOS leaves
(`TCert.sos`) close the remaining subboxes. Everything is kernel-checked (`decide +kernel`,
standard axioms only).
-/
import RealFPMathlib

namespace RealFP.Examples.HybridSOS


/-! ### 1. Degenerate / flat 1D zeros (where PD-Hessian touch leaves fail) -/

/-- Flat 4th-order zero at `x = 0`, negative for `x < -1`. -/
theorem flat_quintic_1d : ∀ x ∈ Set.Icc (-1 / 2 : ℝ) 2, 0 ≤ x ^ 4 + x ^ 5 := by
  realfp_hybrid

/-- Automatic fallback from `interval (touch := auto)` when `f''(0) = 0`. -/
theorem flat_quintic_auto_fallback : ∀ x ∈ Set.Icc (-1 / 2 : ℝ) 2, 0 ≤ x ^ 4 + x ^ 5 := by
  interval (touch := auto)

/-- Non-dyadic rational bound `1/3` with a degenerate zero at `x = 0`. -/
theorem flat_nondyadic_bound :
    ∀ x ∈ Set.Icc (-1 / 2 : ℝ) 2, (1 / 3 : ℝ) ≤ x ^ 4 + x ^ 5 + 1 / 3 := by
  realfp_hybrid

/-! ### 2. Degenerate 2D zero (singular Hessian at the origin, expanded cross-term) -/

/-- Expanded `(x - y)² + x⁴`: singular Hessian `[[2, -2], [-2, 2]]` at `(0, 0)`. -/
theorem degenerate_2d_origin :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      0 ≤ x ^ 2 - 2 * x * y + y ^ 2 + x ^ 4 := by
  interval (touch := sos)

/-- Same degenerate 2D zero via `realfp (touch := auto)` automatic fallback. -/
theorem degenerate_2d_auto :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      0 ≤ x ^ 2 - 2 * x * y + y ^ 2 + x ^ 4 := by
  realfp (touch := auto)

/-! ### 3. Curves of zeros (singular Hessian everywhere along the curve) -/

/-- Vanishes along the entire diagonal `x = y`, goes negative for `x + y < -2`. -/
theorem zero_line_2d :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      0 ≤ (x ^ 2 - 2 * x * y + y ^ 2) * (2 + x + y) := by
  realfp_hybrid

/-- Vanishes along the entire unit circle `x² + y² = 1`, goes negative for `x > 3`. -/
theorem zero_circle_2d :
    ∀ x ∈ Set.Icc (-2 : ℝ) 2, ∀ y ∈ Set.Icc (-2 : ℝ) 2,
      0 ≤ (x ^ 4 + 2 * x ^ 2 * y ^ 2 + y ^ 4 - 2 * x ^ 2 - 2 * y ^ 2 + 1) * (3 - x) := by
  realfp_hybrid

/-! ### 4. Multiple degenerate zeros on a wide box -/

/-- Expanded double well `(x² - 1)² + y⁴` on `[-2, 2]²`: two degenerate zeros at `(±1, 0)`. -/
theorem double_well_2d :
    ∀ x ∈ Set.Icc (-2 : ℝ) 2, ∀ y ∈ Set.Icc (-2 : ℝ) 2,
      0 ≤ x ^ 4 - 2 * x ^ 2 + 1 + y ^ 4 := by
  interval (touch := sos)

/-- Two degenerate zeros at `(-1, 0)` and `(1, 0)` on `[-2, 2]²`, negative for `x > 3`. -/
theorem multi_zero_asymmetric :
    ∀ x ∈ Set.Icc (-2 : ℝ) 2, ∀ y ∈ Set.Icc (-2 : ℝ) 2,
      0 ≤ (x ^ 4 - 2 * x ^ 2 + 1) * (3 - x) + y ^ 4 := by
  realfp_hybrid

/-! ### 5. Local-only positivity (negative outside the box, degenerate zero inside) -/

/-- Goes negative outside `[-1, 1]²` (e.g. `-32` at `(2, -2)`), singular Hessian at `(0, 0)`. -/
theorem local_only_2d :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      0 ≤ (x ^ 2 - 2 * x * y + y ^ 2) * (1 - x) + x ^ 4 * (1 + y) := by
  realfp_hybrid

/-- Upper-bound form `f ≤ 0`: expanded `x⁴(x - 2) ≤ 0` on `[-1, 2]`, positive for `x > 2`. -/
theorem local_upper_bound :
    ∀ x ∈ Set.Icc (-1 : ℝ) 2, x ^ 5 - 2 * x ^ 4 ≤ 0 := by
  realfp (touch := sos)

#print axioms flat_quintic_1d
#print axioms flat_quintic_auto_fallback
#print axioms flat_nondyadic_bound
#print axioms degenerate_2d_origin
#print axioms degenerate_2d_auto
#print axioms zero_line_2d
#print axioms zero_circle_2d
#print axioms double_well_2d
#print axioms multi_zero_asymmetric
#print axioms local_only_2d
#print axioms local_upper_bound

end RealFP.Examples.HybridSOS
