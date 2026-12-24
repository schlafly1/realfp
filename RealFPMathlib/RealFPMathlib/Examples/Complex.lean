/-
Examples of complex interval arithmetic:
1. Auto-dispatch of `ℂ` goals from `interval` (and `realfp`) to `realfp_complex`.
2. Disk hypotheses (`‖z‖ ≤ r`, `‖z - z₀‖ ≤ r`, `‖z + z₀‖ ≤ r`, `Complex.normSq (z - z₀) ≤ r`)
   with kernel-checked subbox pruning during bisection.
3. Complex inverse trigonometric and hyperbolic functions (`Complex.arctan` from Mathlib,
   plus principal-branch `RealFP.carcsin`, `RealFP.carccos`, `RealFP.carsinh`,
   `RealFP.carcosh`, `RealFP.cartanh`).

Every theorem is kernel-checked (`decide +kernel`) with zero `sorry` and only standard axioms.
-/
import RealFPMathlib

open RealFP

namespace RealFP.Examples.Complex

/-! ### 1. Auto-dispatch from `interval` (and `realfp`) -/

/-- Point norm bound over `ℂ`, dispatched automatically by `interval`. -/
theorem interval_point_exp_I : ‖Complex.exp Complex.I‖ ≤ 11 / 10 := by
  interval

/-- Rectangular box bound with bisection, dispatched automatically by `interval`. -/
theorem interval_box_poly :
    ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → -1 ≤ z.im → z.im ≤ 1 → ‖z ^ 2 - z‖ < 3 := by
  interval

/-- `CBox.ofRatRect` hypothesis and conjunctive `.re` / norm goal via `interval`. -/
theorem interval_cbox_conj :
    ∀ z : ℂ, z ∈ CBox.ofRatRect 0 (1 / 2) (-1 / 2) (1 / 2) →
      (Complex.exp z).re > 0 ∧ ‖Complex.sin z‖ < 1 := by
  interval

/-- Non-equality over `ℂ` via `interval`. -/
theorem interval_ne_exp :
    ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 1 → 1 ≤ z.im → z.im ≤ 5 → Complex.exp z ≠ 1 := by
  interval

/-- Front-door `realfp` tactic auto-dispatching a complex disk goal. -/
theorem realfp_disk_exp :
    ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ‖Complex.exp z‖ < 17 / 10 := by
  realfp

/-! ### 2. Disk hypotheses and kernel-checked disk pruning -/

/-- Sharp bound on the unit disk `‖z‖ ≤ 1`: holds on the disk (`‖z² + 1‖ ≤ 2 < 2.1`),
but FAILS on the corners `±1 ± i` of the circumscribing square `[-1, 1]²` (`‖1 + 2i‖ = √5 ≈ 2.236`).
Proves disk pruning is active. -/
theorem disk_unit_pruned :
    ∀ z : ℂ, ‖z‖ ≤ 1 → ‖z ^ 2 + 1‖ < 21 / 10 := by
  interval

/-- Off-center disk `‖z - (1 + i)‖ ≤ 1/2`: holds on the disk (`‖z‖ ≤ √2 + 1/2 ≈ 1.914 < 2`),
but FAILS at the corner `3/2 + 3/2 * i` of the circumscribing square (`3√2/2 ≈ 2.121 > 2`). -/
theorem disk_offcenter_pruned :
    ∀ z : ℂ, ‖z - (1 + Complex.I)‖ ≤ 1 / 2 → ‖z‖ < 2 := by
  interval

/-- Strict disk hypothesis `‖z + i‖ < 1/2` (center `-i`). -/
theorem disk_add_center :
    ∀ z : ℂ, ‖z + Complex.I‖ < 1 / 2 → (Complex.exp z).re > 0 := by
  interval

/-- `Complex.normSq` disk hypothesis `Complex.normSq (z - 2) ≤ 1/4`:
max `normSq z` on the disk is `(5/2)² = 6.25 < 6.3`, whereas at the corner `5/2 + 1/2 * i`
of the bounding square `normSq = 6.5 > 6.3`. -/
theorem disk_normSq_pruned :
    ∀ z : ℂ, Complex.normSq (z - 2) ≤ 1 / 4 → Complex.normSq z < 63 / 10 := by
  interval

/-! ### 3. Complex inverse trig and hyperbolic functions -/

/-- `Complex.arctan 1 = π / 4 ≈ 0.7854`. -/
theorem complex_arctan_one :
    78 / 100 < (Complex.arctan 1).re ∧ (Complex.arctan 1).re < 79 / 100 := by
  interval

/-- `Complex.arctan` on the disk `‖z‖ ≤ 1/4`. -/
theorem complex_arctan_disk :
    ∀ z : ℂ, ‖z‖ ≤ 1 / 4 → ‖Complex.arctan z‖ < 4 / 10 := by
  interval

/-- `RealFP.carcsin (1/2) = π / 6 ≈ 0.5236`. -/
theorem complex_arcsin_half :
    52 / 100 < (RealFP.carcsin (1 / 2)).re ∧ (RealFP.carcsin (1 / 2)).re < 53 / 100 := by
  interval

/-- `RealFP.carcsin` on the disk `‖z‖ ≤ 1/4`. -/
theorem complex_arcsin_disk :
    ∀ z : ℂ, ‖z‖ ≤ 1 / 4 → ‖RealFP.carcsin z‖ < 4 / 10 := by
  interval

/-- `RealFP.carccos (1/2) = π / 3 ≈ 1.0472`. -/
theorem complex_arccos_half :
    104 / 100 < (RealFP.carccos (1 / 2)).re ∧ (RealFP.carccos (1 / 2)).re < 105 / 100 := by
  interval

/-- `RealFP.carccos` on the disk `‖z‖ ≤ 1/4`. -/
theorem complex_arccos_disk :
    ∀ z : ℂ, ‖z‖ ≤ 1 / 4 → (RealFP.carccos z).re > 12 / 10 := by
  interval

/-- `RealFP.carsinh 1 = log (1 + √2) ≈ 0.8814`. -/
theorem complex_arsinh_one :
    88 / 100 < (RealFP.carsinh 1).re ∧ (RealFP.carsinh 1).re < 89 / 100 := by
  interval

/-- `RealFP.carsinh` on the disk `‖z‖ ≤ 1/4`. -/
theorem complex_arsinh_disk :
    ∀ z : ℂ, ‖z‖ ≤ 1 / 4 → ‖RealFP.carsinh z‖ < 4 / 10 := by
  interval

/-- `RealFP.carcosh 2 = log (2 + √3) ≈ 1.3170`. -/
theorem complex_arcosh_two :
    131 / 100 < (RealFP.carcosh 2).re ∧ (RealFP.carcosh 2).re < 132 / 100 := by
  interval

/-- `RealFP.carcosh` on the disk `‖z - 2‖ ≤ 1/2` (away from branch cut `(-∞, 1]`). -/
theorem complex_arcosh_disk :
    ∀ z : ℂ, ‖z - 2‖ ≤ 1 / 2 → (RealFP.carcosh z).re > 9 / 10 := by
  interval

/-- `RealFP.cartanh (1/2) = (1/2) * log 3 ≈ 0.5493`. -/
theorem complex_artanh_half :
    54 / 100 < (RealFP.cartanh (1 / 2)).re ∧ (RealFP.cartanh (1 / 2)).re < 55 / 100 := by
  interval

/-- `RealFP.cartanh` on the disk `‖z‖ ≤ 1/4`. -/
theorem complex_artanh_disk :
    ∀ z : ℂ, ‖z‖ ≤ 1 / 4 → ‖RealFP.cartanh z‖ < 4 / 10 := by
  interval

/-! ### Axiom audit (must list only `[propext, Classical.choice, Quot.sound]`) -/

#print axioms interval_point_exp_I
#print axioms interval_box_poly
#print axioms interval_cbox_conj
#print axioms interval_ne_exp
#print axioms realfp_disk_exp
#print axioms disk_unit_pruned
#print axioms disk_offcenter_pruned
#print axioms disk_add_center
#print axioms disk_normSq_pruned
#print axioms complex_arctan_one
#print axioms complex_arctan_disk
#print axioms complex_arcsin_half
#print axioms complex_arcsin_disk
#print axioms complex_arccos_half
#print axioms complex_arccos_disk
#print axioms complex_arsinh_one
#print axioms complex_arsinh_disk
#print axioms complex_arcosh_two
#print axioms complex_arcosh_disk
#print axioms complex_artanh_half
#print axioms complex_artanh_disk

end RealFP.Examples.Complex
