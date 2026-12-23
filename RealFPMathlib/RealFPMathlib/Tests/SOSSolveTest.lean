/-
Tests for the pure-Lean SOS solver (`RealFPSOSSolve`), `realfp_sos?`, `ℕ`/`ℤ`/`ℚ` goal lifting,
and symmetry reduction (`docs/SOS.md`). All tests pass `(tool := false)` so no external Python
tool is invoked.
-/
import RealFPMathlib.SOS.Tactic

namespace RealFP.SOSSolveTests
open RealFP.SOS

/-! ### 1. Pure-Lean SOS search (`tool := false`, kernel-checked) -/

theorem pure_amgm (x y : ℝ) : 2 * x * y ≤ x ^ 2 + y ^ 2 := by
  realfp_sos (tool := false)

theorem pure_strict_quad (x : ℝ) : x < x ^ 2 + 1 := by
  realfp_sos (tool := false)

theorem pure_sym3_quartic (x y z : ℝ) :
    x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2 ≤ x ^ 4 + y ^ 4 + z ^ 4 := by
  realfp_sos (tool := false) (timing := true)

theorem pure_sym3_quartic_nosym (x y z : ℝ) :
    x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2 ≤ x ^ 4 + y ^ 4 + z ^ 4 := by
  realfp_sos (tool := false) (symmetry := false) (timing := true)

theorem pure_s3_noneven (x y z : ℝ) : 4 * x * y * z ≤ x ^ 4 + y ^ 4 + z ^ 4 + 1 := by
  realfp_sos (tool := false) (timing := true)

theorem pure_amgm4 (a b c d : ℝ) : 4 * a * b * c * d ≤ a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 := by
  realfp_sos (tool := false) (timing := true)

-- Motzkin polynomial: not a sum of squares, proved in pure Lean via automatic Artin multiplier 1 + x² + y²
theorem pure_motzkin (x y : ℝ) : 0 ≤ x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 - 3 * x ^ 2 * y ^ 2 + 1 := by
  realfp_sos (tool := false) (timing := true)

theorem pure_motzkin_nosym (x y : ℝ) : 0 ≤ x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 - 3 * x ^ 2 * y ^ 2 + 1 := by
  realfp_sos (tool := false) (symmetry := false) (timing := true)

-- Constrained box inequalities
theorem pure_box_cubic : ∀ x ∈ Set.Icc (0 : ℝ) 1, x ^ 3 ≤ x := by
  realfp_sos (tool := false)

theorem pure_box_cheb : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 8 * x ^ 4 - 8 * x ^ 2 + 1 ≤ 1 := by
  realfp_sos (tool := false)

-- Explicit hypothesis list
theorem pure_explicit_hyp (x y : ℝ) (h : 1 ≤ x) (_hy : y ≤ 0) : 1 ≤ x ^ 2 := by
  realfp_sos [h] (tool := false)

-- Pure-Lean Gram-matrix certificate (`float := true`, interval Cholesky via `native_decide`)
theorem pure_gram_pd (x y : ℝ) : 2 * x * y ≤ x ^ 4 + y ^ 4 + 2 * x ^ 2 * y ^ 2 + x ^ 2 + y ^ 2 + 1 := by
  realfp_sos (float := true) (tool := false) (timing := true)

/-! ### 2. `realfp_sos?` witness printing and replay -/

theorem witness_real (x y : ℝ) : 2 * x * y ≤ x ^ 2 + y ^ 2 := by
  realfp_sos? (tool := false)

-- Replay of the exact `Try this:` certificate emitted by `witness_real`
theorem witness_real_replay (x y : ℝ) : 2 * x * y ≤ x ^ 2 + y ^ 2 := by
  realfp_sos (cert := "realfp-sos-cert 1
block -
sq 1 1@0,1 -1@1")

theorem witness_strict (x : ℝ) : x < x ^ 2 + 1 := by
  realfp_sos? (tool := false)

-- Replay of the exact `Try this:` certificate emitted by `witness_strict`
theorem witness_strict_replay (x : ℝ) : x < x ^ 2 + 1 := by
  realfp_sos (cert := "realfp-sos-cert 1
eps 3/8
block -
sq 1 -1/2@ 1@1
sq 3/8 1@")

theorem witness_nat (a b : ℕ) : a ^ 2 * b + a * b ^ 2 ≤ a ^ 3 + b ^ 3 := by
  realfp_sos? (tool := false)

-- Replay of the exact `Try this:` certificate emitted by `witness_nat`
theorem witness_nat_replay (a b : ℕ) : a ^ 2 * b + a * b ^ 2 ≤ a ^ 3 + b ^ 3 := by
  realfp_sos (cert := "realfp-sos-cert 1
block 0
sq 1 1@0,1 -1@1
block 1
sq 1 1@0,1 -1@1")

/-! ### 3. `ℕ`, `ℤ`, and `ℚ` goal and hypothesis lifting -/

theorem rat_amgm (x y : ℚ) : 2 * x * y ≤ x ^ 2 + y ^ 2 := by
  realfp_sos (tool := false)

theorem rat_strict (x : ℚ) : x < x ^ 2 + 1 := by
  realfp_sos (tool := false)

theorem rat_hyp (x : ℚ) (h : 0 ≤ x ∧ x ≤ 1) : x ^ 3 ≤ x := by
  realfp_sos (tool := false)

theorem int_amgm (x y : ℤ) : 2 * x * y ≤ x ^ 2 + y ^ 2 := by
  realfp_sos (tool := false)

theorem int_gt (x : ℤ) : x ^ 2 + 1 > x := by
  realfp_sos (tool := false)

theorem int_hyp (x y : ℤ) (h : y = x ^ 2) : 0 ≤ y := by
  realfp_sos [h] (tool := false)

theorem nat_amgm (a b : ℕ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  realfp_sos (tool := false)

-- Uses automatic `Nat.cast_nonneg` for `a` and `b` (false over `ℝ` without `a, b ≥ 0`)
theorem nat_cubic_nonneg (a b : ℕ) : a ^ 2 * b + a * b ^ 2 ≤ a ^ 3 + b ^ 3 := by
  realfp_sos (tool := false)

-- 3-variable AM-GM over `ℕ` (uses automatic `Nat.cast_nonneg` for `x`, `y`, `z`)
theorem nat_amgm3 (x y z : ℕ) : 3 * x * y * z ≤ x ^ 3 + y ^ 3 + z ^ 3 := by
  realfp_sos (tool := false)

theorem nat_strict (n : ℕ) : 0 < n ^ 2 + 1 := by
  realfp_sos (tool := false)

theorem nat_hyp (a b : ℕ) (h : 1 ≤ a) : b ^ 2 ≤ a * b ^ 2 := by
  realfp_sos [h] (tool := false)

/-! ### 4. Symmetry reduction unit checks -/

open RealFP.SOS.Solve in
#guard (let p : Poly := [([4], 1), ([0, 4], 1), ([0, 0, 4], 1), ([2, 2], -1), ([0, 2, 2], -1), ([2, 0, 2], -1)]
        let b := genMons 3 2 2 #[(0, 2), (0, 2), (0, 2)]
        let (sbs, desc) := reduceBasisSymmetry p [] 3 b
        (b.size, sbs.map (·.size), desc)) == (6, #[1, 1, 1, 1, 1, 1], "sign(3)+S3")

open RealFP.SOS.Solve in
#guard (let p : Poly := [([4], 1), ([0, 4], 1), ([0, 0, 4], 1), ([1, 1, 1], -4), ([], 1)]
        let b := genMons 3 0 2 #[(0, 2), (0, 2), (0, 2)]
        let (sbs, desc) := reduceBasisSymmetry p [] 3 b
        (b.size, sbs.map (·.size), desc)) == (10, #[4, 3, 3], "S3")

end RealFP.SOSSolveTests
