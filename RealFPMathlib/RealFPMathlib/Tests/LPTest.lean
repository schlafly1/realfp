/-
Tests for `realfp_lp` (`RealFPMathlib.LP`, `docs/LP.md`): goal and hypothesis shapes, the
checker rejecting wrong certificates, and the certificate parser. All kernel-checked; no tool
needed (certificates are inline).
-/
import RealFPMathlib.LP.Duality
import RealFPMathlib.LP.Tactic


-- `realfp_lp` uses only the hypotheses with a nonzero multiplier; the others are unused
set_option linter.unusedVariables false

namespace RealFP.LPTests
open RealFP.LP

-- goal shapes: `≤ < ≥ >`, `=`, `False`, `¬`, `≠`
theorem le_goal (x : ℝ) (h : 2 * x ≤ 6) : x ≤ 3 := by realfp_lp (cert := "y 1/2")
theorem lt_goal (x : ℝ) (h : 2 * x ≤ 6) : x < 4 := by realfp_lp (cert := "y 1/2")
theorem ge_goal (x : ℝ) (h : x - 1 ≥ 2) : x ≥ 3 := by realfp_lp (cert := "y 1")
theorem gt_goal (x : ℝ) (h : x > 1) : 2 * x > 2 := by realfp_lp (cert := "y 2")
theorem eq_goal (x y : ℝ) (h₁ : x + y = 2) (h₂ : x = y) : x = 1 := by
  realfp_lp (cert := "y 1/2 1/2
y -1/2 -1/2")
theorem false_goal (x : ℝ) (h₁ : x ≤ 0) (h₂ : x ≥ 1) : False := by realfp_lp (cert := "y 1 1")
theorem not_goal (x : ℝ) (h : x ≤ 0) : ¬ (x > 0) := by realfp_lp (cert := "y 1 1")
theorem ne_goal (x : ℝ) (h : x < 0) : x ≠ 0 := by realfp_lp (cert := "y 1 -1")

-- hypothesis shapes: conjunctions, intervals, `≥ >`, constants on both sides, division,
-- multiplication by a constant on the right, negation, nested constants
theorem conj_hyp (x y : ℝ) (h : x ≤ 1 ∧ y ≤ 2) : x + y ≤ 3 := by realfp_lp (cert := "y 1 1")
theorem icc_hyp (x : ℝ) (h : x ∈ Set.Ioo (1 : ℝ) 2) : x < 3 := by realfp_lp (cert := "y 0 1")
theorem shapes (x y : ℝ) (h₁ : x / 3 + 1 ≤ y * 2 - 5) (h₂ : -(y - 1) ≥ (1 / 2) * x)
    (h₃ : 2 * (3 * y) > 0) : x < 7 := by
  realfp_lp (cert := "y 3/4 3/2 0")

-- explicit hypothesis list (here only `h₂` is used)
theorem explicit (x : ℝ) (_h₁ : x ≤ 100) (h₂ : x ≤ 1) : x ≤ 1 := by
  realfp_lp [h₂] (cert := "y 1")

-- forall goals are introduced
theorem forall_goal : ∀ x y : ℝ, x ≤ y → y ≤ 0 → x ≤ 0 := by realfp_lp (cert := "y 1 1")

-- atoms: arbitrary non-linear subterms, matched up to reducible defeq
theorem atom_goal (f : ℝ → ℝ) (x : ℝ) (h₁ : x ^ 2 ≤ 1) (h₂ : f x ≤ x ^ 2) : f x ≤ 1 := by
  realfp_lp (cert := "y 1 1")

-- wrong certificates are rejected
example (x y : ℝ) (h₁ : x ≤ 2) (h₂ : y ≤ 3) : x + y ≤ 5 := by
  fail_if_success realfp_lp (cert := "y 1 2")   -- wrong combination
  fail_if_success realfp_lp (cert := "y 1")     -- too few multipliers
  realfp_lp (cert := "y 1 1")
set_option linter.unusedVariables false in
example (x y : ℝ) (h₁ : x ≤ 2) (h₂ : y ≤ 3) : True := by
  fail_if_success (have : x + y ≤ 4 := by realfp_lp (cert := "y 1 1"))  -- bound 5 > 4
  fail_if_success (have : x + y ≤ 4 := by realfp_lp (cert := "y 1 1 1"))  -- (extra multipliers are ignored)
  trivial
set_option linter.unusedVariables false in
example (x : ℝ) (h₁ : x ≤ 2) : True := by
  fail_if_success (have : -x ≤ -2 := by realfp_lp (cert := "y -1"))  -- negative multiplier
  fail_if_success (have : x < 2 := by realfp_lp (cert := "y 1"))  -- strict goal, no slack
  trivial

-- the checker directly
example : check [⟨[1], 2, .le⟩, ⟨[0, 1], 3, .le⟩] ⟨[1, 1], 5, .le⟩ [1, 1] = true := by
  decide +kernel
example : check [⟨[1], 2, .le⟩, ⟨[0, 1], 3, .le⟩] ⟨[1, 1], 5, .lt⟩ [1, 1] = false := by
  decide +kernel
example : check [⟨[1], 2, .lt⟩, ⟨[0, 1], 3, .le⟩] ⟨[1, 1], 5, .lt⟩ [1, 1] = true := by
  decide +kernel
example : check [⟨[1], 0, .le⟩, ⟨[-1], -1, .le⟩] ⟨[7, 7], 0, .le⟩ [1, 1] = true := by
  decide +kernel  -- Farkas: infeasible rows prove any goal
example : check [⟨[1], 2, .eq⟩] ⟨[-1], -2, .le⟩ [-1] = true := by decide +kernel
example : check [⟨[1], 2, .le⟩] ⟨[-1], -2, .le⟩ [-1] = false := by decide +kernel
example : check [⟨[1], 2, .le⟩] ⟨[1], 2, .eq⟩ [1] = false := by decide +kernel

-- the parser
#guard match Tac.parseCert "realfp-lp-cert 1\ny 1/2 -3 0  # comment\n" with
  | .ok l => l == [[1/2, -3, 0]] | .error _ => false
#guard match Tac.parseCert "y 1\ny 2" with | .ok l => l == [[1], [2]] | .error _ => false
#guard match Tac.parseCert "z 1" with | .ok _ => false | .error _ => true

end RealFP.LPTests
