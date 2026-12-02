/-
Tests for `eventually_bound` / `#realfp_eventually` (`RealFPMathlib/EventualTactic.lean`,
`docs/EVENTUAL_BOUNDS.md`): real and natural tails, the `poly` / `plain` / `exp` strategies, the
step method (increments, ratios), `∀ᶠ` and `∃ N` goals, `Set.Icc` targets, both trust modes, and
refusal of false claims with a counterexample point.
-/
import RealFPMathlib.EventualTactic

namespace RealFP.EventualTests

/-! ### Real tails -/

-- tight at the left end: monotone tail + exact endpoint
example : ∀ x : ℝ, 10 ≤ x → 1 / x ^ 2 ≤ 1 / 100 := by eventually_bound
example : ∀ x : ℝ, 10 ≤ x → x ^ 3 ≤ Real.exp x := by eventually_bound
-- `x = exp u` substitution
example : ∀ x : ℝ, 1 ≤ x → Real.log x ≤ Real.sqrt x := by eventually_bound
example : ∀ x : ℝ, x ≥ 10 → 1 / x ^ 2 ≤ 1 / 100 := by eventually_bound (trust := native)

/-! ### Natural tails -/

example : ∀ n : ℕ, 100 ≤ n → (1 : ℝ) / n ≤ 1 / 100 := by eventually_bound
example : ∀ n : ℕ, 10 ≤ n → (n : ℝ) ^ 3 ≤ 2 ^ n := by eventually_bound
example : ∀ n : ℕ, 1 ≤ n → (1 : ℝ) / n ∈ Set.Icc 0 1 := by eventually_bound
-- rational function, tight at infinity: `poly`
example : ∀ n : ℕ, 1 ≤ n → 1 - (n : ℝ) / (n + 1) ≤ 1 / n := by eventually_bound

/-! ### Step method -/

-- increments (one step of the sum)
example : ∀ n : ℕ, 1 ≤ n →
    ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
  eventually_bound
-- ratios (factorials, powers)
example : ∀ n : ℕ, 4 ≤ n → (2 : ℝ) ^ n ≤ (n.factorial : ℝ) := by eventually_bound

/-! ### `∀ᶠ` and `∃ N` -/

example : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ 2 ≤ 2 ^ n := by eventually_bound
example : ∃ N : ℕ, ∀ n ≥ N, (100 : ℝ) * n ≤ (n : ℝ) ^ 2 := by eventually_bound

/-! ### False claims are refused -/

-- false at n = 11
example : True := by
  fail_if_success
    have : ∀ n : ℕ, 5 ≤ n → (2 : ℝ) ^ n ≤ (n : ℝ) ^ 3 := by eventually_bound
  trivial
-- false at x = 1
example : True := by
  fail_if_success
    have : ∀ x : ℝ, 1 ≤ x → Real.exp x ≤ x ^ 5 := by eventually_bound
  trivial
example : True := by
  fail_if_success
    have : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ 2 ≤ 10 * n := by eventually_bound (trust := native)
  trivial

/-! ### The command -/

-- reports `least certified N = 10 …` (the message includes a timing, so only errors are guarded)
#guard_msgs (drop info) in
#realfp_eventually fun n : ℕ => (n : ℝ) ^ 3 ≤ 2 ^ n

end RealFP.EventualTests
