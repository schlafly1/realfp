/-
Examples for `eventually_bound` / `#realfp_eventually` (`RealFPMathlib/EventualTactic.lean`,
`docs/EVENTUAL_BOUNDS.md`): bounds for all sufficiently large `n : ℕ` or `x : ℝ`. The theorems
without options are kernel-checked (standard axioms only); those with `(trust := native)` use
`native_decide` (`#print axioms` shows the compiler-trust axiom).
-/
import RealFPMathlib.EventualTactic

open Real

namespace RealFP.Examples.Eventual

/-! ### Polynomial against exponential growth -/

/-- `n³ ≤ 2ⁿ` from `n = 10` on (the least such cut-off, see `#realfp_eventually` below). -/
theorem cube_le_two_pow : ∀ n : ℕ, 10 ≤ n → (n : ℝ) ^ 3 ≤ 2 ^ n := by eventually_bound

theorem cube_le_exp : ∀ x : ℝ, 10 ≤ x → x ^ 3 ≤ Real.exp x := by eventually_bound

theorem log_le_sqrt : ∀ x : ℝ, 1 ≤ x → Real.log x ≤ Real.sqrt x := by eventually_bound

theorem sq_le_two_pow_eventually : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ 2 ≤ 2 ^ n := by
  eventually_bound

/-! ### Factorial growth and partial sums (step method) -/

/-- `2ⁿ ≤ n!` for `n ≥ 4` (ratios: `2 ≤ n + 1`). -/
theorem two_pow_le_factorial : ∀ n : ℕ, 4 ≤ n → (2 : ℝ) ^ n ≤ (n.factorial : ℝ) := by
  eventually_bound

/-- Basel partial sums: `∑_{i=1}^{n} 1/i² ≤ 2 − 1/n` (increments `1/(n+1)² ≤ 1/n − 1/(n+1)`), i.e.
the tail estimate behind `∑ 1/i² ≤ 2`. -/
theorem basel_partial_le : ∀ n : ℕ, 1 ≤ n →
    ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + 1) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
  eventually_bound

/-! ### Rates -/

/-- `n/(n+1) → 1` with rate `1/n` (`poly`: tight at infinity). -/
theorem rate_div_succ : ∀ n : ℕ, 1 ≤ n → 1 - (n : ℝ) / (n + 1) ≤ 1 / n := by eventually_bound

theorem inv_le_hundredth : ∀ n : ℕ, 100 ≤ n → (1 : ℝ) / n ≤ 1 / 100 := by eventually_bound

/-- Tight at the left end: monotone tail plus an exact endpoint check. -/
theorem inv_sq_le : ∀ x : ℝ, 10 ≤ x → 1 / x ^ 2 ≤ 1 / 100 := by eventually_bound (trust := native)

theorem linear_le_sq : ∃ N : ℕ, ∀ n ≥ N, (100 : ℝ) * n ≤ (n : ℝ) ^ 2 := by eventually_bound

/-! ### Least cut-offs -/

#realfp_eventually fun n : ℕ => (n : ℝ) ^ 3 ≤ 2 ^ n
#realfp_eventually fun n : ℕ => (100 : ℝ) * n ≤ (n : ℝ) ^ 2

end RealFP.Examples.Eventual
