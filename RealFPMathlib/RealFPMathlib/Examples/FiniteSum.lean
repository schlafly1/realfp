/-
Examples for `sum_bound` / `#realfp_sum` (`RealFPMathlib/FiniteSumTactic.lean`, `docs/FINITE_SUMS.md`):
rigorous bounds on finite sums of reals, checked by the kernel (`decide +kernel`, standard axioms
only). The examples with `(trust := native)` use `native_decide` (compiled evaluation, for large
`N`; `#print axioms` shows the compiler-trust axiom).

Write the index range with a typed numeral (`Finset.Icc (1 : ℕ) 100`): otherwise the `(i : ℝ)`
cast makes Lean elaborate the index as a real.

Heartbeat budgets: each `set_option maxHeartbeats N in` is about 3x the count measured with
`#count_heartbeats in` (C backend, Lean 4.36.0), rounded up; a regression of that size fails the
build. With the pure-Lean backend the interpreter's allocations count too, so the large-`N`
examples need a larger budget there.
-/
import RealFPMathlib.FiniteSumTactic
import RealFPMathlib.Front

open Real

namespace RealFP.Examples.FiniteSum

/-! ### Enclosures (`#realfp_sum` prints a rigorous enclosure) -/

#realfp_sum ∑ i ∈ Finset.range 100, 1 / ((i : ℝ) + 1)
#realfp_sum ∑ i ∈ Finset.range 1000000, 1 / ((i : ℝ) + 1)
#realfp_sum ∑ i ∈ Finset.Icc (1 : ℕ) 20, Real.log i - Real.log (Nat.factorial 20)

/-! ### Harmonic partial sums -/

/-- `H₁₀₀ = 5.18737751763962…` -/
theorem harmonic_100 : (∑ i ∈ Finset.range 100, 1 / ((i : ℝ) + 1)) ∈
    Set.Icc (5.18737751 : ℝ) 5.18737752 := by sum_bound

/-- The same sum written over `Finset.Icc`. -/
theorem harmonic_100_Icc : (5.18737751 : ℝ) ≤ ∑ i ∈ Finset.Icc (1 : ℕ) 100, 1 / (i : ℝ) := by
  sum_bound

/-- `H_N > log N` (the constant `log 100` is enclosed by the same evaluator). -/
theorem harmonic_gt_log : Real.log 100 < ∑ i ∈ Finset.range 100, 1 / ((i : ℝ) + 1) := by
  sum_bound

set_option maxHeartbeats 300000 in
/-- A million terms: native evaluation (the kernel takes about 20 ms per term). -/
theorem harmonic_million : (∑ i ∈ Finset.range 1000000, 1 / ((i : ℝ) + 1)) ∈
    Set.Icc (14.39272672286 : ℝ) 14.39272672287 := by
  sum_bound (trust := native)

/-! ### Basel: partial sums and the tail

`π²/6 - 1/N < ∑_{i ≤ N} 1/i² < π²/6 - 1/(N+1)` (integral test). Kernel-checked for `N = 100`
(about 2 s per check), natively for `N = 10⁵`. -/

theorem basel_100 : (∑ i ∈ Finset.Icc (1 : ℕ) 100, 1 / (i : ℝ) ^ 2) ∈
    Set.Icc (1.63498390 : ℝ) 1.63498391 := by sum_bound

theorem basel_tail_lower : Real.pi ^ 2 / 6 - 1 / 100 <
    ∑ i ∈ Finset.Icc (1 : ℕ) 100, 1 / (i : ℝ) ^ 2 := by
  sum_bound

theorem basel_tail_upper : ∑ i ∈ Finset.Icc (1 : ℕ) 100, 1 / (i : ℝ) ^ 2 <
    Real.pi ^ 2 / 6 - 1 / 101 := by
  sum_bound

set_option maxHeartbeats 100000 in
theorem basel_tail_100000 : Real.pi ^ 2 / 6 - 1 / 100000 <
    ∑ i ∈ Finset.Icc (1 : ℕ) 100000, 1 / (i : ℝ) ^ 2 ∧
    ∑ i ∈ Finset.Icc (1 : ℕ) 100000, 1 / (i : ℝ) ^ 2 < Real.pi ^ 2 / 6 - 1 / 100001 := by
  sum_bound (trust := native)

/-- `ζ(3) = 1.2020569…` is above the partial sum. -/
theorem zeta3_partial : (∑ i ∈ Finset.Icc (1 : ℕ) 50, 1 / (i : ℝ) ^ 3) ∈
    Set.Icc (1.2018608631 : ℝ) 1.2018608632 := by sum_bound

/-! ### Exponential and trigonometric terms -/

/-- `∑ 1/i! → e`; `i !` is an atom of the summand. -/
theorem exp_series : Real.exp 1 - ∑ i ∈ Finset.range 20, 1 / (i.factorial : ℝ) ∈
    Set.Icc (-1e-13 : ℝ) 1e-13 := by sum_bound

/-- Transcendental terms are expensive in the kernel (about 0.5 s per `exp`, several seconds per
`sin`), so these use few terms; see the native versions below for hundreds or thousands. -/
theorem geometric_exp : (∑ i ∈ Finset.range 10, Real.exp (-(i : ℝ) / 10)) ∈
    Set.Icc (6.64253266 : ℝ) 6.64253267 := by sum_bound

theorem sin_sum : (∑ i ∈ Finset.range 5, Real.sin ((i : ℝ) / 10)) ∈
    Set.Icc (0.98344129 : ℝ) 0.98344130 := by sum_bound

set_option maxHeartbeats 5000 in
theorem sin_sum_100 : (∑ i ∈ Finset.range 100, Real.sin ((i : ℝ) / 10)) ∈
    Set.Icc (18.64739769 : ℝ) 18.6473977 := by sum_bound (trust := native)

set_option maxHeartbeats 5000 in
theorem cos_sq_sum : (∑ i ∈ Finset.range 100, Real.cos ((i : ℝ) / 10) ^ 2) ∈
    Set.Icc (52.4227296 : ℝ) 52.4227297 := by sum_bound (trust := native)

set_option maxHeartbeats 5000 in
theorem arctan_sum : (∑ i ∈ Finset.range 100, Real.arctan (i : ℝ) / ((i : ℝ) ^ 2 + 1)) ∈
    Set.Icc (1.11984484 : ℝ) 1.11984485 := by sum_bound (trust := native)

theorem log_factorial : ∑ i ∈ Finset.Icc (1 : ℕ) 20, Real.log i - Real.log (Nat.factorial 20) ∈
    Set.Icc (-1e-12 : ℝ) 1e-12 := by sum_bound

theorem sqrt_sum : (∑ i ∈ Finset.Icc (1 : ℕ) 50, 1 / Real.sqrt i) ∈
    Set.Icc (12.75237394 : ℝ) 12.75237395 := by sum_bound

/-! ### Alternating sums (`(-1) ^ i`, `q ^ i` are atoms) -/

/-- Leibniz: `π/4 - 1/200 < ∑_{i<100} (-1)^i/(2i+1) < π/4`. -/
theorem leibniz : Real.pi / 4 - 1 / 200 < ∑ i ∈ Finset.range 100, (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1) ∧
    ∑ i ∈ Finset.range 100, (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1) < Real.pi / 4 := by sum_bound

set_option maxHeartbeats 10000 in
/-- The same for 1000 terms, natively: the error is `≈ 1/(4N)`. -/
theorem leibniz_1000 : Real.pi / 4 - 1 / 2000 <
    ∑ i ∈ Finset.range 1000, (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1) ∧
    ∑ i ∈ Finset.range 1000, (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1) < Real.pi / 4 := by
  sum_bound (trust := native)

theorem geometric : (∑ i ∈ Finset.range 30, (1 / 2 : ℝ) ^ i) ∈
    Set.Icc (1.9999999981 : ℝ) 1.9999999982 := by sum_bound

/-! ### Index sets and comparisons -/

theorem sum_squares_Ico : (∑ i ∈ Finset.Ico (10 : ℕ) 20, (i : ℝ) ^ 2) ≤ 2185 ∧
    2185 ≤ ∑ i ∈ Finset.Ico (10 : ℕ) 20, (i : ℝ) ^ 2 := by sum_bound


/-- Two sums are compared by enclosing their difference. -/
theorem two_sums : ∑ i ∈ Finset.Icc (2 : ℕ) 100, 1 / (i : ℝ) ^ 2 <
    ∑ i ∈ Finset.Icc (2 : ℕ) 100, 1 / ((i : ℝ) * ((i : ℝ) - 1)) := by sum_bound

/-- `realfp` routes goals with `Finset.sum` to `sum_bound`. -/
theorem via_realfp : (∑ i ∈ Finset.range 50, 1 / ((i : ℝ) + 1)) ≤ 4.5 := by realfp

/-! ### Block size

The enclosures of the terms are added in a pairwise tree whose leaves are blocks of
`block` terms (default 4); a single left-to-right pass (`block` ≥ the number of terms) loses
about `N` roundings instead of `log N`. -/

set_option maxHeartbeats 800000 in
theorem tight_blocks : (∑ i ∈ Finset.range 1000000, 1 / ((i : ℝ) + 1) ^ 2) ∈
    Set.Icc (1.64493306684 : ℝ) 1.64493306685 := by
  sum_bound (trust := native) (block := 1)

end RealFP.Examples.FiniteSum
