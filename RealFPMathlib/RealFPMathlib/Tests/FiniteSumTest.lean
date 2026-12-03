/-
Tests for `sum_bound` / `#realfp_sum` (`RealFPMathlib/FiniteSumTactic.lean`, `docs/FINITE_SUMS.md`):
index sets, relations, edge cases, refusal of false bounds in both trust modes, unsupported
forms, and differential checks of the evaluators:
* the kernel enclosure `SumSpec.encK` and the compiled `SumSpec.encI` agree bit for bit
  (`ofI s.encI = s.encK`) for several summands and block sizes;
* the compiled index atom `SAtom.encIFast` agrees with the specification `SAtom.encI` (`ofRat i`).
The `native` tests need `lake lean` / `lake build` (the C kernels), like `KernelNativeAgree`.
`set_option maxHeartbeats N in` budgets are about 3x the measured count (`#count_heartbeats in`, C backend).
-/
import RealFPMathlib.FiniteSumTactic
import RealFPMathlib.Front

open Interval64 Interval64.KF

namespace RealFP.FiniteSumTests

/-! ### Differential tests of the evaluators -/

private def specs : List SumSpec :=
  [ -- 1 / (i + 1)
    { e := .inv (.add (.var 1) (.var 0)), consts := [1], atoms := [.idx], lo := 0, n := 100, blk := 4 },
    -- exp (-(i / 10))
    { e := .exp (.neg (.mul (.var 1) (.var 0))), consts := [1 / 10], atoms := [.idx],
      lo := 0, n := 100, blk := 4 },
    -- (1/2)^i / i!
    { e := .div (.var 1) (.var 2), consts := [1 / 2], atoms := [.qpow 0, .fact],
      lo := 0, n := 30, blk := 4 },
    -- (-1)^i / (2 i + 1)
    { e := .div (.var 1) (.add (.mul (.var 2) (.var 0)) (.var 3)), consts := [-1, 2, 1],
      atoms := [.qpow 0, .idx], lo := 0, n := 50, blk := 4 },
    -- sin i, starting at 5
    { e := .sin (.var 0), consts := [], atoms := [.idx], lo := 5, n := 37, blk := 3 } ]

private def withBlocks (s : SumSpec) : List SumSpec :=
  [1, 2, 3, 4, 7, 1000].map fun b => { s with blk := b }
private def withRanges (s : SumSpec) : List SumSpec :=
  [(0, 0), (3, 0), (10, 1), (0, 5), (7, 64)].map fun (lo, n) => { s with lo := lo, n := n }

private def agree (s : SumSpec) : Bool :=
  let a := ofI s.encI
  let b := s.encK
  a.lo == b.lo && a.hi == b.hi

-- kernel and compiled enclosures coincide, for every block size and range
#guard (specs.flatMap fun s => withBlocks s ++ withRanges s).all agree

-- the compiled index atom: `i.toFloat` (exact below 2^53) = the rational `i` enclosed
private def idxAgree (i : Nat) : Bool :=
  let a := SAtom.encIFast [] .idx i
  let b := ofRat (i : Rat)
  a.lo.toBits == b.lo.toBits && a.hi.toBits == b.hi.toBits
#guard [0, 1, 2, 3, 10, 12345, 999999, 2 ^ 31, 2 ^ 32 + 1, 2 ^ 52 + 3, 2 ^ 53 - 1, 2 ^ 53,
    2 ^ 53 + 1, 2 ^ 60 + 12345, 2 ^ 64].all idxAgree

-- degenerate enclosure of a small index: exactly `[i, i]`
#guard (SAtom.encIFast [] .idx 123456).lo == 123456.0

/-! ### Accepted: relations and index sets -/

theorem le_ge : (∑ i ∈ Finset.range 10, (i : ℝ)) ≤ 45 ∧ 45 ≤ ∑ i ∈ Finset.range 10, (i : ℝ) := by
  sum_bound
theorem lt_gt : (44.9 : ℝ) < ∑ i ∈ Finset.range 10, (i : ℝ) := by sum_bound
theorem gt_form : ∑ i ∈ Finset.range 10, (i : ℝ) > 44.9 := by sum_bound
theorem ge_form : ∑ i ∈ Finset.range 10, (i : ℝ) ≥ 45 := by sum_bound
theorem mem_icc : (∑ i ∈ Finset.range 10, (i : ℝ)) ∈ Set.Icc (44.9 : ℝ) 45.1 := by sum_bound
theorem conj : (∑ i ∈ Finset.range 10, (i : ℝ)) < 45.1 ∧ 44.9 < ∑ i ∈ Finset.range 10, (i : ℝ) := by
  sum_bound

-- the five index sets of ℕ, all `45`
theorem idx_range : (∑ i ∈ Finset.range 10, (i : ℝ)) ∈ Set.Icc (44.9 : ℝ) 45.1 := by sum_bound
theorem idx_Ico : (∑ i ∈ Finset.Ico (0 : ℕ) 10, (i : ℝ)) ∈ Set.Icc (44.9 : ℝ) 45.1 := by sum_bound
theorem idx_Icc : (∑ i ∈ Finset.Icc (0 : ℕ) 9, (i : ℝ)) ∈ Set.Icc (44.9 : ℝ) 45.1 := by sum_bound
theorem idx_Ioc : (∑ i ∈ Finset.Ioc (0 : ℕ) 9, (i : ℝ)) ∈ Set.Icc (44.9 : ℝ) 45.1 := by sum_bound
theorem idx_Ioo : (∑ i ∈ Finset.Ioo (0 : ℕ) 10, (i : ℝ)) ∈ Set.Icc (44.9 : ℝ) 45.1 := by sum_bound
theorem idx_offset : (∑ i ∈ Finset.Ico (10 : ℕ) 20, (i : ℝ) ^ 2) ∈ Set.Icc (2184.9 : ℝ) 2185.1 := by
  sum_bound

-- empty and degenerate ranges
theorem empty_range : (∑ i ∈ Finset.range 0, (i : ℝ)) ≤ 0 ∧ 0 ≤ ∑ i ∈ Finset.range 0, (i : ℝ) := by
  sum_bound
theorem empty_Ico : (∑ i ∈ Finset.Ico (5 : ℕ) 3, 1 / ((i : ℝ) + 1)) ≤ 0 := by sum_bound
theorem empty_Ioo : (∑ i ∈ Finset.Ioo (4 : ℕ) 5, (i : ℝ)) ≤ 0 := by sum_bound
theorem single_term : (∑ i ∈ Finset.Icc (7 : ℕ) 7, (i : ℝ)) ∈ Set.Icc (6.9 : ℝ) 7.1 := by sum_bound

-- sums in arithmetic, and several sums
theorem scaled : 2 * ∑ i ∈ Finset.range 10, (i : ℝ) ∈ Set.Icc (89.9 : ℝ) 90.1 := by sum_bound
theorem two_sums : (∑ i ∈ Finset.range 10, (i : ℝ)) + ∑ i ∈ Finset.range 5, (i : ℝ) ∈
    Set.Icc (54.9 : ℝ) 55.1 := by sum_bound
theorem compare_sums : ∑ i ∈ Finset.Icc (1 : ℕ) 50, 1 / (i : ℝ) ^ 2 <
    ∑ i ∈ Finset.Icc (1 : ℕ) 50, 2 / ((i : ℝ) + 1) := by sum_bound
theorem with_constant : Real.pi < ∑ i ∈ Finset.range 30, (-1 : ℝ) ^ i * 4 / (2 * (i : ℝ) + 1) + 0.1 := by
  sum_bound

-- every block size is sound (and the same answer for a sum this small)
theorem block_1 : (∑ i ∈ Finset.range 20, 1 / ((i : ℝ) + 1)) ∈ Set.Icc (3.5977 : ℝ) 3.5978 := by
  sum_bound (block := 1)
theorem block_big : (∑ i ∈ Finset.range 20, 1 / ((i : ℝ) + 1)) ∈ Set.Icc (3.5977 : ℝ) 3.5978 := by
  sum_bound (block := 1000)

-- atoms
theorem atom_fact : (∑ i ∈ Finset.range 10, 1 / (i.factorial : ℝ)) ∈ Set.Icc (2.71828 : ℝ) 2.71829 := by
  sum_bound
theorem atom_qpow : (∑ i ∈ Finset.range 10, (3 / 4 : ℝ) ^ i) ∈ Set.Icc (3.77 : ℝ) 3.78 := by
  sum_bound
theorem atom_mixed : (∑ i ∈ Finset.range 10, (i + 1 : ℕ) * (1 / 2 : ℝ) ^ i) ≤ 4 := by sum_bound

-- the `realfp` front door
theorem front : (∑ i ∈ Finset.range 10, (i : ℝ)) ≤ 45 := by realfp

-- native evaluation (same answers); also the large-N path
set_option maxHeartbeats 5000 in
example : (∑ i ∈ Finset.range 100, 1 / ((i : ℝ) + 1)) ∈ Set.Icc (5.18737751 : ℝ) 5.18737752 := by
  sum_bound (trust := native)
set_option maxHeartbeats 40000 in
example : (∑ i ∈ Finset.range 100000, 1 / ((i : ℝ) + 1)) ∈
    Set.Icc (12.0901461298 : ℝ) 12.0901461299 := by
  sum_bound (trust := native)
set_option maxHeartbeats 20000 in
example : (12.0901461298 : ℝ) ≤ ∑ i ∈ Finset.range 100000, 1 / ((i : ℝ) + 1) := by
  sum_bound (trust := native)
set_option maxHeartbeats 8000 in
example : (∑ i ∈ Finset.range 1000, Real.sin (i : ℝ)) ∈ Set.Icc (-0.013 : ℝ) (-0.0128) := by
  sum_bound (trust := native)

/-! ### Refused: false bounds (kernel and native) -/

-- ∑_{i<10} i = 45
theorem false_hi_k : True := by
  fail_if_success
    have : (∑ i ∈ Finset.range 10, (i : ℝ)) ≤ 44.9 := by sum_bound
  trivial
theorem false_lo_k : True := by
  fail_if_success
    have : (45.1 : ℝ) ≤ ∑ i ∈ Finset.range 10, (i : ℝ) := by sum_bound
  trivial
theorem false_strict_k : True := by   -- 45 < 45 is not provable even though 45 ≤ 45 is
  fail_if_success
    have : (∑ i ∈ Finset.range 10, (i : ℝ)) < 45 := by sum_bound
  trivial
theorem false_hi_n : True := by
  fail_if_success
    have : (∑ i ∈ Finset.range 10, (i : ℝ)) ≤ 44.9 := by sum_bound (trust := native)
  trivial
theorem false_lo_n : True := by
  fail_if_success
    have : (45.1 : ℝ) ≤ ∑ i ∈ Finset.range 10, (i : ℝ) := by sum_bound (trust := native)
  trivial
theorem false_conj_k : True := by
  fail_if_success
    have : (∑ i ∈ Finset.range 10, (i : ℝ)) ≤ 45.1 ∧ (∑ i ∈ Finset.range 10, (i : ℝ)) ≤ 44 := by
      sum_bound
  trivial
-- H_100 = 5.18737751763962…: one unit in the 8th digit is false
theorem false_harmonic : True := by
  fail_if_success
    have : (∑ i ∈ Finset.range 100, 1 / ((i : ℝ) + 1)) ≤ 5.18737751 := by sum_bound
  fail_if_success
    have : (∑ i ∈ Finset.range 100, 1 / ((i : ℝ) + 1)) ≤ 5.18737751 := by
      sum_bound (trust := native)
  trivial
-- the naive single-block sum is too wide for a 1e-10 window at N = 10^5, the pairwise tree is not
set_option maxHeartbeats 50000 in
example : True := by
  have : (∑ i ∈ Finset.range 100000, 1 / ((i : ℝ) + 1)) ∈
      Set.Icc (12.0901461298 : ℝ) 12.0901461299 := by sum_bound (trust := native)
  fail_if_success
    have : (∑ i ∈ Finset.range 100000, 1 / ((i : ℝ) + 1)) ∈
        Set.Icc (12.0901461298 : ℝ) 12.0901461299 := by
      sum_bound (trust := native) (block := 100000)
  trivial
-- a division by zero in the summand (i = 0) makes the enclosure whole: nothing is claimed
theorem zero_division : True := by
  fail_if_success
    have : (∑ i ∈ Finset.range 10, 1 / (i : ℝ)) ≤ 1000 := by sum_bound
  trivial

/-! ### Unsupported forms are errors, not wrong proofs -/

theorem var_bound (_N : ℕ) : True := by   -- symbolic `N`
  fail_if_success
    have : (∑ i ∈ Finset.range _N, (i : ℝ)) ≤ 1000000 := by sum_bound
  trivial
theorem nested : True := by
  fail_if_success
    have : (∑ i ∈ Finset.range 5, ∑ j ∈ Finset.range 5, (i : ℝ) * j) ≤ 1000 := by sum_bound
  trivial
theorem free_var (_x : ℝ) : True := by   -- the summand depends on a free variable
  fail_if_success
    have : (∑ i ∈ Finset.range 5, _x * i) ≤ 1000 := by sum_bound
  trivial

end RealFP.FiniteSumTests
