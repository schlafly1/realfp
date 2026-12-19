/-
Soundness: no point `x` in the box satisfies real rows enclosed by the two rows.
-/
import RealFPMathlib.LP.IntTree
import LPPre

namespace LPPre

open RealFP.LP.F

/-- No `x` in `[0, 1]²` satisfies both rows. -/
theorem no_point (x : ℕ → ℝ)
    (hbox : ∀ j < 2, 0 ≤ x j ∧ x j ≤ 1)
    (h0 : x 0 + x 1 ≤ 1) (h1 : -(x 0) + -(x 1) ≤ -2) : False := by
  refine IntLP.false_of_checkInf_ofRows (n := 2) (lo := #[0, 0]) (hi := #[1, 1]) (rs := rows)
    (y := y) checked x ?_ ?_
  · intro j hj
    have hj0 : j = 0 ∨ j = 1 := by omega
    rcases hj0 with rfl | rfl
    · simpa using hbox 0 hj
    · simpa using hbox 1 hj
  · intro r hr
    simp only [rows, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · refine IRow.holds_of_list [1, 1] 1 (by rfl) ?_ (by norm_num) (by norm_num) rfl ?_
      · intro k hk
        match k, hk with
        | 0, _ => norm_num
        | 1, _ => norm_num
      · simp; linarith
    · refine IRow.holds_of_list [-1, -1] (-2) (by rfl) ?_ (by norm_num) (by norm_num) rfl ?_
      · intro k hk
        match k, hk with
        | 0, _ => norm_num
        | 1, _ => norm_num
      · simp; linarith

#print axioms checked
#print axioms no_point

end LPPre
