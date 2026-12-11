/-
Soundness of the linear case-split trees (`RealFPLPTree`, `docs/LP.md` "Split trees"): every
real point satisfies `a·x ≤ t` or `a·x ≥ t`, so if each leaf proves its LP (the LP plus the rows
of its path) infeasible, the root LP is infeasible. Standard axioms only.
-/
import RealFPLPTree
import RealFPMathlib.LP.Batch

namespace RealFP.LP.F

theorem addLe_m (D : RatLP) (a : List (ℕ × ℚ)) (t : ℚ) : (D.addLe a t).m = D.m + 1 := by
  simp [RatLP.addLe, RatLP.m]

theorem addLe_row_lt {D : RatLP} {a : List (ℕ × ℚ)} {t : ℚ} {i : ℕ} (hi : i < D.m) :
    (D.addLe a t).row i = D.row i := by
  have hi' : i < D.rows.size := hi
  simp only [RatLP.addLe, RatLP.row, Array.getD_eq_getD_getElem?, Array.getElem?_push]
  simp [Nat.ne_of_lt hi']

theorem addLe_row_m (D : RatLP) (a : List (ℕ × ℚ)) (t : ℚ) : (D.addLe a t).row D.m = a := by
  simp [RatLP.addLe, RatLP.row, RatLP.m, Array.getD_eq_getD_getElem?, Array.getElem?_push]

theorem addLe_b_lt {D : RatLP} {a : List (ℕ × ℚ)} {t : ℚ} {i : ℕ} (hi : i < D.m) :
    (D.addLe a t).b i = D.b i := by
  simp only [RatLP.addLe, RatLP.b, Array.getD_eq_getD_getElem?, Array.getElem?_push,
    Array.size_ofFn]
  simp [Nat.ne_of_lt hi, Array.getElem?_ofFn, hi, RatLP.b, Array.getD_eq_getD_getElem?]

theorem addLe_b_m (D : RatLP) (a : List (ℕ × ℚ)) (t : ℚ) : (D.addLe a t).b D.m = t := by
  simp only [RatLP.addLe, RatLP.b, Array.getD_eq_getD_getElem?, Array.getElem?_push,
    Array.size_ofFn]
  simp

theorem addLe_eq_lt {D : RatLP} {a : List (ℕ × ℚ)} {t : ℚ} {i : ℕ} (hi : i < D.m) :
    (D.addLe a t).eq i = D.eq i := by
  simp only [RatLP.addLe, RatLP.eq, Array.getD_eq_getD_getElem?, Array.getElem?_push,
    Array.size_ofFn]
  simp [Nat.ne_of_lt hi, Array.getElem?_ofFn, hi, RatLP.eq, Array.getD_eq_getD_getElem?]

theorem addLe_eq_m (D : RatLP) (a : List (ℕ × ℚ)) (t : ℚ) : (D.addLe a t).eq D.m = false := by
  simp only [RatLP.addLe, RatLP.eq, Array.getD_eq_getD_getElem?, Array.getElem?_push,
    Array.size_ofFn]
  simp

theorem inBox_addLe {D : RatLP} {a : List (ℕ × ℚ)} {t : ℚ} {x : ℕ → ℝ} (h : D.inBox x) :
    (D.addLe a t).inBox x := by
  unfold RatLP.inBox at h ⊢
  exact h

/-- Appending a row that `x` satisfies keeps `x` feasible. -/
theorem feasible_addLe {D : RatLP} {a : List (ℕ × ℚ)} {t : ℚ} {x : ℕ → ℝ} (hf : D.feasible x)
    (ha : lin a x ≤ t) : (D.addLe a t).feasible x := by
  unfold RatLP.feasible at hf ⊢
  intro i hi
  rw [addLe_m] at hi
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
  · rw [addLe_row_lt hi, addLe_b_lt hi, addLe_eq_lt hi]; exact hf i hi
  · rw [addLe_row_m, addLe_b_m, addLe_eq_m]; simpa using ha

theorem lin_negForm (a : List (ℕ × ℚ)) (x : ℕ → ℝ) : lin (negForm a) x = - lin a x :=
  lin_neg x a

/-- **Linear split trees**: a passing tree proves the root LP infeasible. -/
theorem not_exists_of_checkTree : ∀ {D : RatLP} {T : LTree}, checkTree D T = true →
    ¬ ∃ x, D.inBox x ∧ D.feasible x
  | D, .leaf y, h => not_exists_of_checkInf h
  | D, .split a t l r, h => by
    simp only [checkTree, Bool.and_eq_true] at h
    rintro ⟨x, hb, hf⟩
    rcases le_total (lin a x) (t : ℝ) with ha | ha
    · exact not_exists_of_checkTree h.1 ⟨x, inBox_addLe hb, feasible_addLe hf ha⟩
    · refine not_exists_of_checkTree h.2 ⟨x, inBox_addLe hb, feasible_addLe hf ?_⟩
      rw [lin_negForm]; push_cast; linarith

end RealFP.LP.F
