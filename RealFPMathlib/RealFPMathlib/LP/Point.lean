/-
Soundness of the exact point certificates for `RatLP` (`docs/LP.md`, lp2): feasibility
(`∃ x` in the box satisfying the rows, optionally with `c·x ≥ v`), unboundedness (a feasible
point and a ray: `∀ M, ∃ x feasible, M < c·x`), and the two-sided enclosure of the optimal
value from a feasible point and a dual certificate. Standard axioms only.
-/
import RealFPMathlib.LP.Float
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace RealFP.LP.F

open Finset

/-- The real point of a rational vector (`x.getD j 0`). -/
noncomputable def ptR (x : Array ℚ) : ℕ → ℝ := fun j => (x.getD j 0 : ℝ)

theorem lin_ptR (x : Array ℚ) : ∀ l : List (ℕ × ℚ), lin l (ptR x) = (linQ l x : ℝ)
  | [] => by simp [lin, linQ]
  | p :: l => by
    have := lin_ptR x l
    simp only [lin, linQ, List.map_cons, List.sum_cons] at this ⊢
    rw [this]; push_cast; simp [ptR]

theorem lin_add_smul (a b : ℕ → ℝ) (t : ℝ) :
    ∀ l : List (ℕ × ℚ), lin l (fun j => a j + t * b j) = lin l a + t * lin l b
  | [] => by simp [lin]
  | p :: l => by rw [lin_cons, lin_cons, lin_cons, lin_add_smul a b t l]; ring

theorem inBox_of_boxQ {D : RatLP} {x : Array ℚ} (h : boxQ D x = true) : D.inBox (ptR x) := by
  unfold RatLP.inBox
  simp only [boxQ, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq] at h
  intro j hj
  obtain ⟨h1, h2⟩ := h j hj
  refine ⟨fun hl => ?_, fun hu => ?_⟩
  · rcases h1 with h1 | h1
    · rw [h1] at hl; exact absurd hl (by decide)
    · unfold ptR; exact_mod_cast h1
  · rcases h2 with h2 | h2
    · rw [h2] at hu; exact absurd hu (by decide)
    · unfold ptR; exact_mod_cast h2

theorem feasible_of_feasQ {D : RatLP} {x : Array ℚ} (h : feasQ D x = true) : D.feasible (ptR x) := by
  unfold RatLP.feasible
  simp only [feasQ, List.all_eq_true, List.mem_range] at h
  intro i hi
  have := h i hi
  rw [lin_ptR]
  split
  · rename_i he; simp only [he, ite_true, decide_eq_true_eq] at this; exact_mod_cast this
  · rename_i he; simp only [he, Bool.false_eq_true, ite_false, decide_eq_true_eq] at this
    exact_mod_cast this

theorem objVal_ptR (D : RatLP) (x : Array ℚ) : D.objVal (ptR x) = (linQ D.obj x : ℝ) := by
  unfold RatLP.objVal; exact lin_ptR x _

/-- **Feasibility**: a checked point gives a feasible point in the box. -/
theorem exists_of_checkFeas {D : RatLP} {x : Array ℚ} (h : checkFeas D x = true) :
    ∃ x, D.inBox x ∧ D.feasible x := by
  simp only [checkFeas, Bool.and_eq_true] at h
  exact ⟨_, inBox_of_boxQ h.1, feasible_of_feasQ h.2⟩

/-- **Feasible point with objective `≥ v`** (a lower bound on the maximum). -/
theorem exists_ge_of_checkFeasGe {D : RatLP} {x : Array ℚ} {v : ℚ} (h : checkFeasGe D x v = true) :
    ∃ x, D.inBox x ∧ D.feasible x ∧ (v : ℝ) ≤ D.objVal x := by
  simp only [checkFeasGe, checkFeas, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨_, inBox_of_boxQ h.1.1, feasible_of_feasQ h.1.2, by rw [objVal_ptR]; exact_mod_cast h.2⟩

/-- **Feasible point with objective `> v`**. -/
theorem exists_gt_of_checkFeasGt {D : RatLP} {x : Array ℚ} {v : ℚ} (h : checkFeasGt D x v = true) :
    ∃ x, D.inBox x ∧ D.feasible x ∧ (v : ℝ) < D.objVal x := by
  simp only [checkFeasGt, checkFeas, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨_, inBox_of_boxQ h.1.1, feasible_of_feasQ h.1.2, by rw [objVal_ptR]; exact_mod_cast h.2⟩

/-- Moving along the ray keeps the point in the box and feasible. -/
theorem ray_ok {D : RatLP} {x d : Array ℚ} (hb : boxQ D x = true) (hf : feasQ D x = true)
    (hr : rayRowsQ D d = true) (hc : rayConeQ D d = true) {t : ℝ} (ht : 0 ≤ t) :
    D.inBox (fun j => ptR x j + t * ptR d j) ∧ D.feasible (fun j => ptR x j + t * ptR d j) := by
  have hB := inBox_of_boxQ hb
  have hF := feasible_of_feasQ hf
  unfold RatLP.inBox at hB ⊢
  unfold RatLP.feasible at hF ⊢
  simp only [rayConeQ, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq] at hc
  simp only [rayRowsQ, List.all_eq_true, List.mem_range] at hr
  refine ⟨fun j hj => ⟨fun hl => ?_, fun hu => ?_⟩, fun i hi => ?_⟩
  · have h0 := (hB j hj).1 hl
    rcases (hc j hj).1 with h1 | h1
    · rw [h1] at hl; exact absurd hl (by decide)
    · have : (0 : ℝ) ≤ ptR d j := by unfold ptR; exact_mod_cast h1
      nlinarith
  · have h0 := (hB j hj).2 hu
    rcases (hc j hj).2 with h1 | h1
    · rw [h1] at hu; exact absurd hu (by decide)
    · have : ptR d j ≤ 0 := by unfold ptR; exact_mod_cast h1
      nlinarith
  · have h0 := hF i hi
    have h1 := hr i hi
    rw [lin_add_smul]
    rw [lin_ptR d] at *
    split
    · rename_i he
      simp only [he, ite_true, decide_eq_true_eq] at h0 h1
      rw [h0]; simp [h1]
    · rename_i he
      simp only [he, Bool.false_eq_true, ite_false, decide_eq_true_eq] at h0 h1
      have : ((linQ (D.row i) d : ℚ) : ℝ) ≤ 0 := by exact_mod_cast h1
      nlinarith

/-- **Unboundedness**: a feasible point and a ray with `c·d > 0` give feasible points with
    arbitrarily large objective. -/
theorem unbounded_of_checkUnb {D : RatLP} {x d : Array ℚ} (h : checkUnb D x d = true) :
    ∀ M : ℝ, ∃ x, D.inBox x ∧ D.feasible x ∧ M < D.objVal x := by
  simp only [checkUnb, checkFeas, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hb, hf⟩, hr⟩, hc⟩, hpos⟩ := h
  intro M
  have hcd : (0 : ℝ) < (linQ D.obj d : ℝ) := by exact_mod_cast hpos
  set t : ℝ := max 0 ((M - linQ D.obj x) / linQ D.obj d) + 1
  have ht : 0 ≤ t := by positivity
  obtain ⟨hB, hF⟩ := ray_ok hb hf hr hc ht
  refine ⟨_, hB, hF, ?_⟩
  unfold RatLP.objVal
  rw [lin_add_smul, lin_ptR, lin_ptR]
  have h1 : (M - linQ D.obj x) / linQ D.obj d < t := by
    have := le_max_right 0 ((M - (linQ D.obj x : ℝ)) / linQ D.obj d); linarith
  rw [div_lt_iff₀ hcd] at h1
  linarith

/-- No real number bounds the objective on the feasible set. -/
theorem not_bdd_of_checkUnb {D : RatLP} {x d : Array ℚ} (h : checkUnb D x d = true) :
    ¬ ∃ B : ℝ, ∀ x, D.inBox x → D.feasible x → D.objVal x ≤ B := by
  rintro ⟨B, hB⟩
  obtain ⟨y, hb, hf, hy⟩ := unbounded_of_checkUnb h B
  exact absurd (hB y hb hf) (not_le.2 hy)

theorem objVal_negObj (D : RatLP) (x : ℕ → ℝ) : D.negObj.objVal x = - D.objVal x := by
  unfold RatLP.objVal; simp only [RatLP.negObj]; exact lin_neg x _

/-- **Unboundedness below**: the ray certificate for `-c`. -/
theorem unbounded_below_of_checkUnbBelow {D : RatLP} {x d : Array ℚ} (h : checkUnbBelow D x d = true) :
    ∀ M : ℝ, ∃ x, D.inBox x ∧ D.feasible x ∧ D.objVal x < M := by
  intro M
  obtain ⟨y, hb, hf, hy⟩ := unbounded_of_checkUnb h (-M)
  refine ⟨y, by unfold RatLP.inBox at hb ⊢; exact hb, by unfold RatLP.feasible at hf ⊢; exact hf, ?_⟩
  rw [objVal_negObj] at hy; linarith

/-! ### The optimal value -/

/-- The optimal value `sup {c·x | x in the box, feasible}` (`sSup` of reals: `0` when the set is
    empty or unbounded above, so use it with the certificates below). -/
noncomputable def RatLP.optVal (D : RatLP) : ℝ :=
  sSup (D.objVal '' {x | D.inBox x ∧ D.feasible x})

/-- **Two-sided enclosure**: a feasible point with value `≥ a` and a dual certificate for `≤ b`
    put the optimum in `[a, b]` (and it is attained in the sense of `sSup`). -/
theorem optVal_mem_of_checks {D : RatLP} {x : Array ℚ} {y : FloatArray} {a b : ℚ}
    (h1 : checkFeasGe D x a = true) (h2 : check D y b = true) :
    D.optVal ∈ Set.Icc (a : ℝ) (b : ℝ) := by
  obtain ⟨z, hz, hfz, haz⟩ := exists_ge_of_checkFeasGe h1
  have hne : (D.objVal '' {x | D.inBox x ∧ D.feasible x}).Nonempty := ⟨_, z, ⟨hz, hfz⟩, rfl⟩
  have hbdd : BddAbove (D.objVal '' {x | D.inBox x ∧ D.feasible x}) := by
    refine ⟨b, ?_⟩
    rintro _ ⟨w, ⟨hw, hfw⟩, rfl⟩
    exact le_of_check h2 hw hfw
  refine ⟨haz.trans (le_csSup hbdd ⟨z, ⟨hz, hfz⟩, rfl⟩), csSup_le hne ?_⟩
  rintro _ ⟨w, ⟨hw, hfw⟩, rfl⟩
  exact le_of_check h2 hw hfw

/-- The same enclosure, stated without `sSup`. -/
theorem encl_of_checks {D : RatLP} {x : Array ℚ} {y : FloatArray} {a b : ℚ}
    (h1 : checkFeasGe D x a = true) (h2 : check D y b = true) :
    (∃ x, D.inBox x ∧ D.feasible x ∧ (a : ℝ) ≤ D.objVal x) ∧
      ∀ x, D.inBox x → D.feasible x → D.objVal x ≤ b :=
  ⟨exists_ge_of_checkFeasGe h1, fun _ hb hf => le_of_check h2 hb hf⟩

end RealFP.LP.F

namespace RealFP.LP.F

/-! ### Forms with a real bound `b = (v : ℚ)` (used by the tactic) -/

theorem exists_ge_of_checkFeasGe' {D : RatLP} {x : Array ℚ} {v : ℚ} {b : ℝ}
    (h : checkFeasGe D x v = true) (hv : (v : ℝ) = b) :
    ∃ x, D.inBox x ∧ D.feasible x ∧ b ≤ D.objVal x := hv ▸ exists_ge_of_checkFeasGe h

theorem exists_gt_of_checkFeasGt' {D : RatLP} {x : Array ℚ} {v : ℚ} {b : ℝ}
    (h : checkFeasGt D x v = true) (hv : (v : ℝ) = b) :
    ∃ x, D.inBox x ∧ D.feasible x ∧ b < D.objVal x := hv ▸ exists_gt_of_checkFeasGt h

theorem optVal_mem_of_checks' {D : RatLP} {x : Array ℚ} {y : FloatArray} {a b : ℚ} {A B : ℝ}
    (h1 : checkFeasGe D x a = true) (h2 : check D y b = true) (ha : (a : ℝ) = A) (hb : (b : ℝ) = B) :
    D.optVal ∈ Set.Icc A B := ha ▸ hb ▸ optVal_mem_of_checks h1 h2

end RealFP.LP.F
