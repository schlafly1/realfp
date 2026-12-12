/-
Soundness of the mixed-integer LP certificates (`RealFPMILP`, `docs/Optimization.md`):
branch-and-bound trees whose leaves are LP dual bounds (binary64 Neumaier–Shcherbina, or exact
rational). Standard axioms only; applications close the Boolean check by `native_decide` (float
leaves) or `decide +kernel` (exact leaves).
-/
import RealFPMILP
import RealFPMathlib.LP.Point
import Mathlib.Data.Rat.BigOperators

namespace RealFP.MILP

open RealFP.LP.F
open Finset

/-! ## Real semantics -/

/-- `x` lies in the box. -/
@[irreducible] def RatMILP.inBox (P : RatMILP) (x : ℕ → ℝ) : Prop := P.lp.inBox x

/-- `x` satisfies every row. -/
@[irreducible] def RatMILP.feasible (P : RatMILP) (x : ℕ → ℝ) : Prop := P.lp.feasible x

/-- The integer variables of `x` are integers. -/
@[irreducible] def RatMILP.integral (P : RatMILP) (x : ℕ → ℝ) : Prop :=
  ∀ j < P.lp.n, P.int j = true → ∃ z : ℤ, x j = z

/-- Objective value `c·x`. -/
@[irreducible] noncomputable def RatMILP.objVal (P : RatMILP) (x : ℕ → ℝ) : ℝ := P.lp.objVal x

/-- The feasible set of the mixed-integer problem. -/
def RatMILP.feasSet (P : RatMILP) : Set (ℕ → ℝ) := {x | P.inBox x ∧ P.feasible x ∧ P.integral x}

/-- The optimal value `sup {c·x | x feasible}` (meaningful with the certificates below). -/
noncomputable def RatMILP.optVal (P : RatMILP) : ℝ := sSup (P.objVal '' P.feasSet)

/-- The minimal value `inf {c·x | x feasible}`. -/
noncomputable def RatMILP.minVal (P : RatMILP) : ℝ := sInf (P.objVal '' P.feasSet)

/-! ## Sub-boxes -/

theorem getD_range_map {β : Type} (n : ℕ) (f : ℕ → β) (d : β) {j : ℕ} (hj : j < n) :
    ((List.range n).map f).toArray.getD j d = f j := by
  simp [Array.getD, hj]

theorem setHi_u (D : RatLP) (j : ℕ) (k : ℚ) {i : ℕ} (hi : i < D.n) :
    (setHi D j k).u i = if i = j then k else D.u i := by
  unfold RatLP.u setHi; dsimp only
  rw [getD_range_map _ _ _ hi]; rfl

theorem setHi_hasHi (D : RatLP) (j : ℕ) (k : ℚ) {i : ℕ} (hi : i < D.n) :
    (setHi D j k).hasHi i = if i = j then true else D.hasHi i := by
  unfold RatLP.hasHi setHi; dsimp only
  rw [getD_range_map _ _ _ hi]
  split <;> simp [RatLP.hasHi]

theorem setLo_l (D : RatLP) (j : ℕ) (k : ℚ) {i : ℕ} (hi : i < D.n) :
    (setLo D j k).l i = if i = j then k else D.l i := by
  unfold RatLP.l setLo; dsimp only
  rw [getD_range_map _ _ _ hi]; rfl

theorem setLo_hasLo (D : RatLP) (j : ℕ) (k : ℚ) {i : ℕ} (hi : i < D.n) :
    (setLo D j k).hasLo i = if i = j then true else D.hasLo i := by
  unfold RatLP.hasLo setLo; dsimp only
  rw [getD_range_map _ _ _ hi]
  split <;> simp [RatLP.hasLo]

theorem inBox_setHi {D : RatLP} {x : ℕ → ℝ} (hx : D.inBox x) {j : ℕ} {k : ℚ} (hk : x j ≤ k) :
    (setHi D j k).inBox x := by
  unfold RatLP.inBox at hx ⊢
  intro i hi
  have hi' : i < D.n := hi
  refine ⟨fun h => (hx i hi').1 h, fun h => ?_⟩
  rw [setHi_hasHi _ _ _ hi'] at h
  rw [setHi_u _ _ _ hi']
  by_cases e : i = j
  · subst e; simpa using hk
  · simp only [e, ↓reduceIte] at h ⊢; exact (hx i hi').2 h

theorem inBox_setLo {D : RatLP} {x : ℕ → ℝ} (hx : D.inBox x) {j : ℕ} {k : ℚ} (hk : (k : ℝ) ≤ x j) :
    (setLo D j k).inBox x := by
  unfold RatLP.inBox at hx ⊢
  intro i hi
  have hi' : i < D.n := hi
  refine ⟨fun h => ?_, fun h => (hx i hi').2 h⟩
  rw [setLo_hasLo _ _ _ hi'] at h
  rw [setLo_l _ _ _ hi']
  by_cases e : i = j
  · subst e; simpa using hk
  · simp only [e, ↓reduceIte] at h ⊢; exact (hx i hi').1 h

theorem feasible_setHi {D : RatLP} {x : ℕ → ℝ} {j : ℕ} {k : ℚ} :
    (setHi D j k).feasible x ↔ D.feasible x := by
  unfold RatLP.feasible; exact Iff.rfl

theorem feasible_setLo {D : RatLP} {x : ℕ → ℝ} {j : ℕ} {k : ℚ} :
    (setLo D j k).feasible x ↔ D.feasible x := by
  unfold RatLP.feasible; exact Iff.rfl

theorem objVal_setHi (D : RatLP) (x : ℕ → ℝ) (j : ℕ) (k : ℚ) :
    (setHi D j k).objVal x = D.objVal x := by
  unfold RatLP.objVal; rfl

theorem objVal_setLo (D : RatLP) (x : ℕ → ℝ) (j : ℕ) (k : ℚ) :
    (setLo D j k).objVal x = D.objVal x := by
  unfold RatLP.objVal; rfl

theorem not_inBox_of_emptyBox {D : RatLP} (h : emptyBox D = true) (x : ℕ → ℝ) : ¬ D.inBox x := by
  intro hx
  unfold RatLP.inBox at hx
  simp only [emptyBox, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨j, hj, ⟨hl, hh⟩, hlt⟩ := h
  have h1 := (hx j hj).1 hl
  have h2 := (hx j hj).2 hh
  have : ((D.u j : ℚ) : ℝ) < (D.l j : ℝ) := by exact_mod_cast hlt
  linarith

/-! ## Tree soundness -/

theorem checkBB_sound {α : Type} {leaf : RatLP → α → Bool} {Q : ℝ → Prop}
    (hleaf : ∀ D c, leaf D c = true → ∀ x, D.inBox x → D.feasible x → Q (D.objVal x))
    (P : RatMILP) : ∀ (T : BB α) (D : RatLP), D.n = P.lp.n → checkBB leaf P D T = true →
      ∀ x, D.inBox x → D.feasible x → P.integral x → Q (D.objVal x)
  | .leaf c, D, _, h, x, hb, hf, _ => hleaf D c h x hb hf
  | .empty, D, _, h, x, hb, _, _ => absurd hb (not_inBox_of_emptyBox h x)
  | .split j k l r, D, hn, h, x, hb, hf, hi => by
    simp only [checkBB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hj, hint⟩, hl⟩, hr⟩ := h
    unfold RatMILP.integral at hi
    obtain ⟨z, hz⟩ := hi j (hn ▸ hj) hint
    rcases le_or_gt z k with hzk | hzk
    · have hxk : x j ≤ ((k : ℚ) : ℝ) := by rw [hz]; exact_mod_cast hzk
      have := checkBB_sound hleaf P l (setHi D j k) hn hl x (inBox_setHi hb hxk)
        (feasible_setHi.2 hf) (by unfold RatMILP.integral; exact hi)
      rwa [objVal_setHi] at this
    · have hxk : (((k : ℚ) + 1 : ℚ) : ℝ) ≤ x j := by
        rw [hz]; push_cast; exact_mod_cast (Int.add_one_le_iff.2 hzk)
      have := checkBB_sound hleaf P r (setLo D j ((k : ℚ) + 1)) hn hr x (inBox_setLo hb hxk)
        (feasible_setLo.2 hf) (by unfold RatMILP.integral; exact hi)
      rwa [objVal_setLo] at this

/-- Soundness of a leaf family: `leaf s w D c` bounds the LP on `D` by `w` (strictly when `s`). -/
def LeafSound {α : Type} (leaf : Bool → ℚ → RatLP → α → Bool) : Prop :=
  ∀ s w D c, leaf s w D c = true → ∀ x, D.inBox x → D.feasible x →
    if s then D.objVal x < (w : ℝ) else D.objVal x ≤ (w : ℝ)

theorem lin_int {P : RatMILP} {x : ℕ → ℝ} (hx : P.integral x) :
    ∀ l : List (ℕ × ℚ), (∀ p ∈ l, p.1 < P.lp.n ∧ P.int p.1 = true ∧ p.2.den = 1) →
      ∃ z : ℤ, lin l x = z
  | [], _ => ⟨0, by simp [lin]⟩
  | p :: l, hl => by
    obtain ⟨z, hz⟩ := lin_int hx l (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    obtain ⟨h1, h2, h3⟩ := hl p List.mem_cons_self
    unfold RatMILP.integral at hx
    obtain ⟨w, hw⟩ := hx p.1 h1 h2
    refine ⟨p.2.num * w + z, ?_⟩
    rw [lin_cons, hz, hw]
    have : (p.2 : ℝ) = (p.2.num : ℝ) := by
      have := Rat.intCast_num_of_den_eq_one h3
      rw [← this]; push_cast; rfl
    rw [this]; push_cast; ring

theorem objVal_int {P : RatMILP} (h : P.objIntOk = true) {x : ℕ → ℝ} (hx : P.integral x) :
    ∃ z : ℤ, P.lp.objVal x = z := by
  unfold RatLP.objVal
  apply lin_int hx
  intro p hp
  simp only [RatMILP.objIntOk, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  exact ⟨(h p hp).1.1, (h p hp).1.2, (h p hp).2⟩

/-- `c·x < v + 1`, `c·x ∈ ℤ`, `v ∈ ℤ` give `c·x ≤ v`. -/
theorem le_of_lt_add_one_int {t : ℝ} {z : ℤ} (hz : t = z) {v : ℚ} (hv : v.den = 1)
    (h : t < ((v + 1 : ℚ) : ℝ)) : t ≤ (v : ℝ) := by
  have hv' : (v : ℝ) = (v.num : ℝ) := by
    have := Rat.intCast_num_of_den_eq_one hv
    rw [← this]; push_cast; rfl
  rw [hz] at h ⊢
  push_cast at h
  rw [hv'] at h ⊢
  have : z < v.num + 1 := by exact_mod_cast h
  exact_mod_cast Int.lt_add_one_iff.1 this

theorem negObj_inBox {D : RatLP} {x : ℕ → ℝ} : D.negObj.inBox x ↔ D.inBox x := by
  unfold RatLP.inBox; exact Iff.rfl

theorem negObj_feasible {D : RatLP} {x : ℕ → ℝ} : D.negObj.feasible x ↔ D.feasible x := by
  unfold RatLP.feasible; exact Iff.rfl

theorem zeroObj_inBox {D : RatLP} {x : ℕ → ℝ} : D.zeroObj.inBox x ↔ D.inBox x := by
  unfold RatLP.inBox; exact Iff.rfl

theorem zeroObj_feasible {D : RatLP} {x : ℕ → ℝ} : D.zeroObj.feasible x ↔ D.feasible x := by
  unfold RatLP.feasible; exact Iff.rfl

/-- Upper bound from a checked tree. -/
theorem le_of_checkG {α : Type} {leaf : Bool → ℚ → RatLP → α → Bool} (hL : LeafSound leaf)
    {P : RatMILP} {intObj : Bool} {v : ℚ} {T : BB α} (h : checkG leaf P false intObj v T = true) :
    ∀ x, P.inBox x → P.feasible x → P.integral x → P.objVal x ≤ v := by
  intro x hb hf hi
  unfold RatMILP.inBox at hb; unfold RatMILP.feasible at hf; unfold RatMILP.objVal
  simp only [checkG, Bool.false_eq_true, ↓reduceIte] at h
  cases intObj
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact checkBB_sound (Q := fun t => t ≤ (v : ℝ))
      (fun D c hc x hb hf => by simpa using hL false v D c hc x hb hf) P T P.lp rfl h x hb hf hi
  · simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hv, ho⟩, h⟩ := h
    have := checkBB_sound (Q := fun t => t < ((v + 1 : ℚ) : ℝ))
      (fun D c hc x hb hf => by simpa using hL true (v + 1) D c hc x hb hf) P T P.lp rfl h x hb hf hi
    obtain ⟨z, hz⟩ := objVal_int ho hi
    exact le_of_lt_add_one_int hz hv this

/-- Lower bound from a checked tree (the tree bounds the objective `-c`). -/
theorem ge_of_checkG {α : Type} {leaf : Bool → ℚ → RatLP → α → Bool} (hL : LeafSound leaf)
    {P : RatMILP} {intObj : Bool} {v : ℚ} {T : BB α} (h : checkG leaf P true intObj v T = true) :
    ∀ x, P.inBox x → P.feasible x → P.integral x → (v : ℝ) ≤ P.objVal x := by
  intro x hb hf hi
  unfold RatMILP.inBox at hb; unfold RatMILP.feasible at hf; unfold RatMILP.objVal
  have hneg : P.lp.negObj.objVal x = - P.lp.objVal x := objVal_negObj _ _
  have hb' := negObj_inBox.2 hb
  have hf' := negObj_feasible.2 hf
  simp only [checkG, ↓reduceIte] at h
  cases intObj
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    have := checkBB_sound (Q := fun t => t ≤ ((-v : ℚ) : ℝ))
      (fun D c hc x hb hf => by simpa using hL false (-v) D c hc x hb hf) P T P.lp.negObj rfl h
      x hb' hf' hi
    simp only [hneg, Rat.cast_neg] at this
    linarith
  · simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hv, ho⟩, h⟩ := h
    have := checkBB_sound (Q := fun t => t < ((-v + 1 : ℚ) : ℝ))
      (fun D c hc x hb hf => by simpa using hL true (-v + 1) D c hc x hb hf) P T P.lp.negObj rfl h
      x hb' hf' hi
    obtain ⟨z, hz⟩ := objVal_int ho hi
    have hz' : P.lp.negObj.objVal x = ((-z : ℤ) : ℝ) := by rw [hneg, hz]; push_cast; ring
    have hv' : (-v).den = 1 := by simpa using hv
    have := le_of_lt_add_one_int hz' hv' this
    rw [hneg] at this; push_cast at this; linarith

/-- Infeasibility from a checked tree. -/
theorem infeasible_of_checkInfG {α : Type} {leaf : Bool → ℚ → RatLP → α → Bool} (hL : LeafSound leaf)
    {P : RatMILP} {T : BB α} (h : checkInfG leaf P T = true) :
    ¬ ∃ x, P.inBox x ∧ P.feasible x ∧ P.integral x := by
  rintro ⟨x, hb, hf, hi⟩
  unfold RatMILP.inBox at hb; unfold RatMILP.feasible at hf
  have := checkBB_sound (Q := fun t => t < ((0 : ℚ) : ℝ))
    (fun D c hc x hb hf => by simpa using hL true 0 D c hc x hb hf) P T P.lp.zeroObj rfl h
    x (zeroObj_inBox.2 hb) (zeroObj_feasible.2 hf) hi
  simp [RatLP.objVal, RatLP.zeroObj, lin] at this

/-! ## Float leaves -/

theorem leafF_sound : LeafSound leafF := by
  intro s w D y h x hb hf
  simp only [leafF, Bool.or_eq_true] at h
  rcases h with h | h
  · cases s
    · simpa using le_of_check h hb hf
    · simpa using lt_of_checkLt h hb hf
  · exact absurd hf (infeasible_of_checkInf h hb)

theorem le_of_checkF {P : RatMILP} {intObj : Bool} {v : ℚ} {T : BB FloatArray}
    (h : checkF P false intObj v T = true) :
    ∀ x, P.inBox x → P.feasible x → P.integral x → P.objVal x ≤ v :=
  le_of_checkG leafF_sound h

theorem ge_of_checkF {P : RatMILP} {intObj : Bool} {v : ℚ} {T : BB FloatArray}
    (h : checkF P true intObj v T = true) :
    ∀ x, P.inBox x → P.feasible x → P.integral x → (v : ℝ) ≤ P.objVal x :=
  ge_of_checkG leafF_sound h

theorem infeasible_of_checkInfF {P : RatMILP} {T : BB FloatArray} (h : checkInfF P T = true) :
    ¬ ∃ x, P.inBox x ∧ P.feasible x ∧ P.integral x :=
  infeasible_of_checkInfG leafF_sound h

/-! ## Exact leaves -/

theorem cfQ_eq : ∀ (l : List (ℕ × ℚ)) (j : ℕ), cfQ l j = cf l j
  | [], _ => rfl
  | p :: l, j => by simp only [cfQ, cf, cfQ_eq l j]

/-- `rⱼ xⱼ ≤ termⱼ` on the box. -/
theorem term_le_Q {D : RatLP} {x : ℕ → ℝ} (hx : D.inBox x) {j : ℕ} (hj : j < D.n) {r t : ℚ}
    (ht : termQ D r j = some t) : (r : ℝ) * x j ≤ t := by
  unfold RatLP.inBox at hx
  have hb := hx j hj
  unfold termQ at ht
  cases hl : D.hasLo j <;> cases hh : D.hasHi j <;>
    simp only [hl, hh, ite_true, Bool.false_eq_true, ite_false] at hb ht
  · split at ht
    · rename_i hr; cases ht; simp [hr]
    · cases ht
  · split at ht
    · rename_i hr; cases ht; push_cast
      exact mul_le_mul_of_nonneg_left (hb.2 trivial) (by exact_mod_cast hr)
    · cases ht
  · split at ht
    · rename_i hr; cases ht; push_cast
      exact mul_le_mul_of_nonpos_left (hb.1 trivial) (by exact_mod_cast hr)
    · cases ht
  · cases ht; push_cast
    have h1 := hb.1 trivial
    have h2 := hb.2 trivial
    rcases le_total 0 (r : ℝ) with hr | hr
    · exact (mul_le_mul_of_nonneg_left h2 hr).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left h1 hr).trans (le_max_left _ _)

theorem objVal_le_boundQ {D : RatLP} {y : Array ℚ} (hi : idxOk D = true) (hy : yOkQ D y = true)
    (ht : termsOk D y = true) {x : ℕ → ℝ} (hb : D.inBox x) (hf : D.feasible x) :
    D.objVal x ≤ (boundQ D y : ℝ) := by
  have hrow := rows_lt hi
  have hobj := obj_lt hi
  unfold RatLP.feasible at hf
  simp only [yOkQ, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at hy
  simp only [termsOk, List.all_eq_true, List.mem_range] at ht
  let r : ℕ → ℝ := fun j => (cf D.obj j : ℝ) -
    ((List.range D.m).map fun i => ((y.getD i 0 : ℚ) : ℝ) * cf (D.row i) j).sum
  have hr : ∀ j, ((redQ D y j : ℚ) : ℝ) = r j := by
    intro j
    simp only [redQ, cfQ_eq, r, Rat.cast_sub, Rat.cast_list_sum, List.map_map]
    congr 2
  have hlin : ∀ i, lin (D.row i) x = ∑ j ∈ range D.n, (cf (D.row i) j : ℝ) * x j :=
    fun i => lin_eq_sum x _ (hrow i)
  have hid : D.objVal x = (∑ i ∈ range D.m, ((y.getD i 0 : ℚ) : ℝ) * lin (D.row i) x) +
      ∑ j ∈ range D.n, r j * x j := by
    simp only [RatLP.objVal, lin_eq_sum x _ hobj, hlin, r, list_sum_range, sub_mul, sum_sub_distrib,
      sum_mul, mul_sum]
    rw [sum_comm (s := range D.m)]
    simp only [mul_assoc]; ring
  rw [hid]
  simp only [boundQ, Rat.cast_add, Rat.cast_list_sum, List.map_map]
  rw [list_sum_range, list_sum_range]
  refine add_le_add (Finset.sum_le_sum fun i hi' => ?_) (Finset.sum_le_sum fun j hj => ?_)
  · have hfi := hf i (mem_range.1 hi')
    simp only [Function.comp_apply, Rat.cast_mul]
    by_cases he : D.eq i = true
    · simp only [he, ↓reduceIte] at hfi; rw [hfi]
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at hfi
      have h0 : (0 : ℚ) ≤ y.getD i 0 := by
        rcases hy i (mem_range.1 hi') with h | h
        · exact absurd h he
        · exact h
      exact mul_le_mul_of_nonneg_left hfi (Rat.cast_nonneg.2 h0)
  · have hjn := mem_range.1 hj
    have hs := ht j hjn
    obtain ⟨t, htt⟩ := Option.isSome_iff_exists.1 hs
    simp only [Function.comp_apply, htt, Option.getD_some]
    rw [← hr]
    exact term_le_Q hb hjn htt

theorem le_of_checkQ {D : RatLP} {y : Array ℚ} {v : ℚ} (h : checkQ D y v = true)
    {x : ℕ → ℝ} (hb : D.inBox x) (hf : D.feasible x) : D.objVal x ≤ v := by
  simp only [checkQ, Bool.and_eq_true, decide_eq_true_eq] at h
  exact (objVal_le_boundQ h.1.1.1 h.1.1.2 h.1.2 hb hf).trans (by exact_mod_cast h.2)

theorem lt_of_checkLtQ {D : RatLP} {y : Array ℚ} {v : ℚ} (h : checkLtQ D y v = true)
    {x : ℕ → ℝ} (hb : D.inBox x) (hf : D.feasible x) : D.objVal x < v := by
  simp only [checkLtQ, Bool.and_eq_true, decide_eq_true_eq] at h
  exact (objVal_le_boundQ h.1.1.1 h.1.1.2 h.1.2 hb hf).trans_lt (by exact_mod_cast h.2)

theorem infeasible_of_checkInfQ {D : RatLP} {y : Array ℚ} (h : checkInfQ D y = true)
    {x : ℕ → ℝ} (hb : D.inBox x) : ¬ D.feasible x := by
  intro hf
  have := lt_of_checkLtQ (D := D.zeroObj) h (zeroObj_inBox.2 hb) (zeroObj_feasible.2 hf)
  simp [RatLP.objVal, RatLP.zeroObj, lin] at this

theorem leafQ_sound : LeafSound leafQ := by
  intro s w D y h x hb hf
  simp only [leafQ, Bool.or_eq_true] at h
  rcases h with h | h
  · cases s
    · simpa using le_of_checkQ h hb hf
    · simpa using lt_of_checkLtQ h hb hf
  · exact absurd hf (infeasible_of_checkInfQ h hb)

theorem le_of_checkQT {P : RatMILP} {intObj : Bool} {v : ℚ} {T : BB (Array ℚ)}
    (h : checkQT P false intObj v T = true) :
    ∀ x, P.inBox x → P.feasible x → P.integral x → P.objVal x ≤ v :=
  le_of_checkG leafQ_sound h

theorem ge_of_checkQT {P : RatMILP} {intObj : Bool} {v : ℚ} {T : BB (Array ℚ)}
    (h : checkQT P true intObj v T = true) :
    ∀ x, P.inBox x → P.feasible x → P.integral x → (v : ℝ) ≤ P.objVal x :=
  ge_of_checkG leafQ_sound h

theorem infeasible_of_checkInfQT {P : RatMILP} {T : BB (Array ℚ)} (h : checkInfQT P T = true) :
    ¬ ∃ x, P.inBox x ∧ P.feasible x ∧ P.integral x :=
  infeasible_of_checkInfG leafQ_sound h

/-! ## Incumbents and the optimal value -/

theorem integral_ptR {P : RatMILP} {x : Array ℚ} (h : P.intQ x = true) : P.integral (ptR x) := by
  unfold RatMILP.integral
  intro j hj hint
  simp only [RatMILP.intQ, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq] at h
  rcases h j hj with h | h
  · rw [hint] at h; exact absurd h (by decide)
  · refine ⟨(x.getD j 0).num, ?_⟩
    unfold ptR
    have := Rat.intCast_num_of_den_eq_one h
    rw [← this]; push_cast; rfl

/-- An integral feasible point with `c·x ≥ a`. -/
theorem exists_of_checkPoint {P : RatMILP} {x : Array ℚ} {a : ℚ} (h : checkPoint P x a = true) :
    ∃ x, P.inBox x ∧ P.feasible x ∧ P.integral x ∧ (a : ℝ) ≤ P.objVal x := by
  simp only [checkPoint, Bool.and_eq_true] at h
  obtain ⟨z, hb, hf, ha⟩ := exists_ge_of_checkFeasGe h.1
  refine ⟨ptR x, ?_, ?_, integral_ptR h.2, ?_⟩
  · unfold RatMILP.inBox
    simp only [checkFeasGe, checkFeas, Bool.and_eq_true] at h
    exact inBox_of_boxQ h.1.1.1
  · unfold RatMILP.feasible
    simp only [checkFeasGe, checkFeas, Bool.and_eq_true] at h
    exact feasible_of_feasQ h.1.1.2
  · unfold RatMILP.objVal
    simp only [checkFeasGe, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [objVal_ptR]; exact_mod_cast h.1.2

/-- An integral feasible point with `c·x ≤ a`. -/
theorem exists_of_checkPointLe {P : RatMILP} {x : Array ℚ} {a : ℚ} (h : checkPointLe P x a = true) :
    ∃ x, P.inBox x ∧ P.feasible x ∧ P.integral x ∧ P.objVal x ≤ (a : ℝ) := by
  simp only [checkPointLe, Bool.and_eq_true] at h
  refine ⟨ptR x, ?_, ?_, integral_ptR h.2, ?_⟩
  · unfold RatMILP.inBox
    simp only [checkFeasGe, checkFeas, Bool.and_eq_true] at h
    exact negObj_inBox.1 (inBox_of_boxQ h.1.1.1)
  · unfold RatMILP.feasible
    simp only [checkFeasGe, checkFeas, Bool.and_eq_true] at h
    exact negObj_feasible.1 (feasible_of_feasQ h.1.1.2)
  · unfold RatMILP.objVal
    simp only [checkFeasGe, Bool.and_eq_true, decide_eq_true_eq] at h
    have h2 : ((-a : ℚ) : ℝ) ≤ (linQ P.lp.negObj.obj x : ℝ) := by exact_mod_cast h.1.2
    rw [← objVal_ptR, objVal_negObj] at h2
    push_cast at h2; linarith

/-- **Enclosure of the maximum**: incumbent `≥ a` and a tree for `≤ b`. -/
theorem optVal_mem {P : RatMILP} {a b : ℚ}
    (h1 : ∃ x, P.inBox x ∧ P.feasible x ∧ P.integral x ∧ (a : ℝ) ≤ P.objVal x)
    (h2 : ∀ x, P.inBox x → P.feasible x → P.integral x → P.objVal x ≤ b) :
    P.optVal ∈ Set.Icc (a : ℝ) b := by
  obtain ⟨z, hz, hfz, hiz, haz⟩ := h1
  have hne : (P.objVal '' P.feasSet).Nonempty := ⟨_, z, ⟨hz, hfz, hiz⟩, rfl⟩
  have hbdd : BddAbove (P.objVal '' P.feasSet) := by
    refine ⟨b, ?_⟩
    rintro _ ⟨w, ⟨hw, hfw, hiw⟩, rfl⟩
    exact h2 w hw hfw hiw
  refine ⟨haz.trans (le_csSup hbdd ⟨z, ⟨hz, hfz, hiz⟩, rfl⟩), csSup_le hne ?_⟩
  rintro _ ⟨w, ⟨hw, hfw, hiw⟩, rfl⟩
  exact h2 w hw hfw hiw

/-- **Enclosure of the minimum**: incumbent `≤ b` and a tree for `≥ a`. -/
theorem minVal_mem {P : RatMILP} {a b : ℚ}
    (h1 : ∃ x, P.inBox x ∧ P.feasible x ∧ P.integral x ∧ P.objVal x ≤ (b : ℝ))
    (h2 : ∀ x, P.inBox x → P.feasible x → P.integral x → (a : ℝ) ≤ P.objVal x) :
    P.minVal ∈ Set.Icc (a : ℝ) b := by
  obtain ⟨z, hz, hfz, hiz, hbz⟩ := h1
  have hne : (P.objVal '' P.feasSet).Nonempty := ⟨_, z, ⟨hz, hfz, hiz⟩, rfl⟩
  have hbdd : BddBelow (P.objVal '' P.feasSet) := by
    refine ⟨a, ?_⟩
    rintro _ ⟨w, ⟨hw, hfw, hiw⟩, rfl⟩
    exact h2 w hw hfw hiw
  refine ⟨le_csInf hne ?_, (csInf_le hbdd ⟨z, ⟨hz, hfz, hiz⟩, rfl⟩).trans hbz⟩
  rintro _ ⟨w, ⟨hw, hfw, hiw⟩, rfl⟩
  exact h2 w hw hfw hiw

/-- The maximum equals `v`: an incumbent with value `≥ v` and a tree for `≤ v`. -/
theorem optVal_eq {P : RatMILP} {v : ℚ}
    (h1 : ∃ x, P.inBox x ∧ P.feasible x ∧ P.integral x ∧ (v : ℝ) ≤ P.objVal x)
    (h2 : ∀ x, P.inBox x → P.feasible x → P.integral x → P.objVal x ≤ v) :
    P.optVal = v := by
  have := optVal_mem h1 h2
  exact le_antisymm this.2 this.1

theorem minVal_eq {P : RatMILP} {v : ℚ}
    (h1 : ∃ x, P.inBox x ∧ P.feasible x ∧ P.integral x ∧ P.objVal x ≤ (v : ℝ))
    (h2 : ∀ x, P.inBox x → P.feasible x → P.integral x → (v : ℝ) ≤ P.objVal x) :
    P.minVal = v := by
  have := minVal_mem h1 h2
  exact le_antisymm this.2 this.1

end RealFP.MILP
