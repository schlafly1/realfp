/-
Soundness of the floating-point LP certificates (`RealFPLPFloat`, `docs/LP.md` phase 2):
Neumaier–Shcherbina bounds from a binary64 dual vector, evaluated in outward-rounded
`Interval64` arithmetic. Standard axioms only; applications close the Boolean check by
`native_decide` (see `RealFPMathlib/Examples/LPFloat.lean`).
-/
import RealFPLPFloat
import RealFPMathlib.Conv
import RealFPMathlib.Mem
import RealFPMathlib.Unbounded
import RealFPMathlib.Ops
import RealFPMathlib.Basic
import RealFPMathlib.Ext

namespace RealFP.LP.F

open Interval64 (fget)
open Interval64.Spec Interval64Proofs.Value
open Finset

/-! ## Real semantics -/

/-- `Σ a x_j` for a sparse list of `(j, a)`. -/
noncomputable def lin (l : List (ℕ × ℚ)) (x : ℕ → ℝ) : ℝ := (l.map fun p => (p.2 : ℝ) * x p.1).sum

/-- `x` satisfies every row. (Irreducible, like `inBox` and `objVal`, so that elaboration
    never unfolds a large concrete `D`.) -/
@[irreducible] def RatLP.feasible (D : RatLP) (x : ℕ → ℝ) : Prop :=
  ∀ i < D.m, if D.eq i then lin (D.row i) x = (D.b i : ℝ) else lin (D.row i) x ≤ (D.b i : ℝ)

/-- `x` lies in the box (only the finite ends count: `hasLo` / `hasHi`). -/
@[irreducible] def RatLP.inBox (D : RatLP) (x : ℕ → ℝ) : Prop :=
  ∀ j < D.n, (D.hasLo j = true → (D.l j : ℝ) ≤ x j) ∧ (D.hasHi j = true → x j ≤ (D.u j : ℝ))

/-- Objective value `c·x`. -/
@[irreducible] noncomputable def RatLP.objVal (D : RatLP) (x : ℕ → ℝ) : ℝ := lin D.obj x

/-- The real value of multiplier `i`. -/
noncomputable def yr (y : FloatArray) (i : ℕ) : ℝ := Float.toReal (fget y i)

/-- Coefficient of `x_j` in a sparse list (duplicates add up). -/
def cf : List (ℕ × ℚ) → ℕ → ℚ
  | [], _ => 0
  | p :: l, j => (if p.1 = j then p.2 else 0) + cf l j

theorem lin_nil (x : ℕ → ℝ) : lin [] x = 0 := by simp [lin]

theorem lin_cons (p : ℕ × ℚ) (l : List (ℕ × ℚ)) (x : ℕ → ℝ) :
    lin (p :: l) x = (p.2 : ℝ) * x p.1 + lin l x := by simp [lin]

theorem lin_eq_sum {n : ℕ} (x : ℕ → ℝ) :
    ∀ l : List (ℕ × ℚ), (∀ p ∈ l, p.1 < n) → lin l x = ∑ j ∈ range n, (cf l j : ℝ) * x j
  | [], _ => by simp [lin, cf]
  | p :: l, hl => by
    rw [lin_cons, lin_eq_sum x l (fun q hq => hl q (List.mem_cons_of_mem _ hq))]
    simp only [cf, Rat.cast_add, add_mul, sum_add_distrib]
    congr 1
    have : ∀ j, ((if p.1 = j then p.2 else 0 : ℚ) : ℝ) * x j = if p.1 = j then (p.2 : ℝ) * x j else 0 := by
      intro j; split_ifs <;> simp
    simp only [this, sum_ite_eq, mem_range, hl p List.mem_cons_self, ite_true]

theorem lin_neg (x : ℕ → ℝ) : ∀ l : List (ℕ × ℚ), lin (l.map fun p => (p.1, -p.2)) x = - lin l x
  | [] => by simp [lin]
  | p :: l => by rw [List.map_cons, lin_cons, lin_cons, lin_neg x l]; push_cast; ring

theorem list_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∀ m, ((List.range m).map f).sum = ∑ i ∈ range m, f i
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, list_sum_range f m, sum_range_succ]
    simp

/-! ## Interval facts -/

theorem zero_mem_zI : (0 : ℝ) ∈ zI.toSet := by
  have h := ratCoe_mem (0 : ℚ)
  rw [Rat.cast_zero] at h
  exact h

theorem rat_mem (q : ℚ) : (q : ℝ) ∈ (q : Interval64).toSet := ratCoe_mem q

theorem mem_pt {f : Float} {q : ℚ} (h : bitsToRat? f.toBits = some q) : Float.toReal f ∈ (pt f).toSet := by
  rw [toReal_of_bitsToRat? h]
  exact mem_toSet_of_toE (I := pt f) (isNaN_false_of_bitsToRat? h) (isNaN_false_of_bitsToRat? h)
    (le_of_eq (toE_of_bitsToRat? h)) (ge_of_eq (toE_of_bitsToRat? h))

theorem mem_civ (q : ℚ) : (q : ℝ) ∈ (civ q).toSet := by
  unfold civ
  dsimp only
  by_cases h : (bitsToRat? (Float.ofInt q.num / Float.ofNat q.den).toBits == some q) = true
  · simp only [h, ↓reduceIte]
    have h' := beq_iff_eq.1 h
    have := mem_pt h'
    rwa [toReal_of_bitsToRat? h'] at this
  · simp only [h, ↓reduceIte, Bool.false_eq_true]; exact rat_mem q

theorem mem_boxIv {D : RatLP} {j : ℕ} {x : ℝ} (h1 : (D.l j : ℝ) ≤ x) (h2 : x ≤ (D.u j : ℝ)) :
    x ∈ (boxIv D j).toSet := by
  obtain ⟨⟨hl, hl'⟩, -⟩ := mem_toSet_iff_toE.1 (ratCoe_mem (D.l j))
  obtain ⟨-, ⟨hh, hh'⟩⟩ := mem_toSet_iff_toE.1 (ratCoe_mem (D.u j))
  exact mem_toSet_of_toE (I := boxIv D j) hl hh
    (hl'.trans (EReal.coe_le_coe_iff.2 h1)) ((EReal.coe_le_coe_iff.2 h2).trans hh')

/-! ## Array invariants -/

/-- `R` has size `n` and encloses `base j` at every `j < n`. -/
def Inv (n : ℕ) (R : Array Interval64) (base : ℕ → ℝ) : Prop :=
  R.size = n ∧ ∀ j < n, base j ∈ (R.getD j zI).toSet

theorem getD_modify {R : Array Interval64} {i j : ℕ} {f : Interval64 → Interval64} (hj : j < R.size) :
    (R.modify i f).getD j zI = if i = j then f (R.getD j zI) else R.getD j zI := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify, Array.getElem?_eq_getElem hj]
  split <;> rfl

theorem inv_replicate (n : ℕ) : Inv n (Array.replicate n zI) (fun _ => 0) := by
  refine ⟨Array.size_replicate, fun j hj => ?_⟩
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, hj, ite_true, Option.getD_some]
  exact zero_mem_zI

theorem inv_addObj {n : ℕ} : ∀ (l : List (ℕ × ℚ)) (R : Array Interval64) (base : ℕ → ℝ),
    Inv n R base → (∀ p ∈ l, p.1 < n) → Inv n (addObj R l) (fun j => base j + cf l j)
  | [], R, base, h, _ => by simpa [addObj, cf] using h
  | p :: l, R, base, ⟨hs, hR⟩, hl => by
    have hstep : Inv n (R.modify p.1 (· + civ p.2))
        (fun j => base j + ((if p.1 = j then p.2 else 0 : ℚ) : ℝ)) := by
      refine ⟨by simp [hs], fun j hj => ?_⟩
      rw [getD_modify (hs ▸ hj)]
      by_cases he : p.1 = j
      · simp only [he, ↓reduceIte]; exact add_mem_toSet (hR j hj) (mem_civ p.2)
      · simp only [he, ↓reduceIte, Rat.cast_zero, add_zero]; exact hR j hj
    have := inv_addObj l _ _ hstep (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    have he : (fun j => base j + ((if p.1 = j then p.2 else 0 : ℚ) : ℝ) + (cf l j : ℝ)) =
        (fun j => base j + (cf (p :: l) j : ℝ)) := by
      funext j; simp only [cf, Rat.cast_add]; ring
    rw [he] at this
    simpa [addObj] using this

theorem inv_subRow {n : ℕ} {Y : Interval64} {s : ℝ} (hY : s ∈ Y.toSet) :
    ∀ (l : List (ℕ × ℚ)) (R : Array Interval64) (base : ℕ → ℝ),
    Inv n R base → (∀ p ∈ l, p.1 < n) → Inv n (subRow Y R l) (fun j => base j - s * cf l j)
  | [], R, base, h, _ => by simpa [subRow, cf] using h
  | p :: l, R, base, ⟨hs, hR⟩, hl => by
    have hstep : Inv n (R.modify p.1 (· - Y * civ p.2))
        (fun j => base j - s * ((if p.1 = j then p.2 else 0 : ℚ) : ℝ)) := by
      refine ⟨by simp [hs], fun j hj => ?_⟩
      rw [getD_modify (hs ▸ hj)]
      by_cases he : p.1 = j
      · simp only [he, ↓reduceIte]; exact sub_mem_toSet (hR j hj) (mem_toSet_mul hY (mem_civ p.2))
      · simp only [he, ↓reduceIte, Rat.cast_zero, mul_zero, sub_zero]; exact hR j hj
    have := inv_subRow hY l _ _ hstep (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    have he : (fun j => base j - s * ((if p.1 = j then p.2 else 0 : ℚ) : ℝ) - s * (cf l j : ℝ)) =
        (fun j => base j - s * (cf (p :: l) j : ℝ)) := by
      funext j; simp only [cf, Rat.cast_add]; ring
    rw [he] at this
    simpa [subRow] using this

/-- All multipliers in `L` are finite floats. -/
def Fin' (y : FloatArray) (L : List ℕ) : Prop := ∀ i ∈ L, ∃ q, bitsToRat? (fget y i).toBits = some q

theorem inv_subRows {D : RatLP} {y : FloatArray} (hrow : ∀ i, ∀ p ∈ D.row i, p.1 < D.n) :
    ∀ (L : List ℕ) (R : Array Interval64) (base : ℕ → ℝ), Fin' y L → Inv D.n R base →
    Inv D.n (subRows D y R L) (fun j => base j - (L.map fun i => yr y i * cf (D.row i) j).sum)
  | [], R, base, _, h => by simpa [subRows] using h
  | i :: L, R, base, hy, h => by
    obtain ⟨q, hq⟩ := hy i List.mem_cons_self
    have h1 := inv_subRow (mem_pt hq) (D.row i) R base h (hrow i)
    have := inv_subRows hrow L _ _ (fun k hk => hy k (List.mem_cons_of_mem _ hk)) h1
    have he : (fun j => base j - Float.toReal (fget y i) * (cf (D.row i) j : ℝ) -
        (L.map fun i => yr y i * cf (D.row i) j).sum) =
        (fun j => base j - ((i :: L).map fun i => yr y i * cf (D.row i) j).sum) := by
      funext j; simp only [List.map_cons, List.sum_cons, yr]; ring
    rw [he] at this
    simpa [subRows] using this

theorem mem_sumYB {D : RatLP} {y : FloatArray} :
    ∀ (L : List ℕ) (T : Interval64) (t : ℝ), Fin' y L → t ∈ T.toSet →
    t + (L.map fun i => yr y i * D.b i).sum ∈ (sumYB D y T L).toSet
  | [], T, t, _, h => by simpa [sumYB] using h
  | i :: L, T, t, hy, h => by
    obtain ⟨q, hq⟩ := hy i List.mem_cons_self
    have h1 := add_mem_toSet h (mem_toSet_mul (mem_pt hq) (mem_civ (D.b i)))
    have := mem_sumYB (D := D) L _ _ (fun k hk => hy k (List.mem_cons_of_mem _ hk)) h1
    have he : t + Float.toReal (fget y i) * (D.b i : ℝ) + (L.map fun i => yr y i * D.b i).sum =
        t + ((i :: L).map fun i => yr y i * D.b i).sum := by
      simp only [List.map_cons, List.sum_cons, yr]; ring
    rw [he] at this
    simpa [sumYB] using this

/-- The point at which the reduced cost of `x_j` is evaluated: `x_j` itself in a finite box,
    the finite end for a one-sided variable, `0` for a free one. -/
noncomputable def zpt (D : RatLP) (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  if D.hasLo j then (if D.hasHi j then x j else (D.l j : ℝ))
  else (if D.hasHi j then (D.u j : ℝ) else 0)

theorem mem_zIv {D : RatLP} {x : ℕ → ℝ} (hx : D.inBox x) {j : ℕ} (hj : j < D.n) :
    zpt D x j ∈ (zIv D j).toSet := by
  unfold RatLP.inBox at hx
  have hb := hx j hj
  unfold zpt zIv
  cases hl : D.hasLo j <;> cases hh : D.hasHi j <;> simp only [hl, hh, ite_true, Bool.false_eq_true,
    ite_false] at hb ⊢
  · exact zero_mem_zI
  · exact rat_mem _
  · exact rat_mem _
  · exact mem_boxIv (hb.1 trivial) (hb.2 trivial)

/-- With the sign condition, `rⱼ xⱼ ≤ rⱼ zⱼ` on the box. -/
theorem term_le {D : RatLP} {R : Array Interval64} {r : ℝ} {x : ℕ → ℝ} (hx : D.inBox x) {j : ℕ}
    (hj : j < D.n) (hr : r ∈ (R.getD j zI).toSet) (hc : colOk D R j = true) :
    r * x j ≤ r * zpt D x j := by
  unfold RatLP.inBox at hx
  have hb := hx j hj
  unfold zpt
  unfold colOk at hc
  cases hl : D.hasLo j <;> cases hh : D.hasHi j <;> simp only [hl, hh, ite_true, Bool.false_eq_true,
    ite_false, Bool.and_eq_true] at hb hc ⊢
  · have h1 := le_of_mem_hiLe hr hc.1
    have h2 := ge_of_mem_loGe hr hc.2
    simp only [Rat.cast_zero] at h1 h2
    have : r = 0 := le_antisymm h1 h2
    simp [this]
  · have h2 := ge_of_mem_loGe hr hc
    simp only [Rat.cast_zero] at h2
    exact mul_le_mul_of_nonneg_left (hb.2 trivial) h2
  · have h1 := le_of_mem_hiLe hr hc
    simp only [Rat.cast_zero] at h1
    exact mul_le_mul_of_nonpos_left (hb.1 trivial) h1
  · exact le_rfl

theorem mem_sumRX {D : RatLP} {R : Array Interval64} {r z : ℕ → ℝ} (hR : Inv D.n R r)
    (hz : ∀ j < D.n, z j ∈ (zIv D j).toSet) :
    ∀ (L : List ℕ) (T : Interval64) (t : ℝ), (∀ j ∈ L, j < D.n) → t ∈ T.toSet →
    t + (L.map fun j => r j * z j).sum ∈ (sumRX D R T L).toSet
  | [], T, t, _, h => by simpa [sumRX] using h
  | j :: L, T, t, hL, h => by
    have hj := hL j List.mem_cons_self
    have h1 := add_mem_toSet h (mem_toSet_mul (hR.2 j hj) (hz j hj))
    have := mem_sumRX hR hz L _ _ (fun k hk => hL k (List.mem_cons_of_mem _ hk)) h1
    have he : t + r j * z j + (L.map fun j => r j * z j).sum =
        t + ((j :: L).map fun j => r j * z j).sum := by
      simp only [List.map_cons, List.sum_cons]; ring
    rw [he] at this
    simpa [sumRX] using this

theorem getD_false_of_all {A : Array Bool} (h : A.all (! ·) = true) (j : ℕ) : A.getD j false = false := by
  rw [Array.all_eq_true] at h
  rw [Array.getD_eq_getD_getElem?]
  by_cases hj : j < A.size
  · rw [Array.getElem?_eq_getElem hj, Option.getD_some]
    simpa using h j hj
  · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hj)]; rfl

theorem colOk_of_colsOk {D : RatLP} {y : FloatArray} (h : colsOk D y = true) (j : ℕ) (hj : j < D.n) :
    colOk D (resid D y) j = true := by
  unfold colsOk at h
  simp only [Bool.or_eq_true, List.all_eq_true, List.mem_range] at h
  rcases h with h | h
  · simp only [allBounded, Bool.and_eq_true] at h
    have h1 : D.hasLo j = true := by simp [RatLP.hasLo, getD_false_of_all h.1 j]
    have h2 : D.hasHi j = true := by simp [RatLP.hasHi, getD_false_of_all h.2 j]
    simp [colOk, h1, h2]
  · exact h j hj

/-! ## Soundness -/

theorem rows_lt {D : RatLP} (h : idxOk D = true) : ∀ i, ∀ p ∈ D.row i, p.1 < D.n := by
  intro i p hp
  simp only [idxOk, Bool.and_eq_true, Array.all_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  unfold RatLP.row at hp
  rw [Array.getD_eq_getD_getElem?] at hp
  by_cases hi : i < D.rows.size
  · rw [Array.getElem?_eq_getElem hi, Option.getD_some] at hp
    exact h.1 i hi p hp
  · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hi)] at hp
    simp at hp

theorem obj_lt {D : RatLP} (h : idxOk D = true) : ∀ p ∈ D.obj, p.1 < D.n := by
  simp only [idxOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- The real value enclosed by `bound D y`, and `c·x ≤` it. -/
theorem objVal_le_mem {D : RatLP} {y : FloatArray} (hi : idxOk D = true) (hy : yOk D y = true)
    (hc : colsOk D y = true) {x : ℕ → ℝ} (hb : D.inBox x) (hf : D.feasible x) :
    ∃ τ, τ ∈ (bound D y).toSet ∧ D.objVal x ≤ τ := by
  have hrow := rows_lt hi
  have hobj := obj_lt hi
  unfold RatLP.feasible at hf
  simp only [yOk, List.all_eq_true, List.mem_range] at hy
  have hfin : Fin' y (List.range D.m) := by
    intro i hi'
    have := hy i (List.mem_range.1 hi')
    unfold yOk1 at this
    split at this
    · exact ⟨_, by assumption⟩
    · exact absurd this (by simp)
  -- reduced costs
  let r : ℕ → ℝ := fun j => (cf D.obj j : ℝ) -
    ((List.range D.m).map fun i => yr y i * cf (D.row i) j).sum
  have hR0 := inv_addObj D.obj _ _ (inv_replicate D.n) hobj
  have hR := inv_subRows hrow (List.range D.m) _ _ hfin hR0
  have hR' : Inv D.n (resid D y) r := by
    have e : (fun j => (fun j => (0 : ℝ) + (cf D.obj j : ℝ)) j -
        ((List.range D.m).map fun i => yr y i * cf (D.row i) j).sum) = r := by
      funext j; simp [r]
    rw [e] at hR; exact hR
  have hT1 := mem_sumYB (D := D) (List.range D.m) zI 0 hfin zero_mem_zI
  have hT := mem_sumRX hR' (fun j hj => mem_zIv hb hj) (List.range D.n) _ _
    (fun j hj => List.mem_range.1 hj) hT1
  refine ⟨_, hT, ?_⟩
  rw [list_sum_range, list_sum_range, zero_add]
  -- the identity c·x = Σ yᵢ (A x)ᵢ + Σ rⱼ xⱼ
  have hlin : ∀ i, lin (D.row i) x = ∑ j ∈ range D.n, (cf (D.row i) j : ℝ) * x j :=
    fun i => lin_eq_sum x _ (hrow i)
  have hid : D.objVal x = (∑ i ∈ range D.m, yr y i * lin (D.row i) x) +
      ∑ j ∈ range D.n, r j * x j := by
    simp only [RatLP.objVal, lin_eq_sum x _ hobj, hlin, r, list_sum_range, sub_mul, sum_sub_distrib,
      sum_mul, mul_sum]
    rw [sum_comm (s := range D.m)]
    simp only [mul_assoc]; ring
  rw [hid]
  refine add_le_add (Finset.sum_le_sum fun i hi' => ?_)
    (Finset.sum_le_sum fun j hj => term_le hb (mem_range.1 hj) (hR'.2 j (mem_range.1 hj))
      (colOk_of_colsOk hc j (mem_range.1 hj)))
  have hyi := hy i (mem_range.1 hi')
  have hfi := hf i (mem_range.1 hi')
  unfold yOk1 at hyi
  split at hyi
  · rename_i q hq
    unfold yr; rw [toReal_of_bitsToRat? hq]
    by_cases he : D.eq i = true
    · simp only [he, ↓reduceIte] at hfi; exact le_of_eq (by rw [hfi])
    · simp only [he, ↓reduceIte, Bool.false_eq_true] at hfi
      have : (0 : ℚ) ≤ q := by simpa [he] using hyi
      exact mul_le_mul_of_nonneg_left hfi (Rat.cast_nonneg.2 this)
  · exact absurd hyi (by simp)

/-- **Upper bound**: `check D y v` gives `c·x ≤ v` for every feasible `x` in the box. -/
theorem le_of_check {D : RatLP} {y : FloatArray} {v : ℚ} (h : check D y v = true)
    {x : ℕ → ℝ} (hb : D.inBox x) (hf : D.feasible x) : D.objVal x ≤ v := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨τ, hτ, hle⟩ := objVal_le_mem h.1.1.1 h.1.1.2 h.1.2 hb hf
  exact hle.trans (le_of_mem_hiLe hτ h.2)

theorem lt_of_mem_hiLt {X : Interval64} {x : ℝ} {q : ℚ} (hx : x ∈ X.toSet)
    (h : hiLt X q = true) : x < (q : ℝ) := by
  unfold hiLt at h
  split at h
  · rename_i hq e
    have h2 := hx.2
    rw [bitsToEVal_rat_of_bitsToRat? e] at h2
    exact lt_of_le_of_lt h2 (by exact_mod_cast (of_decide_eq_true h))
  · exact absurd h (by simp)

/-- **Strict upper bound**: `checkLt D y v` gives `c·x < v`. -/
theorem lt_of_checkLt {D : RatLP} {y : FloatArray} {v : ℚ} (h : checkLt D y v = true)
    {x : ℕ → ℝ} (hb : D.inBox x) (hf : D.feasible x) : D.objVal x < v := by
  simp only [checkLt, Bool.and_eq_true] at h
  obtain ⟨τ, hτ, hle⟩ := objVal_le_mem h.1.1.1 h.1.1.2 h.1.2 hb hf
  exact hle.trans_lt (lt_of_mem_hiLt hτ h.2)

/-- **Lower bound**: `checkGe D y v` gives `v ≤ c·x`. -/
theorem ge_of_checkGe {D : RatLP} {y : FloatArray} {v : ℚ} (h : checkGe D y v = true)
    {x : ℕ → ℝ} (hb : D.inBox x) (hf : D.feasible x) : (v : ℝ) ≤ D.objVal x := by
  have := le_of_check (D := D.negObj) h (x := x) (by unfold RatLP.inBox at hb ⊢; exact hb)
    (by unfold RatLP.feasible at hf ⊢; exact hf)
  simp only [RatLP.objVal, RatLP.negObj, lin_neg, Rat.cast_neg] at this
  simpa [RatLP.objVal] using this

/-- **Infeasibility**: `checkInf D y` shows no point of the box satisfies all rows. -/
theorem infeasible_of_checkInf {D : RatLP} {y : FloatArray} (h : checkInf D y = true)
    {x : ℕ → ℝ} (hb : D.inBox x) : ¬ D.feasible x := by
  intro hf
  have := lt_of_checkLt (D := D.zeroObj) h (x := x) (by unfold RatLP.inBox at hb ⊢; exact hb)
    (by unfold RatLP.feasible at hf ⊢; exact hf)
  simp [RatLP.objVal, RatLP.zeroObj, lin] at this

/-- Infeasibility, stated without the box hypothesis inside. -/
theorem not_exists_of_checkInf {D : RatLP} {y : FloatArray} (h : checkInf D y = true) :
    ¬ ∃ x, D.inBox x ∧ D.feasible x := fun ⟨_, hb, hf⟩ => infeasible_of_checkInf h hb hf

end RealFP.LP.F
