/-
Soundness of the interval LP certificates (`RealFPIntLP`, `docs/LP.md` "Interval data"):
one binary64 Farkas vector proves that *every* real LP whose coefficients and right sides lie
in the given rational intervals is infeasible on the box. Standard axioms only; applications
close the Boolean check by `native_decide` (`RealFPMathlib/Examples/LPKepler.lean`).

Real data is positional: `a i k` is the real coefficient of the `k`-th entry `(j, aLo, aHi)` of
row `i` (it multiplies `x j`), `b i` the real right side of row `i`.
-/
import RealFPIntLP
import RealFPMathlib.LP.Float

namespace RealFP.LP.F

open Interval64 (fget)
open Interval64.Spec Interval64Proofs.Value
open Finset

/-! ## Real semantics -/

/-- `Σₖ f k · x (jₖ)` for the entries `(jₖ, _, _)` of a row and real coefficients `f k`. -/
noncomputable def linA : List (ℕ × ℚ × ℚ) → (ℕ → ℝ) → (ℕ → ℝ) → ℝ
  | [], _, _ => 0
  | p :: l, f, x => f 0 * x p.1 + linA l (fun k => f (k + 1)) x

/-- The real coefficients `f k` lie in the intervals `[aLo, aHi]` of the row's entries. -/
def EnclRow : List (ℕ × ℚ × ℚ) → (ℕ → ℝ) → Prop
  | [], _ => True
  | p :: l, f => ((p.2.1 : ℝ) ≤ f 0 ∧ f 0 ≤ (p.2.2 : ℝ)) ∧ EnclRow l (fun k => f (k + 1))

namespace IntLP

/-- The real LP `(a, b)` is enclosed by `D`: for each row `i < m`, every coefficient `a i k`
    lies in the interval of the `k`-th entry and `bLo i ≤ b i ≤ bHi i`. -/
def Encl (D : IntLP) (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ) : Prop :=
  ∀ i < D.m, EnclRow (D.row i) (a i) ∧ (D.bLo i : ℝ) ≤ b i ∧ b i ≤ (D.bHi i : ℝ)

/-- `x` lies in the (finite, outer) box. -/
@[irreducible] def inBox (D : IntLP) (x : ℕ → ℝ) : Prop :=
  ∀ j < D.n, (D.l j : ℝ) ≤ x j ∧ x j ≤ (D.u j : ℝ)

/-- `x` satisfies every row of the real LP `(a, b)`. -/
@[irreducible] def feasibleWith (D : IntLP) (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ) (x : ℕ → ℝ) : Prop :=
  ∀ i < D.m, if D.eq i then linA (D.row i) (a i) x = b i else linA (D.row i) (a i) x ≤ b i

/-- The lower ends of the coefficient intervals (a real LP that `D` encloses when every
    interval is nonempty; for a point-data `IntLP` it is the data itself). -/
noncomputable def aLo (D : IntLP) (i k : ℕ) : ℝ := (((D.row i).getD k (0, 0, 0)).2.1 : ℝ)

/-- The lower ends of the right-hand side intervals. -/
noncomputable def bLoR (D : IntLP) (i : ℕ) : ℝ := (D.bLo i : ℝ)

end IntLP

/-- Coefficient of `x_j` in a row with real coefficients `f` (duplicates add up). -/
noncomputable def cfA : List (ℕ × ℚ × ℚ) → (ℕ → ℝ) → ℕ → ℝ
  | [], _, _ => 0
  | p :: l, f, j => (if p.1 = j then f 0 else 0) + cfA l (fun k => f (k + 1)) j

theorem linA_eq_sum {n : ℕ} (x : ℕ → ℝ) :
    ∀ (l : List (ℕ × ℚ × ℚ)) (f : ℕ → ℝ), (∀ p ∈ l, p.1 < n) →
      linA l f x = ∑ j ∈ range n, cfA l f j * x j
  | [], _, _ => by simp [linA, cfA]
  | p :: l, f, hl => by
    rw [linA, linA_eq_sum x l _ (fun q hq => hl q (List.mem_cons_of_mem _ hq))]
    simp only [cfA, add_mul, sum_add_distrib]
    congr 1
    have : ∀ j, (if p.1 = j then f 0 else 0) * x j = if p.1 = j then f 0 * x j else 0 := by
      intro j; split_ifs <;> simp
    simp only [this, sum_ite_eq, mem_range, hl p List.mem_cons_self, ite_true]

/-! ## Interval facts -/

theorem mem_ivQ {lo hi : ℚ} {x : ℝ} (h1 : (lo : ℝ) ≤ x) (h2 : x ≤ (hi : ℝ)) :
    x ∈ (ivQ lo hi).toSet := by
  obtain ⟨⟨hl, hl'⟩, -⟩ := mem_toSet_iff_toE.1 (ratCoe_mem lo)
  obtain ⟨-, ⟨hh, hh'⟩⟩ := mem_toSet_iff_toE.1 (ratCoe_mem hi)
  exact mem_toSet_of_toE (I := ivQ lo hi) hl hh
    (hl'.trans (EReal.coe_le_coe_iff.2 h1)) ((EReal.coe_le_coe_iff.2 h2).trans hh')

theorem mem_civ2 {lo hi : ℚ} {x : ℝ} (h1 : (lo : ℝ) ≤ x) (h2 : x ≤ (hi : ℝ)) :
    x ∈ (civ2 lo hi).toSet := by
  unfold civ2
  by_cases h : (lo == hi) = true
  · simp only [h, ↓reduceIte]
    have e := beq_iff_eq.1 h
    subst e
    have : x = (lo : ℝ) := le_antisymm h2 h1
    rw [this]; exact mem_civ lo
  · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact mem_ivQ h1 h2

/-! ## Array invariants -/

namespace IntLP

theorem inv_subRow {n : ℕ} {Y : Interval64} {s : ℝ} (hY : s ∈ Y.toSet) :
    ∀ (l : List (ℕ × ℚ × ℚ)) (f : ℕ → ℝ) (R : Array Interval64) (base : ℕ → ℝ),
    EnclRow l f → Inv n R base → (∀ p ∈ l, p.1 < n) →
    Inv n (subRow Y R l) (fun j => base j - s * cfA l f j)
  | [], _, R, base, _, h, _ => by simpa [subRow, cfA] using h
  | p :: l, f, R, base, ⟨⟨hf1, hf2⟩, hfl⟩, ⟨hs, hR⟩, hl => by
    have hstep : Inv n (R.modify p.1 (· - Y * civ2 p.2.1 p.2.2))
        (fun j => base j - s * (if p.1 = j then f 0 else 0)) := by
      refine ⟨by simp [hs], fun j hj => ?_⟩
      rw [getD_modify (hs ▸ hj)]
      by_cases he : p.1 = j
      · simp only [he, ↓reduceIte]
        exact sub_mem_toSet (hR j hj) (mem_toSet_mul hY (mem_civ2 hf1 hf2))
      · simp only [he, ↓reduceIte, mul_zero, sub_zero]; exact hR j hj
    have := inv_subRow hY l _ _ _ hfl hstep (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    have he : (fun j => base j - s * (if p.1 = j then f 0 else 0) -
        s * cfA l (fun k => f (k + 1)) j) = (fun j => base j - s * cfA (p :: l) f j) := by
      funext j; simp only [cfA]; ring
    rw [he] at this
    simpa [subRow] using this

/-- All multipliers in `L` are finite floats. -/
theorem inv_subRows {D : IntLP} {y : FloatArray} {a : ℕ → ℕ → ℝ}
    (hrow : ∀ i, ∀ p ∈ D.row i, p.1 < D.n) (henc : ∀ i ∈ (List.range D.m), EnclRow (D.row i) (a i)) :
    ∀ (L : List ℕ) (R : Array Interval64) (base : ℕ → ℝ), (∀ i ∈ L, i ∈ List.range D.m) →
    Fin' y L → Inv D.n R base →
    Inv D.n (subRows D y R L) (fun j => base j - (L.map fun i => yr y i * cfA (D.row i) (a i) j).sum)
  | [], R, base, _, _, h => by simpa [subRows] using h
  | i :: L, R, base, hL, hy, h => by
    obtain ⟨q, hq⟩ := hy i List.mem_cons_self
    have h1 := inv_subRow (mem_pt hq) (D.row i) (a i) R base
      (henc i (hL i List.mem_cons_self)) h (hrow i)
    have := inv_subRows hrow henc L _ _ (fun k hk => hL k (List.mem_cons_of_mem _ hk))
      (fun k hk => hy k (List.mem_cons_of_mem _ hk)) h1
    have he : (fun j => base j - Float.toReal (fget y i) * cfA (D.row i) (a i) j -
        (L.map fun i => yr y i * cfA (D.row i) (a i) j).sum) =
        (fun j => base j - ((i :: L).map fun i => yr y i * cfA (D.row i) (a i) j).sum) := by
      funext j; simp only [List.map_cons, List.sum_cons, yr]; ring
    rw [he] at this
    simpa [subRows] using this

theorem mem_sumYB {D : IntLP} {y : FloatArray} {b : ℕ → ℝ}
    (hb : ∀ i ∈ List.range D.m, (D.bLo i : ℝ) ≤ b i ∧ b i ≤ (D.bHi i : ℝ)) :
    ∀ (L : List ℕ) (T : Interval64) (t : ℝ), (∀ i ∈ L, i ∈ List.range D.m) → Fin' y L →
    t ∈ T.toSet → t + (L.map fun i => yr y i * b i).sum ∈ (sumYB D y T L).toSet
  | [], T, t, _, _, h => by simpa [sumYB] using h
  | i :: L, T, t, hL, hy, h => by
    obtain ⟨q, hq⟩ := hy i List.mem_cons_self
    have hbi := hb i (hL i List.mem_cons_self)
    have h1 := add_mem_toSet h (mem_toSet_mul (mem_pt hq) (mem_civ2 hbi.1 hbi.2))
    have := mem_sumYB hb L _ _ (fun k hk => hL k (List.mem_cons_of_mem _ hk))
      (fun k hk => hy k (List.mem_cons_of_mem _ hk)) h1
    have he : t + Float.toReal (fget y i) * b i + (L.map fun i => yr y i * b i).sum =
        t + ((i :: L).map fun i => yr y i * b i).sum := by
      simp only [List.map_cons, List.sum_cons, yr]; ring
    rw [he] at this
    simpa [sumYB] using this

theorem mem_sumRX {D : IntLP} {R : Array Interval64} {r x : ℕ → ℝ} (hR : Inv D.n R r)
    (hx : D.inBox x) :
    ∀ (L : List ℕ) (T : Interval64) (t : ℝ), (∀ j ∈ L, j < D.n) → t ∈ T.toSet →
    t + (L.map fun j => r j * x j).sum ∈ (sumRX D R T L).toSet
  | [], T, t, _, h => by simpa [sumRX] using h
  | j :: L, T, t, hL, h => by
    have hj := hL j List.mem_cons_self
    have hxj : x j ∈ (ivQ (D.l j) (D.u j)).toSet := by
      unfold inBox at hx; exact mem_ivQ (hx j hj).1 (hx j hj).2
    have h1 := add_mem_toSet h (mem_toSet_mul (hR.2 j hj) hxj)
    have := mem_sumRX hR hx L _ _ (fun k hk => hL k (List.mem_cons_of_mem _ hk)) h1
    have he : t + r j * x j + (L.map fun j => r j * x j).sum =
        t + ((j :: L).map fun j => r j * x j).sum := by
      simp only [List.map_cons, List.sum_cons]; ring
    rw [he] at this
    simpa [sumRX] using this

theorem rows_lt {D : IntLP} (h : idxOk D = true) : ∀ i, ∀ p ∈ D.row i, p.1 < D.n := by
  intro i p hp
  simp only [idxOk, Array.all_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  unfold IntLP.row at hp
  rw [Array.getD_eq_getD_getElem?] at hp
  by_cases hi : i < D.rows.size
  · rw [Array.getElem?_eq_getElem hi, Option.getD_some] at hp
    exact h i hi p hp
  · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hi)] at hp
    simp at hp

/-! ## Soundness -/

/-- For an enclosed real LP and a feasible point of the box, `0` is at most a real number
    enclosed by `bound D y`. -/
theorem zero_le_mem {D : IntLP} {y : FloatArray} (hi : idxOk D = true) (hy : yOk D y = true)
    {a : ℕ → ℕ → ℝ} {b : ℕ → ℝ} (henc : D.Encl a b) {x : ℕ → ℝ} (hbx : D.inBox x)
    (hf : D.feasibleWith a b x) : ∃ τ, τ ∈ (bound D y).toSet ∧ (0 : ℝ) ≤ τ := by
  have hrow := rows_lt hi
  unfold feasibleWith at hf
  simp only [yOk, List.all_eq_true, List.mem_range] at hy
  have hfin : Fin' y (List.range D.m) := by
    intro i hi'
    have := hy i (List.mem_range.1 hi')
    unfold yOk1 at this
    split at this
    · exact ⟨_, by assumption⟩
    · exact absurd this (by simp)
  let r : ℕ → ℝ := fun j => - ((List.range D.m).map fun i => yr y i * cfA (D.row i) (a i) j).sum
  have hR := inv_subRows (a := a) hrow (fun i hi' => (henc i (List.mem_range.1 hi')).1)
    (List.range D.m) _ _ (fun i h => h) hfin (inv_replicate D.n)
  have hR' : Inv D.n (resid D y) r := by
    have e : (fun j => (fun _ => (0 : ℝ)) j -
        ((List.range D.m).map fun i => yr y i * cfA (D.row i) (a i) j).sum) = r := by
      funext j; simp [r]
    rw [e] at hR; exact hR
  have hT1 := mem_sumYB (D := D) (y := y) (b := b)
    (fun i hi' => (henc i (List.mem_range.1 hi')).2) (List.range D.m) zI 0 (fun i h => h) hfin
    zero_mem_zI
  have hT := mem_sumRX hR' hbx (List.range D.n) _ _ (fun j hj => List.mem_range.1 hj) hT1
  refine ⟨_, hT, ?_⟩
  rw [list_sum_range, list_sum_range, zero_add]
  have hlin : ∀ i, linA (D.row i) (a i) x = ∑ j ∈ range D.n, cfA (D.row i) (a i) j * x j :=
    fun i => linA_eq_sum x _ _ (hrow i)
  -- 0 = Σᵢ yᵢ (aᵢ·x) + Σⱼ rⱼ xⱼ
  have hid : (0 : ℝ) = (∑ i ∈ range D.m, yr y i * linA (D.row i) (a i) x) +
      ∑ j ∈ range D.n, r j * x j := by
    simp only [hlin, r, list_sum_range, neg_mul, sum_neg_distrib, sum_mul, mul_sum]
    rw [sum_comm (s := range D.m)]
    simp only [mul_assoc]; ring
  rw [hid]
  apply add_le_add_left
  apply Finset.sum_le_sum
  intro i hi'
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

/-- **Infeasibility of every enclosed real LP**: `checkInf D y` shows that for all real
    coefficients `a` and right sides `b` in the intervals of `D`, no point of the box satisfies
    the rows. -/
theorem infeasible_of_checkInf {D : IntLP} {y : FloatArray} (h : checkInf D y = true)
    {a : ℕ → ℕ → ℝ} {b : ℕ → ℝ} (henc : D.Encl a b) {x : ℕ → ℝ} (hbx : D.inBox x) :
    ¬ D.feasibleWith a b x := by
  intro hf
  simp only [checkInf, Bool.and_eq_true] at h
  obtain ⟨τ, hτ, hle⟩ := zero_le_mem h.1.1 h.1.2 henc hbx hf
  have := lt_of_mem_hiLt hτ h.2
  simp only [Rat.cast_zero] at this
  exact absurd hle (not_le.2 this)

/-- **Interval infeasibility** in the form of the goal `realfp_lp` proves. -/
theorem not_exists_of_checkInf {D : IntLP} {y : FloatArray} (h : checkInf D y = true) :
    ∀ (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ), D.Encl a b → ¬ ∃ x, D.inBox x ∧ D.feasibleWith a b x :=
  fun _ _ henc ⟨_, hbx, hf⟩ => infeasible_of_checkInf h henc hbx hf

end IntLP

end RealFP.LP.F
