/-
Soundness of `realfp_lp`'s float mode on hypothesis-style goals (`docs/LP.md`): the reified
rows become a `RatLP` (`RealFP.LP.F.ofRows`, box from the single-variable rows) and the
Neumaier–Shcherbina check `checkLF` gives the goal. Standard axioms only.
-/
import RealFPMathlib.LP.Float
import RealFPMathlib.LP.Basic

namespace RealFP.LP.F

open RealFP.LP

/-! ### Sparse rows -/

theorem lin_sparse (x : ℕ → ℝ) :
    ∀ (l : List ℚ) (k : ℕ), lin (sparse l k) x = veval l (fun i => x (i + k))
  | [], k => by simp [sparse, lin]
  | a :: l, k => by
    have ih := lin_sparse x l (k + 1)
    have e : (fun i => x (i + 1 + k)) = (fun i => x (i + (k + 1))) := by
      funext i; congr 1; omega
    by_cases ha : a = 0
    · simp only [sparse, ha, ite_true, ih, veval, Rat.cast_zero, zero_mul, zero_add, e]
    · simp only [sparse, ha, ite_false, lin_cons, ih, veval, Nat.zero_add, e]

theorem lin_sparse0 (x : ℕ → ℝ) (l : List ℚ) : lin (sparse l 0) x = veval l x := by
  simp [lin_sparse]

theorem sparse_ne_zero : ∀ (l : List ℚ) (k : ℕ), ∀ p ∈ sparse l k, p.2 ≠ 0
  | [], _ => by simp [sparse]
  | a :: l, k => by
    intro p hp
    by_cases ha : a = 0
    · simp only [sparse, ha, ite_true] at hp; exact sparse_ne_zero l (k + 1) p hp
    · simp only [sparse, ha, ite_false, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ha
      · exact sparse_ne_zero l (k + 1) p hp

/-- A row's value through its sparse form. -/
theorem row_le (r : Row) (x : ℕ → ℝ) (h : r.holds x) : lin (sparse r.coef 0) x ≤ r.rhs := by
  rw [lin_sparse0]; unfold Row.holds at h
  rcases hk : r.kind with _ | _ | _ <;> rw [hk] at h
  · exact h
  · exact h.le
  · exact h.le

/-! ### The box -/

/-- `lo`/`hi` (size `n`) are valid bounds at `x`. -/
def BoxInv (n : ℕ) (x : ℕ → ℝ) (p : Array (Option ℚ) × Array (Option ℚ)) : Prop :=
  p.1.size = n ∧ p.2.size = n ∧
  (∀ j (l : ℚ), p.1[j]? = some (some l) → (l : ℝ) ≤ x j) ∧ (∀ j (u : ℚ), p.2[j]? = some (some u) → x j ≤ u)

theorem lift_ok {x : ℝ} {q : ℚ} {o : Option ℚ} (hc : (q : ℝ) ≤ x)
    (ho : ∀ l, o = some l → (l : ℝ) ≤ x) : ∀ l, lift q o = some l → (l : ℝ) ≤ x := by
  intro l hl
  cases o with
  | none => simp [lift] at hl; subst hl; exact hc
  | some l0 =>
    simp [lift] at hl; subst hl
    rw [Rat.cast_max]; exact max_le (ho l0 rfl) hc

theorem drop_ok {x : ℝ} {q : ℚ} {o : Option ℚ} (hc : x ≤ (q : ℝ))
    (ho : ∀ u, o = some u → x ≤ (u : ℝ)) : ∀ u, drop q o = some u → x ≤ (u : ℝ) := by
  intro u hu
  cases o with
  | none => simp [drop] at hu; subst hu; exact hc
  | some u0 =>
    simp [drop] at hu; subst hu
    rw [Rat.cast_min]; exact le_min (ho u0 rfl) hc

theorem modify_lo {A : Array (Option ℚ)} {x : ℕ → ℝ} {j : ℕ} {q : ℚ}
    (hA : ∀ i (l : ℚ), A[i]? = some (some l) → (l : ℝ) ≤ x i) (hq : (q : ℝ) ≤ x j) :
    ∀ i (l : ℚ), (A.modify j (lift q))[i]? = some (some l) → (l : ℝ) ≤ x i := by
  intro i l h
  rw [Array.getElem?_modify] at h
  split at h
  · rename_i hji; subst hji
    cases hAj : A[j]? with
    | none => rw [hAj] at h; simp at h
    | some o =>
      rw [hAj] at h; simp only [Option.map_some, Option.some.injEq] at h
      exact lift_ok hq (fun l' hl' => hA j l' (by rw [hAj, hl'])) l h
  · exact hA i l h

theorem modify_hi {A : Array (Option ℚ)} {x : ℕ → ℝ} {j : ℕ} {q : ℚ}
    (hA : ∀ i (u : ℚ), A[i]? = some (some u) → x i ≤ (u : ℝ)) (hq : x j ≤ (q : ℝ)) :
    ∀ i (u : ℚ), (A.modify j (drop q))[i]? = some (some u) → x i ≤ (u : ℝ) := by
  intro i u h
  rw [Array.getElem?_modify] at h
  split at h
  · rename_i hji; subst hji
    cases hAj : A[j]? with
    | none => rw [hAj] at h; simp at h
    | some o =>
      rw [hAj] at h; simp only [Option.map_some, Option.some.injEq] at h
      exact drop_ok hq (fun u' hu' => hA j u' (by rw [hAj, hu'])) u h
  · exact hA i u h

theorem boxStep_inv {n : ℕ} {x : ℕ → ℝ} {p : Array (Option ℚ) × Array (Option ℚ)} {r : Row}
    (hp : BoxInv n x p) (hr : r.holds x) : BoxInv n x (boxStep p r) := by
  obtain ⟨h1, h2, hl, hu⟩ := hp
  unfold boxStep
  split
  · rename_i j a hs
    have ha : a ≠ 0 := sparse_ne_zero r.coef 0 (j, a) (by rw [hs]; exact List.mem_singleton_self _)
    have hv : veval r.coef x = (a : ℝ) * x j := by
      rw [← lin_sparse0, hs]; simp [lin]
    have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    unfold Row.holds at hr
    rw [hv] at hr
    split
    · rename_i hk
      rw [hk] at hr
      have hx : x j = ((r.rhs / a : ℚ) : ℝ) := by
        rw [Rat.cast_div, eq_div_iff ha', mul_comm]; exact hr
      exact ⟨by simp [h1], by simp [h2], modify_lo hl hx.ge, modify_hi hu hx.le⟩
    · rename_i hk
      have hle : (a : ℝ) * x j ≤ r.rhs := by
        rcases hk' : r.kind with _ | _ | _ <;> rw [hk'] at hr
        · exact hr
        · exact hr.le
        · exact absurd hk' hk
      split
      · rename_i hpos
        have hpos' : (0 : ℝ) < a := by exact_mod_cast hpos
        have : x j ≤ ((r.rhs / a : ℚ) : ℝ) := by
          rw [Rat.cast_div, le_div_iff₀ hpos', mul_comm]; exact hle
        exact ⟨h1, by simp [h2], hl, modify_hi hu this⟩
      · rename_i hpos
        have hneg' : (a : ℝ) < 0 := by
          have : a < 0 := lt_of_le_of_ne (not_lt.1 hpos) ha
          exact_mod_cast this
        have : ((r.rhs / a : ℚ) : ℝ) ≤ x j := by
          rw [Rat.cast_div, div_le_iff_of_neg hneg', mul_comm]; exact hle
        exact ⟨by simp [h1], h2, modify_lo hl this, hu⟩
  · exact ⟨h1, h2, hl, hu⟩

theorem boxOf_inv {n : ℕ} {x : ℕ → ℝ} :
    ∀ (rows : List Row) (p : Array (Option ℚ) × Array (Option ℚ)), BoxInv n x p →
    (∀ r ∈ rows, r.holds x) → BoxInv n x (rows.foldl boxStep p)
  | [], _, hp, _ => hp
  | r :: rows, _, hp, hr =>
    boxOf_inv rows _ (boxStep_inv hp (hr r List.mem_cons_self))
      (fun r' h => hr r' (List.mem_cons_of_mem _ h))

theorem boxInv_init (n : ℕ) (x : ℕ → ℝ) :
    BoxInv n x (Array.replicate n none, Array.replicate n none) := by
  refine ⟨by simp, by simp, ?_, ?_⟩ <;> intro j l h <;>
    simp [Array.getElem?_replicate] at h

theorem inBox_ofRows {n : ℕ} {rows : List Row} {g : Row} {x : ℕ → ℝ} (hb : boxOk n rows = true)
    (hr : ∀ r ∈ rows, r.holds x) : (ofRows n rows g).inBox x := by
  have hinv : BoxInv n x (boxOf n rows) := boxOf_inv rows _ (boxInv_init n x) hr
  obtain ⟨h1, h2, hl, hu⟩ := hinv
  simp only [boxOk, Bool.and_eq_true, Array.all_eq_true] at hb
  unfold RatLP.inBox
  intro j hj
  simp only [ofRows] at hj ⊢
  have hj1 : j < (boxOf n rows).1.size := by omega
  have hj2 : j < (boxOf n rows).2.size := by omega
  obtain ⟨l, hl'⟩ := Option.isSome_iff_exists.1 (hb.1 j hj1)
  obtain ⟨u, hu'⟩ := Option.isSome_iff_exists.1 (hb.2 j hj2)
  simp only [RatLP.l, RatLP.u, Array.getD_eq_getD_getElem?, Array.getElem?_map,
    Array.getElem?_eq_getElem hj1, Array.getElem?_eq_getElem hj2, Option.map_some,
    Option.getD_some, hl', hu', Option.getD_some]
  refine ⟨hl j l ?_, hu j u ?_⟩
  · rw [Array.getElem?_eq_getElem hj1, hl']
  · rw [Array.getElem?_eq_getElem hj2, hu']

theorem feasible_ofRows {n : ℕ} {rows : List Row} {g : Row} {x : ℕ → ℝ}
    (hr : ∀ r ∈ rows, r.holds x) : (ofRows n rows g).feasible x := by
  unfold RatLP.feasible
  intro i hi
  simp only [RatLP.m, ofRows, List.size_toArray, List.length_map] at hi
  have hmem := hr (rows[i]) (List.getElem_mem hi)
  simp only [RatLP.eq, RatLP.row, RatLP.b, ofRows, Array.getD_eq_getD_getElem?,
    List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
    Option.getD_some]
  split
  · rename_i he
    rw [lin_sparse0]; unfold Row.holds at hmem
    have : rows[i].kind = .eq := by simpa using he
    rw [this] at hmem; exact hmem
  · exact row_le _ x hmem

/-! ### Soundness -/

theorem holds_of_checkRowsF {n : ℕ} {rows : List Row} {g : Row} {y : FloatArray}
    (h : checkRowsF n rows g y = true) {x : ℕ → ℝ} (hr : ∀ r ∈ rows, r.holds x) : g.holds x := by
  simp only [checkRowsF, Bool.and_eq_true] at h
  have hb := inBox_ofRows (g := g) h.1 hr
  have hf := feasible_ofRows (n := n) (g := g) hr
  unfold Row.holds
  have hobj : (ofRows n rows g).objVal x = veval g.coef x := by
    unfold RatLP.objVal; simp only [ofRows]; exact lin_sparse0 x g.coef
  have h2 := h.2
  rcases hk : g.kind with _ | _ | _ <;> rw [hk] at h2 <;> simp only at h2
  · rw [← hobj]; exact le_of_check h2 hb hf
  · rw [← hobj]; exact lt_of_checkLt h2 hb hf
  · exact absurd h2 (by simp)

theorem false_of_checkRowsInf {n : ℕ} {rows : List Row} {y : FloatArray}
    (h : checkRowsInf n rows y = true) {x : ℕ → ℝ} (hr : ∀ r ∈ rows, r.holds x) : False := by
  simp only [checkRowsInf, Bool.and_eq_true] at h
  exact infeasible_of_checkInf h.2 (inBox_ofRows (g := ⟨[], 0, .le⟩) h.1 hr)
    (feasible_ofRows (n := n) (g := ⟨[], 0, .le⟩) hr)

theorem rows_holds {hs : List LCons} {x : ℕ → ℝ} (hx : ∀ c ∈ hs, c.holds x) :
    ∀ r ∈ hs.map LCons.toRow, r.holds x := by
  intro r hr
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hr
  exact (LCons.toRow_holds c x).2 (hx c hc)

/-- Float mode of `realfp_lp`, `≤` goals (mirrors `RealFP.LP.Tac.le_of_checkL`). -/
theorem le_of_checkLF {n : ℕ} {x : ℕ → ℝ} {hs : List LCons} {A B : LExpr} {y : FloatArray}
    {a b : ℝ} (h : checkLF n hs ⟨A, B, .le⟩ y = true) (hx : ∀ c ∈ hs, c.holds x)
    (ha : A.eval x = a) (hb : B.eval x = b) : a ≤ b := by
  have := (LCons.toRow_holds _ x).1 (holds_of_checkRowsF h (rows_holds hx))
  unfold LCons.holds at this; rw [ha, hb] at this; exact this

theorem lt_of_checkLF {n : ℕ} {x : ℕ → ℝ} {hs : List LCons} {A B : LExpr} {y : FloatArray}
    {a b : ℝ} (h : checkLF n hs ⟨A, B, .lt⟩ y = true) (hx : ∀ c ∈ hs, c.holds x)
    (ha : A.eval x = a) (hb : B.eval x = b) : a < b := by
  have := (LCons.toRow_holds _ x).1 (holds_of_checkRowsF h (rows_holds hx))
  unfold LCons.holds at this; rw [ha, hb] at this; exact this

theorem false_of_checkLFInf {n : ℕ} {x : ℕ → ℝ} {hs : List LCons} {y : FloatArray}
    (h : checkLFInf n hs y = true) (hx : ∀ c ∈ hs, c.holds x) : False :=
  false_of_checkRowsInf h (rows_holds hx)

end RealFP.LP.F
