/-
Soundness of the GPU paths for counting, singular values, nonsymmetric eigenvalues and least
squares (`Interval64.LinGpu2`).

* The new trusted kernels are attached to Lean specifications (`countRowsSpec`, `gramSpec`), and
  `countsAtGpu_getD` / `gramIGpu_eq` prove that the GPU-path checks compute exactly what the CPU
  checks compute: `countsOKGpu_eq`, `eigSepCheckGpu_eq`, `eigBndCheckGpu_eq`, …,
  `svMinGtGpu_eq`, `sigMinGtGpu_eq`.
* The checks that only reuse `linOutGpu` / `mulXPGpu` are equal by `rfl` in the core
  (`nsCheckGpu_eq`, `lsqCheckGpu_eq`, …).
* The searches (`eigBndsGpu`, `svBoundsGpu`, `mkNsCertGpu`, `lsqSolveGpu`) are untrusted; their
  soundness goes through the check they end with (`eigBndsGpu_sound`, `svBoundsGpu_sound`, …).
-/
import RealFPMathlib.LinCount
import RealFPMathlib.LinSV
import RealFPMathlib.LinEigNs
import RealFPMathlib.LinLsq
import RealFPMathlib.LinGpu
import Interval64.LinGpu2

open Interval64 Interval64.Mat Interval64.Lin Matrix Finset RealFP.Mat RealFP.Lsq

namespace RealFP.Lin

/-! ### Index arithmetic and `FloatArray.ofFn` -/

theorem floatArray_ofFn_congr {m : ℕ} {f g : ℕ → Float} (h : ∀ k, k < m → f k = g k) :
    Interval64.FloatArray.ofFn m f = Interval64.FloatArray.ofFn m g := by
  have : (fun k : Fin m => f k.val) = fun k => g k.val := funext fun k => h k.val k.isLt
  simp only [Interval64.FloatArray.ofFn, this]

theorem all_congr_mem {α : Type*} {l : List α} {p q : α → Bool} (h : ∀ x ∈ l, p x = q x) :
    l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons, h a List.mem_cons_self,
      ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-! ### `countAtI` only reads `d_j` for `j < n` -/

theorem isumSkip_congr {f g : ℕ → Interval64} {skip : ℕ} :
    ∀ {m : ℕ}, (∀ j, j < m → f j = g j) → isumSkip f skip m = isumSkip g skip m
  | 0, _ => rfl
  | m + 1, h => by
    simp only [isumSkip]
    rw [isumSkip_congr (fun j hj => h j (by omega)), h m (by omega)]

theorem countAtI_congr_d {cd : CongrData} {qI : Interval64} {d d' : FloatArray}
    (h : ∀ j, j < cd.n → fget d j = fget d' j) : countAtI cd qI d = countAtI cd qI d' := by
  have hrow : ∀ i, i < cd.n → rowSign cd qI d i = rowSign cd qI d' i := by
    intro i hi
    have h1 : diagW cd qI d i = diagW cd qI d' i := by simp only [diagW, h i hi]
    have h2 : radW cd qI d i = radW cd qI d' i := by
      simp only [radW]; exact isumSkip_congr fun j hj => by rw [h j hj]
    simp only [rowSign, h1, h2]
  have hp : dPos cd.n d = dPos cd.n d' := by
    simp only [dPos]
    exact all_congr_mem fun i hi => by rw [h i (List.mem_range.1 hi)]
  have ha : ((List.range cd.n).all fun i => (rowSign cd qI d i).isSome) =
      (List.range cd.n).all fun i => (rowSign cd qI d' i).isSome :=
    all_congr_mem fun i hi => by rw [hrow i (List.mem_range.1 hi)]
  have hc : ((List.range cd.n).countP fun i => rowSign cd qI d i == some false) =
      (List.range cd.n).countP fun i => rowSign cd qI d' i == some false :=
    List.countP_congr fun i hi => by rw [hrow i (List.mem_range.1 hi)]
  simp only [countAtI, hp, ha, hc]

/-! ### The row data kernel -/

theorem countRowsSpec_get {cd : CongrData} {Q : ℕ} {qlo qhi D : FloatArray} {t i c : ℕ}
    (ht : t < Q) (hi : i < cd.n) (hc : c < 3) :
    fget (countRowsSpec cd Q qlo qhi D) (3 * (t * cd.n + i) + c) =
      let qI : Interval64 := ⟨fget qlo t, fget qhi t⟩
      let d := dSlice cd.n D t
      if c = 0 then (diagW cd qI d i).lo
      else if c = 1 then (diagW cd qI d i).hi
      else (radW cd qI d i).hi := by
  have hp : t * cd.n + i < Q * cd.n := by
    calc t * cd.n + i < t * cd.n + cd.n := by omega
      _ = (t + 1) * cd.n := by ring
      _ ≤ Q * cd.n := Nat.mul_le_mul_right _ ht
  have hk : 3 * (t * cd.n + i) + c < 3 * (Q * cd.n) := by omega
  have e3 : (3 * (t * cd.n + i) + c) / 3 = t * cd.n + i := by omega
  have m3 : (3 * (t * cd.n + i) + c) % 3 = c := by omega
  simp only [countRowsSpec, fget_ofFn hk, e3, m3, idx_div hi, idx_mod hi]

theorem rowSignR_countRows {cd : CongrData} {Q : ℕ} {qlo qhi D : FloatArray} {t i : ℕ}
    (ht : t < Q) (hi : i < cd.n) :
    rowSignR (countRowsOutGpu cd Q qlo qhi D) (t * cd.n + i) =
      rowSign cd ⟨fget qlo t, fget qhi t⟩ (dSlice cd.n D t) i := by
  have g0 := countRowsSpec_get (qlo := qlo) (qhi := qhi) (D := D) ht hi (show 0 < 3 by omega)
  have g1 := countRowsSpec_get (qlo := qlo) (qhi := qhi) (D := D) ht hi (show 1 < 3 by omega)
  have g2 := countRowsSpec_get (qlo := qlo) (qhi := qhi) (D := D) ht hi (show 2 < 3 by omega)
  simp only [Nat.add_zero, ite_true, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega,
    show (2 : ℕ) ≠ 1 by omega, ite_false] at g0 g1 g2
  simp only [rowSignR, rowSign, countRowsOutGpu, g0, g1, g2]

theorem countAtR_countRows {cd : CongrData} {Q : ℕ} {qlo qhi D : FloatArray} {t : ℕ}
    (ht : t < Q) :
    countAtR cd.n (countRowsOutGpu cd Q qlo qhi D) t (dSlice cd.n D t) =
      countAtI cd ⟨fget qlo t, fget qhi t⟩ (dSlice cd.n D t) := by
  have hrow : ∀ i ∈ List.range cd.n, rowSignR (countRowsOutGpu cd Q qlo qhi D) (t * cd.n + i) =
      rowSign cd ⟨fget qlo t, fget qhi t⟩ (dSlice cd.n D t) i :=
    fun i hi => rowSignR_countRows ht (List.mem_range.1 hi)
  have ha := all_congr_mem (l := List.range cd.n)
    (p := fun i => (rowSignR (countRowsOutGpu cd Q qlo qhi D) (t * cd.n + i)).isSome)
    (q := fun i => (rowSign cd ⟨fget qlo t, fget qhi t⟩ (dSlice cd.n D t) i).isSome)
    fun i hi => by simp only [hrow i hi]
  have hc : ((List.range cd.n).countP fun i =>
        rowSignR (countRowsOutGpu cd Q qlo qhi D) (t * cd.n + i) == some false) =
      (List.range cd.n).countP fun i =>
        rowSign cd ⟨fget qlo t, fget qhi t⟩ (dSlice cd.n D t) i == some false :=
    List.countP_congr fun i hi => by rw [hrow i hi]
  simp only [countAtR, countAtI, ha, hc]

/-! ### Batched counting is `countAt` -/

theorem getD_toArray {α : Type*} (l : List α) (t : ℕ) (d : α) : l.toArray.getD t d = l.getD t d := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

theorem countsAtGpu_getD (cd : CongrData) (ps : List (ℚ × FloatArray)) {t : ℕ}
    (ht : t < ps.length) :
    (countsAtGpu cd ps).getD t none = countAt cd (ps.getD t default).1 (ps.getD t default).2 := by
  set pa := ps.toArray with hpa
  have hts : t < pa.size := by simpa [hpa] using ht
  have hget : (countsAtGpu cd ps).getD t none =
      countAtR cd.n (countRowsOutGpu cd pa.size (qLoF pa) (qHiF pa) (qDF cd.n pa)) t
        (dSlice cd.n (qDF cd.n pa) t) := by
    have ht2 : t < ps.length := ht
    simp [countsAtGpu, Array.getD_eq_getD_getElem?, hpa, ht2]
  rw [hget, countAtR_countRows hts]
  have hq : (⟨fget (qLoF pa) t, fget (qHiF pa) t⟩ : Interval64) = ofRat (pa.getD t default).1 := by
    simp only [qLoF, qHiF, fget_ofFn hts]
  have hd : ∀ j, j < cd.n → fget (dSlice cd.n (qDF cd.n pa) t) j = fget (pa.getD t default).2 j := by
    intro j hj
    have hk : t * cd.n + j < pa.size * cd.n := by
      calc t * cd.n + j < t * cd.n + cd.n := by omega
        _ = (t + 1) * cd.n := by ring
        _ ≤ pa.size * cd.n := Nat.mul_le_mul_right _ hts
    simp only [dSlice, qDF, fget_ofFn hj, fget_ofFn hk, idx_div hj, idx_mod hj]
  rw [hq, countAtI_congr_d hd, countAt, getD_toArray]

theorem list_getD_of_lt {α : Type*} {l : List α} {t : ℕ} (d : α) (ht : t < l.length) :
    l.getD t d = l[t] := by
  simp [List.getD_eq_getElem?_getD, ht]

/-- `(List.range l.length).all (f ∘ l.getD · default) = l.all f`. -/
theorem all_range_getD {α : Type*} [Inhabited α] (l : List α) (f : α → Bool) :
    ((List.range l.length).all fun t => f (l.getD t default)) = l.all f := by
  apply Bool.eq_iff_iff.2
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hx
    have := h t ht
    rwa [list_getD_of_lt _ ht] at this
  · intro h t ht
    rw [list_getD_of_lt _ ht]
    exact h _ (List.getElem_mem ht)

/-- **The GPU counting check is the CPU counting check.** -/
theorem countsOKGpu_eq : countsOKGpu = countsOK := by
  funext A X qs
  simp only [countsOKGpu, countsOK, congrDataGpu_eq]
  congr 1
  rw [← all_range_getD qs]
  apply all_congr_mem
  intro t ht
  have ht' : t < (qs.map fun q => (q.1, q.2.1)).length := by simpa using ht
  rw [countsAtGpu_getD _ _ ht']
  have hl : t < qs.length := List.mem_range.1 ht
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]

theorem eigSepCheckGpu_eq : eigSepCheckGpu = eigSepCheck := by
  funext A X ts; simp only [eigSepCheckGpu, eigSepCheck, countsOKGpu_eq]

theorem eigSeparatedGpu_eq : eigSeparatedGpu = eigSeparated := by
  funext A; simp only [eigSeparatedGpu, eigSeparated, eigSepCheckGpu_eq, eigX, eigMu]

theorem eigBndCheckGpu_eq : eigBndCheckGpu = eigBndCheck := by
  funext A X bs; simp only [eigBndCheckGpu, eigBndCheck, countsOKGpu_eq]

theorem eigMinGtGpu_eq : eigMinGtGpu = eigMinGt := by
  funext A q; simp only [eigMinGtGpu, eigMinGt, countsOKGpu_eq]

theorem eigMaxLtGpu_eq : eigMaxLtGpu = eigMaxLt := by
  funext A q; simp only [eigMaxLtGpu, eigMaxLt, countsOKGpu_eq]

theorem eigCountPDGpu_eq : eigCountPDGpu = eigCountPD := by
  funext A; simp only [eigCountPDGpu, eigCountPD, eigMinGtGpu_eq]

theorem eigCountInGpu_eq : eigCountInGpu = eigCountIn := by
  funext A lo hi m
  have h0 := countsAtGpu_getD (congrDataGpu A (eigX A)) [(lo, onesF A.n), (hi, onesF A.n)]
    (t := 0) (by simp)
  have h1 := countsAtGpu_getD (congrDataGpu A (eigX A)) [(lo, onesF A.n), (hi, onesF A.n)]
    (t := 1) (by simp)
  simp only [List.getD_cons_zero, List.getD_cons_succ] at h0 h1
  rw [congrDataGpu_eq] at h0 h1
  simp only [eigCountInGpu, eigCountIn, congrDataGpu_eq, h0, h1]
  rcases countAt (congrData A (eigX A)) lo (onesF A.n) with _ | a <;>
    rcases countAt (congrData A (eigX A)) hi (onesF A.n) with _ | b <;> rfl

theorem eigVecCheckGpu_eq : eigVecCheckGpu = eigVecCheck := by
  funext A X k lo rho hi x e; simp only [eigVecCheckGpu, eigVecCheck, countsOKGpu_eq]

theorem eigVecCertOKGpu_eq : eigVecCertOKGpu = eigVecCertOK := by
  funext A X c; simp only [eigVecCertOKGpu, eigVecCertOK, eigVecCheckGpu_eq]

theorem svMaxLtGpu_eq : svMaxLtGpu = svMaxLt := by
  funext A s; simp only [svMaxLtGpu, svMaxLt, eigMaxLtGpu_eq]

theorem svMinGtGpu_eq : svMinGtGpu = svMinGt := by
  funext A s; simp only [svMinGtGpu, svMinGt, countsOKGpu_eq]

theorem cond2LeGpu_eq : cond2LeGpu = cond2Le := by
  funext A lo hi c; simp only [cond2LeGpu, cond2Le, svMinGtGpu_eq, svMaxLtGpu_eq]

/-! ### Soundness restated for the GPU names -/

theorem countsOKGpu_sound {A : IMat} {X : FloatArray} {qs : List CountQ}
    (h : countsOKGpu A X qs = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hsym : A'ᵀ = A') (hA : A.Mem A')
    {q : ℚ} {d : FloatArray} {k : ℕ} (hq : (q, d, k) ∈ qs) :
    (univ.filter fun i => (isHermitian_of_symm hsym).eigenvalues i < q).card = k ∧
    ∀ i, (isHermitian_of_symm hsym).eigenvalues i ≠ q :=
  countsOK_sound (countsOKGpu_eq ▸ h) hsym hA hq

theorem eigSeparatedGpu_sound {A : IMat} (h : eigSeparatedGpu A = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hsym : A'ᵀ = A') (hA : A.Mem A')
    (k : ℕ) (hk : k < A.n) :
    ∃ h1 : k < (eigSepPoints A).length, ∃ h2 : k + 1 < (eigSepPoints A).length,
      (univ.filter fun i => ((eigSepPoints A)[k] : ℝ) < (isHermitian_of_symm hsym).eigenvalues i ∧
        (isHermitian_of_symm hsym).eigenvalues i < ((eigSepPoints A)[k + 1] : ℝ)).card = 1 :=
  eigSeparated_sound (eigSeparatedGpu_eq ▸ h) hsym hA k hk

theorem eigBndCheckGpu_sound {A : IMat} {X : FloatArray} {bs : List EigBnd}
    (h : eigBndCheckGpu A X bs = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hsym : A'ᵀ = A') (hA : A.Mem A')
    (k : ℕ) (hk : k < bs.length) :
    (univ.filter fun i => (isHermitian_of_symm hsym).eigenvalues i < (bs[k].1 : ℝ)).card = k ∧
    (univ.filter fun i => (bs[k].1 : ℝ) < (isHermitian_of_symm hsym).eigenvalues i ∧
        (isHermitian_of_symm hsym).eigenvalues i < (bs[k].2.1 : ℝ)).card = 1 :=
  eigBndCheck_sound (eigBndCheckGpu_eq ▸ h) hsym hA k hk

/-- `eigBndsGpu A = some bs` (untrusted batched search, then `eigBndCheckGpu`): the statement of
    `eigBnds_sound`. -/
theorem eigBndsGpu_sound {A : IMat} {bs : List (ℚ × ℚ)} (h : eigBndsGpu A = some bs)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hsym : A'ᵀ = A') (hA : A.Mem A')
    (k : ℕ) (hk : k < bs.length) :
    (univ.filter fun i => (isHermitian_of_symm hsym).eigenvalues i < (bs[k].1 : ℝ)).card = k ∧
    (univ.filter fun i => (bs[k].1 : ℝ) < (isHermitian_of_symm hsym).eigenvalues i ∧
        (isHermitian_of_symm hsym).eigenvalues i < (bs[k].2 : ℝ)).card = 1 := by
  simp only [eigBndsGpu] at h
  split at h
  · rename_i bs' _
    split_ifs at h with hc
    cases h
    have hk' : k < bs'.length := by simpa using hk
    have := eigBndCheckGpu_sound hc hsym hA k hk'
    simpa using this
  · cases h

theorem eigMinGtGpu_sound {A : IMat} {q : ℚ} (h : eigMinGtGpu A q = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hsym : A'ᵀ = A') (hA : A.Mem A') (i : Fin A.n) :
    (q : ℝ) < (isHermitian_of_symm hsym).eigenvalues i :=
  eigMinGt_sound (eigMinGtGpu_eq ▸ h) hsym hA i

theorem eigMaxLtGpu_sound {A : IMat} {q : ℚ} (h : eigMaxLtGpu A q = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hsym : A'ᵀ = A') (hA : A.Mem A') (i : Fin A.n) :
    (isHermitian_of_symm hsym).eigenvalues i < q :=
  eigMaxLt_sound (eigMaxLtGpu_eq ▸ h) hsym hA i

theorem posDef_of_eigCountPDGpu {A : IMat} (h : eigCountPDGpu A = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hsym : A'ᵀ = A') (hA : A.Mem A') : A'.PosDef :=
  posDef_of_eigCountPD (eigCountPDGpu_eq ▸ h) hsym hA

theorem eigCountInGpu_sound {A : IMat} {lo hi : ℚ} {m : ℕ} (h : eigCountInGpu A lo hi m = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hsym : A'ᵀ = A') (hA : A.Mem A') :
    (univ.filter fun i => (lo : ℝ) < (isHermitian_of_symm hsym).eigenvalues i ∧
        (isHermitian_of_symm hsym).eigenvalues i < hi).card = m :=
  eigCountIn_sound (eigCountInGpu_eq ▸ h) hsym hA

theorem svMaxLtGpu_sound {A : IMat} {s : ℚ} (h : svMaxLtGpu A s = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A') (v : Fin A.n → ℝ) :
    (A' *ᵥ v) ⬝ᵥ (A' *ᵥ v) ≤ (s : ℝ) ^ 2 * (v ⬝ᵥ v) :=
  svMaxLt_sound (svMaxLtGpu_eq ▸ h) hA v

theorem svMinGtGpu_sound {A : IMat} {s : ℚ} (h : svMinGtGpu A s = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A') (v : Fin A.n → ℝ) :
    (s : ℝ) ^ 2 * (v ⬝ᵥ v) ≤ (A' *ᵥ v) ⬝ᵥ (A' *ᵥ v) :=
  svMinGt_sound (svMinGtGpu_eq ▸ h) hA v

theorem det_ne_zero_of_svMinGtGpu {A : IMat} {s : ℚ} (h : svMinGtGpu A s = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A') : A'.det ≠ 0 :=
  det_ne_zero_of_svMinGt (svMinGtGpu_eq ▸ h) hA

/-- `svBoundsCheckGpu A X lo hi` (any `X`): `‖A' v‖² ≤ hi² ‖v‖²`, and (when `lo ≠ 0`)
    `lo² ‖v‖² ≤ ‖A' v‖²`, for every real `A' ∈ A`. -/
theorem svBoundsCheckGpu_sound {A : IMat} {X : FloatArray} {lo hi : ℚ}
    (h : svBoundsCheckGpu A X lo hi = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A') (v : Fin A.n → ℝ) :
    (A' *ᵥ v) ⬝ᵥ (A' *ᵥ v) ≤ (hi : ℝ) ^ 2 * (v ⬝ᵥ v) ∧
      (lo ≠ 0 → (lo : ℝ) ^ 2 * (v ⬝ᵥ v) ≤ (A' *ᵥ v) ⬝ᵥ (A' *ᵥ v)) := by
  simp only [svBoundsCheckGpu, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨hhi, hlo⟩, hc⟩ := h
  have hsym := jw_symm A'
  have hJ := mem_jwI hA
  refine ⟨?_, fun hne => ?_⟩
  · obtain ⟨c, -⟩ := countsOKGpu_sound (A := jwI A) hc (A' := jw A') hsym hJ
      (List.mem_cons_self ..)
    refine sv_upper A' hi (by exact_mod_cast hhi) (fun i => ?_) v
    have : (univ.filter fun i => (isHermitian_of_symm hsym).eigenvalues i < hi) = univ :=
      Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact c)
    have hi' : i ∈ univ.filter fun i => (isHermitian_of_symm hsym).eigenvalues i < hi := by
      rw [this]; exact mem_univ i
    simpa using hi'
  · have hs : 0 < lo := hlo.resolve_left hne
    simp only [hne, ↓reduceIte] at hc
    obtain ⟨c1, n1⟩ := countsOKGpu_sound (A := jwI A) hc (A' := jw A') hsym hJ
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    obtain ⟨c2, -⟩ := countsOKGpu_sound (A := jwI A) hc (A' := jw A') hsym hJ
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
    have hb := card_between _ c1 c2 n1
    rw [Nat.sub_self] at hb
    have hs' : (0 : ℝ) < lo := by exact_mod_cast hs
    refine sv_lower A' lo hs'.le (fun i => ?_) v
    have hni := not_between_of_card _ _ _ hb i
    have h1 := n1 i
    push_cast at h1 hni
    exact abs_ge_aux _ _ hs' h1 hni

/-- `svBoundsGpu A = some (lo, hi)` (untrusted batched search, then `svBoundsCheckGpu`): the
    statement of `svBounds_sound`. -/
theorem svBoundsGpu_sound {A : IMat} {lo hi : ℚ} (h : svBoundsGpu A = some (lo, hi))
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A') (v : Fin A.n → ℝ) :
    (A' *ᵥ v) ⬝ᵥ (A' *ᵥ v) ≤ (hi : ℝ) ^ 2 * (v ⬝ᵥ v) ∧
      (lo ≠ 0 → (lo : ℝ) ^ 2 * (v ⬝ᵥ v) ≤ (A' *ᵥ v) ⬝ᵥ (A' *ᵥ v)) := by
  simp only [svBoundsGpu] at h
  split at h
  · split_ifs at h with hc
    obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj h)
    subst h1; subst h2
    exact svBoundsCheckGpu_sound hc hA v
  · cases h

/-! ### Gram matrix (least squares `σ_min`) -/

/-- **The GPU Gram matrix is `gramI`.** -/
theorem gramIGpu_eq : gramIGpu = gramI := by
  funext A
  have hlo : ∀ k, k < A.cols * A.cols → fget (gramOutGpu A) (2 * k) =
      (idot (fun t => A.get t (k / A.cols)) (fun t => A.get t (k % A.cols)) A.rows).lo := by
    intro k hk
    have hk2 : 2 * k < 2 * (A.cols * A.cols) := by omega
    have e : 2 * k / 2 = k := by omega
    have m : 2 * k % 2 = 0 := by omega
    simp only [gramOutGpu, gramSpec, fget_ofFn hk2, e, m, ↓reduceIte]
  have hhi : ∀ k, k < A.cols * A.cols → fget (gramOutGpu A) (2 * k + 1) =
      (idot (fun t => A.get t (k / A.cols)) (fun t => A.get t (k % A.cols)) A.rows).hi := by
    intro k hk
    have hk2 : 2 * k + 1 < 2 * (A.cols * A.cols) := by omega
    have e : (2 * k + 1) / 2 = k := by omega
    have m : (2 * k + 1) % 2 = 1 := by omega
    simp only [gramOutGpu, gramSpec, fget_ofFn hk2, e, m, one_ne_zero, ↓reduceIte]
  simp only [gramIGpu, gramI, IMat.ofFn, floatArray_ofFn_congr hlo, floatArray_ofFn_congr hhi]

theorem sigSqGtGpu_eq : sigSqGtGpu = sigSqGt := by
  funext A t; simp only [sigSqGtGpu, sigSqGt, gramIGpu_eq]

theorem sigMinGtGpu_eq : sigMinGtGpu = sigMinGt := by
  funext A s; simp only [sigMinGtGpu, sigMinGt, sigSqGtGpu_eq]

theorem sigMinGtTGpu_eq : sigMinGtTGpu = sigMinGtT := by
  funext A s; simp only [sigMinGtTGpu, sigMinGtT, sigMinGtGpu_eq]

theorem sigMinGtGpu_sound {A : IRect} {s : ℚ} (h : sigMinGtGpu A s = true)
    {A' : Matrix (Fin A.rows) (Fin A.cols) ℝ} (hA : A.Mem A') (v : Fin A.cols → ℝ) :
    (s : ℝ) ^ 2 * (v ⬝ᵥ v) ≤ (A' *ᵥ v) ⬝ᵥ (A' *ᵥ v) :=
  sigMinGt_sound (sigMinGtGpu_eq ▸ h) hA v

theorem sigMinGtTGpu_sound {A : IRect} {s : ℚ} (h : sigMinGtTGpu A s = true)
    {A' : Matrix (Fin A.rows) (Fin A.cols) ℝ} (hA : A.Mem A') (y : Fin A.rows → ℝ) :
    (s : ℝ) ^ 2 * (y ⬝ᵥ y) ≤ (A'ᵀ *ᵥ y) ⬝ᵥ (A'ᵀ *ᵥ y) :=
  sigMinGtT_sound (sigMinGtTGpu_eq ▸ h) hA y

theorem lsq_norm_bound_gpu {A : IRect} {s : ℚ} (h : sigMinGtGpu A s = true)
    {A' : Matrix (Fin A.rows) (Fin A.cols) ℝ} (hA : A.Mem A') {b' : Fin A.rows → ℝ}
    {x : Fin A.cols → ℝ} (hx : IsLSQ A' b' x) : (s : ℝ) ^ 2 * (x ⬝ᵥ x) ≤ b' ⬝ᵥ b' :=
  lsq_norm_bound (sigMinGtGpu_eq ▸ h) hA hx

/-! ### Nonsymmetric eigenvalues (any certificate; `nsCheckGpu_eq` is `rfl`) -/

theorem inDisks_of_nsCheckGpu {A : IMat} {c : NsCert} (h : nsCheckGpu A c = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A') {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A'.map Complex.ofReal)) μ) :
    InDisks (nsDisksGpu A c) μ :=
  inDisks_of_nsCheck (nsCheckGpu_eq ▸ h) hA hμ

theorem inDisks_of_nsOKGpu {A : IMat} (h : nsOKGpu A = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A') {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A'.map Complex.ofReal)) μ) :
    InDisks (nsIGpu A) μ :=
  inDisks_of_nsCheckGpu h hA hμ

theorem rhoLeGpu_sound {A : IMat} {s : ℚ} (h : rhoLeGpu A s = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A')
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A'.map Complex.ofReal)) μ) :
    ‖μ‖ ≤ (s : ℝ) := by
  simp only [rhoLeGpu, Bool.and_eq_true] at h
  exact modLeD_sound h.2 (inDisks_of_nsCheckGpu h.1 hA hμ)

theorem reLeGpu_sound {A : IMat} {s : ℚ} (h : reLeGpu A s = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A')
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A'.map Complex.ofReal)) μ) :
    μ.re ≤ (s : ℝ) := by
  simp only [reLeGpu, Bool.and_eq_true] at h
  exact reLeD_sound h.2 (inDisks_of_nsCheckGpu h.1 hA hμ)

theorem hurwitzGpu_sound {A : IMat} (h : hurwitzCheckGpu A = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A')
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A'.map Complex.ofReal)) μ) :
    μ.re < 0 := by
  simp only [hurwitzCheckGpu, Bool.and_eq_true] at h
  exact reNegD_sound h.2 (inDisks_of_nsCheckGpu h.1 hA hμ)

theorem schurGpu_sound {A : IMat} (h : schurCheckGpu A = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A')
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A'.map Complex.ofReal)) μ) :
    ‖μ‖ < 1 := by
  simp only [schurCheckGpu, Bool.and_eq_true] at h
  exact modLtOneD_sound h.2 (inDisks_of_nsCheckGpu h.1 hA hμ)

/-! ### Least squares / minimum norm (the checks are `rfl`; any certificate) -/

theorem lsq_bounds_of_lsqWithinGpu {A b : IRect} {bnds : List Bound}
    (h : lsqWithinGpu A b bnds = true) {A' : Matrix (Fin A.rows) (Fin A.cols) ℝ}
    (hA : A.Mem A') {b' : Fin A.rows → ℝ} (hb : ∀ i : Fin A.rows, b' i ∈ b.get i 0) :
    (∀ x, A' *ᵥ x = 0 → x = 0) ∧
    ∃ x : Fin A.cols → ℝ, IsLSQ A' b' x ∧ (∀ y, IsLSQ A' b' y → y = x) ∧
      ∀ y, IsLSQ A' b' y → ∀ (j : Fin A.cols) (lo hi : ℚ),
        ((j : ℕ), 0, lo, hi) ∈ bnds → (lo : ℝ) ≤ y j ∧ y j ≤ (hi : ℝ) := by
  unfold lsqWithinGpu at h
  dsimp only at h
  split at h <;> exact lsq_bounds_of_certWithin (lsqCertWithinGpu_eq ▸ h) hA hb

theorem mn_bounds_of_mnWithinGpu {A b : IRect} {bnds : List Bound}
    (h : mnWithinGpu A b bnds = true) {A' : Matrix (Fin A.rows) (Fin A.cols) ℝ}
    (hA : A.Mem A') {b' : Fin A.rows → ℝ} (hb : ∀ i : Fin A.rows, b' i ∈ b.get i 0) :
    (∀ y, A'ᵀ *ᵥ y = 0 → y = 0) ∧
    ∃ z : Fin A.cols → ℝ, IsMinNorm A' b' z ∧ (∀ w, IsMinNorm A' b' w → w = z) ∧
      ∀ w, IsMinNorm A' b' w → ∀ (j : Fin A.cols) (lo hi : ℚ),
        ((j : ℕ), 0, lo, hi) ∈ bnds → (lo : ℝ) ≤ w j ∧ w j ≤ (hi : ℝ) := by
  unfold mnWithinGpu at h
  dsimp only at h
  split at h <;> exact mn_bounds_of_certWithin (mnCertWithinGpu_eq ▸ h) hA hb

theorem fullColRank_of_checkGpu {A : IRect} (h : fullColRankCheckGpu A = true)
    {A' : Matrix (Fin A.rows) (Fin A.cols) ℝ} (hA : A.Mem A') :
    ∀ x : Fin A.cols → ℝ, A' *ᵥ x = 0 → x = 0 :=
  (lsq_bounds_of_lsqWithinGpu h hA (b' := 0) (fun i => zeroRhs_mem A.rows i)).1

theorem fullRowRank_of_checkGpu {A : IRect} (h : fullRowRankCheckGpu A = true)
    {A' : Matrix (Fin A.rows) (Fin A.cols) ℝ} (hA : A.Mem A') :
    ∀ y : Fin A.rows → ℝ, A'ᵀ *ᵥ y = 0 → y = 0 :=
  (mn_bounds_of_mnWithinGpu h hA (b' := 0) (fun i => zeroRhs_mem A.rows i)).1

end RealFP.Lin
