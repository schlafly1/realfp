/-
Soundness of verified eigenvalue counting (`Interval64.Lin`, core file `Interval64/LinCount.lean`).

* `countAt_sound` : `countAt (congrData A X) qI d = some k` → for every real symmetric `A' ∈ A`,
  exactly `k` eigenvalues are `< q`, exactly `n - k` are `> q`, none equals `q`.
* `countsOK_sound` : the same for every query of a passing `countsOK`.
* `card_between` : counts at two thresholds give the number of eigenvalues strictly between.
* `eigSepCheck_sound` / `eigSeparated_sound` : each `(ts[k], ts[k+1])` contains exactly one
  eigenvalue (counted with multiplicity).
-/
import RealFPMathlib.LinCountAlg
import RealFPMathlib.LinEig
import RealFPMathlib.Tight
import Interval64.LinCount

open Interval64 Interval64.Mat Interval64.Lin Matrix Finset RealFP.Mat

noncomputable section

namespace RealFP.Lin

/-! ### Entries of `M`, `G`, `N` -/

theorem rectT_get {n : ℕ} {B : IRect} (hc : B.cols = n) {i j : ℕ} (hi : i < n) (hj : j < n) :
    (rectT n B).get i j = B.get j i := by
  have hidx : i * n + j < n * n := idx_lt hi hj
  simp only [IMat.get, rectT, fget_ofFn hidx, idx_div hj, idx_mod hj, IRect.get, hc]

theorem rmat_transF {n : ℕ} (X : FloatArray) :
    rmat n n (transF n X) = (rmat n n X)ᵀ := by
  ext i j
  simp only [rmat, transpose_apply, transF, fget_ofFn (idx_lt i.isLt j.isLt),
    idx_div j.isLt, idx_mod j.isLt]

theorem mem_rectT {A : IMat} {X : FloatArray} {A' : Matrix (Fin A.n) (Fin A.n) ℝ}
    (hA : A.Mem A') (hf : allFinite X (A.n * A.n) = true) :
    (rectT A.n (mulXP A X)).Mem (A' * rmat A.n A.n X)ᵀ := by
  intro i j
  have h : (A' * rmat A.n A.n X) j i ∈ (rectT A.n (mulXP A X)).get i j := by
    rw [rectT_get (mulXP_cols A X) i.isLt j.isLt]; exact mem_mulXP hA hf j i
  exact h

/-- The real matrix `Xᵀ (A' - q I) X`. -/
def nMat {n : ℕ} (A' : Matrix (Fin n) (Fin n) ℝ) (X : FloatArray) (q : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (rmat n n X)ᵀ * (A' - q • 1) * rmat n n X

theorem mem_M {A : IMat} {X : FloatArray} {A' : Matrix (Fin A.n) (Fin A.n) ℝ}
    (hsym : A'ᵀ = A') (hA : A.Mem A') (hf : allFinite X (A.n * A.n) = true) (i j : Fin A.n) :
    ((rmat A.n A.n X)ᵀ * A' * rmat A.n A.n X) i j ∈ (congrData A X).M.get i j := by
  have h : ((A' * rmat A.n A.n X)ᵀ * rmat A.n A.n X) i j ∈ (congrData A X).M.get i j :=
    mem_mulXP (A := rectT A.n (mulXP A X)) (mem_rectT hA hf) hf i j
  have e : (A' * rmat A.n A.n X)ᵀ * rmat A.n A.n X = (rmat A.n A.n X)ᵀ * A' * rmat A.n A.n X := by
    rw [transpose_mul, hsym]
  rw [e] at h
  exact h

theorem mem_G {A : IMat} {X : FloatArray} (hT : allFinite (transF A.n X) (A.n * A.n) = true)
    (hf : allFinite X (A.n * A.n) = true) (i j : Fin A.n) :
    ((rmat A.n A.n X)ᵀ * rmat A.n A.n X) i j ∈ (congrData A X).G.get i j := by
  have h : (rmat A.n A.n (transF A.n X) * rmat A.n A.n X) i j ∈ (congrData A X).G.get i j :=
    mem_mulXP (A := IMat.ofFloats A.n (transF A.n X)) (mem_ofFloats hT) hf i j
  rw [rmat_transF] at h
  exact h

theorem mem_nEnt {A : IMat} {X : FloatArray} {A' : Matrix (Fin A.n) (Fin A.n) ℝ}
    (hsym : A'ᵀ = A') (hA : A.Mem A') (hx : xOK A.n X = true) {qI : Interval64} {q : ℝ}
    (hq : q ∈ qI) (i j : Fin A.n) :
    nMat A' X q i j ∈ nEnt (congrData A X) qI i j := by
  simp only [xOK, Bool.and_eq_true] at hx
  have e : nMat A' X q i j = ((rmat A.n A.n X)ᵀ * A' * rmat A.n A.n X) i j -
      q * ((rmat A.n A.n X)ᵀ * rmat A.n A.n X) i j := by
    simp only [nMat, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one]
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [e, nEnt]
  exact Iv.sub_mem (mem_M hsym hA hx.1 i j) (Iv.mem_mul hq (mem_G hx.2 hx.1 i j))

/-! ### Row signs -/

theorem fin_iff {x : Float} : fin x = true ↔ x.isNaN = false ∧ x.isInf = false := by
  simp [fin]

theorem dPos_of {n : ℕ} {d : FloatArray} (h : dPos n d = true) {i : ℕ} (hi : i < n) :
    (fget d i).isNaN = false ∧ (fget d i).isInf = false ∧ 0 < (fget d i).toReal := by
  simp only [dPos, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hf, hp⟩ := h i hi
  obtain ⟨h1, h2⟩ := fin_iff.1 hf
  exact ⟨h1, h2, toReal_pos hp h1 h2⟩

theorem sum_skip_fin {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    ∑ l, (if l = i then 0 else f l) = ∑ k ∈ range n, if k = (i : ℕ) then 0 else extV f k := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => if k = (i : ℕ) then 0 else extV f k)]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [extV, Fin.val_inj]

section Rows
variable {A : IMat} {X : FloatArray} {A' : Matrix (Fin A.n) (Fin A.n) ℝ}
  (hsym : A'ᵀ = A') (hA : A.Mem A') (hx : xOK A.n X = true) {qI : Interval64} {q : ℝ}
  (hq : q ∈ qI) {d : FloatArray} (hd : dPos A.n d = true)
include hsym hA hx hq hd

/-- The real scaling vector. -/
abbrev dR (d : FloatArray) {n : ℕ} : Fin n → ℝ := fun i => (fget d i).toReal

theorem mem_radW (i : Fin A.n) :
    (∑ l, if l = i then 0 else |nMat A' X q i l| * dR d l) ∈ radW (congrData A X) qI d i := by
  rw [sum_skip_fin, radW]
  refine mem_isumSkip (i : ℕ) A.n fun k hk _ => ?_
  simp only [extV, hk, ↓reduceDIte]
  obtain ⟨h1, h2, -⟩ := dPos_of hd hk
  exact Iv.mem_mul (mem_abs (mem_nEnt hsym hA hx hq i ⟨k, hk⟩)) (toReal_mem_point h1 h2)

theorem mem_diagW (i : Fin A.n) :
    dR d i * nMat A' X q i i ∈ diagW (congrData A X) qI d i := by
  obtain ⟨h1, h2, -⟩ := dPos_of hd i.isLt
  exact Iv.mem_mul (toReal_mem_point h1 h2) (mem_nEnt hsym hA hx hq i i)

theorem pos_row (i : Fin A.n) (h : rowSign (congrData A X) qI d i = some true) :
    (∑ l, if l = i then 0 else |nMat A' X q i l| * dR d l) < dR d i * nMat A' X q i i := by
  simp only [rowSign] at h
  split_ifs at h with h1 h2
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨hf, hlt⟩ := h1
    obtain ⟨hn, hi⟩ := fin_iff.1 hf
    exact lt_of_lt_of_le (lt_of_mem_hi_lt (mem_radW hsym hA hx hq hd i) hlt hn hi)
      (ge_of_mem_lo (mem_diagW hsym hA hx hq hd i) hn hi)
  · exact absurd h (by simp)

theorem neg_row (i : Fin A.n) (h : rowSign (congrData A X) qI d i = some false) :
    (∑ l, if l = i then 0 else |nMat A' X q i l| * dR d l) < -(dR d i * nMat A' X q i i) := by
  simp only [rowSign] at h
  split_ifs at h with h1 h2
  · exact absurd h (by simp)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  obtain ⟨hf, hlt⟩ := h2
  obtain ⟨hn, hi⟩ := fin_iff.1 hf
  have hm : 0 - dR d i * nMat A' X q i i ∈ zeroI - diagW (congrData A X) qI d i :=
    Iv.sub_mem zeroI_mem (mem_diagW hsym hA hx hq hd i)
  have := lt_of_lt_of_le (lt_of_mem_hi_lt (mem_radW hsym hA hx hq hd i) hlt hn hi)
    (ge_of_mem_lo hm hn hi)
  linarith

end Rows

/-! ### Counting -/

theorem card_filter_countP (n : ℕ) (p : ℕ → Bool) :
    (univ.filter fun i : Fin n => p i = true).card = (List.range n).countP p := by
  rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun k => if p k = true then 1 else 0) n]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, List.range_succ, List.countP_append]
    simp [List.countP_cons]

/-- **Soundness of a counting query** (threshold `q` enclosed by `qI`). -/
theorem countAtI_sound {A : IMat} {X : FloatArray} {qI : Interval64} {q : ℝ} (hq : q ∈ qI)
    {d : FloatArray} {k : ℕ}
    (hx : xOK A.n X = true) (h : countAtI (congrData A X) qI d = some k)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hsym : A'ᵀ = A') (hA : A.Mem A') :
    (univ.filter fun i => (isHermitian_of_symm hsym).eigenvalues i < q).card = k ∧
    (univ.filter fun i => q < (isHermitian_of_symm hsym).eigenvalues i).card = A.n - k ∧
    ∀ i, (isHermitian_of_symm hsym).eigenvalues i ≠ q := by
  simp only [countAtI] at h
  split_ifs at h with hc
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  obtain ⟨hd, hs⟩ := hc
  have hk : (List.range (congrData A X).n).countP
      (fun i => rowSign (congrData A X) qI d i == some false) = k := Option.some.inj h
  set s : Fin A.n → Bool := fun i => rowSign (congrData A X) qI d i == some true
  have hs' : ∀ i : Fin A.n, s i = false → rowSign (congrData A X) qI d i = some false := by
    intro i hi
    have := hs i i.isLt
    simp only [s, beq_eq_false_iff_ne, ne_eq] at hi
    rcases e : rowSign (congrData A X) qI d i with _ | b
    · rw [e] at this; simp at this
    · cases b
      · rfl
      · exact absurd e hi
  have hd' : ∀ i : Fin A.n, 0 < dR d i := fun i => (dPos_of hd i.isLt).2.2
  obtain ⟨hlt, hgt, hne⟩ := count_of_signs_scaled (isHermitian_of_symm hsym) (rmat A.n A.n X)
    (dR d) hd' q s
    (fun i hi => pos_row hsym hA hx hq hd i (by simpa [s] using hi))
    (fun i hi => neg_row hsym hA hx hq hd i (hs' i hi))
  have hcnt : (univ.filter fun i => s i = false).card = k := by
    rw [← hk]
    have e : (univ.filter fun i : Fin A.n => s i = false) =
        univ.filter fun i : Fin A.n =>
          (fun j => rowSign (congrData A X) qI d j == some false) i = true := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hi; rw [hs' i hi]; rfl
      · intro hi; simp only [s]; simp only [beq_iff_eq] at hi; rw [hi]; rfl
    rw [e]
    have := card_filter_countP A.n (fun j => rowSign (congrData A X) qI d j == some false)
    exact this
  have htot : (univ.filter fun i => s i = true).card + (univ.filter fun i => s i = false).card =
      A.n := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin A.n)))
      (p := fun i => s i = true)
    simpa using this
  refine ⟨hlt.trans hcnt, ?_, hne⟩
  rw [hgt]; omega

/-- **Soundness of a counting query** at a rational threshold. -/
theorem countAt_sound {A : IMat} {X : FloatArray} {q : ℚ} {d : FloatArray} {k : ℕ}
    (hx : xOK A.n X = true) (h : countAt (congrData A X) q d = some k)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hsym : A'ᵀ = A') (hA : A.Mem A') :
    (univ.filter fun i => (isHermitian_of_symm hsym).eigenvalues i < q).card = k ∧
    (univ.filter fun i => (q : ℝ) < (isHermitian_of_symm hsym).eigenvalues i).card = A.n - k ∧
    ∀ i, (isHermitian_of_symm hsym).eigenvalues i ≠ q :=
  countAtI_sound (mem_toSet_ofRat q) hx h hsym hA

/-- Every query of a passing `countsOK` is sound. -/
theorem countsOK_sound {A : IMat} {X : FloatArray} {qs : List CountQ} (h : countsOK A X qs = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hsym : A'ᵀ = A') (hA : A.Mem A')
    {q : ℚ} {d : FloatArray} {k : ℕ} (hq : (q, d, k) ∈ qs) :
    (univ.filter fun i => (isHermitian_of_symm hsym).eigenvalues i < q).card = k ∧
    ∀ i, (isHermitian_of_symm hsym).eigenvalues i ≠ q := by
  simp only [countsOK, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hx, hall⟩ := h
  have := hall _ hq
  simp only [beq_iff_eq] at this
  obtain ⟨h1, -, h3⟩ := countAt_sound hx this hsym hA
  exact ⟨h1, h3⟩

/-- Counts `k` below `t` and `k'` below `t'`, and no eigenvalue at `t`: exactly `k' - k`
    eigenvalues lie strictly between `t` and `t'`. -/
theorem card_between {n : Type*} [Fintype n] [DecidableEq n] (ev : n → ℝ) {t t' : ℝ} {k k' : ℕ}
    (hk : (univ.filter fun i => ev i < t).card = k) (hk' : (univ.filter fun i => ev i < t').card = k')
    (hne : ∀ i, ev i ≠ t) :
    (univ.filter fun i => t < ev i ∧ ev i < t').card = k' - k := by
  rcases lt_or_ge t t' with htt | htt
  · have e : (univ.filter fun i => ev i < t') =
        (univ.filter fun i => ev i < t) ∪ (univ.filter fun i => t < ev i ∧ ev i < t') := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro h
        rcases lt_or_gt_of_ne (hne i) with h1 | h1
        · exact Or.inl h1
        · exact Or.inr ⟨h1, h⟩
      · rintro (h | ⟨-, h⟩)
        · linarith
        · exact h
    have hdis : Disjoint (univ.filter fun i => ev i < t)
        (univ.filter fun i => t < ev i ∧ ev i < t') := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; linarith [h2.1]
    rw [e, Finset.card_union_of_disjoint hdis] at hk'
    omega
  · have e : (univ.filter fun i => t < ev i ∧ ev i < t') = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and, not_lt]
      intro h; linarith
    have hsub : (univ.filter fun i => ev i < t') ⊆ (univ.filter fun i => ev i < t) := by
      intro i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; intro h; linarith
    have := Finset.card_le_card hsub
    rw [e, Finset.card_empty]
    omega

/-- **Isolation.** If `eigSepCheck A X ts` passes, then for every real symmetric `A' ∈ A` and
    every `k < n`, exactly one eigenvalue (with multiplicity) lies in `(ts[k], ts[k+1])`. -/
theorem eigSepCheck_sound {A : IMat} {X : FloatArray} {ts : List ℚ} (h : eigSepCheck A X ts = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hsym : A'ᵀ = A') (hA : A.Mem A')
    (k : ℕ) (hk : k < A.n) :
    ∃ h1 : k < ts.length, ∃ h2 : k + 1 < ts.length,
      (univ.filter fun i => (ts[k] : ℝ) < (isHermitian_of_symm hsym).eigenvalues i ∧
        (isHermitian_of_symm hsym).eigenvalues i < (ts[k+1] : ℝ)).card = 1 := by
  simp only [eigSepCheck, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hlen, hc⟩ := h
  have h1 : k < ts.length := by omega
  have h2 : k + 1 < ts.length := by omega
  have mem : ∀ j (hj : j < ts.length), (ts[j], onesF A.n, j) ∈ sepQueries A.n ts := by
    intro j hj
    refine List.mem_map.2 ⟨(ts[j], j), ?_, rfl⟩
    refine List.mem_iff_getElem.2 ⟨j, by simpa using hj, ?_⟩
    simp [List.getElem_zipIdx]
  obtain ⟨c1, n1⟩ := countsOK_sound hc hsym hA (mem k h1)
  obtain ⟨c2, -⟩ := countsOK_sound hc hsym hA (mem (k + 1) h2)
  refine ⟨h1, h2, ?_⟩
  have := card_between _ c1 c2 n1
  rw [this]; omega

/-- `eigSeparated A` : every symmetric `A' ∈ A` has `n` simple eigenvalues, one in each interval
    between consecutive points of `eigSepPoints A`. -/
theorem eigSeparated_sound {A : IMat} (h : eigSeparated A = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hsym : A'ᵀ = A') (hA : A.Mem A')
    (k : ℕ) (hk : k < A.n) :
    ∃ h1 : k < (eigSepPoints A).length, ∃ h2 : k + 1 < (eigSepPoints A).length,
      (univ.filter fun i => ((eigSepPoints A)[k] : ℝ) < (isHermitian_of_symm hsym).eigenvalues i ∧
        (isHermitian_of_symm hsym).eigenvalues i < ((eigSepPoints A)[k+1] : ℝ)).card = 1 :=
  eigSepCheck_sound h hsym hA k hk

/-! ### Two-sided bounds, `λ_min`, `λ_max`, positive definiteness -/

/-- **Tight bounds.** If `eigBndCheck A X bs` passes, then for every real symmetric `A' ∈ A` and
    every `k < n`, with `bs[k] = (lo, hi, d)`: exactly `k` eigenvalues are `< lo`, and exactly one
    lies in `(lo, hi)` (so it is the `(k+1)`-th smallest, counted with multiplicity). -/
theorem eigBndCheck_sound {A : IMat} {X : FloatArray} {bs : List EigBnd}
    (h : eigBndCheck A X bs = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hsym : A'ᵀ = A') (hA : A.Mem A')
    (k : ℕ) (hk : k < bs.length) :
    (univ.filter fun i => (isHermitian_of_symm hsym).eigenvalues i < (bs[k].1 : ℝ)).card = k ∧
    (univ.filter fun i => (bs[k].1 : ℝ) < (isHermitian_of_symm hsym).eigenvalues i ∧
        (isHermitian_of_symm hsym).eigenvalues i < (bs[k].2.1 : ℝ)).card = 1 := by
  simp only [eigBndCheck, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨-, hc⟩ := h
  have hmem : [(bs[k].1, bs[k].2.2, k), (bs[k].2.1, bs[k].2.2, k + 1)] ∈
      bs.zipIdx.map (fun x : EigBnd × ℕ => [(x.1.1, x.1.2.2, x.2), (x.1.2.1, x.1.2.2, x.2 + 1)]) := by
    refine List.mem_map.2 ⟨(bs[k], k), ?_, rfl⟩
    refine List.mem_iff_getElem.2 ⟨k, by simpa using hk, ?_⟩
    simp [List.getElem_zipIdx]
  have m1 : (bs[k].1, bs[k].2.2, k) ∈ bndQueries bs :=
    List.mem_flatten.2 ⟨_, hmem, by simp⟩
  have m2 : (bs[k].2.1, bs[k].2.2, k + 1) ∈ bndQueries bs :=
    List.mem_flatten.2 ⟨_, hmem, by simp⟩
  obtain ⟨c1, n1⟩ := countsOK_sound hc hsym hA m1
  obtain ⟨c2, -⟩ := countsOK_sound hc hsym hA m2
  refine ⟨c1, ?_⟩
  rw [card_between _ c1 c2 n1]; omega

/-- `eigMinGt A q` : every eigenvalue of every symmetric `A' ∈ A` is `> q`. -/
theorem eigMinGt_sound {A : IMat} {q : ℚ} (h : eigMinGt A q = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hsym : A'ᵀ = A') (hA : A.Mem A') (i : Fin A.n) :
    (q : ℝ) < (isHermitian_of_symm hsym).eigenvalues i := by
  obtain ⟨c, hne⟩ := countsOK_sound h hsym hA (List.mem_singleton.2 rfl)
  have hi : i ∉ univ.filter fun i => (isHermitian_of_symm hsym).eigenvalues i < q := by
    rw [Finset.card_eq_zero.1 c]; simp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
  exact lt_of_le_of_ne hi (Ne.symm (hne i))

/-- `eigMaxLt A q` : every eigenvalue of every symmetric `A' ∈ A` is `< q`. -/
theorem eigMaxLt_sound {A : IMat} {q : ℚ} (h : eigMaxLt A q = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hsym : A'ᵀ = A') (hA : A.Mem A') (i : Fin A.n) :
    (isHermitian_of_symm hsym).eigenvalues i < q := by
  obtain ⟨c, -⟩ := countsOK_sound h hsym hA (List.mem_singleton.2 rfl)
  have : (univ.filter fun i => (isHermitian_of_symm hsym).eigenvalues i < q) = univ :=
    Finset.eq_univ_of_card _ (by rw [c, Fintype.card_fin])
  have hi : i ∈ univ.filter fun i => (isHermitian_of_symm hsym).eigenvalues i < q := by
    rw [this]; exact mem_univ i
  simpa using hi

/-- `eigCountPD A` : every symmetric `A' ∈ A` is positive definite. -/
theorem posDef_of_eigCountPD {A : IMat} (h : eigCountPD A = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hsym : A'ᵀ = A') (hA : A.Mem A') : A'.PosDef := by
  refine (isHermitian_of_symm hsym).posDef_iff_eigenvalues_pos.2 fun i => ?_
  have := eigMinGt_sound h hsym hA i
  simpa using this

/-- `eigBnds A = some bs` : for every symmetric `A' ∈ A` and `k < n`, exactly `k` eigenvalues lie
    below `bs[k].1` and exactly one in `(bs[k].1, bs[k].2)`. -/
theorem eigBnds_sound {A : IMat} {bs : List (ℚ × ℚ)} (h : eigBnds A = some bs)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hsym : A'ᵀ = A') (hA : A.Mem A')
    (k : ℕ) (hk : k < bs.length) :
    (univ.filter fun i => (isHermitian_of_symm hsym).eigenvalues i < (bs[k].1 : ℝ)).card = k ∧
    (univ.filter fun i => (bs[k].1 : ℝ) < (isHermitian_of_symm hsym).eigenvalues i ∧
        (isHermitian_of_symm hsym).eigenvalues i < (bs[k].2 : ℝ)).card = 1 := by
  simp only [eigBnds] at h
  split at h
  · rename_i bs' _
    split_ifs at h with hc
    cases h
    have hk' : k < bs'.length := by simpa using hk
    have := eigBndCheck_sound hc hsym hA k hk'
    simpa using this
  · cases h

/-! ### Eigenvector enclosures -/

/-- Real vector of a float array. -/
def rvec (n : ℕ) (x : FloatArray) : Fin n → ℝ := fun i => (fget x i).toReal

theorem mem_vresEnt {A : IMat} {x : FloatArray} {A' : Matrix (Fin A.n) (Fin A.n) ℝ}
    (hA : A.Mem A') (hx : allFinite x A.n = true) {rhoI : Interval64} {ρ : ℝ} (hρ : ρ ∈ rhoI)
    (i : Fin A.n) :
    (A' *ᵥ rvec A.n x - ρ • rvec A.n x) i ∈ vresEnt A x rhoI i := by
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vresEnt]
  refine Iv.sub_mem ?_ (Iv.mem_mul hρ ?_)
  · rw [mulVec, dotProduct, sum_fin_mul]
    refine mem_idot A.n (fun k hk => ?_) (fun k hk => ?_)
    · simp only [extV, hk, ↓reduceDIte]; exact hA i ⟨k, hk⟩
    · have hf := fin_of_allFinite hx hk
      simp only [extV, hk, ↓reduceDIte, rvec]
      exact toReal_mem_point hf.1 hf.2
  · have hf := fin_of_allFinite hx i.isLt
    exact toReal_mem_point hf.1 hf.2

theorem mem_vres2 {A : IMat} {x : FloatArray} {A' : Matrix (Fin A.n) (Fin A.n) ℝ}
    (hA : A.Mem A') (hx : allFinite x A.n = true) {rhoI : Interval64} {ρ : ℝ} (hρ : ρ ∈ rhoI) :
    (A' *ᵥ rvec A.n x - ρ • rvec A.n x) ⬝ᵥ (A' *ᵥ rvec A.n x - ρ • rvec A.n x) ∈
      vres2 A x rhoI := by
  rw [dotProduct, sum_fin, vres2]
  refine mem_isum A.n fun k hk => ?_
  simp only [extV, hk, ↓reduceDIte]
  rw [← abs_mul_abs_self]
  have h := mem_abs (mem_vresEnt hA hx hρ ⟨k, hk⟩)
  exact Iv.mem_mul h h

/-- **Eigenvector enclosure.** If `eigVecCheck A X k lo ρ hi x e` passes, then for every real
    symmetric `A' ∈ A` there are a unique eigenvalue `μ ∈ (lo, hi)` (with multiplicity one,
    the `(k+1)`-th smallest) and an eigenvector `v` (`A' v = μ v`) with `‖x - v‖₂² ≤ e²`. -/
theorem eigVecCheck_sound {A : IMat} {X : FloatArray} {k : ℕ} {lo rho hi : ℚ} {x : FloatArray}
    {e : ℚ} (h : eigVecCheck A X k lo rho hi x e = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hsym : A'ᵀ = A') (hA : A.Mem A') :
    ∃ i0 : Fin A.n,
      (univ.filter fun i => (lo : ℝ) < (isHermitian_of_symm hsym).eigenvalues i ∧
        (isHermitian_of_symm hsym).eigenvalues i < hi) = {i0} ∧
      (univ.filter fun i => (isHermitian_of_symm hsym).eigenvalues i < lo).card = k ∧
      ∃ v : Fin A.n → ℝ, A' *ᵥ v = (isHermitian_of_symm hsym).eigenvalues i0 • v ∧
        (rvec A.n x - v) ⬝ᵥ (rvec A.n x - v) ≤ (e : ℝ) ^ 2 := by
  simp only [eigVecCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hx, hlr⟩, hrh⟩, hc⟩, hres⟩ := h
  set hH := isHermitian_of_symm hsym
  obtain ⟨c1, n1⟩ := countsOK_sound hc hsym hA (List.mem_cons_self ..)
  obtain ⟨c2, -⟩ := countsOK_sound hc hsym hA
    (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  have hb := card_between _ c1 c2 n1
  rw [show k + 1 - k = 1 by omega] at hb
  obtain ⟨i0, hi0⟩ := Finset.card_eq_one.1 hb
  refine ⟨i0, hi0, c1, ?_⟩
  set g : ℚ := min (rho - lo) (hi - rho)
  have hg : (0 : ℝ) < g := by
    have : (0 : ℚ) < g := lt_min (sub_pos.2 hlr) (sub_pos.2 hrh)
    exact_mod_cast this
  have hgap : ∀ i, i ≠ i0 → (g : ℝ) ≤ |hH.eigenvalues i - rho| := by
    intro i hii
    have hnot : ¬ ((lo : ℝ) < hH.eigenvalues i ∧ hH.eigenvalues i < hi) := by
      intro hin
      have : i ∈ univ.filter fun i => (lo : ℝ) < hH.eigenvalues i ∧ hH.eigenvalues i < hi := by
        simp [hin]
      rw [hi0, Finset.mem_singleton] at this
      exact hii this
    have hg1 : (g : ℝ) ≤ rho - lo := by
      have : g ≤ rho - lo := min_le_left _ _
      exact_mod_cast this
    have hg2 : (g : ℝ) ≤ hi - rho := by
      have : g ≤ hi - rho := min_le_right _ _
      exact_mod_cast this
    rcases le_or_gt (hH.eigenvalues i) lo with h1 | h1
    · rw [abs_sub_comm, abs_of_nonneg (by linarith [(by exact_mod_cast hlr : (lo : ℝ) < rho)])]
      linarith
    · have h2 : (hi : ℝ) ≤ hH.eigenvalues i := by
        by_contra h3; exact hnot ⟨h1, lt_of_not_ge h3⟩
      rw [abs_of_nonneg (by linarith [(by exact_mod_cast hrh : (rho : ℝ) < hi)])]
      linarith
  obtain ⟨v, hv, hbound⟩ := evec_bound hH (rvec A.n x) rho g i0 hgap hg.le
  refine ⟨v, hv, ?_⟩
  have hr := le_of_mem_hiLe (mem_vres2 hA hx (mem_toSet_ofRat rho)) hres
  push_cast at hr
  have hg2 : (0 : ℝ) < (g : ℝ) ^ 2 := by positivity
  have : (g : ℝ) ^ 2 * ((rvec A.n x - v) ⬝ᵥ (rvec A.n x - v)) ≤ (g : ℝ) ^ 2 * (e : ℝ) ^ 2 := by
    have e1 : ((e : ℝ) ^ 2 * (min ((rho : ℝ) - lo) ((hi : ℝ) - rho)) ^ 2) = (g : ℝ) ^ 2 * (e : ℝ) ^ 2 := by
      simp only [g]; push_cast; ring
    linarith
  exact le_of_mul_le_mul_left this hg2

/-- `eigCountIn A lo hi m` : exactly `m` eigenvalues (with multiplicity) of every symmetric
    `A' ∈ A` lie in `(lo, hi)`. -/
theorem eigCountIn_sound {A : IMat} {lo hi : ℚ} {m : ℕ} (h : eigCountIn A lo hi m = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hsym : A'ᵀ = A') (hA : A.Mem A') :
    (univ.filter fun i => (lo : ℝ) < (isHermitian_of_symm hsym).eigenvalues i ∧
        (isHermitian_of_symm hsym).eigenvalues i < hi).card = m := by
  simp only [eigCountIn] at h
  split at h
  · rename_i a b ha hb
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hx, hm⟩ := h
    obtain ⟨c1, -, n1⟩ := countAt_sound hx ha hsym hA
    obtain ⟨c2, -, -⟩ := countAt_sound hx hb hsym hA
    rw [card_between _ c1 c2 n1, hm]
  · exact absurd h (by simp)

end RealFP.Lin
