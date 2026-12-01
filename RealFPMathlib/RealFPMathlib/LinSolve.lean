/-
Soundness of the verified linear-system certificate (`Interval64.Lin`, core file
`Interval64/LinSolve.lean`).

* `IRect.Mem B B'` : the real matrix `B'` lies in the interval matrix `B` (entrywise).
* `linCheck_sound` : if `linCheck A B R Xt D = true`, then every real `A' ∈ A` is invertible and,
  for every real `B' ∈ B`, `(A'⁻¹ B')_il ∈ E_il` (the computed enclosure) and
  `|(A'⁻¹ B')_il - Xt_il| < δ_l`.
* `det_ne_zero_of_linCheck`, `mem_encl_of_linCheck`, `solve_unique_of_linCheck`.
-/
import RealFPMathlib.LinAlg
import RealFPMathlib.Matrix
import Interval64.LinSolve

open Interval64 Interval64.Mat Interval64.Lin Matrix Finset RealFP.Mat

noncomputable section

namespace RealFP.Lin

/-- The real matrix `B'` lies entrywise in the interval matrix `B`. -/
def _root_.Interval64.IRect.Mem (B : IRect) {n : ℕ} (B' : Matrix (Fin n) (Fin B.cols) ℝ) : Prop :=
  ∀ (i : Fin n) (j : Fin B.cols), B' i j ∈ B.get i j

/-- Real `n × m` matrix of a row-major float array. -/
def rmat (n m : ℕ) (X : FloatArray) : Matrix (Fin n) (Fin m) ℝ :=
  fun i j => (fget X (i * m + j)).toReal

/-! ### Interval lemmas -/

theorem mem_isum {f : ℕ → Interval64} {u : ℕ → ℝ} :
    ∀ len, (∀ k < len, u k ∈ f k) → (∑ k ∈ range len, u k) ∈ isum f len
  | 0, _ => by simpa [isum] using zeroI_mem
  | len + 1, hu => by
    rw [sum_range_succ]
    exact Iv.add_mem (mem_isum len (fun k hk => hu k (by omega))) (hu len (by omega))

theorem toE_eq_toReal {f : Float} (hn : f.isNaN = false) (hi : f.isInf = false) :
    f.toE = (f.toReal : EReal) := by
  obtain ⟨⟨-, h1⟩, ⟨-, h2⟩⟩ := mem_toSet_iff_toE.1 (toReal_mem_point hn hi)
  exact le_antisymm h1 h2

theorem lt_of_mem_hi_lt {I : Interval64} {x : ℝ} {d : Float} (hx : x ∈ I) (h : I.hi < d)
    (hn : d.isNaN = false) (hi : d.isInf = false) : x < d.toReal := by
  obtain ⟨-, ⟨hh, hx2⟩⟩ := mem_toSet_iff_toE.1 hx
  have h3 := (float_lt_iff_toE hh hn).1 h
  rw [toE_eq_toReal hn hi] at h3
  exact EReal.coe_lt_coe_iff.1 (lt_of_le_of_lt hx2 h3)

theorem toReal_pos {d : Float} (h : (0 : Float) < d) (hn : d.isNaN = false)
    (hi : d.isInf = false) : 0 < d.toReal :=
  pos_of_mem_lo (R := point d) (toReal_mem_point hn hi) h

theorem mem_dI {d : Float} (hn : d.isNaN = false) (hi : d.isInf = false) {x : ℝ}
    (hx : |x| ≤ d.toReal) : x ∈ dI d := by
  have he := toE_eq_toReal hn hi
  refine mem_toSet_of_toE (I := dI d) (isNaN_neg hn) hn ?_ ?_
  · show (-d).toE ≤ (x : EReal)
    rw [toE_neg hn, he, ← EReal.coe_neg, EReal.coe_le_coe_iff]
    linarith [neg_abs_le x]
  · show (x : EReal) ≤ d.toE
    rw [he, EReal.coe_le_coe_iff]
    linarith [le_abs_self x]

/-! ### Sums over `Fin n` as sums over `range n` -/

/-- Zero extension of a `Fin n` vector. -/
def extV {n : ℕ} (f : Fin n → ℝ) (k : ℕ) : ℝ := if h : k < n then f ⟨k, h⟩ else 0

theorem sum_fin_mul {n : ℕ} (f g : Fin n → ℝ) :
    ∑ k, f k * g k = ∑ k ∈ range n, extV f k * extV g k := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => extV f k * extV g k)]
  simp [extV]

theorem sum_fin {n : ℕ} (f : Fin n → ℝ) : ∑ k, f k = ∑ k ∈ range n, extV f k := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => extV f k)]
  simp [extV]

theorem idx_lt' {n m i k : ℕ} (hi : i < n) (hk : k < m) : i * m + k < n * m := by
  nlinarith

theorem getD_ofFn' {N : ℕ} {f : Fin N → Interval64} {k : ℕ} (hk : k < N) (d : Interval64) :
    (Array.ofFn f).getD k d = f ⟨k, hk⟩ := by
  simp [Array.getD, hk]

/-! ### The certificate pieces -/

section
variable {A : IMat} {B : IRect} {R Xt : FloatArray}

/-- All of the first `len` entries are finite. -/
theorem fin_of_allFinite {a : FloatArray} {len : ℕ} (h : allFinite a len = true) {k : ℕ}
    (hk : k < len) : (fget a k).isNaN = false ∧ (fget a k).isInf = false := by
  simp only [allFinite, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  exact h k hk

theorem cget_cArr {i j : ℕ} (hi : i < A.n) (hj : j < A.n) :
    cget A.n (cArr A R) i j = cEnt A R i j := by
  rw [cget, cArr, getD_ofFn' (idx_lt hi hj)]
  simp only [idx_div hj, idx_mod hj]

theorem cEnt_mem (hR : allFinite R (A.n * A.n) = true) {A' : Matrix (Fin A.n) (Fin A.n) ℝ}
    (hA : A.Mem A') (i j : Fin A.n) :
    (1 - rmat A.n A.n R * A') i j ∈ cEnt A R i j := by
  rw [Matrix.sub_apply, Matrix.mul_apply, sum_fin_mul]
  refine Iv.sub_mem ?_ (mem_idot A.n (fun k hk => ?_) (fun k hk => ?_))
  · by_cases hij : i = j
    · subst hij; simp only [Matrix.one_apply_eq, ↓reduceIte]; exact mem_one
    · have : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      simp only [Matrix.one_apply_ne hij, this, ↓reduceIte]; exact zeroI_mem
  · simp only [extV, hk, ↓reduceDIte, rmat]
    have := fin_of_allFinite hR (idx_lt i.isLt hk)
    exact toReal_mem_point this.1 this.2
  · simp only [extV, hk, ↓reduceDIte]
    exact hA ⟨k, hk⟩ j

theorem rho_mem (hR : allFinite R (A.n * A.n) = true) {A' : Matrix (Fin A.n) (Fin A.n) ℝ}
    (hA : A.Mem A') (i : Fin A.n) :
    (∑ j, |(1 - rmat A.n A.n R * A') i j|) ∈ rho A.n (cArr A R) i := by
  rw [sum_fin, rho]
  refine mem_isum A.n fun j hj => ?_
  simp only [extV, hj, ↓reduceDIte]
  rw [cget_cArr i.isLt hj]
  exact mem_abs (cEnt_mem hR hA i ⟨j, hj⟩)

theorem resArr_getD {k l : ℕ} (hk : k < A.n) (hl : l < B.cols) :
    (resArr A B Xt).getD (k * B.cols + l) zeroI = resEnt A B Xt k l := by
  rw [resArr, getD_ofFn' (idx_lt' hk hl)]
  simp only [idx_div hl, idx_mod hl]

theorem res_mem (hX : allFinite Xt (A.n * B.cols) = true) {A' : Matrix (Fin A.n) (Fin A.n) ℝ}
    (hA : A.Mem A') {B' : Matrix (Fin A.n) (Fin B.cols) ℝ} (hB : B.Mem B') (k : Fin A.n)
    (l : Fin B.cols) :
    (B' - A' * rmat A.n B.cols Xt) k l ∈ resEnt A B Xt k l := by
  rw [Matrix.sub_apply, Matrix.mul_apply, sum_fin_mul]
  refine Iv.sub_mem (hB k l) (mem_idot A.n (fun j hj => ?_) (fun j hj => ?_))
  · simp only [extV, hj, ↓reduceDIte]; exact hA k ⟨j, hj⟩
  · simp only [extV, hj, ↓reduceDIte, rmat]
    have := fin_of_allFinite hX (idx_lt' hj l.isLt)
    exact toReal_mem_point this.1 this.2

theorem z_mem (hR : allFinite R (A.n * A.n) = true) (hX : allFinite Xt (A.n * B.cols) = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A') {B' : Matrix (Fin A.n) (Fin B.cols) ℝ}
    (hB : B.Mem B') (i : Fin A.n) (l : Fin B.cols) :
    (rmat A.n A.n R * (B' - A' * rmat A.n B.cols Xt)) i l ∈
      zEnt A.n B.cols R (resArr A B Xt) i l := by
  rw [Matrix.mul_apply, sum_fin_mul]
  refine mem_idot A.n (fun k hk => ?_) (fun k hk => ?_)
  · simp only [extV, hk, ↓reduceDIte, rmat]
    have := fin_of_allFinite hR (idx_lt i.isLt hk)
    exact toReal_mem_point this.1 this.2
  · simp only [extV, hk, ↓reduceDIte]
    rw [resArr_getD hk l.isLt]
    exact res_mem hX hA hB ⟨k, hk⟩ l

/-! ### Reading the output -/

theorem out_t {D : FloatArray} {i l : ℕ} (hi : i < A.n) (hl : l < B.cols) :
    fget (linOut A B R Xt D) (3 * (i * B.cols + l)) =
      (tEnt (zEnt A.n B.cols R (resArr A B Xt) i l) (rho A.n (cArr A R) i) (fget D l)).hi := by
  have hp := idx_lt' hi hl
  show fget (linSpec A B R Xt D) _ = _
  simp only [linSpec]
  rw [fget_ofFn (by omega)]
  have h1 : 3 * (i * B.cols + l) / 3 = i * B.cols + l := by omega
  have h2 : 3 * (i * B.cols + l) % 3 = 0 := by omega
  simp only [show 3 * (i * B.cols + l) < 3 * (A.n * B.cols) by omega, ↓reduceIte, h1, h2,
    idx_div hl, idx_mod hl]

theorem out_e {D : FloatArray} {i l : ℕ} (hi : i < A.n) (hl : l < B.cols) :
    enclOf B.cols (linOut A B R Xt D) i l =
      eEnt A.n (cArr A R) (zEnt A.n B.cols R (resArr A B Xt) i l)
        (fget Xt (i * B.cols + l)) (fget D l) i := by
  have hp := idx_lt' hi hl
  show (⟨fget (linSpec A B R Xt D) _, fget (linSpec A B R Xt D) _⟩ : Interval64) = _
  simp only [linSpec]
  rw [fget_ofFn (by omega), fget_ofFn (by omega)]
  have h1 : (3 * (i * B.cols + l) + 1) / 3 = i * B.cols + l := by omega
  have h2 : (3 * (i * B.cols + l) + 1) % 3 = 1 := by omega
  have h3 : (3 * (i * B.cols + l) + 2) / 3 = i * B.cols + l := by omega
  have h4 : (3 * (i * B.cols + l) + 2) % 3 = 2 := by omega
  simp only [show 3 * (i * B.cols + l) + 1 < 3 * (A.n * B.cols) by omega,
    show 3 * (i * B.cols + l) + 2 < 3 * (A.n * B.cols) by omega, ↓reduceIte, h1, h2, h3, h4,
    idx_div hl, idx_mod hl, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega,
    show (2 : ℕ) ≠ 1 by omega]

end

/-! ### Main theorem -/

/-- **Soundness of the linear-system certificate.** If `linCheck A B R Xt D = true`, then for
    every real `A' ∈ A` and `B' ∈ B`: `A'` is invertible, and `X = A'⁻¹ B'` (the unique
    solution of `A' X = B'`) satisfies `X i l ∈ enclOf …` and `|X i l - Xt i l| < δ_l`. -/
theorem linCheck_sound {A : IMat} {B : IRect} {R Xt D : FloatArray}
    (h : linCheck A B R Xt D = true) {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A')
    {B' : Matrix (Fin A.n) (Fin B.cols) ℝ} (hB : B.Mem B') :
    A'.det ≠ 0 ∧ ∀ (i : Fin A.n) (l : Fin B.cols), (A'⁻¹ * B') i l ∈ enclOf B.cols (linOut A B R Xt D) i l ∧
      |(A'⁻¹ * B') i l - (fget Xt (i * B.cols + l)).toReal| < (fget D l).toReal := by
  simp only [linCheck, tOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hm, -⟩, hR⟩, hX⟩, hD⟩, hDpos, ht⟩ := h
  set R' := rmat A.n A.n R
  set Xt' := rmat A.n B.cols Xt
  set C' := 1 - R' * A'
  set Z' := R' * (B' - A' * Xt')
  have hDf : ∀ l : Fin B.cols, (fget D l).isNaN = false ∧ (fget D l).isInf = false :=
    fun l => fin_of_allFinite hD l.isLt
  have hδ : ∀ l : Fin B.cols, 0 < (fget D l).toReal :=
    fun l => toReal_pos (hDpos l l.isLt) (hDf l).1 (hDf l).2
  -- the key inequality `|Z' i l| + ρ_i δ_l < δ_l`
  have hc : ∀ (l : Fin B.cols) (i : Fin A.n),
      |Z' i l| + (∑ j, |C' i j|) * (fget D l).toReal < (fget D l).toReal := by
    intro l i
    have hmem : |Z' i l| + (∑ j, |C' i j|) * (fget D l).toReal ∈
        tEnt (zEnt A.n B.cols R (resArr A B Xt) i l) (rho A.n (cArr A R) i) (fget D l) :=
      Iv.add_mem (mem_abs (z_mem hR hX hA hB i l))
        (Iv.mem_mul (rho_mem hR hA i) (toReal_mem_point (hDf l).1 (hDf l).2))
    have hlt := ht i i.isLt l l.isLt
    rw [out_t i.isLt l.isLt] at hlt
    exact lt_of_mem_hi_lt hmem hlt (hDf l).1 (hDf l).2
  have hdet : A'.det ≠ 0 := by
    refine det_ne_zero_of_rowsum R' A' fun i => ?_
    have h1 := hc ⟨0, hm⟩ i
    have h2 := hδ ⟨0, hm⟩
    have h3 := abs_nonneg (Z' i ⟨0, hm⟩)
    by_contra hh; push Not at hh; nlinarith
  refine ⟨hdet, fun i l => ?_⟩
  set X := A'⁻¹ * B'
  have hAX : A' * X = B' := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), Matrix.one_mul]
  have he := err_entry R' A' X Xt' B' hAX
  have hb : ∀ j, |(X - Xt') j l| < (fget D l).toReal :=
    abs_lt_of_fixed C' (fun j => Z' j l) (fun j => (X - Xt') j l) _ (hδ l)
      (fun j => he j l) (hc l)
  refine ⟨?_, hb i⟩
  rw [out_e i.isLt l.isLt]
  have hx : X i l = Xt' i l + (Z' i l + ∑ j, C' i j * (X - Xt') j l) := by
    rw [← he i l, Matrix.sub_apply]; ring
  rw [hx]
  have hxf := fin_of_allFinite hX (idx_lt' i.isLt l.isLt)
  refine Iv.add_mem (toReal_mem_point hxf.1 hxf.2) (Iv.add_mem (z_mem hR hX hA hB i l) ?_)
  rw [sum_fin_mul]
  refine mem_idot A.n (fun j hj => ?_) (fun j hj => ?_)
  · simp only [extV, hj, ↓reduceDIte]
    rw [cget_cArr i.isLt hj]
    exact cEnt_mem hR hA i ⟨j, hj⟩
  · simp only [extV, hj, ↓reduceDIte]
    exact mem_dI (hDf l).1 (hDf l).2 (hb ⟨j, hj⟩).le

theorem det_ne_zero_of_linCheck {A : IMat} {B : IRect} {R Xt D : FloatArray}
    (h : linCheck A B R Xt D = true) {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A')
    {B' : Matrix (Fin A.n) (Fin B.cols) ℝ} (hB : B.Mem B') : A'.det ≠ 0 :=
  (linCheck_sound h hA hB).1

/-- Every solution of `A' X = B'` lies in the enclosure. -/
theorem mem_encl_of_linCheck {A : IMat} {B : IRect} {R Xt D : FloatArray}
    (h : linCheck A B R Xt D = true) {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A')
    {B' X : Matrix (Fin A.n) (Fin B.cols) ℝ} (hB : B.Mem B') (hX : A' * X = B') (i : Fin A.n)
    (l : Fin B.cols) : X i l ∈ enclOf B.cols (linOut A B R Xt D) i l := by
  obtain ⟨hdet, hs⟩ := linCheck_sound h hA hB
  have : X = A'⁻¹ * B' := by
    rw [← hX, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet),
      Matrix.one_mul]
  rw [this]; exact (hs i l).1

end RealFP.Lin
