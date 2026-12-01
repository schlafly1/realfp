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



/-- `solveCheck A B = true` (e.g. by `native_decide`) → every real `A' ∈ A` is invertible. -/
theorem det_ne_zero_of_solveCheck {A : IMat} {B : IRect} (h : solveCheck A B = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A') {B' : Matrix (Fin A.n) (Fin B.cols) ℝ}
    (hB : B.Mem B') : A'.det ≠ 0 :=
  det_ne_zero_of_linCheck h hA hB

/-! ### Rational bounds, vectors, inverses -/

theorem bounds_of_certWithin {A : IMat} {B : IRect} {c : LinCert} {bnds : List Bound}
    (h : certWithin A B c bnds = true) {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A')
    {B' X : Matrix (Fin A.n) (Fin B.cols) ℝ} (hB : B.Mem B') (hX : A' * X = B') :
    A'.det ≠ 0 ∧ ∀ (i : Fin A.n) (l : Fin B.cols) (lo hi : ℚ), ((i : ℕ), (l : ℕ), lo, hi) ∈ bnds →
      (lo : ℝ) ≤ X i l ∧ X i l ≤ (hi : ℝ) := by
  simp only [certWithin, Bool.and_eq_true] at h
  obtain ⟨hc, hb⟩ := h
  refine ⟨det_ne_zero_of_linCheck hc hA hB, fun i l lo hi hmem => ?_⟩
  have hx := mem_encl_of_linCheck hc hA hB hX i l
  simp only [boundsOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨-, h1⟩, h2⟩ := hb _ hmem
  exact ⟨ge_of_mem_loGe hx h1, le_of_mem_hiLe hx h2⟩

/-- `solveWithin A B bnds = true` (e.g. by `native_decide`) → for real `A' ∈ A`, `B' ∈ B`,
    `A'` is invertible and every solution of `A' X = B'` obeys the bounds. -/
theorem bounds_of_solveWithin {A : IMat} {B : IRect} {bnds : List Bound}
    (h : solveWithin A B bnds = true) {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A')
    {B' X : Matrix (Fin A.n) (Fin B.cols) ℝ} (hB : B.Mem B') (hX : A' * X = B') :
    A'.det ≠ 0 ∧ ∀ (i : Fin A.n) (l : Fin B.cols) (lo hi : ℚ), ((i : ℕ), (l : ℕ), lo, hi) ∈ bnds →
      (lo : ℝ) ≤ X i l ∧ X i l ≤ (hi : ℝ) :=
  bounds_of_certWithin h hA hB hX

/-- Column-vector form: if `B` has one column, every solution of `A' x = b'` (`b' ∈ B`)
    obeys the bounds `(i, 0, lo, hi)`. -/
theorem vec_bounds_of_solveWithin {A : IMat} {B : IRect} {bnds : List Bound}
    (h : solveWithin A B bnds = true) (hc : B.cols = 1) {A' : Matrix (Fin A.n) (Fin A.n) ℝ}
    (hA : A.Mem A') {b x : Fin A.n → ℝ} (hb : ∀ i : Fin A.n, b i ∈ B.get i 0)
    (hx : A' *ᵥ x = b) :
    A'.det ≠ 0 ∧ ∀ (i : Fin A.n) (lo hi : ℚ), ((i : ℕ), 0, lo, hi) ∈ bnds →
      (lo : ℝ) ≤ x i ∧ x i ≤ (hi : ℝ) := by
  have h0 : 0 < B.cols := by omega
  obtain ⟨hd, hbd⟩ := bounds_of_solveWithin (B' := Matrix.of fun i _ => b i) (X := Matrix.of fun i _ => x i) h hA
    (fun i j => by
      have : (j : ℕ) = 0 := by have := j.isLt; omega
      rw [this]; exact hb i)
    (by
      ext i j
      rw [Matrix.mul_apply]
      have := congrFun hx i
      simpa [Matrix.mulVec, dotProduct] using this)
  exact ⟨hd, fun i lo hi hm => by simpa using hbd i ⟨0, h0⟩ lo hi hm⟩

theorem eye_cols (n : ℕ) : (IRect.eye n).cols = n := rfl

theorem one_mem_eye (n : ℕ) (i : Fin n) (j : Fin (IRect.eye n).cols) :
    (1 : Matrix (Fin n) (Fin n) ℝ) i (Fin.cast (eye_cols n) j) ∈ (IRect.eye n).get i j := by
  have hi := i.isLt
  have hj : (j : ℕ) < n := j.isLt
  show _ ∈ (⟨fget (IRect.eye n).lo (i * n + j), fget (IRect.eye n).hi (i * n + j)⟩ : Interval64)
  simp only [IRect.eye, IRect.ofFn]
  rw [fget_ofFn (idx_lt hi hj), fget_ofFn (idx_lt hi hj)]
  simp only [idx_div hj, idx_mod hj]
  by_cases hij : (i : ℕ) = j
  · have : i = Fin.cast (eye_cols n) j := Fin.ext hij
    rw [← this]; simp only [Matrix.one_apply_eq, hij, ↓reduceIte]; exact mem_one
  · have : i ≠ Fin.cast (eye_cols n) j := fun h => hij (congrArg Fin.val h)
    simp only [Matrix.one_apply_ne this, hij, ↓reduceIte]; exact zeroI_mem

/-- Inverse bounds: `solveWithin A (IRect.eye A.n) bnds = true` → every real `A' ∈ A` is
    invertible and `A'⁻¹ i j ∈ [lo, hi]` for each requested `(i, j, lo, hi)`. -/
theorem inv_bounds_of_solveWithin {A : IMat} {bnds : List Bound}
    (h : solveWithin A (IRect.eye A.n) bnds = true) {A' : Matrix (Fin A.n) (Fin A.n) ℝ}
    (hA : A.Mem A') :
    A'.det ≠ 0 ∧ ∀ (i j : Fin A.n) (lo hi : ℚ), ((i : ℕ), (j : ℕ), lo, hi) ∈ bnds →
      (lo : ℝ) ≤ A'⁻¹ i j ∧ A'⁻¹ i j ≤ (hi : ℝ) := by
  have hB : (IRect.eye A.n).Mem (n := A.n)
      (Matrix.of fun i j => (1 : Matrix (Fin A.n) (Fin A.n) ℝ) i (Fin.cast (eye_cols A.n) j)) :=
    fun i j => one_mem_eye A.n i j
  obtain ⟨hd, hbd⟩ := bounds_of_solveWithin (X := Matrix.of fun i j => A'⁻¹ i (Fin.cast (eye_cols A.n) j))
    h hA hB (by
      ext i j
      rw [Matrix.mul_apply]
      have := congrFun (congrFun (Matrix.mul_nonsing_inv A' (isUnit_iff_ne_zero.2
        (det_ne_zero_of_linCheck (B := IRect.eye A.n) (by
          simp only [solveWithin, certWithin, Bool.and_eq_true] at h; exact h.1) hA hB))) i)
        (Fin.cast (eye_cols A.n) j)
      simpa [Matrix.mul_apply] using this)
  refine ⟨hd, fun i j lo hi hm => ?_⟩
  have := hbd i (Fin.cast (eye_cols A.n).symm j) lo hi (by simpa using hm)
  simpa using this


/-! ### Membership for matrices built from rationals -/

theorem rect_get_ofFn {r c : ℕ} {f : ℕ → ℕ → Interval64} {i j : ℕ} (hi : i < r) (hj : j < c) :
    (IRect.ofFn r c f).get i j = f i j := by
  simp only [IRect.get, IRect.ofFn]
  rw [fget_ofFn (idx_lt' hi hj), fget_ofFn (idx_lt' hi hj)]
  simp only [idx_div hj, idx_mod hj]

theorem mem_ratIv {lo hi : ℚ} {x : ℝ} (h1 : (lo : ℝ) ≤ x) (h2 : x ≤ (hi : ℝ)) :
    x ∈ ratIv lo hi := by
  obtain ⟨⟨hl, hl'⟩, -⟩ := mem_toSet_iff_toE.1 (ratCoe_mem lo)
  obtain ⟨-, ⟨hh, hh'⟩⟩ := mem_toSet_iff_toE.1 (ratCoe_mem hi)
  exact mem_toSet_of_toE (I := ratIv lo hi) hl hh
    (hl'.trans (EReal.coe_le_coe_iff.2 h1)) ((EReal.coe_le_coe_iff.2 h2).trans hh')

theorem boxMat_mem {n : ℕ} {lo hi : ℕ → ℕ → ℚ} {A' : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ i j : Fin n, (lo i j : ℝ) ≤ A' i j ∧ A' i j ≤ hi i j) : (boxMat n lo hi).Mem A' := by
  intro i j
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  change i < n at hi
  change j < n at hj
  show A' ⟨i, hi⟩ ⟨j, hj⟩ ∈ (IMat.ofFn n _).get i j
  rw [get_ofFn hi hj]
  exact mem_ratIv (h ⟨i, hi⟩ ⟨j, hj⟩).1 (h ⟨i, hi⟩ ⟨j, hj⟩).2

theorem ratMat_mem (n : ℕ) (q : ℕ → ℕ → ℚ) :
    (ratMat n q).Mem (Matrix.of fun i j : Fin n => ((q i j : ℚ) : ℝ)) := by
  intro i j
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  change i < n at hi
  change j < n at hj
  show ((q i j : ℚ) : ℝ) ∈ (IMat.ofFn n _).get i j
  rw [get_ofFn hi hj]
  exact ratCoe_mem _

theorem boxRect_mem {r c : ℕ} {lo hi : ℕ → ℕ → ℚ} {B' : Matrix (Fin r) (Fin c) ℝ}
    (h : ∀ (i : Fin r) (j : Fin c), (lo i j : ℝ) ≤ B' i j ∧ B' i j ≤ hi i j) :
    (boxRect r c lo hi).Mem (n := r) B' := by
  intro i j
  obtain ⟨j, hj⟩ := j
  change j < c at hj
  show B' i ⟨j, hj⟩ ∈ (IRect.ofFn r c _).get i j
  rw [rect_get_ofFn i.isLt hj]
  exact mem_ratIv (h i ⟨j, hj⟩).1 (h i ⟨j, hj⟩).2

theorem ratRect_mem (r c : ℕ) (q : ℕ → ℕ → ℚ) :
    (ratRect r c q).Mem (n := r) (Matrix.of fun (i : Fin r) (j : Fin c) => ((q i j : ℚ) : ℝ)) := by
  intro i j
  obtain ⟨j, hj⟩ := j
  change j < c at hj
  show ((q i j : ℚ) : ℝ) ∈ (IRect.ofFn r c _).get i j
  rw [rect_get_ofFn i.isLt hj]
  exact ratCoe_mem _

/-- Column vector `b` with rational entries `q i 0`: `b i ∈ (ratRect n 1 q).get i 0`. -/
theorem ratRect_vec_mem (n : ℕ) (q : ℕ → ℕ → ℚ) (i : Fin n) :
    ((q i 0 : ℚ) : ℝ) ∈ (ratRect n 1 q).get i 0 := by
  rw [ratRect, rect_get_ofFn i.isLt (by omega)]
  exact ratCoe_mem _

theorem boxRect_vec_mem {n : ℕ} {lo hi : ℕ → ℕ → ℚ} {b : Fin n → ℝ}
    (h : ∀ i : Fin n, (lo i 0 : ℝ) ≤ b i ∧ b i ≤ hi i 0) (i : Fin n) :
    b i ∈ (boxRect n 1 lo hi).get i 0 := by
  rw [boxRect, rect_get_ofFn i.isLt (by omega)]
  exact mem_ratIv (h i).1 (h i).2

end RealFP.Lin
