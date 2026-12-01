/-
Soundness of the double-double residual linear-system certificate
(`Interval64.Lin.linCheck128`).

The argument is the same as `linCheck_sound`: any enclosure of `I - R A` and of
`R (B - A Xt)` yields the contraction `|Z| + ρ δ < δ`, hence invertibility and
the stated enclosure of `A⁻¹ B`. The residual is computed in `Interval128` and
hulled to binary64 for the output; `mem_toInterval64` transfers membership.
-/
import RealFPMathlib.LinSolve
import RealFPMathlib.Ops
import RealFPMathlib.I128Mem
import Interval64.LinSolve128

open Interval64 Interval64.Mat Interval64.Lin Interval128
open Matrix Finset RealFP.Mat RealFP.I128 RealFP.Lin
open Interval64.Spec Interval64Proofs.Value Interval64Proofs.FloatBits

noncomputable section

namespace RealFP.Lin

/-- The real matrix `A'` lies entrywise in the `Interval128` matrix `A`. -/
def _root_.Interval64.IMat128.Mem (A : IMat128) (A' : Matrix (Fin A.n) (Fin A.n) ℝ) : Prop :=
  ∀ (i j : Fin A.n), A' i j ∈ toSet (A.get i j)

/-- The real matrix `B'` lies entrywise in the `Interval128` matrix `B`. -/
def _root_.Interval64.IRect128.Mem (B : IRect128) {n : ℕ}
    (B' : Matrix (Fin n) (Fin B.cols) ℝ) : Prop :=
  ∀ (i : Fin n) (j : Fin B.cols), B' i j ∈ toSet (B.get i j)

/-- Real `n × m` matrix of a double-double array (`hi.toReal + lo.toReal`). -/
def rmatDD (n m : ℕ) (X : DDRect) : Matrix (Fin n) (Fin m) ℝ :=
  fun i j => (fget X.hi (i * m + j)).toReal + (fget X.lo (i * m + j)).toReal

theorem fv_toReal {f : Float} (hn : f.isNaN = false) (hi : f.isInf = false) :
    Fv f f.toReal := by
  have hb : f.toE ≠ ⊥ := fun h => by
    have := (isInf_iff_toE (f := f)).2 ⟨Or.inr h, hn⟩; rw [hi] at this; exact absurd this (by simp)
  have ht : f.toE ≠ ⊤ := fun h => by
    have := (isInf_iff_toE (f := f)).2 ⟨Or.inl h, hn⟩; rw [hi] at this; exact absurd this (by simp)
  obtain ⟨q, hq, -⟩ := exists_rat_of_toE hn hb ht
  unfold Fv
  rw [toReal?_of_bitsToRat? hq, toReal_of_bitsToRat? hq]

theorem mem_ddpt {h l : Float} (hn1 : h.isNaN = false) (hi1 : h.isInf = false)
    (hn2 : l.isNaN = false) (hi2 : l.isInf = false) :
    h.toReal + l.toReal ∈ toSet (⟨h, l, h, l⟩ : Interval128) := by
  have fh := fv_toReal hn1 hi1
  have fl := fv_toReal hn2 hi2
  refine mem_toSet_iff.2 ⟨?_, ?_⟩
  · exact Or.inl ⟨h.toReal, l.toReal, fh, fl, le_rfl⟩
  · exact Or.inl ⟨h.toReal, l.toReal, fh, fl, le_rfl⟩

theorem mem_zero128 : (0 : ℝ) ∈ toSet zero128 := I128.mem_point fv_zero

theorem isInf_one : (1 : Float).isInf = false := by
  have h : ¬ ((1 : Float).toE = ⊤ ∨ (1 : Float).toE = ⊥) := by
    rw [toE_one]
    intro h'; rcases h' with h' | h'
    · exact (EReal.coe_ne_top (1 : ℝ)) (by exact_mod_cast h')
    · exact (EReal.coe_ne_bot (1 : ℝ)) (by exact_mod_cast h')
  exact Bool.eq_false_iff.2 (fun ht => h ((isInf_iff_toE (f := (1 : Float))).1 ht).1)

theorem toReal_one : (1 : Float).toReal = 1 := by
  rw [toReal_of_bitsToRat? (q := 1) (by decide +kernel)]; simp

theorem mem_one128 : (1 : ℝ) ∈ toSet (Interval128.point 1) := by
  have := I128.mem_point (fv_toReal isNaN_one isInf_one)
  rwa [toReal_one] at this

theorem mem_isum128 {f : ℕ → Interval128} {u : ℕ → ℝ} :
    ∀ len, (∀ k < len, u k ∈ toSet (f k)) → (∑ k ∈ range len, u k) ∈ toSet (isum128 f len)
  | 0, _ => by simpa [isum128] using mem_zero128
  | len + 1, hu => by
    rw [sum_range_succ]
    exact mem_add (mem_isum128 len (fun k hk => hu k (by omega))) (hu len (by omega))

theorem mem_idot128 {f g : ℕ → Interval128} {u v : ℕ → ℝ} :
    ∀ len, (∀ k < len, u k ∈ toSet (f k)) → (∀ k < len, v k ∈ toSet (g k)) →
      (∑ k ∈ range len, u k * v k) ∈ toSet (idot128 f g len)
  | 0, _, _ => by simpa [idot128] using mem_zero128
  | len + 1, hu, hv => by
    rw [sum_range_succ]
    exact mem_add (mem_idot128 len (fun k hk => hu k (by omega)) (fun k hk => hv k (by omega)))
      (mem_mul (hu len (by omega)) (hv len (by omega)))

theorem abs_le_max_neg {a x b : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) : |x| ≤ max (-a) b := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; exact le_max_of_le_right h2
  · rw [abs_of_nonpos hx]; exact le_max_of_le_left (neg_le_neg_iff.mpr h1)

theorem mem_abs128 {X : Interval128} {x : ℝ} (hx : x ∈ toSet X) :
    |x| ∈ toSet (Interval128.abs X) := by
  unfold Interval128.abs
  by_cases hf : X.isFin = true
  · simp only [hf, ↓reduceIte]
    obtain ⟨a1, a2, a3, a4, fa1, fa2, fa3, fa4⟩ := isFin_vals hf
    have hx1 : a1 + a2 ≤ x := loIn_val hx.1 fa1 fa2
    have hx2 : x ≤ a3 + a4 := hiIn_val hx.2 fa3 fa4
    by_cases hlo : DD.nonneg X.lh X.ll = true
    · simp only [hlo, ↓reduceIte]
      have : 0 ≤ a1 + a2 := (nonneg_iff fa1 fa2).1 hlo
      have hx0 : 0 ≤ x := le_trans this hx1
      rwa [abs_of_nonneg hx0]
    · simp only [hlo, Bool.false_eq_true, ↓reduceIte]
      by_cases hhi : DD.nonpos X.uh X.ul = true
      · simp only [hhi, ↓reduceIte]
        have : a3 + a4 ≤ 0 := (nonpos_iff fa3 fa4).1 hhi
        have hx0 : x ≤ 0 := le_trans hx2 this
        rw [abs_of_nonpos hx0]
        exact I128.mem_neg hx
      · simp only [hhi, Bool.false_eq_true, ↓reduceIte]
        set u := DD.maxHi ⟨-X.lh, -X.ll⟩ ⟨X.uh, X.ul⟩ with hu_def
        by_cases hu : u.isFin = true
        · simp only [hu, ↓reduceIte]
          have huf : u.hi.isFinite = true ∧ u.lo.isFinite = true := by
            simpa [DD.isFin, Bool.and_eq_true] using hu
          obtain ⟨H, hH⟩ := isFinite_fv huf.1
          obtain ⟨L, hL⟩ := isFinite_fv huf.2
          obtain ⟨A, B, hA, hB, hAle, hBle⟩ := maxHi_ge (a := ⟨-X.lh, -X.ll⟩)
            (b := ⟨X.uh, X.ul⟩) hH hL
          have hA' : A = -(a1 + a2) := by
            obtain ⟨p, q, hp, hq, hpq⟩ := hA
            have : p = -a1 := fv_unique hp (fv_neg fa1)
            have : q = -a2 := fv_unique hq (fv_neg fa2)
            linarith
          have hB' : B = a3 + a4 := by
            obtain ⟨p, q, hp, hq, hpq⟩ := hB
            have : p = a3 := fv_unique hp fa3
            have : q = a4 := fv_unique hq fa4
            linarith
          have hmax : |x| ≤ max (-(a1 + a2)) (a3 + a4) := abs_le_max_neg hx1 hx2
          have hHL : |x| ≤ H + L := by
            rw [← hA', ← hB'] at hmax
            exact le_trans hmax (max_le hAle hBle)
          refine mem_toSet_iff.2 ⟨?_, ?_⟩
          · exact Or.inl ⟨0, 0, fv_zero, fv_zero, by have := abs_nonneg x; linarith⟩
          · exact Or.inl ⟨H, L, hH, hL, hHL⟩
        · simp only [hu, Bool.false_eq_true, ↓reduceIte]
          exact mem_ofInterval64 (mem_abs (mem_toInterval64 hx))
  · simp only [hf, Bool.false_eq_true, ↓reduceIte]
    exact mem_ofInterval64 (mem_abs (mem_toInterval64 hx))

theorem getD_ofFn128 {N : ℕ} {f : Fin N → Interval128} {k : ℕ} (hk : k < N) (d : Interval128) :
    (Array.ofFn f).getD k d = f ⟨k, hk⟩ := by
  simp [Array.getD, hk]

section
variable {A : IMat128} {B : IRect128} {R Xt : DDRect}

theorem fin_of_allFiniteDD {a : DDRect} {len : ℕ} (h : allFiniteDD a len = true) {k : ℕ}
    (hk : k < len) :
    (((fget a.hi k).isNaN = false ∧ (fget a.hi k).isInf = false) ∧
      (fget a.lo k).isNaN = false) ∧ (fget a.lo k).isInf = false := by
  simp only [allFiniteDD, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  exact h k hk

theorem cget_cArr128 {i j : ℕ} (hi : i < A.n) (hj : j < A.n) :
    cget128 A.n (cArr128 A R) i j = cEnt128 A R i j := by
  rw [cget128, cArr128, getD_ofFn128 (idx_lt hi hj)]
  simp only [idx_div hj, idx_mod hj]

theorem mem_R (hR : allFiniteDD R (A.n * A.n) = true) (i k : Fin A.n) :
    rmatDD A.n A.n R i k ∈ toSet (R.ent A.n i k) := by
  have h := fin_of_allFiniteDD hR (idx_lt i.isLt k.isLt)
  have hn1 := h.1.1.1; have hi1 := h.1.1.2; have hn2 := h.1.2; have hi2 := h.2
  simpa [rmatDD, DDRect.ent] using mem_ddpt hn1 hi1 hn2 hi2

theorem mem_Xt (hX : allFiniteDD Xt (A.n * B.cols) = true) (j : Fin A.n) (l : Fin B.cols) :
    rmatDD A.n B.cols Xt j l ∈ toSet (Xt.ent B.cols j l) := by
  have h := fin_of_allFiniteDD hX (idx_lt' j.isLt l.isLt)
  have hn1 := h.1.1.1; have hi1 := h.1.1.2; have hn2 := h.1.2; have hi2 := h.2
  simpa [rmatDD, DDRect.ent] using mem_ddpt hn1 hi1 hn2 hi2

theorem cEnt128_mem (hR : allFiniteDD R (A.n * A.n) = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A') (i j : Fin A.n) :
    (1 - rmatDD A.n A.n R * A') i j ∈ toSet (cEnt128 A R i j) := by
  rw [Matrix.sub_apply, Matrix.mul_apply, sum_fin_mul, cEnt128]
  refine mem_sub ?_ (mem_idot128 A.n (fun k hk => ?_) (fun k hk => ?_))
  · by_cases hij : i = j
    · subst hij; simp only [Matrix.one_apply_eq, ↓reduceIte]
      exact mem_one128
    · have : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      simp only [Matrix.one_apply_ne hij, this, ↓reduceIte]; exact mem_zero128
  · simp only [extV, hk, ↓reduceDIte]; exact mem_R hR i ⟨k, hk⟩
  · simp only [extV, hk, ↓reduceDIte]; exact hA ⟨k, hk⟩ j

theorem rho128_mem (hR : allFiniteDD R (A.n * A.n) = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A') (i : Fin A.n) :
    (∑ j, |(1 - rmatDD A.n A.n R * A') i j|) ∈ toSet (rho128 A.n (cArr128 A R) i) := by
  rw [sum_fin, rho128]
  refine mem_isum128 A.n fun j hj => ?_
  simp only [extV, hj, ↓reduceDIte]
  rw [cget_cArr128 i.isLt hj]
  exact mem_abs128 (cEnt128_mem hR hA i ⟨j, hj⟩)

theorem resArr128_getD {k l : ℕ} (hk : k < A.n) (hl : l < B.cols) :
    (resArr128 A B Xt).getD (k * B.cols + l) zero128 = resEnt128 A B Xt k l := by
  rw [resArr128, getD_ofFn128 (idx_lt' hk hl)]
  simp only [idx_div hl, idx_mod hl]

theorem res128_mem (hX : allFiniteDD Xt (A.n * B.cols) = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A')
    {B' : Matrix (Fin A.n) (Fin B.cols) ℝ} (hB : B.Mem B') (k : Fin A.n) (l : Fin B.cols) :
    (B' - A' * rmatDD A.n B.cols Xt) k l ∈ toSet (resEnt128 A B Xt k l) := by
  rw [Matrix.sub_apply, Matrix.mul_apply, sum_fin_mul, resEnt128]
  refine mem_sub (hB k l) (mem_idot128 A.n (fun j hj => ?_) (fun j hj => ?_))
  · simp only [extV, hj, ↓reduceDIte]; exact hA k ⟨j, hj⟩
  · simp only [extV, hj, ↓reduceDIte]; exact mem_Xt hX ⟨j, hj⟩ l

theorem z128_mem (hR : allFiniteDD R (A.n * A.n) = true)
    (hX : allFiniteDD Xt (A.n * B.cols) = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A')
    {B' : Matrix (Fin A.n) (Fin B.cols) ℝ} (hB : B.Mem B') (i : Fin A.n) (l : Fin B.cols) :
    (rmatDD A.n A.n R * (B' - A' * rmatDD A.n B.cols Xt)) i l ∈
      toSet (zEnt128 A.n B.cols R (resArr128 A B Xt) i l) := by
  rw [Matrix.mul_apply, sum_fin_mul, zEnt128]
  refine mem_idot128 A.n (fun k hk => ?_) (fun k hk => ?_)
  · simp only [extV, hk, ↓reduceDIte]; exact mem_R hR i ⟨k, hk⟩
  · simp only [extV, hk, ↓reduceDIte]
    rw [resArr128_getD hk l.isLt]
    exact res128_mem hX hA hB ⟨k, hk⟩ l



private theorem idx3_lt_branch {n m i l k : ℕ} (hi : i < n) (hl : l < m) (hk : k ≤ 2) :
    3 * (i * m + l) + k < 3 * (n * m) := by
  have hle : i * m + l + 1 ≤ n * m := Nat.succ_le_of_lt (idx_lt' (m := m) hi hl)
  have h3 : 3 * (i * m + l + 1) ≤ 3 * (n * m) := Nat.mul_le_mul_left 3 hle
  have : 3 * (i * m + l) + k < 3 * (i * m + l + 1) := by
    have hs : k + 1 ≤ 3 := Nat.succ_le_succ (Nat.le_trans hk (by decide : 2 ≤ 2))
    have : 3 * (i * m + l) + (k + 1) ≤ 3 * (i * m + l) + 3 := Nat.add_le_add_left hs _
    have eq : 3 * (i * m + l) + 3 = 3 * (i * m + l + 1) := by rw [Nat.mul_succ]
    exact Nat.lt_of_succ_le (eq ▸ this)
  exact Nat.lt_of_lt_of_le this h3

private theorem idx3_lt {n m i l : ℕ} (hi : i < n) (hl : l < m) :
    3 * (i * m + l) < 3 * (n * m) + n :=
  Nat.lt_of_lt_of_le (idx3_lt_branch (k := 0) hi hl (by decide)) (Nat.le_add_right _ _)

private theorem idx3_lt_add {n m i l k : ℕ} (hi : i < n) (hl : l < m) (hk : k ≤ 2) :
    3 * (i * m + l) + k < 3 * (n * m) + n :=
  Nat.lt_of_lt_of_le (idx3_lt_branch hi hl hk) (Nat.le_add_right _ _)

theorem out128_t {D : FloatArray} {i l : ℕ} (hi : i < A.n) (hl : l < B.cols) :
    fget (linOut128 A B R Xt D) (3 * (i * B.cols + l)) =
      (Interval128.toInterval64
        (tEnt128 (zEnt128 A.n B.cols R (resArr128 A B Xt) i l)
          (rho128 A.n (cArr128 A R) i) (fget D l))).hi := by
  have hm : 0 < B.cols := Nat.zero_lt_of_lt hl
  show fget (linSpec128 A B R Xt D) _ = _
  simp only [linSpec128]
  rw [fget_ofFn (idx3_lt hi hl)]
  have h1 : 3 * (i * B.cols + l) / 3 = i * B.cols + l := by omega
  have h2 : 3 * (i * B.cols + l) % 3 = 0 := by omega
  simp only [show 3 * (i * B.cols + l) < 3 * (A.n * B.cols) by exact Nat.mul_lt_mul_of_pos_left (idx_lt' hi hl) (by decide), ↓reduceIte, h1, h2,
    idx_div hl, idx_mod hl]

theorem out128_e {D : FloatArray} {i l : ℕ} (hi : i < A.n) (hl : l < B.cols) :
    enclOf B.cols (linOut128 A B R Xt D) i l =
      Interval128.toInterval64
        (eEnt128 A.n (cArr128 A R) (zEnt128 A.n B.cols R (resArr128 A B Xt) i l)
          (Xt.ent B.cols i l) (fget D l) i) := by
  have hm : 0 < B.cols := Nat.zero_lt_of_lt hl
  show (⟨fget (linSpec128 A B R Xt D) _, fget (linSpec128 A B R Xt D) _⟩ : Interval64) = _
  simp only [linSpec128]
  rw [fget_ofFn (idx3_lt_add hi hl (by decide)), fget_ofFn (idx3_lt_add hi hl (by decide))]
  have h1 : (3 * (i * B.cols + l) + 1) / 3 = i * B.cols + l := by omega
  have h2 : (3 * (i * B.cols + l) + 1) % 3 = 1 := by omega
  have h3 : (3 * (i * B.cols + l) + 2) / 3 = i * B.cols + l := by omega
  have h4 : (3 * (i * B.cols + l) + 2) % 3 = 2 := by omega
  simp only [show 3 * (i * B.cols + l) + 1 < 3 * (A.n * B.cols) by exact idx3_lt_branch hi hl (by decide),
    show 3 * (i * B.cols + l) + 2 < 3 * (A.n * B.cols) by exact idx3_lt_branch hi hl (by decide), ↓reduceIte, h1, h2, h3, h4,
    idx_div hl, idx_mod hl, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega,
    show (2 : ℕ) ≠ 1 by omega]

end

/-- **Soundness of the double-double residual certificate.** If
    `linCheck128 A B R Xt D = true`, then for every real `A' ∈ A` and `B' ∈ B`:
    `A'` is invertible, and `X = A'⁻¹ B'` satisfies `X i l ∈ enclOf …` and
    `|X i l - (Xt i l)| < δ_l`. -/
theorem linCheck128_sound {A : IMat128} {B : IRect128} {R Xt : DDRect} {D : FloatArray}
    (h : linCheck128 A B R Xt D = true) {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A')
    {B' : Matrix (Fin A.n) (Fin B.cols) ℝ} (hB : B.Mem B') :
    A'.det ≠ 0 ∧
      ∀ (i : Fin A.n) (l : Fin B.cols),
        (A'⁻¹ * B') i l ∈ enclOf B.cols (linOut128 A B R Xt D) i l ∧
          |(A'⁻¹ * B') i l - rmatDD A.n B.cols Xt i l| < (fget D l).toReal := by
  simp only [linCheck128, tOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hm, -⟩, hR⟩, hX⟩, hD⟩, hDpos, ht⟩ := h
  set R' := rmatDD A.n A.n R
  set Xt' := rmatDD A.n B.cols Xt
  set C' := 1 - R' * A'
  set Z' := R' * (B' - A' * Xt')
  have hDf : ∀ l : Fin B.cols, (fget D l).isNaN = false ∧ (fget D l).isInf = false :=
    fun l => fin_of_allFinite hD l.isLt
  have hδ : ∀ l : Fin B.cols, 0 < (fget D l).toReal :=
    fun l => toReal_pos (hDpos l l.isLt) (hDf l).1 (hDf l).2
  have hc : ∀ (l : Fin B.cols) (i : Fin A.n),
      |Z' i l| + (∑ j, |C' i j|) * (fget D l).toReal < (fget D l).toReal := by
    intro l i
    have hmem128 : |Z' i l| + (∑ j, |C' i j|) * (fget D l).toReal ∈
        toSet (tEnt128 (zEnt128 A.n B.cols R (resArr128 A B Xt) i l)
          (rho128 A.n (cArr128 A R) i) (fget D l)) :=
      mem_add (mem_abs128 (z128_mem hR hX hA hB i l))
        (I128.mem_mul (rho128_mem hR hA i) (I128.mem_point (fv_toReal (hDf l).1 (hDf l).2)))
    have hmem := mem_toInterval64 hmem128
    have hlt := ht i i.isLt l l.isLt
    rw [out128_t i.isLt l.isLt] at hlt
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
  rw [out128_e i.isLt l.isLt]
  have hx : X i l = Xt' i l + (Z' i l + ∑ j, C' i j * (X - Xt') j l) := by
    rw [← he i l, Matrix.sub_apply]; ring
  rw [hx]
  refine mem_toInterval64 (mem_add (mem_Xt hX i l) (mem_add (z128_mem hR hX hA hB i l) ?_))
  rw [sum_fin_mul]
  refine mem_idot128 A.n (fun j hj => ?_) (fun j hj => ?_)
  · simp only [extV, hj, ↓reduceDIte]
    rw [cget_cArr128 i.isLt hj]
    exact cEnt128_mem hR hA i ⟨j, hj⟩
  · simp only [extV, hj, ↓reduceDIte]
    -- (X - Xt') j l ∈ dI128 (fget D l) = ⟨-d, 0, d, 0⟩ = ofInterval64 (dI d)
    have hdi : (X - Xt') ⟨j, hj⟩ l ∈ dI (fget D l) :=
      mem_dI (hDf l).1 (hDf l).2 (hb ⟨j, hj⟩).le
    have : dI128 (fget D l) = Interval128.ofInterval64 (dI (fget D l)) := rfl
    rw [this]
    exact mem_ofInterval64 hdi

theorem det_ne_zero_of_linCheck128 {A : IMat128} {B : IRect128} {R Xt : DDRect} {D : FloatArray}
    (h : linCheck128 A B R Xt D = true) {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A')
    {B' : Matrix (Fin A.n) (Fin B.cols) ℝ} (hB : B.Mem B') : A'.det ≠ 0 :=
  (linCheck128_sound h hA hB).1

theorem mem_encl_of_linCheck128 {A : IMat128} {B : IRect128} {R Xt : DDRect} {D : FloatArray}
    (h : linCheck128 A B R Xt D = true) {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A')
    {B' : Matrix (Fin A.n) (Fin B.cols) ℝ} (hB : B.Mem B') (i : Fin A.n) (l : Fin B.cols) :
    (A'⁻¹ * B') i l ∈ enclOf B.cols (linOut128 A B R Xt D) i l :=
  (linCheck128_sound h hA hB).2 i l |>.1



theorem get_ofFn128 {n : ℕ} {f : ℕ → ℕ → Interval128} {i j : ℕ} (hi : i < n) (hj : j < n) :
    (IMat128.ofFn n f).get i j = f i j := by
  simp only [IMat128.get, IMat128.ofFn]
  rw [fget_ofFn (idx_lt hi hj), fget_ofFn (idx_lt hi hj),
      fget_ofFn (idx_lt hi hj), fget_ofFn (idx_lt hi hj)]
  simp only [idx_div hj, idx_mod hj]

theorem get_ofFnRect128 {r c : ℕ} {f : ℕ → ℕ → Interval128} {i j : ℕ}
    (hi : i < r) (hj : j < c) : (IRect128.ofFn r c f).get i j = f i j := by
  simp only [IRect128.get, IRect128.ofFn]
  rw [fget_ofFn (idx_lt' hi hj), fget_ofFn (idx_lt' hi hj),
      fget_ofFn (idx_lt' hi hj), fget_ofFn (idx_lt' hi hj)]
  simp only [idx_div hj, idx_mod hj]

theorem ofIMat_mem {A : IMat} {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (h : A.Mem A') :
    (IMat128.ofIMat A).Mem A' := by
  intro i j
  have : (IMat128.ofIMat A).get i j = Interval128.ofInterval64 (A.get i j) :=
    get_ofFn128 i.isLt j.isLt
  rw [this]
  exact mem_ofInterval64 (h i j)

theorem ofIRect_mem {B : IRect} {B' : Matrix (Fin B.rows) (Fin B.cols) ℝ} (h : B.Mem B') :
    (IRect128.ofIRect B).Mem (n := B.rows) B' := by
  intro i j
  have : (IRect128.ofIRect B).get i j = Interval128.ofInterval64 (B.get i j) :=
    get_ofFnRect128 i.isLt j.isLt
  rw [this]
  exact mem_ofInterval64 (h i j)

theorem ratMat128_mem (n : ℕ) (q : ℕ → ℕ → ℚ) :
    (ratMat128 n q).Mem (Matrix.of fun i j : Fin n => ((q i j : ℚ) : ℝ)) := by
  intro i j
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  change i < n at hi
  change j < n at hj
  show ((q i j : ℚ) : ℝ) ∈ toSet ((IMat128.ofFn n _).get i j)
  rw [get_ofFn128 hi hj]
  exact mem_ofRat _

theorem ratRect128_mem (r c : ℕ) (q : ℕ → ℕ → ℚ) :
    (ratRect128 r c q).Mem (n := r)
      (Matrix.of fun (i : Fin r) (j : Fin c) => ((q i j : ℚ) : ℝ)) := by
  intro i j
  obtain ⟨j, hj⟩ := j
  change j < c at hj
  show ((q i j : ℚ) : ℝ) ∈ toSet ((IRect128.ofFn r c _).get i j)
  rw [get_ofFnRect128 i.isLt hj]
  exact mem_ofRat _

theorem eye128_cols (n : ℕ) : (IRect128.eye n).cols = n := rfl

theorem one_mem_eye128 (n : ℕ) (i : Fin n) (j : Fin (IRect128.eye n).cols) :
    (1 : Matrix (Fin n) (Fin n) ℝ) i (Fin.cast (eye128_cols n) j) ∈
      toSet ((IRect128.eye n).get i j) := by
  have hi := i.isLt
  have hj : (j : ℕ) < n := j.isLt
  simp only [IRect128.eye]
  rw [get_ofFnRect128 hi hj]
  by_cases hij : (i : ℕ) = j
  · have : i = Fin.cast (eye128_cols n) j := Fin.ext hij
    rw [← this]; simp only [Matrix.one_apply_eq, hij, ↓reduceIte]; exact mem_one128
  · have : i ≠ Fin.cast (eye128_cols n) j := fun h => hij (congrArg Fin.val h)
    simp only [Matrix.one_apply_ne this, hij, ↓reduceIte]; exact mem_zero128

theorem eye128_mem (n : ℕ) :
    (IRect128.eye n).Mem (n := n)
      (Matrix.of fun i (j : Fin (IRect128.eye n).cols) =>
        (1 : Matrix (Fin n) (Fin n) ℝ) i (Fin.cast (eye128_cols n) j)) :=
  fun i j => one_mem_eye128 n i j

/-- `solveCheck128 A B = true` → every real `A' ∈ A` is invertible. -/
theorem det_ne_zero_of_solveCheck128 {A : IMat128} {B : IRect128}
    (h : solveCheck128 A B = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A')
    {B' : Matrix (Fin A.n) (Fin B.cols) ℝ} (hB : B.Mem B') : A'.det ≠ 0 :=
  det_ne_zero_of_linCheck128 h hA hB

end RealFP.Lin
