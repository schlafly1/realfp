/-
Soundness of the verified eigenvalue enclosure (`Interval64.Lin`, core file
`Interval64/LinEig.lean`).

* `eigCheck_sound` : if `eigCheck A c = true`, then every eigenvalue of every real
  symmetric `A' ∈ A` lies in one of the computed Gershgorin intervals.
* `ev_mem_of_eigCheck` : the same for `IsHermitian.eigenvalues i`.
* `lamMin_ge_of_lamMinGe`, `lamMax_le_of_lamMaxLe`, `posDef_of_eigIsPD`.
* `bounds_of_eigWithin`.
-/
import RealFPMathlib.LinEigAlg
import RealFPMathlib.LinSolve
import Interval64.LinEig
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef

open Interval64 Interval64.Mat Interval64.Lin Matrix Finset RealFP.Mat

noncomputable section

namespace RealFP.Lin

/-! ### Point-matrix and `A X` membership -/

theorem mem_ofFloats {n : ℕ} {X : FloatArray} (hf : allFinite X (n * n) = true) :
    (IMat.ofFloats n X).Mem (rmat n n X) := by
  intro i j
  have hfin := fin_of_allFinite hf (idx_lt i.isLt j.isLt)
  change (fget X (i * n + j)).toReal ∈ _
  exact toReal_mem_point hfin.1 hfin.2

theorem fget_mulXPSpec_lo {A : IMat} {X : FloatArray} {i l : ℕ}
    (hi : i < A.n) (hl : l < A.n) :
    fget (mulXPSpec A X) (2 * (i * A.n + l)) = (axEnt A X i l).lo := by
  have hidx : 2 * (i * A.n + l) < 2 * (A.n * A.n) := by nlinarith
  have hp : (2 * (i * A.n + l)) / 2 = i * A.n + l := by omega
  have h0 : (2 * (i * A.n + l)) % 2 = 0 := by omega
  simp only [mulXPSpec, fget_ofFn hidx, hp, h0, idx_div hl, idx_mod hl]
  simp

theorem fget_mulXPSpec_hi {A : IMat} {X : FloatArray} {i l : ℕ}
    (hi : i < A.n) (hl : l < A.n) :
    fget (mulXPSpec A X) (2 * (i * A.n + l) + 1) = (axEnt A X i l).hi := by
  have hidx : 2 * (i * A.n + l) + 1 < 2 * (A.n * A.n) := by nlinarith
  have hp : (2 * (i * A.n + l) + 1) / 2 = i * A.n + l := by omega
  have h1 : (2 * (i * A.n + l) + 1) % 2 = 1 := by omega
  simp only [mulXPSpec, fget_ofFn hidx, hp, h1, idx_div hl, idx_mod hl]
  simp

theorem mulXP_get {A : IMat} {X : FloatArray} {i l : ℕ} (hi : i < A.n) (hl : l < A.n) :
    (mulXP A X).get i l = axEnt A X i l := by
  have hidx : i * A.n + l < A.n * A.n := idx_lt' hi hl
  simp only [IRect.get, mulXP, fget_ofFn hidx, mulXPOut]
  rw [fget_mulXPSpec_lo hi hl, fget_mulXPSpec_hi hi hl]

theorem mulXP_cols (A : IMat) (X : FloatArray) : (mulXP A X).cols = A.n := rfl

theorem mem_mulXP {A : IMat} {X : FloatArray} {A' : Matrix (Fin A.n) (Fin A.n) ℝ}
    (hA : A.Mem A') (hf : allFinite X (A.n * A.n) = true) (i l : Fin A.n) :
    (A' * rmat A.n A.n X) i l ∈ (mulXP A X).get i l := by
  rw [mulXP_get i.isLt l.isLt, Matrix.mul_apply, sum_fin_mul]
  refine mem_idot A.n (fun k hk => ?_) (fun k hk => ?_)
  · simp only [extV, hk, ↓reduceDIte]
    exact hA i ⟨k, hk⟩
  · have hfin := fin_of_allFinite hf (idx_lt hk l.isLt)
    simp only [extV, hk, ↓reduceDIte, rmat, xent]
    exact toReal_mem_point hfin.1 hfin.2

theorem mem_mulXP_rect {A : IMat} {X : FloatArray} {A' : Matrix (Fin A.n) (Fin A.n) ℝ}
    (hA : A.Mem A') (hf : allFinite X (A.n * A.n) = true) :
    (mulXP A X).Mem (A' * rmat A.n A.n X) :=
  fun i l => mem_mulXP hA hf i (Fin.cast (mulXP_cols A X) l)

theorem eigEncl_get {A : IMat} {c : EigCert} {i : ℕ} (hi : i < A.n) :
    (eigEncl A c).getD i zeroI = gEncl A.n (eigC A c) i := by
  simp only [eigEncl, getD_ofFn hi]

theorem eigC_get {A : IMat} {c : EigCert} {i j : ℕ} (hi : i < A.n) (hj : j < A.n) :
    (eigC A c).getD (i * A.n + j) zeroI =
      enclOf A.n (linOut (IMat.ofFloats A.n c.X) (mulXP A c.X) c.R c.Xt c.D) i j := by
  simp only [eigC, getD_ofFn (idx_lt hi hj), idx_div hj, idx_mod hj]

/-! ### Real comparison of finite endpoints -/

theorem le_of_mem_hi {I : Interval64} {x : ℝ} (hx : x ∈ I)
    (hn : I.hi.isNaN = false) (hi : I.hi.isInf = false) : x ≤ I.hi.toReal := by
  obtain ⟨-, ⟨hh, hx2⟩⟩ := mem_toSet_iff_toE.1 hx
  rw [toE_eq_toReal hn hi] at hx2
  exact EReal.coe_le_coe_iff.1 hx2

theorem ge_of_mem_lo {I : Interval64} {x : ℝ} (hx : x ∈ I)
    (hn : I.lo.isNaN = false) (hi : I.lo.isInf = false) : I.lo.toReal ≤ x := by
  obtain ⟨⟨_, hx1⟩, -⟩ := mem_toSet_iff_toE.1 hx
  rw [toE_eq_toReal hn hi] at hx1
  exact EReal.coe_le_coe_iff.1 hx1

/-! ### Gershgorin interval membership -/

theorem gFinite_of {n : ℕ} {C : Array Interval64} (h : gFinite n C = true) (i : ℕ)
    (hi : i < n) :
    (gEncl n C i).lo.isNaN = false ∧ (gEncl n C i).lo.isInf = false ∧
      (gEncl n C i).hi.isNaN = false ∧ (gEncl n C i).hi.isInf = false ∧
      (gRadI n C i).hi.isNaN = false ∧ (gRadI n C i).hi.isInf = false ∧
      0 ≤ (gRadI n C i).hi := by
  simp only [gFinite, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h i hi
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem sum_offdiag_eq {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    ∑ j ∈ univ.erase i, f j = ∑ k ∈ range n, if k = (i : ℕ) then 0 else extV f k := by
  have h1 : ∑ j ∈ univ.erase i, f j + f i = ∑ j, f j :=
    Finset.sum_erase_add univ f (mem_univ i)
  have herase : ∑ j ∈ univ.erase i, (if j = i then (0 : ℝ) else f j) =
      ∑ j ∈ univ.erase i, f j :=
    Finset.sum_congr rfl fun j hj => by
      have : j ≠ i := (Finset.mem_erase.1 hj).1
      simp [this]
  have hite : ∑ j ∈ univ.erase i, (if j = i then (0 : ℝ) else f j) +
        (if i = i then (0 : ℝ) else f i) =
      ∑ j, (if j = i then (0 : ℝ) else f j) :=
    Finset.sum_erase_add univ (fun j => if j = i then (0 : ℝ) else f j) (mem_univ i)
  have h3 : ∑ j ∈ univ.erase i, f j = ∑ j, (if j = i then (0 : ℝ) else f j) := by
    simp only [↓reduceIte] at hite
    linarith
  rw [h3, ← Fin.sum_univ_eq_sum_range (fun k => if k = (i : ℕ) then 0 else extV f k)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [extV, j.isLt, ↓reduceDIte]
  by_cases hji : j = i
  · simp [hji]
  · have hval : (j : ℕ) ≠ (i : ℕ) := fun e => hji (Fin.ext e)
    simp [hji, hval]

theorem mem_gEncl {n : ℕ} {Cenc : Array Interval64} {C' : Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ i j : Fin n, C' i j ∈ Cenc.getD (i * n + j) zeroI)
    (hfin : gFinite n Cenc = true) {μ : ℝ} {i : Fin n}
    (hμ : μ ∈ Metric.closedBall (C' i i) (∑ j ∈ univ.erase i, |C' i j|)) :
    μ ∈ gEncl n Cenc i := by
  have hf := gFinite_of hfin i i.isLt
  set r := (gRadI n Cenc i).hi
  have hr_nan : r.isNaN = false := hf.2.2.2.2.1
  have hr_inf : r.isInf = false := hf.2.2.2.2.2.1
  have hr0 : 0 ≤ r := hf.2.2.2.2.2.2
  have hsum : (∑ j ∈ univ.erase i, |C' i j|) ∈ gRadI n Cenc i := by
    rw [gRadI, sum_offdiag_eq]
    refine mem_isumSkip i n fun k hk _ => ?_
    simp only [extV, hk, ↓reduceDIte]
    exact mem_abs (hC i ⟨k, hk⟩)
  have hle : ∑ j ∈ univ.erase i, |C' i j| ≤ r.toReal :=
    le_of_mem_hi hsum hr_nan hr_inf
  have hball : |μ - C' i i| ≤ r.toReal := by
    have := (Metric.mem_closedBall.1 hμ)
    simp only [dist_eq_norm, Real.norm_eq_abs] at this
    exact this.trans hle
  have hδ : μ - C' i i ∈ dI r :=
    mem_dI hr_nan hr_inf hball
  have hCii : C' i i ∈ Cenc.getD (i * n + i) zeroI := hC i i
  have hdecomp : μ = C' i i + (μ - C' i i) := by ring
  rw [gEncl, hdecomp]
  exact Iv.add_mem hCii hδ

/-! ### Main soundness theorem -/

/-- If `eigCheck A c` passes, every eigenvalue of every real symmetric `A' ∈ A` lies in
    one of the computed Gershgorin intervals. -/
theorem eigCheck_sound {A : IMat} {c : EigCert} (h : eigCheck A c = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A')
    {μ : ℝ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' A') μ) :
    ∃ i : Fin A.n, μ ∈ (eigEncl A c).getD i.val zeroI := by
  rcases Nat.eq_zero_or_pos A.n with hn | hn
  · obtain ⟨v, -, hv0⟩ := hμ.exists_hasEigenvector
    exact absurd (funext fun i =>
      (Nat.not_lt_zero i.val (by rw [← hn]; exact i.isLt)).elim) hv0
  have ⟨hXfin, hlin, hg⟩ : allFinite c.X (A.n * A.n) = true ∧
      linCheck (IMat.ofFloats A.n c.X) (mulXP A c.X) c.R c.Xt c.D = true ∧
      gFinite A.n (eigC A c) = true := by
    have h0 : (A.n == 0) = false := by
      apply Bool.eq_false_iff.2
      intro hb
      exact hn.ne' (beq_iff_eq.1 hb)
    simp only [eigCheck] at h
    rw [h0, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    exact ⟨h1, h2, h3⟩
  set X' := rmat A.n A.n c.X
  set B' := A' * X'
  have hXm : (IMat.ofFloats A.n c.X).Mem X' := mem_ofFloats hXfin
  have hB : (mulXP A c.X).Mem B' := mem_mulXP_rect hA hXfin
  have hs := linCheck_sound hlin hXm hB
  have hC : ∀ i j : Fin A.n,
      (X'⁻¹ * A' * X') i j ∈ (eigC A c).getD (i * A.n + j) zeroI := by
    intro i j
    have : X'⁻¹ * A' * X' = X'⁻¹ * B' := by simp [B', Matrix.mul_assoc]
    rw [this, eigC_get i.isLt j.isLt]
    exact (hs.2 i j).1
  have hμC : Module.End.HasEigenvalue (Matrix.toLin' (X'⁻¹ * A' * X')) μ :=
    hasEigenvalue_conj hs.1 hμ
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball hμC
  refine ⟨k, ?_⟩
  rw [eigEncl_get k.isLt]
  have hk' : μ ∈ Metric.closedBall ((X'⁻¹ * A' * X') k k)
      (∑ j ∈ univ.erase k, |(X'⁻¹ * A' * X') k j|) := by
    simpa [Real.norm_eq_abs] using hk
  exact mem_gEncl hC hg hk'

/-- Every `IsHermitian.eigenvalues i` of a symmetric `A' ∈ A` lies in some Gershgorin
    interval of a passing certificate. -/
theorem ev_mem_of_eigCheck {A : IMat} {c : EigCert} (h : eigCheck A c = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hsym : A'ᵀ = A') (hA : A.Mem A') (i : Fin A.n) :
    ∃ j : Fin A.n,
      (isHermitian_of_symm hsym).eigenvalues i ∈ (eigEncl A c).getD j.val zeroI :=
  eigCheck_sound h hA (hasEigenvalue_eigenvalues (isHermitian_of_symm hsym) i)

/-- `lamMinGe A s` implies every eigenvalue of every symmetric `A' ∈ A` is `≥ s`. -/
theorem lamMin_ge_of_lamMinGe {A : IMat} {s : ℚ} (h : lamMinGe A s = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A')
    {μ : ℝ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' A') μ) : (s : ℝ) ≤ μ := by
  simp only [lamMinGe, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨hc, hb⟩ := h
  obtain ⟨i, hi⟩ := eigCheck_sound hc hA hμ
  have hlo := hb i i.isLt
  exact ge_of_mem_loGe hi hlo

/-- `lamMaxLe A s` implies every eigenvalue of every symmetric `A' ∈ A` is `≤ s`. -/
theorem lamMax_le_of_lamMaxLe {A : IMat} {s : ℚ} (h : lamMaxLe A s = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A')
    {μ : ℝ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' A') μ) : μ ≤ (s : ℝ) := by
  simp only [lamMaxLe, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨hc, hb⟩ := h
  obtain ⟨i, hi⟩ := eigCheck_sound hc hA hμ
  have hhi := hb i i.isLt
  exact le_of_mem_hiLe (by exact hi) hhi

/-- `eigIsPD A` implies every real symmetric `A' ∈ A` is positive definite. -/
theorem posDef_of_eigIsPD {A : IMat} (h : eigIsPD A = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hsym : A'ᵀ = A') (hA : A.Mem A') : A'.PosDef := by
  simp only [eigIsPD, Bool.and_eq_true, eigPos, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨hc, hp⟩ := h
  refine (isHermitian_of_symm hsym).posDef_iff_eigenvalues_pos.2 fun i => ?_
  obtain ⟨j, hj⟩ := ev_mem_of_eigCheck hc hsym hA i
  have hsz : (eigEncl A (mkEigCert A)).size = A.n := by simp [eigEncl]
  have hlo : 0 < ((eigEncl A (mkEigCert A)).getD j.val zeroI).lo := hp j (by rw [hsz]; exact j.isLt)
  exact pos_of_mem_lo hj hlo

/-- Requested rational bounds hold for the corresponding Gershgorin intervals, hence for
    any eigenvalue that lands in that interval. -/
theorem bounds_of_eigWithin {A : IMat} {bnds : List EigBound} (h : eigWithin A bnds = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (_hA : A.Mem A')
    {μ : ℝ} (_hμ : Module.End.HasEigenvalue (Matrix.toLin' A') μ)
    {i : ℕ} {lo hi : ℚ} (hb : (i, lo, hi) ∈ bnds)
    (hmem : μ ∈ (eigEncl A (mkEigCert A)).getD i zeroI) :
    (lo : ℝ) ≤ μ ∧ μ ≤ (hi : ℝ) := by
  simp only [eigWithin, eigCertWithin, Bool.and_eq_true] at h
  obtain ⟨-, hok⟩ := h
  simp only [eigBoundsOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨-, hlo⟩, hhi⟩ := hok (i, lo, hi) hb
  exact ⟨ge_of_mem_loGe hmem hlo, le_of_mem_hiLe hmem hhi⟩

/-- `eigOK A` is `eigCheck` on a fresh certificate. -/
theorem ev_mem_of_eigOK {A : IMat} (h : eigOK A = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A')
    {μ : ℝ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' A') μ) :
    ∃ i : Fin A.n, μ ∈ (eigI A).getD i.val zeroI := by
  simp only [eigOK, eigI] at h ⊢
  exact eigCheck_sound h hA hμ

end RealFP.Lin
