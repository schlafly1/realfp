/-
Soundness of the nonsymmetric / complex eigenvalue enclosure (`Interval64.Lin.nsCheck`, core
file `Interval64/LinEigNs.lean`).

* `nsCheck_sound` : if `nsCheck A c = true`, every complex eigenvalue of every real `A' ∈ A`
  lies in one of the computed Gershgorin disks.
* `rhoLe_sound`, `reLe_sound`, `hurwitz_sound`, `schur_sound` : the applications.
-/
import RealFPMathlib.LinEigNsAlg
import RealFPMathlib.LinEig
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Analysis.Complex.Basic

open Interval64 Interval64.Mat Interval64.Lin Matrix Finset RealFP.Mat

noncomputable section

namespace RealFP.Lin

/-- `z` lies in the disk: some centre `a + i b` with `a ∈ re`, `b ∈ im` is within `r`. -/
def _root_.Interval64.Lin.NsDisk.Mem (d : NsDisk) (z : ℂ) : Prop :=
  ∃ a b : ℝ, a ∈ d.re ∧ b ∈ d.im ∧ ‖z - ⟨a, b⟩‖ ≤ d.r.toReal

/-! ### The embedding -/

theorem eIdx_val0 {n : ℕ} (i : Fin n) : (eIdx n 0 i : ℕ) = i := by
  simp [eIdx_val]

theorem eIdx_val1 {n : ℕ} (i : Fin n) : (eIdx n 1 i : ℕ) = n + i := by
  simp [eIdx_val]; omega

theorem toReal_neg_fin {f : Float} (hn : f.isNaN = false) (hi : f.isInf = false)
    (hn' : (-f).isNaN = false) (hi' : (-f).isInf = false) : (-f).toReal = -f.toReal := by
  have h1 := toE_eq_toReal hn' hi'
  have h2 := toE_eq_toReal hn hi
  rw [toE_neg hn, h2, ← EReal.coe_neg] at h1
  exact (EReal.coe_injective h1).symm

section emb
variable {n : ℕ} {Xr Xi : FloatArray}

theorem embX_tl {i j : ℕ} (hi : i < n) (hj : j < n) :
    fget (embX n Xr Xi) (i * (2 * n) + j) = fget Xr (i * n + j) := by
  have hk : i * (2 * n) + j < (2 * n) * (2 * n) := idx_lt (by omega) (by omega)
  simp only [embX, fget_ofFn hk, idx_div (show j < 2 * n by omega), idx_mod (show j < 2 * n by omega),
    hi, hj, ↓reduceIte]

theorem embX_tr {i j : ℕ} (hi : i < n) (hj : j < n) :
    fget (embX n Xr Xi) (i * (2 * n) + (n + j)) = -fget Xi (i * n + j) := by
  have hk : i * (2 * n) + (n + j) < (2 * n) * (2 * n) := idx_lt (by omega) (by omega)
  have h1 : ¬ (n + j < n) := by omega
  simp only [embX, fget_ofFn hk, idx_div (show n + j < 2 * n by omega),
    idx_mod (show n + j < 2 * n by omega), hi, h1, ↓reduceIte, Nat.add_sub_cancel_left]

theorem embX_bl {i j : ℕ} (hi : i < n) (hj : j < n) :
    fget (embX n Xr Xi) ((n + i) * (2 * n) + j) = fget Xi (i * n + j) := by
  have hk : (n + i) * (2 * n) + j < (2 * n) * (2 * n) := idx_lt (by omega) (by omega)
  have h1 : ¬ (n + i < n) := by omega
  simp only [embX, fget_ofFn hk, idx_div (show j < 2 * n by omega),
    idx_mod (show j < 2 * n by omega), h1, hj, ↓reduceIte, Nat.add_sub_cancel_left]

theorem embX_br {i j : ℕ} (hi : i < n) (hj : j < n) :
    fget (embX n Xr Xi) ((n + i) * (2 * n) + (n + j)) = fget Xr (i * n + j) := by
  have hk : (n + i) * (2 * n) + (n + j) < (2 * n) * (2 * n) := idx_lt (by omega) (by omega)
  have h1 : ¬ (n + i < n) := by omega
  have h2 : ¬ (n + j < n) := by omega
  simp only [embX, fget_ofFn hk, idx_div (show n + j < 2 * n by omega),
    idx_mod (show n + j < 2 * n by omega), h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]

theorem isEmb_rmat (hi : allFinite Xi (n * n) = true)
    (he : allFinite (embX n Xr Xi) ((2 * n) * (2 * n)) = true) :
    IsEmb (rmat (2 * n) (2 * n) (embX n Xr Xi)) (rmat n n Xr) (rmat n n Xi) := by
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · simp only [rmat, eIdx_val0]
    rw [embX_tl i.isLt j.isLt]
  · simp only [rmat, eIdx_val0, eIdx_val1]
    rw [embX_tr i.isLt j.isLt]
    have hx := fin_of_allFinite hi (idx_lt i.isLt j.isLt)
    have hy := fin_of_allFinite he (idx_lt' (show (i : ℕ) < 2 * n by omega)
      (show n + (j : ℕ) < 2 * n by omega))
    rw [embX_tr i.isLt j.isLt] at hy
    exact toReal_neg_fin hx.1 hx.2 hy.1 hy.2
  · simp only [rmat, eIdx_val0, eIdx_val1]
    rw [embX_bl i.isLt j.isLt]
  · simp only [rmat, eIdx_val1]
    rw [embX_br i.isLt j.isLt]

end emb

/-! ### Membership of the right-hand side -/

theorem nsB_cols (A : IMat) (Xr Xi : FloatArray) : (nsB A Xr Xi).cols = A.n := rfl

/-- The real `2n × n` matrix `[A' Xr; A' Xi]`. -/
def bmat {n : ℕ} (A' : Matrix (Fin n) (Fin n) ℝ) (Xr Xi : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (2 * n)) (Fin n) ℝ :=
  Matrix.of fun J l => if h : (J : ℕ) < n then (A' * Xr) ⟨J, h⟩ l else (A' * Xi) ⟨J - n, by omega⟩ l

theorem bmat_top {n : ℕ} (A' Xr Xi : Matrix (Fin n) (Fin n) ℝ) (k l : Fin n) :
    bmat A' Xr Xi (eIdx n 0 k) l = (A' * Xr) k l := by
  have h : (eIdx n 0 k : ℕ) < n := by rw [eIdx_val0]; exact k.isLt
  simp only [bmat, Matrix.of_apply, h, ↓reduceDIte]
  exact congrArg (fun x => (A' * Xr) x l) (Fin.ext (by rw [eIdx_val0]))

theorem bmat_bot {n : ℕ} (A' Xr Xi : Matrix (Fin n) (Fin n) ℝ) (k l : Fin n) :
    bmat A' Xr Xi (eIdx n 1 k) l = (A' * Xi) k l := by
  have h : ¬ (eIdx n 1 k : ℕ) < n := by rw [eIdx_val1]; omega
  simp only [bmat, Matrix.of_apply, h, ↓reduceDIte]
  exact congrArg (fun x => (A' * Xi) x l) (Fin.ext (by
    show (eIdx n 1 k : ℕ) - n = k
    have := eIdx_val1 k; omega))

theorem mem_nsB {A : IMat} {Xr Xi : FloatArray} {A' : Matrix (Fin A.n) (Fin A.n) ℝ}
    (hA : A.Mem A') (hr : allFinite Xr (A.n * A.n) = true) (hi : allFinite Xi (A.n * A.n) = true) :
    (nsB A Xr Xi).Mem (bmat (n := A.n) A' (rmat A.n A.n Xr) (rmat A.n A.n Xi)) := by
  intro J l
  have hl : (l : ℕ) < A.n := l.isLt
  by_cases hJ : (J : ℕ) < A.n
  · have h1 : (nsB A Xr Xi).get J l = (mulXP A Xr).get J l := by
      simp only [nsB]
      rw [rect_get_ofFn (show (J : ℕ) < 2 * A.n by omega) hl]
      simp [hJ]
    rw [h1]
    have := mem_mulXP hA hr ⟨J, hJ⟩ l
    have e : bmat (n := A.n) A' (rmat A.n A.n Xr) (rmat A.n A.n Xi) J l =
        (A' * rmat A.n A.n Xr) ⟨J, hJ⟩ l := dite_eq_left_of_eq_true (eq_true hJ)
    rw [e]
    exact this
  · have h1 : (nsB A Xr Xi).get J l = (mulXP A Xi).get (J - A.n) l := by
      simp only [nsB]
      rw [rect_get_ofFn (show (J : ℕ) < 2 * A.n by omega) hl]
      simp [hJ]
    rw [h1]
    have := mem_mulXP hA hi ⟨J - A.n, by omega⟩ l
    have e : bmat (n := A.n) A' (rmat A.n A.n Xr) (rmat A.n A.n Xi) J l =
        (A' * rmat A.n A.n Xi) ⟨J - A.n, by omega⟩ l := dite_eq_right_of_eq_false (eq_false hJ)
    rw [e]
    exact this

/-! ### Soundness -/

theorem dFinite_of {n : ℕ} {out : FloatArray} (h : nsFinite n out = true) {i : ℕ} (hi : i < n) :
    dFinite (nsDisk n out i) = true := by
  simp only [nsFinite, List.all_eq_true, List.mem_range] at h
  exact h i hi

theorem dFinite_fields {d : NsDisk} (h : dFinite d = true) :
    d.re.lo.isNaN = false ∧ d.re.lo.isInf = false ∧ d.re.hi.isNaN = false ∧ d.re.hi.isInf = false ∧
    d.im.lo.isNaN = false ∧ d.im.lo.isInf = false ∧ d.im.hi.isNaN = false ∧ d.im.hi.isInf = false ∧
    d.r.isNaN = false ∧ d.r.isInf = false ∧ 0 ≤ d.r := by
  simp only [dFinite, fin1, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩, h7, h8⟩, h9, h10⟩, h11⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

theorem nsDisks_get {A : IMat} {c : NsCert} {i : ℕ} (hi : i < A.n) :
    (nsDisks A c).getD i default = nsDisk A.n (nsOut A c) i := by
  simp [nsDisks, Array.getD, hi]

theorem nsRadI_mem {n : ℕ} {out : FloatArray} {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : ∀ i j : Fin n, P i j ∈ enclOf n out i j)
    (hQ : ∀ i j : Fin n, Q i j ∈ enclOf n out (n + i) j) (i : Fin n) :
    (∑ j ∈ univ.erase i, (|P i j| + |Q i j|)) ∈ nsRadI n out i := by
  rw [nsRadI, sum_offdiag_eq (fun j => |P i j| + |Q i j|) i]
  refine mem_isumSkip i n fun k hk _ => ?_
  simp only [extV, hk, ↓reduceDIte]
  exact Iv.add_mem (mem_abs (hP i ⟨k, hk⟩)) (mem_abs (hQ i ⟨k, hk⟩))

/-- **Core of both soundness theorems.** Suppose `X̂` (the real embedding of `Xr + i Xi`) is
    invertible and every entry of `W = X̂⁻¹ [A' Xr; A' Xi]` lies in the interval read at the same
    position of `out`, and every disk read from `out` is finite. Then every complex eigenvalue of
    `A'` lies in a finite disk. -/
theorem ns_core {n : ℕ} {out : FloatArray} {Xh : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    {Xr' Xi' A' : Matrix (Fin n) (Fin n) ℝ} (hE : IsEmb Xh Xr' Xi') (hdet : Xh.det ≠ 0)
    (henc : ∀ (J : Fin (2 * n)) (l : Fin n),
      (Xh⁻¹ * bmat A' Xr' Xi') J l ∈ enclOf n out J l)
    (hfin : nsFinite n out = true) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A'.map Complex.ofReal)) μ) :
    ∃ i : Fin n, dFinite (nsDisk n out i) = true ∧ NsDisk.Mem (nsDisk n out i) μ := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    obtain ⟨v, -, hv0⟩ := hμ.exists_hasEigenvector
    exact absurd (funext fun i => (Nat.not_lt_zero i.val i.isLt).elim) hv0
  set B' := bmat A' Xr' Xi'
  set W : Matrix (Fin (2 * n)) (Fin n) ℝ := Xh⁻¹ * B' with hW
  have hinv : Xh * Xh⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet)
  have hXW : Xh * W = B' := by
    rw [hW, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
  obtain ⟨hdetC, hsim⟩ := nsEmb_similar (A := A') hE hdet (W := W) (fun l k => by
    refine ⟨?_, ?_⟩
    · rw [hXW]; exact bmat_top A' Xr' Xi' k l
    · rw [hXW]; exact bmat_bot A' Xr' Xi' k l)
  set M := cmat (topM W) (botM W)
  have hμM : Module.End.HasEigenvalue (Matrix.toLin' M) μ :=
    hasEigenvalue_conj_field hdetC hsim hμ
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball hμM
  refine ⟨k, ?_⟩
  have hfk := dFinite_of hfin k.isLt
  refine ⟨hfk, ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, hrn, hri, hr0⟩ := dFinite_fields hfk
  -- entries of `P` and `Q` lie in the enclosure
  have hP : ∀ i j : Fin n, topM W i j ∈ enclOf n out i j := fun i j => by
    have := henc (eIdx n 0 i) j
    rw [eIdx_val0] at this
    exact this
  have hQ : ∀ i j : Fin n, botM W i j ∈ enclOf n out (n + i) j := fun i j => by
    have := henc (eIdx n 1 i) j
    rw [eIdx_val1] at this
    exact this
  have hsum := nsRadI_mem hP hQ k
  have hle : (∑ j ∈ univ.erase k, (|topM W k j| + |botM W k j|)) ≤
      (nsRadI n out k).hi.toReal :=
    le_of_mem_hi hsum (by
      have := (dFinite_fields hfk).2.2.2.2.2.2.2.2.1
      simpa [nsDisk] using this) (by
      have := (dFinite_fields hfk).2.2.2.2.2.2.2.2.2.1
      simpa [nsDisk] using this)
  refine ⟨topM W k k, botM W k k, hP k k, hQ k k, ?_⟩
  have hball : ‖μ - M k k‖ ≤ ∑ j ∈ univ.erase k, ‖M k j‖ := by
    have := Metric.mem_closedBall.1 hk
    simpa [dist_eq_norm] using this
  have hMkk : M k k = ⟨topM W k k, botM W k k⟩ := rfl
  have hnorm : ∀ j, ‖M k j‖ ≤ |topM W k j| + |botM W k j| := fun j => by
    have := Complex.norm_le_abs_re_add_abs_im (M k j)
    simpa [M, cmat] using this
  calc ‖μ - ⟨topM W k k, botM W k k⟩‖ = ‖μ - M k k‖ := by rw [hMkk]
    _ ≤ ∑ j ∈ univ.erase k, ‖M k j‖ := hball
    _ ≤ ∑ j ∈ univ.erase k, (|topM W k j| + |botM W k j|) := Finset.sum_le_sum fun j _ => hnorm j
    _ ≤ _ := hle

/-- **Soundness of the nonsymmetric eigenvalue check.** If `nsCheck A c` passes, every complex
    eigenvalue of every real `A' ∈ A` lies in one of the (finite) Gershgorin disks. -/
theorem nsCheck_sound {A : IMat} {c : NsCert} (h : nsCheck A c = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A')
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A'.map Complex.ofReal)) μ) :
    ∃ i : Fin A.n, dFinite ((nsDisks A c).getD i.val default) = true ∧
      NsDisk.Mem ((nsDisks A c).getD i.val default) μ := by
  rcases Nat.eq_zero_or_pos A.n with hn | hn
  · obtain ⟨v, -, hv0⟩ := hμ.exists_hasEigenvector
    exact absurd (funext fun i =>
      (Nat.not_lt_zero i.val (by rw [← hn]; exact i.isLt)).elim) hv0
  have ⟨hXr, hXi, hXe, hlin, hfin⟩ :
      allFinite c.Xr (A.n * A.n) = true ∧ allFinite c.Xi (A.n * A.n) = true ∧
      allFinite (embX A.n c.Xr c.Xi) ((2 * A.n) * (2 * A.n)) = true ∧
      linCheck (IMat.ofFloats (2 * A.n) (embX A.n c.Xr c.Xi)) (nsB A c.Xr c.Xi) c.R c.Xt c.D = true ∧
      nsFinite A.n (nsOut A c) = true := by
    have h0 : (A.n == 0) = false := by
      apply Bool.eq_false_iff.2
      intro hb
      exact hn.ne' (beq_iff_eq.1 hb)
    simp only [nsCheck] at h
    rw [h0, Bool.false_or] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    exact ⟨h1, h2, h3, h4, h5⟩
  have hXm : (IMat.ofFloats (2 * A.n) (embX A.n c.Xr c.Xi)).Mem
      (rmat (2 * A.n) (2 * A.n) (embX A.n c.Xr c.Xi)) := mem_ofFloats hXe
  have hB := mem_nsB hA hXr hXi
  have hs := linCheck_sound hlin hXm hB
  obtain ⟨i, hf, hz⟩ := ns_core (isEmb_rmat hXi hXe) hs.1 (fun J l => (hs.2 J l).1) hfin hμ
  refine ⟨i, ?_⟩
  rw [nsDisks_get i.isLt]
  exact ⟨hf, hz⟩

theorem nsDisks_size (A : IMat) (c : NsCert) : (nsDisks A c).size = A.n := by simp [nsDisks]

/-! ### Applications -/

section apps

theorem toReal_zero' : (0 : Float).toReal = 0 := by
  have h := toE_eq_toReal (f := 0) isNaN_zero (by decide)
  rw [toE_zero] at h
  exact (EReal.coe_injective (by simpa using h.symm))

theorem isInf_one' : (1 : Float).isInf = false := by decide

theorem toReal_one' : (1 : Float).toReal = 1 := by
  have h := toE_eq_toReal (f := 1) isNaN_one isInf_one'
  rw [toE_one] at h
  exact (EReal.coe_injective (by simpa using h.symm))

theorem disk_re_mem {d : NsDisk} (hf : dFinite d = true) {z : ℂ} (hz : d.Mem z) :
    z.re ∈ dRe d := by
  obtain ⟨a, b, ha, hb, hd⟩ := hz
  obtain ⟨-, -, -, -, -, -, -, -, hrn, hri, -⟩ := dFinite_fields hf
  have h1 : |z.re - a| ≤ d.r.toReal := by
    have := Complex.abs_re_le_norm (z - ⟨a, b⟩)
    simpa using this.trans hd
  have : z.re = a + (z.re - a) := by ring
  rw [dRe, this]
  exact Iv.add_mem ha (mem_dI hrn hri h1)

theorem disk_im_mem {d : NsDisk} (hf : dFinite d = true) {z : ℂ} (hz : d.Mem z) :
    z.im ∈ dIm d := by
  obtain ⟨a, b, ha, hb, hd⟩ := hz
  obtain ⟨-, -, -, -, -, -, -, -, hrn, hri, -⟩ := dFinite_fields hf
  have h1 : |z.im - b| ≤ d.r.toReal := by
    have := Complex.abs_im_le_norm (z - ⟨a, b⟩)
    simpa using this.trans hd
  have : z.im = b + (z.im - b) := by ring
  rw [dIm, this]
  exact Iv.add_mem hb (mem_dI hrn hri h1)

theorem disk_mod_mem {d : NsDisk} (hf : dFinite d = true) {z : ℂ} (hz : d.Mem z) :
    ‖z‖ ∈ dMod d := by
  obtain ⟨a, b, ha, hb, hd⟩ := hz
  obtain ⟨-, -, -, -, -, -, -, -, hrn, hri, -⟩ := dFinite_fields hf
  have h1 : |‖z‖ - ‖(⟨a, b⟩ : ℂ)‖| ≤ d.r.toReal :=
    (abs_norm_sub_norm_le z ⟨a, b⟩).trans hd
  have hc : ‖(⟨a, b⟩ : ℂ)‖ ∈ Interval64.sqrt (Interval64.abs d.re * Interval64.abs d.re +
      Interval64.abs d.im * Interval64.abs d.im) := by
    have e : ‖(⟨a, b⟩ : ℂ)‖ = Real.sqrt (|a| * |a| + |b| * |b|) := by
      rw [Complex.norm_def, Complex.normSq_mk, abs_mul_abs_self, abs_mul_abs_self]
    rw [e]
    exact Iv.mem_sqrt (Iv.add_mem (Iv.mem_mul (mem_abs ha) (mem_abs ha))
      (Iv.mem_mul (mem_abs hb) (mem_abs hb))) (by positivity)
  have : ‖z‖ = ‖(⟨a, b⟩ : ℂ)‖ + (‖z‖ - ‖(⟨a, b⟩ : ℂ)‖) := by ring
  rw [dMod, this]
  exact Iv.add_mem hc (mem_dI hrn hri h1)

/-- Some disk of `ds` contains `μ` (and is finite). -/
def InDisks (ds : Array NsDisk) (μ : ℂ) : Prop :=
  ∃ i : ℕ, i < ds.size ∧ dFinite (ds.getD i default) = true ∧ NsDisk.Mem (ds.getD i default) μ

theorem inDisks_of_sound {ds : Array NsDisk} {n : ℕ} (hsz : ds.size = n) {μ : ℂ}
    (h : ∃ i : Fin n, dFinite (ds.getD i.val default) = true ∧
      NsDisk.Mem (ds.getD i.val default) μ) : InDisks ds μ := by
  obtain ⟨i, hf, hz⟩ := h
  exact ⟨i.val, by rw [hsz]; exact i.isLt, hf, hz⟩

theorem modLeD_sound {ds : Array NsDisk} {s : ℚ} (h : modLeD ds s = true) {μ : ℂ}
    (hμ : InDisks ds μ) : ‖μ‖ ≤ (s : ℝ) := by
  obtain ⟨i, hi, hf, hz⟩ := hμ
  simp only [modLeD, Array.all_eq_true] at h
  have := h i hi
  rw [Array.getElem_eq_getD (default : NsDisk)] at this
  exact le_of_mem_hiLe (disk_mod_mem hf hz) this

theorem reLeD_sound {ds : Array NsDisk} {s : ℚ} (h : reLeD ds s = true) {μ : ℂ}
    (hμ : InDisks ds μ) : μ.re ≤ (s : ℝ) := by
  obtain ⟨i, hi, hf, hz⟩ := hμ
  simp only [reLeD, Array.all_eq_true] at h
  have := h i hi
  rw [Array.getElem_eq_getD (default : NsDisk)] at this
  exact le_of_mem_hiLe (disk_re_mem hf hz) this

theorem reNegD_sound {ds : Array NsDisk} (h : reNegD ds = true) {μ : ℂ}
    (hμ : InDisks ds μ) : μ.re < 0 := by
  obtain ⟨i, hi, hf, hz⟩ := hμ
  simp only [reNegD, Array.all_eq_true, decide_eq_true_eq] at h
  have := h i hi
  rw [Array.getElem_eq_getD (default : NsDisk)] at this
  have h0 := lt_of_mem_hi_lt (disk_re_mem hf hz) this isNaN_zero (by decide)
  rwa [toReal_zero'] at h0

theorem modLtOneD_sound {ds : Array NsDisk} (h : modLtOneD ds = true) {μ : ℂ}
    (hμ : InDisks ds μ) : ‖μ‖ < 1 := by
  obtain ⟨i, hi, hf, hz⟩ := hμ
  simp only [modLtOneD, Array.all_eq_true, decide_eq_true_eq] at h
  have := h i hi
  rw [Array.getElem_eq_getD (default : NsDisk)] at this
  have h0 := lt_of_mem_hi_lt (disk_mod_mem hf hz) this isNaN_one isInf_one'
  rwa [toReal_one'] at h0

theorem inDisks_of_nsCheck {A : IMat} {c : NsCert} (h : nsCheck A c = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A') {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A'.map Complex.ofReal)) μ) :
    InDisks (nsDisks A c) μ :=
  inDisks_of_sound (nsDisks_size A c) (nsCheck_sound h hA hμ)

/-- `rhoLe A s` implies every complex eigenvalue of every real `A' ∈ A` has `|λ| ≤ s`
    (a bound on the spectral radius). -/
theorem rhoLe_sound {A : IMat} {s : ℚ} (h : rhoLe A s = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A')
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A'.map Complex.ofReal)) μ) :
    ‖μ‖ ≤ (s : ℝ) := by
  simp only [rhoLe, Bool.and_eq_true] at h
  exact modLeD_sound h.2 (inDisks_of_nsCheck h.1 hA hμ)

/-- `reLe A s` implies every complex eigenvalue of every real `A' ∈ A` has `Re λ ≤ s`. -/
theorem reLe_sound {A : IMat} {s : ℚ} (h : reLe A s = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A')
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A'.map Complex.ofReal)) μ) :
    μ.re ≤ (s : ℝ) := by
  simp only [reLe, Bool.and_eq_true] at h
  exact reLeD_sound h.2 (inDisks_of_nsCheck h.1 hA hμ)

/-- **Hurwitz stability.** `hurwitzCheck A = true` implies every complex eigenvalue of every
    real `A' ∈ A` has `Re λ < 0`. -/
theorem hurwitz_sound {A : IMat} (h : hurwitzCheck A = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A')
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A'.map Complex.ofReal)) μ) :
    μ.re < 0 := by
  simp only [hurwitzCheck, Bool.and_eq_true] at h
  exact reNegD_sound h.2 (inDisks_of_nsCheck h.1 hA hμ)

/-- **Schur stability.** `schurCheck A = true` implies every complex eigenvalue of every real
    `A' ∈ A` has `|λ| < 1`. -/
theorem schur_sound {A : IMat} (h : schurCheck A = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A')
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A'.map Complex.ofReal)) μ) :
    ‖μ‖ < 1 := by
  simp only [schurCheck, Bool.and_eq_true] at h
  exact modLtOneD_sound h.2 (inDisks_of_nsCheck h.1 hA hμ)

end apps

end RealFP.Lin
