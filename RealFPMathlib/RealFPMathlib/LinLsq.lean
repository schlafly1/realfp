/-
Soundness of verified least squares and minimum-norm solutions (`Interval64.Lin.lsqCheck`,
`mnCheck`; core file `Interval64/LinLsq.lean`). Both are one `linCheck` of Rump's augmented
system (`RealFPMathlib.LinLsqAlg`).

For `A : IRect` (`m × n`), real `A' ∈ A` and `b' ∈ b` (`Fin m → ℝ`):

* `lsqCheck_sound` : if `lsqCheck α A b R Xt D = true`, `A'` has full column rank, there is a
  unique least-squares solution `x` (`IsLSQ A' b' x`), and it lies in `lsqXEncl`, with the residual
  `b' - A' x` in `lsqREncl`.
* `mnCheck_sound` : if `mnCheck α A b R Xt D = true`, `A'` has full row rank
  (`A'ᵀ y = 0 → y = 0`), there is a unique minimum-norm solution of `A' z = b'`
  (`IsMinNorm A' b' z`), and it lies in `mnXEncl`.
-/
import RealFPMathlib.LinLsqAlg
import RealFPMathlib.LinSolve
import Interval64.LinLsq

open Interval64 Interval64.Mat Interval64.Lin Matrix Finset RealFP.Mat RealFP.Lsq

noncomputable section

namespace RealFP.Lin

/-! ### Membership of the augmented matrix and right-hand sides -/

theorem rect_transpose_get (A : IRect) {i j : ℕ} (hi : i < A.cols) (hj : j < A.rows) :
    A.transpose.get i j = A.get j i := by
  simp only [IRect.transpose]
  exact rect_get_ofFn hi hj

theorem alphaOK_finite {α : Float} (h : alphaOK α = true) :
    α.isNaN = false ∧ α.isInf = false ∧ (0 : Float) < α := by
  simp only [alphaOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  exact ⟨h.1.2, h.2, h.1.1⟩

theorem augMat_mem {α : Float} (hn : α.isNaN = false) (hi : α.isInf = false) {A : IRect}
    {A' : Matrix (Fin A.rows) (Fin A.cols) ℝ} (hA : A.Mem A') :
    (augMat α A).Mem (augR α.toReal A') := by
  intro i j
  have key : ∀ i j : Fin (A.rows + A.cols), augR α.toReal A' i j ∈ (augMat α A).get i j := by
    intro i j
    induction i using Fin.addCases with
    | left i' =>
      induction j using Fin.addCases with
      | left j' =>
        have h1 := (Fin.castAdd A.cols i').isLt
        have h2 := (Fin.castAdd A.cols j').isLt
        unfold augMat
        rw [get_ofFn h1 h2]
        simp only [Fin.val_castAdd, i'.isLt, j'.isLt, ↓reduceIte, augR_ll]
        by_cases hij : (i' : ℕ) = j'
        · have : i' = j' := Fin.ext hij
          simp only [this, ↓reduceIte]; exact toReal_mem_point hn hi
        · have : ¬ i' = j' := fun h => hij (congrArg Fin.val h)
          simp only [hij, this, ↓reduceIte]; exact zeroI_mem
      | right j' =>
        have h1 := (Fin.castAdd A.cols i').isLt
        have h2 := (Fin.natAdd A.rows j').isLt
        unfold augMat
        rw [get_ofFn h1 h2]
        simp only [ Fin.val_castAdd, Fin.val_natAdd, i'.isLt,
          ↓reduceIte, augR_lr, Nat.not_lt.2 (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        exact hA i' j'
    | right i' =>
      induction j using Fin.addCases with
      | left j' =>
        have h1 := (Fin.natAdd A.rows i').isLt
        have h2 := (Fin.castAdd A.cols j').isLt
        unfold augMat
        rw [get_ofFn h1 h2]
        simp only [ Fin.val_castAdd, Fin.val_natAdd, j'.isLt,
          ↓reduceIte, augR_rl, Nat.not_lt.2 (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        exact hA j' i'
      | right j' =>
        have h1 := (Fin.natAdd A.rows i').isLt
        have h2 := (Fin.natAdd A.rows j').isLt
        unfold augMat
        rw [get_ofFn h1 h2]
        simp only [ Fin.val_natAdd,
          ↓reduceIte, augR_rr, Nat.not_lt.2 (Nat.le_add_right _ _)]
        exact zeroI_mem
  exact key i j

/-- Membership of the transpose. -/
theorem transpose_mem {A : IRect} {A' : Matrix (Fin A.rows) (Fin A.cols) ℝ} (hA : A.Mem A') :
    A.transpose.Mem (n := A.transpose.rows) (A'ᵀ : Matrix (Fin A.cols) (Fin A.rows) ℝ) := by
  intro i j
  rw [rect_transpose_get A i.isLt j.isLt]
  exact hA j i

/-- Generic: the augmented system `augMat α A` with a right-hand side `B` with one column whose
    column-`0` entries contain the vector `[c; d]`. -/
theorem aug_sound {α : Float} (hn : α.isNaN = false) (hi : α.isInf = false) {A B : IRect}
    {R Xt D : FloatArray} (h : linCheck (augMat α A) B R Xt D = true)
    {A' : Matrix (Fin A.rows) (Fin A.cols) ℝ} (hA : A.Mem A') (hc : B.cols = 1)
    (c : Fin A.rows → ℝ) (d : Fin A.cols → ℝ)
    (hB : ∀ i : Fin (A.rows + A.cols), (Fin.append c d : Fin (A.rows + A.cols) → ℝ) i ∈ B.get i 0) :
    (augR α.toReal A').det ≠ 0 ∧
      ∀ (s : Fin A.rows → ℝ) (x : Fin A.cols → ℝ), α.toReal • s + A' *ᵥ x = c → A'ᵀ *ᵥ s = d →
        (∀ i : Fin A.rows, s i ∈ enclOf B.cols (linOut (augMat α A) B R Xt D) i 0) ∧
        (∀ j : Fin A.cols, x j ∈ enclOf B.cols (linOut (augMat α A) B R Xt D) (A.rows + j) 0) := by
  have h0 : 0 < B.cols := by omega
  have hB' : B.Mem (n := (augMat α A).n)
      (Matrix.of fun (i : Fin (A.rows + A.cols)) (_ : Fin B.cols) =>
        (Fin.append c d : Fin (A.rows + A.cols) → ℝ) i) := by
    intro i j
    have : (j : ℕ) = 0 := by have := j.isLt; omega
    change (Fin.append c d : Fin (A.rows + A.cols) → ℝ) i ∈ B.get i j
    rw [this]; exact hB i
  have hK := augMat_mem hn hi hA
  refine ⟨?_, fun s x h1 h2 => ?_⟩
  · exact det_ne_zero_of_linCheck h hK hB'
  · have hX : (augR α.toReal A') * (Matrix.of fun (i : Fin (A.rows + A.cols)) (_ : Fin B.cols) =>
        (Fin.append s x : Fin (A.rows + A.cols) → ℝ) i) =
        Matrix.of fun (i : Fin (A.rows + A.cols)) (_ : Fin B.cols) =>
          (Fin.append c d : Fin (A.rows + A.cols) → ℝ) i := by
      ext i l
      have := congrFun (augR_mulVec α.toReal A' s x) i
      rw [h1, h2] at this
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
    have hm := mem_encl_of_linCheck h hK hB' hX
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have := hm (Fin.castAdd A.cols i) ⟨0, h0⟩
      simpa using this
    · have := hm (Fin.natAdd A.rows j) ⟨0, h0⟩
      simpa using this

/-! ### Least squares -/

theorem lsRhs_cols (p q : ℕ) (b : IRect) : (lsRhs p q b).cols = 1 := rfl
theorem mnRhs_cols (n m : ℕ) (b : IRect) : (mnRhs n m b).cols = 1 := rfl

/-- **Soundness of verified least squares.** -/
theorem lsqCheck_sound {α : Float} {A b : IRect} {R Xt D : FloatArray}
    (h : lsqCheck α A b R Xt D = true) {A' : Matrix (Fin A.rows) (Fin A.cols) ℝ} (hA : A.Mem A')
    {b' : Fin A.rows → ℝ} (hb : ∀ i : Fin A.rows, b' i ∈ b.get i 0) :
    (∀ x, A' *ᵥ x = 0 → x = 0) ∧
    ∃ x : Fin A.cols → ℝ, IsLSQ A' b' x ∧ (∀ y, IsLSQ A' b' y → y = x) ∧
      ∀ y, IsLSQ A' b' y →
        (∀ j : Fin A.cols, y j ∈ lsqXEncl A (lsqOut α A b R Xt D) j) ∧
        (∀ i : Fin A.rows, (b' - A' *ᵥ y) i ∈ lsqREncl α (lsqOut α A b R Xt D) i) := by
  simp only [lsqCheck, Bool.and_eq_true] at h
  obtain ⟨hα, hl⟩ := h
  obtain ⟨hn, hi, hpos⟩ := alphaOK_finite hα
  have hαr : 0 < α.toReal := toReal_pos hpos hn hi
  have hB : ∀ i : Fin (A.rows + A.cols),
      (Fin.append b' (0 : Fin A.cols → ℝ) : Fin (A.rows + A.cols) → ℝ) i ∈
        (lsRhs A.rows A.cols b).get i 0 := by
    intro i
    induction i using Fin.addCases with
    | left i' =>
      have h1 := (Fin.castAdd A.cols i').isLt
      rw [Fin.append_left]
      simp only [lsRhs]
      rw [rect_get_ofFn h1 (by omega)]
      simpa [i'.isLt] using hb i'
    | right j' =>
      have h1 := (Fin.natAdd A.rows j').isLt
      rw [Fin.append_right]
      simp only [lsRhs]
      rw [rect_get_ofFn h1 (by omega)]
      simpa using zeroI_mem
  obtain ⟨hdet, hs⟩ := aug_sound hn hi hl hA (lsRhs_cols _ _ _) b' 0 hB
  have hinj := fun x (hx : A' *ᵥ x = 0) => inj_of_det hdet hx
  refine ⟨hinj, ?_⟩
  obtain ⟨s, x, h1, h2⟩ := exists_aug hdet b' 0
  have h2' : A'ᵀ *ᵥ s = 0 := h2
  refine ⟨x, isLSQ_of_aug _ h1 h2', fun y hy => eq_of_isLSQ _ h1 h2' hinj hy, fun y hy => ?_⟩
  have hyx : y = x := eq_of_isLSQ _ h1 h2' hinj hy
  subst hyx
  obtain ⟨hs1, hs2⟩ := hs s y h1 h2'
  refine ⟨fun j => hs2 j, fun i => ?_⟩
  rw [residual_eq _ h1]
  simp only [Pi.smul_apply, smul_eq_mul]
  exact Iv.mem_mul (toReal_mem_point hn hi) (hs1 i)

/-! ### Minimum norm -/

/-- **Soundness of the verified minimum-norm solution.** -/
theorem mnCheck_sound {α : Float} {A b : IRect} {R Xt D : FloatArray}
    (h : mnCheck α A b R Xt D = true) {A' : Matrix (Fin A.rows) (Fin A.cols) ℝ} (hA : A.Mem A')
    {b' : Fin A.rows → ℝ} (hb : ∀ i : Fin A.rows, b' i ∈ b.get i 0) :
    (∀ y, A'ᵀ *ᵥ y = 0 → y = 0) ∧
    ∃ z : Fin A.cols → ℝ, IsMinNorm A' b' z ∧ (∃ y : Fin A.rows → ℝ, z = A'ᵀ *ᵥ y) ∧
      (∀ w, IsMinNorm A' b' w → w = z) ∧
      ∀ w, IsMinNorm A' b' w → ∀ j : Fin A.cols, w j ∈ mnXEncl (mnOut α A b R Xt D) j := by
  simp only [mnCheck, Bool.and_eq_true] at h
  obtain ⟨hα, hl⟩ := h
  obtain ⟨hn, hi, hpos⟩ := alphaOK_finite hα
  have hαr : 0 < α.toReal := toReal_pos hpos hn hi
  have hAt := transpose_mem hA
  have hB : ∀ i : Fin (A.cols + A.rows),
      (Fin.append (0 : Fin A.cols → ℝ) b' :
        Fin (A.cols + A.rows) → ℝ) i ∈ (mnRhs A.cols A.rows b).get i 0 := by
    intro i
    induction i using Fin.addCases with
    | left i' =>
      have h1 := (Fin.castAdd A.rows i').isLt
      rw [Fin.append_left]
      simp only [mnRhs]
      rw [rect_get_ofFn h1 (by omega)]
      have : (i' : ℕ) < A.cols := i'.isLt
      simpa [this] using zeroI_mem
    | right j' =>
      have h1 := (Fin.natAdd A.cols j').isLt
      rw [Fin.append_right]
      simp only [mnRhs]
      rw [rect_get_ofFn h1 (by omega)]
      have h3 : ¬ (A.cols + (j' : ℕ) < A.cols) := by omega
      have h4 : A.cols + (j' : ℕ) - A.cols = j' := by omega
      simpa [h3, h4, IRect.transpose] using hb j'
  obtain ⟨hdet, hs⟩ := aug_sound (A := A.transpose) hn hi hl hAt (mnRhs_cols _ _ _) 0 b' (by exact hB)
  have hinj := fun y (hy : A'ᵀ *ᵥ y = 0) => inj_of_det hdet hy
  refine ⟨hinj, ?_⟩
  obtain ⟨s, y, h1, h2'⟩ : ∃ (s : Fin A.cols → ℝ) (y : Fin A.rows → ℝ),
      α.toReal • s + A'ᵀ *ᵥ y = 0 ∧ A' *ᵥ s = b' := by
    obtain ⟨s, y, h1, h2⟩ := exists_aug hdet 0 b'
    exact ⟨s, y, h1, by
      calc A' *ᵥ s = A'ᵀᵀ *ᵥ s := by rw [Matrix.transpose_transpose]
        _ = b' := h2⟩
  have h1' := h1
  have hne : α.toReal ≠ 0 := hαr.ne'
  have hrow : s = A'ᵀ *ᵥ ((-(α.toReal)⁻¹) • y) := by
    have h3 : A'ᵀ *ᵥ y = -(α.toReal • s) := by
      rw [eq_neg_iff_add_eq_zero, add_comm]; exact h1
    rw [mulVec_smul, h3]
    simp [smul_smul, hne]
  refine ⟨s, isMinNorm_of_aug hne (by simpa using h1') h2', ⟨_, hrow⟩, fun w hw =>
    eq_of_isMinNorm hne (by simpa using h1') h2' hw, fun w hw j => ?_⟩
  have hws : w = s := eq_of_isMinNorm hne (by simpa using h1') h2' hw
  subst hws
  obtain ⟨hs1, -⟩ := hs w y h1 (by
    calc A'ᵀᵀ *ᵥ w = A' *ᵥ w := by rw [Matrix.transpose_transpose]
      _ = b' := h2')
  have := hs1 j
  exact this

/-! ### Rational bounds -/

theorem lsq_bounds_of_certWithin {α : Float} {A b : IRect} {c : LinCert} {bnds : List Bound}
    (h : lsqCertWithin α A b c bnds = true) {A' : Matrix (Fin A.rows) (Fin A.cols) ℝ}
    (hA : A.Mem A') {b' : Fin A.rows → ℝ} (hb : ∀ i : Fin A.rows, b' i ∈ b.get i 0) :
    (∀ x, A' *ᵥ x = 0 → x = 0) ∧
    ∃ x : Fin A.cols → ℝ, IsLSQ A' b' x ∧ (∀ y, IsLSQ A' b' y → y = x) ∧
      ∀ y, IsLSQ A' b' y → ∀ (j : Fin A.cols) (lo hi : ℚ),
        ((j : ℕ), 0, lo, hi) ∈ bnds → (lo : ℝ) ≤ y j ∧ y j ≤ (hi : ℝ) := by
  simp only [lsqCertWithin, Bool.and_eq_true] at h
  obtain ⟨hc, hbd⟩ := h
  obtain ⟨hr, x, hx, hu, hm⟩ := lsqCheck_sound hc hA hb
  refine ⟨hr, x, hx, hu, fun y hy j lo hi hmem => ?_⟩
  have hyj := (hm y hy).1 j
  simp only [lsqBoundsOK, boundsOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hbd
  obtain ⟨⟨-, h1⟩, h2⟩ := hbd _ (List.mem_map.2 ⟨_, hmem, rfl⟩)
  exact ⟨ge_of_mem_loGe hyj h1, le_of_mem_hiLe hyj h2⟩

/-- `lsqWithin A b bnds = true` (by `native_decide`) → every least-squares solution of every
    `A' ∈ A`, `b' ∈ b` obeys the bounds, and `A'` has full column rank. -/
theorem lsq_bounds_of_lsqWithin {A b : IRect} {bnds : List Bound}
    (h : lsqWithin A b bnds = true) {A' : Matrix (Fin A.rows) (Fin A.cols) ℝ}
    (hA : A.Mem A') {b' : Fin A.rows → ℝ} (hb : ∀ i : Fin A.rows, b' i ∈ b.get i 0) :
    (∀ x, A' *ᵥ x = 0 → x = 0) ∧
    ∃ x : Fin A.cols → ℝ, IsLSQ A' b' x ∧ (∀ y, IsLSQ A' b' y → y = x) ∧
      ∀ y, IsLSQ A' b' y → ∀ (j : Fin A.cols) (lo hi : ℚ),
        ((j : ℕ), 0, lo, hi) ∈ bnds → (lo : ℝ) ≤ y j ∧ y j ≤ (hi : ℝ) := by
  unfold lsqWithin at h
  dsimp only at h
  split at h <;> exact lsq_bounds_of_certWithin h hA hb

theorem mn_bounds_of_certWithin {α : Float} {A b : IRect} {c : LinCert} {bnds : List Bound}
    (h : mnCertWithin α A b c bnds = true) {A' : Matrix (Fin A.rows) (Fin A.cols) ℝ}
    (hA : A.Mem A') {b' : Fin A.rows → ℝ} (hb : ∀ i : Fin A.rows, b' i ∈ b.get i 0) :
    (∀ y, A'ᵀ *ᵥ y = 0 → y = 0) ∧
    ∃ z : Fin A.cols → ℝ, IsMinNorm A' b' z ∧ (∀ w, IsMinNorm A' b' w → w = z) ∧
      ∀ w, IsMinNorm A' b' w → ∀ (j : Fin A.cols) (lo hi : ℚ),
        ((j : ℕ), 0, lo, hi) ∈ bnds → (lo : ℝ) ≤ w j ∧ w j ≤ (hi : ℝ) := by
  simp only [mnCertWithin, Bool.and_eq_true] at h
  obtain ⟨hc, hbd⟩ := h
  obtain ⟨hr, z, hz, -, hu, hm⟩ := mnCheck_sound hc hA hb
  refine ⟨hr, z, hz, hu, fun w hw j lo hi hmem => ?_⟩
  have hwj := hm w hw j
  simp only [mnBoundsOK, boundsOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hbd
  obtain ⟨⟨-, h1⟩, h2⟩ := hbd _ hmem
  exact ⟨ge_of_mem_loGe hwj h1, le_of_mem_hiLe hwj h2⟩

theorem mn_bounds_of_mnWithin {A b : IRect} {bnds : List Bound}
    (h : mnWithin A b bnds = true) {A' : Matrix (Fin A.rows) (Fin A.cols) ℝ}
    (hA : A.Mem A') {b' : Fin A.rows → ℝ} (hb : ∀ i : Fin A.rows, b' i ∈ b.get i 0) :
    (∀ y, A'ᵀ *ᵥ y = 0 → y = 0) ∧
    ∃ z : Fin A.cols → ℝ, IsMinNorm A' b' z ∧ (∀ w, IsMinNorm A' b' w → w = z) ∧
      ∀ w, IsMinNorm A' b' w → ∀ (j : Fin A.cols) (lo hi : ℚ),
        ((j : ℕ), 0, lo, hi) ∈ bnds → (lo : ℝ) ≤ w j ∧ w j ≤ (hi : ℝ) := by
  unfold mnWithin at h
  dsimp only at h
  split at h <;> exact mn_bounds_of_certWithin h hA hb

/-! ### Rational data -/

/-- Rational least-squares fit: with `A = (q i j)` and `b = (y i)` rational, if
    `lsqWithin A b [(j, 0, sol j - ε, sol j + ε)] = true` (by `native_decide`), then `A` has full
    column rank, a least-squares solution exists, and every one is within `ε` of `sol`. -/
theorem lsq_ratFit {m n : ℕ} {q : ℕ → ℕ → ℚ} {y sol : ℕ → ℚ} {ε : ℚ}
    (h : lsqWithin (ratRect m n q) (ratRect m 1 fun i _ => y i)
      ((List.range n).map fun j => (j, 0, sol j - ε, sol j + ε)) = true) :
    (∀ z : Fin n → ℝ, (Matrix.of fun (i : Fin m) (j : Fin n) => ((q i j : ℚ) : ℝ)) *ᵥ z = 0 →
        z = 0) ∧
    (∃ x : Fin n → ℝ, IsLSQ (Matrix.of fun (i : Fin m) (j : Fin n) => ((q i j : ℚ) : ℝ))
        (fun i => ((y i : ℚ) : ℝ)) x) ∧
    ∀ x : Fin n → ℝ, IsLSQ (Matrix.of fun (i : Fin m) (j : Fin n) => ((q i j : ℚ) : ℝ))
        (fun i => ((y i : ℚ) : ℝ)) x → ∀ j : Fin n, |x j - (sol j : ℝ)| ≤ (ε : ℝ) := by
  obtain ⟨hr, x, hx, -, hb⟩ := lsq_bounds_of_lsqWithin h (ratRect_mem m n q)
    (b' := fun i => ((y i : ℚ) : ℝ)) (fun i => ratRect_vec_mem m (fun i _ => y i) i)
  refine ⟨hr, ⟨x, hx⟩, fun x' hx' j => ?_⟩
  have := hb x' hx' j (sol j - ε) (sol j + ε)
    (List.mem_map.2 ⟨j, List.mem_range.2 j.isLt, rfl⟩)
  push_cast at this
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

/-- Rational minimum-norm solution: `A = (q i j)` is `m × n`, `b = (y i)`. -/
theorem mn_ratFit {m n : ℕ} {q : ℕ → ℕ → ℚ} {y sol : ℕ → ℚ} {ε : ℚ}
    (h : mnWithin (ratRect m n q) (ratRect m 1 fun i _ => y i)
      ((List.range n).map fun j => (j, 0, sol j - ε, sol j + ε)) = true) :
    (∀ z : Fin m → ℝ, (Matrix.of fun (i : Fin m) (j : Fin n) => ((q i j : ℚ) : ℝ))ᵀ *ᵥ z = 0 →
        z = 0) ∧
    (∃ x : Fin n → ℝ, IsMinNorm (Matrix.of fun (i : Fin m) (j : Fin n) => ((q i j : ℚ) : ℝ))
        (fun i => ((y i : ℚ) : ℝ)) x) ∧
    ∀ x : Fin n → ℝ, IsMinNorm (Matrix.of fun (i : Fin m) (j : Fin n) => ((q i j : ℚ) : ℝ))
        (fun i => ((y i : ℚ) : ℝ)) x → ∀ j : Fin n, |x j - (sol j : ℝ)| ≤ (ε : ℝ) := by
  obtain ⟨hr, x, hx, -, hb⟩ := mn_bounds_of_mnWithin h (ratRect_mem m n q)
    (b' := fun i => ((y i : ℚ) : ℝ)) (fun i => ratRect_vec_mem m (fun i _ => y i) i)
  refine ⟨hr, ⟨x, hx⟩, fun x' hx' j => ?_⟩
  have := hb x' hx' j (sol j - ε) (sol j + ε)
    (List.mem_map.2 ⟨j, List.mem_range.2 j.isLt, rfl⟩)
  push_cast at this
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

/-! ### `σ_min` and norm bounds (Gram matrix) -/

theorem le_hi_of_mem {I : Interval64} {x : ℝ} (hx : x ∈ I) (hn : I.hi.isNaN = false)
    (hi : I.hi.isInf = false) : x ≤ I.hi.toReal := by
  obtain ⟨-, ⟨hh, hx2⟩⟩ := mem_toSet_iff_toE.1 hx
  rw [toE_eq_toReal hn hi] at hx2
  exact EReal.coe_le_coe_iff.1 hx2

theorem gramI_mem {A : IRect} {A' : Matrix (Fin A.rows) (Fin A.cols) ℝ} (hA : A.Mem A') :
    (gramI A).Mem (A'ᵀ * A') := by
  have key : ∀ i j : Fin A.cols, (A'ᵀ * A') i j ∈ (gramI A).get i j := by
    intro i j
    obtain ⟨i, hi⟩ := i
    obtain ⟨j, hj⟩ := j
    show _ ∈ (IMat.ofFn A.cols _).get i j
    rw [get_ofFn hi hj]
    have : (A'ᵀ * A') ⟨i, hi⟩ ⟨j, hj⟩ = ∑ k : Fin A.rows, A' k ⟨i, hi⟩ * A' k ⟨j, hj⟩ := by
      simp [Matrix.mul_apply]
    rw [this, sum_fin_mul]
    refine mem_idot A.rows (fun k hk => ?_) (fun k hk => ?_)
    · simp only [extV, hk, ↓reduceDIte]; exact hA ⟨k, hk⟩ ⟨i, hi⟩
    · simp only [extV, hk, ↓reduceDIte]; exact hA ⟨k, hk⟩ ⟨j, hj⟩
  exact key

theorem quad_gram {p q : ℕ} {A' : Matrix (Fin p) (Fin q) ℝ} (x : Fin q → ℝ) :
    x ⬝ᵥ ((A'ᵀ * A') *ᵥ x) = (A' *ᵥ x) ⬝ᵥ (A' *ᵥ x) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- `sigSqGt A t = true`: `t ‖v‖² < ‖A' v‖²` for every `v ≠ 0`, every real `A' ∈ A`. -/
theorem sigSqGt_sound {A : IRect} {t : Float} (h : sigSqGt A t = true)
    {A' : Matrix (Fin A.rows) (Fin A.cols) ℝ} (hA : A.Mem A') {v : Fin A.cols → ℝ} (hv : v ≠ 0) :
    t.toReal * (v ⬝ᵥ v) < (A' *ᵥ v) ⬝ᵥ (A' *ᵥ v) := by
  simp only [sigSqGt, lamMinGt, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨-, hc⟩ := h
  have hsym : (A'ᵀ * A')ᵀ = A'ᵀ * A' := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have := lt_quad_of_lamMinCheck hc hsym (gramI_mem hA) hv
  exact lt_of_lt_of_eq this (quad_gram v)

/-- `sigMinGt A s = true` (`s ≥ 0`): `s² ‖v‖² ≤ ‖A' v‖²` for every `v`, every real `A' ∈ A`
    (`σ_min(A') ≥ s`). -/
theorem sigMinGt_sound {A : IRect} {s : ℚ} (h : sigMinGt A s = true)
    {A' : Matrix (Fin A.rows) (Fin A.cols) ℝ} (hA : A.Mem A') (v : Fin A.cols → ℝ) :
    (s : ℝ) ^ 2 * (v ⬝ᵥ v) ≤ (A' *ᵥ v) ⬝ᵥ (A' *ᵥ v) := by
  simp only [sigMinGt, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hs0, hg⟩ := h
  by_cases hv : v = 0
  · subst hv; simp
  · set t : Float := ((s * s : ℚ) : Interval64).hi with ht
    have hlt := sigSqGt_sound hg hA hv
    have hfin : t.isNaN = false ∧ t.isInf = false := by
      simp only [sigSqGt, lamMinGt, lamMinCheck, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq] at hg
      exact hg.2.1
    have hle : ((s * s : ℚ) : ℝ) ≤ t.toReal := le_hi_of_mem (ratCoe_mem (s * s)) hfin.1 hfin.2
    have hd := dot_self_nonneg v
    have : (s : ℝ) ^ 2 ≤ t.toReal := by push_cast at hle; nlinarith
    nlinarith

/-- **`‖A'⁺‖₂ ≤ 1 / s`.** With `sigMinGt A s = true`, every least-squares solution `x` of every
    `A' ∈ A` has `s² ‖x‖² ≤ ‖b'‖²` (for any `b'`). -/
theorem lsq_norm_bound {A : IRect} {s : ℚ} (h : sigMinGt A s = true)
    {A' : Matrix (Fin A.rows) (Fin A.cols) ℝ} (hA : A.Mem A') {b' : Fin A.rows → ℝ}
    {x : Fin A.cols → ℝ} (hx : IsLSQ A' b' x) : (s : ℝ) ^ 2 * (x ⬝ᵥ x) ≤ b' ⬝ᵥ b' :=
  pinv_bound (sigMinGt_sound h hA) (normal_of_isLSQ hx)

/-- `sigMinGtT A s = true`: `s² ‖y‖² ≤ ‖A'ᵀ y‖²` for every `y` (full row rank). -/
theorem sigMinGtT_sound {A : IRect} {s : ℚ} (h : sigMinGtT A s = true)
    {A' : Matrix (Fin A.rows) (Fin A.cols) ℝ} (hA : A.Mem A') (y : Fin A.rows → ℝ) :
    (s : ℝ) ^ 2 * (y ⬝ᵥ y) ≤ (A'ᵀ *ᵥ y) ⬝ᵥ (A'ᵀ *ᵥ y) :=
  sigMinGt_sound (A := A.transpose) h (transpose_mem hA) y

/-- **Minimum-norm bound.** With `sigMinGtT A s = true` and `mnCheck α A b R Xt D = true`, the
    minimum-norm solution `z` of `A' z = b'` has `s² ‖z‖² ≤ ‖b'‖²`. -/
theorem mn_norm_bound {α : Float} {A b : IRect} {R Xt D : FloatArray} {s : ℚ}
    (hc : mnCheck α A b R Xt D = true) (h : sigMinGtT A s = true)
    {A' : Matrix (Fin A.rows) (Fin A.cols) ℝ} (hA : A.Mem A') {b' : Fin A.rows → ℝ}
    (hb : ∀ i : Fin A.rows, b' i ∈ b.get i 0) {z : Fin A.cols → ℝ} (hz : IsMinNorm A' b' z) :
    (s : ℝ) ^ 2 * (z ⬝ᵥ z) ≤ b' ⬝ᵥ b' := by
  obtain ⟨-, z0, hz0, ⟨y, hy⟩, hu, -⟩ := mnCheck_sound hc hA hb
  have hzz := hu z hz
  subst hzz
  exact mn_bound (sigMinGtT_sound h hA) hz.1 hy

/-! ### Rank -/

theorem zeroRhs_mem (m : ℕ) (i : Fin m) :
    (0 : ℝ) ∈ (zeroRhs m).get i 0 := by
  simp only [zeroRhs]
  rw [rect_get_ofFn i.isLt (by omega)]
  exact zeroI_mem

/-- **Full column rank.** `fullColRankCheck A = true` (by `native_decide`) → every real
    `A' ∈ A` (`m × n`) has linearly independent columns (`A' x = 0 → x = 0`). -/
theorem fullColRank_of_check {A : IRect} (h : fullColRankCheck A = true)
    {A' : Matrix (Fin A.rows) (Fin A.cols) ℝ} (hA : A.Mem A') :
    ∀ x : Fin A.cols → ℝ, A' *ᵥ x = 0 → x = 0 :=
  (lsq_bounds_of_lsqWithin h hA (b' := 0) (fun i => zeroRhs_mem A.rows i)).1

/-- **Full row rank.** `fullRowRankCheck A = true` → `A'ᵀ y = 0 → y = 0` for every real
    `A' ∈ A`. -/
theorem fullRowRank_of_check {A : IRect} (h : fullRowRankCheck A = true)
    {A' : Matrix (Fin A.rows) (Fin A.cols) ℝ} (hA : A.Mem A') :
    ∀ y : Fin A.rows → ℝ, A'ᵀ *ᵥ y = 0 → y = 0 :=
  (mn_bounds_of_mnWithin h hA (b' := 0) (fun i => zeroRhs_mem A.rows i)).1

end RealFP.Lin
