/-
Soundness of verified least squares and minimum-norm solutions with a double-double residual
(`Interval64.Lin.lsqCheck128`, `mnCheck128`; core file `Interval64/LinLsq128.lean`). Same
statements as `RealFPMathlib.LinLsq` (`lsqCheck128_sound`, `mnCheck128_sound`); the data
`A`, `b` are `Interval128` matrices and the augmented system is checked by `linCheck128`.
-/
import RealFPMathlib.LinLsq
import RealFPMathlib.LinSolve128
import Interval64.LinLsq128

open Interval64 Interval64.Mat Interval64.Lin Interval128 Matrix Finset RealFP.Mat RealFP.Lsq
  RealFP.I128

noncomputable section

namespace RealFP.Lin

theorem rect128_transpose_get (A : IRect128) {i j : ℕ} (hi : i < A.cols) (hj : j < A.rows) :
    A.transpose.get i j = A.get j i := by
  simp only [IRect128.transpose]
  exact get_ofFnRect128 hi hj

theorem mem_point128 {α : Float} (hn : α.isNaN = false) (hi : α.isInf = false) :
    α.toReal ∈ toSet (Interval128.point α) := I128.mem_point (fv_toReal hn hi)

theorem augMat128_mem {α : Float} (hn : α.isNaN = false) (hi : α.isInf = false) {A : IRect128}
    {A' : Matrix (Fin A.rows) (Fin A.cols) ℝ} (hA : A.Mem (n := A.rows) A') :
    (augMat128 α A).Mem (augR α.toReal A') := by
  intro i j
  have key : ∀ i j : Fin (A.rows + A.cols), augR α.toReal A' i j ∈
      toSet ((augMat128 α A).get i j) := by
    intro i j
    induction i using Fin.addCases with
    | left i' =>
      induction j using Fin.addCases with
      | left j' =>
        have h1 := (Fin.castAdd A.cols i').isLt
        have h2 := (Fin.castAdd A.cols j').isLt
        unfold augMat128
        rw [get_ofFn128 h1 h2]
        simp only [Fin.val_castAdd, i'.isLt, j'.isLt, ↓reduceIte, augR_ll]
        by_cases hij : (i' : ℕ) = j'
        · have : i' = j' := Fin.ext hij
          simp only [this, ↓reduceIte]; exact mem_point128 hn hi
        · have : ¬ i' = j' := fun h => hij (congrArg Fin.val h)
          simp only [hij, this, ↓reduceIte]; exact mem_zero128
      | right j' =>
        have h1 := (Fin.castAdd A.cols i').isLt
        have h2 := (Fin.natAdd A.rows j').isLt
        unfold augMat128
        rw [get_ofFn128 h1 h2]
        simp only [Fin.val_castAdd, Fin.val_natAdd, i'.isLt,
          ↓reduceIte, augR_lr, Nat.not_lt.2 (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        exact hA i' j'
    | right i' =>
      induction j using Fin.addCases with
      | left j' =>
        have h1 := (Fin.natAdd A.rows i').isLt
        have h2 := (Fin.castAdd A.cols j').isLt
        unfold augMat128
        rw [get_ofFn128 h1 h2]
        simp only [Fin.val_castAdd, Fin.val_natAdd, j'.isLt,
          ↓reduceIte, augR_rl, Nat.not_lt.2 (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        exact hA j' i'
      | right j' =>
        have h1 := (Fin.natAdd A.rows i').isLt
        have h2 := (Fin.natAdd A.rows j').isLt
        unfold augMat128
        rw [get_ofFn128 h1 h2]
        simp only [Fin.val_natAdd,
          ↓reduceIte, augR_rr, Nat.not_lt.2 (Nat.le_add_right _ _)]
        exact mem_zero128
  exact key i j

theorem transpose128_mem {A : IRect128} {A' : Matrix (Fin A.rows) (Fin A.cols) ℝ}
    (hA : A.Mem (n := A.rows) A') :
    A.transpose.Mem (n := A.transpose.rows) (A'ᵀ : Matrix (Fin A.cols) (Fin A.rows) ℝ) := by
  intro i j
  rw [rect128_transpose_get A i.isLt j.isLt]
  exact hA j i

theorem aug_sound128 {α : Float} (hn : α.isNaN = false) (hi : α.isInf = false) {A B : IRect128}
    {R Xt : DDRect} {D : FloatArray} (h : linCheck128 (augMat128 α A) B R Xt D = true)
    {A' : Matrix (Fin A.rows) (Fin A.cols) ℝ} (hA : A.Mem (n := A.rows) A') (hc : B.cols = 1)
    (c : Fin A.rows → ℝ) (d : Fin A.cols → ℝ)
    (hB : ∀ i : Fin (A.rows + A.cols),
      (Fin.append c d : Fin (A.rows + A.cols) → ℝ) i ∈ toSet (B.get i 0)) :
    (augR α.toReal A').det ≠ 0 ∧
      ∀ (s : Fin A.rows → ℝ) (x : Fin A.cols → ℝ), α.toReal • s + A' *ᵥ x = c → A'ᵀ *ᵥ s = d →
        (∀ i : Fin A.rows, s i ∈ enclOf B.cols (linOut128 (augMat128 α A) B R Xt D) i 0) ∧
        (∀ j : Fin A.cols,
          x j ∈ enclOf B.cols (linOut128 (augMat128 α A) B R Xt D) (A.rows + j) 0) := by
  have h0 : 0 < B.cols := by omega
  have hB' : B.Mem (n := (augMat128 α A).n)
      (Matrix.of fun (i : Fin (A.rows + A.cols)) (_ : Fin B.cols) =>
        (Fin.append c d : Fin (A.rows + A.cols) → ℝ) i) := by
    intro i j
    have : (j : ℕ) = 0 := by have := j.isLt; omega
    change (Fin.append c d : Fin (A.rows + A.cols) → ℝ) i ∈ toSet (B.get i j)
    rw [this]; exact hB i
  have hK := augMat128_mem hn hi hA
  refine ⟨?_, fun s x h1 h2 => ?_⟩
  · exact det_ne_zero_of_linCheck128 h hK hB'
  · have hX : (augR α.toReal A') * (Matrix.of fun (i : Fin (A.rows + A.cols)) (_ : Fin B.cols) =>
        (Fin.append s x : Fin (A.rows + A.cols) → ℝ) i) =
        Matrix.of fun (i : Fin (A.rows + A.cols)) (_ : Fin B.cols) =>
          (Fin.append c d : Fin (A.rows + A.cols) → ℝ) i := by
      ext i l
      have := congrFun (augR_mulVec α.toReal A' s x) i
      rw [h1, h2] at this
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
    have hdet := det_ne_zero_of_linCheck128 h hK hB'
    have e : ∀ (i : Fin (A.rows + A.cols)) (l : Fin B.cols),
        ((augR α.toReal A')⁻¹ * (Matrix.of fun (i : Fin (A.rows + A.cols)) (_ : Fin B.cols) =>
          (Fin.append c d : Fin (A.rows + A.cols) → ℝ) i)) i l =
        (Fin.append s x : Fin (A.rows + A.cols) → ℝ) i := by
      intro i l
      have e0 : (augR α.toReal A')⁻¹ * (Matrix.of fun (i : Fin (A.rows + A.cols))
          (_ : Fin B.cols) => (Fin.append c d : Fin (A.rows + A.cols) → ℝ) i) =
          Matrix.of fun (i : Fin (A.rows + A.cols)) (_ : Fin B.cols) =>
            (Fin.append s x : Fin (A.rows + A.cols) → ℝ) i := by
        have hi1 := Matrix.nonsing_inv_mul (augR α.toReal A') (isUnit_iff_ne_zero.2 hdet)
        calc _ = (augR α.toReal A')⁻¹ * ((augR α.toReal A') * (Matrix.of fun (i : Fin (A.rows + A.cols))
              (_ : Fin B.cols) => (Fin.append s x : Fin (A.rows + A.cols) → ℝ) i)) := by rw [hX]
          _ = ((augR α.toReal A')⁻¹ * (augR α.toReal A')) * (Matrix.of fun (i : Fin (A.rows + A.cols))
              (_ : Fin B.cols) => (Fin.append s x : Fin (A.rows + A.cols) → ℝ) i) :=
            (Matrix.mul_assoc _ _ _).symm
          _ = _ := by rw [hi1, Matrix.one_mul]
      exact congrFun (congrFun e0 i) l
    have hinv : ∀ (i : Fin (A.rows + A.cols)) (l : Fin B.cols),
        (Fin.append s x : Fin (A.rows + A.cols) → ℝ) i ∈
          enclOf B.cols (linOut128 (augMat128 α A) B R Xt D) i l := by
      intro i l
      rw [← e i l]
      exact mem_encl_of_linCheck128 h hK hB' i l
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have := hinv (Fin.castAdd A.cols i) ⟨0, h0⟩
      simpa using this
    · have := hinv (Fin.natAdd A.rows j) ⟨0, h0⟩
      simpa using this

theorem lsRhs128_cols (p q : ℕ) (b : IRect128) : (lsRhs128 p q b).cols = 1 := rfl
theorem mnRhs128_cols (n m : ℕ) (b : IRect128) : (mnRhs128 n m b).cols = 1 := rfl

/-- **Soundness of verified least squares, double-double residual.** -/
theorem lsqCheck128_sound {α : Float} {A b : IRect128} {R Xt : DDRect} {D : FloatArray}
    (h : lsqCheck128 α A b R Xt D = true) {A' : Matrix (Fin A.rows) (Fin A.cols) ℝ}
    (hA : A.Mem (n := A.rows) A') {b' : Fin A.rows → ℝ}
    (hb : ∀ i : Fin A.rows, b' i ∈ toSet (b.get i 0)) :
    (∀ x, A' *ᵥ x = 0 → x = 0) ∧
    ∃ x : Fin A.cols → ℝ, IsLSQ A' b' x ∧ (∀ y, IsLSQ A' b' y → y = x) ∧
      ∀ y, IsLSQ A' b' y →
        (∀ j : Fin A.cols, y j ∈ lsqXEnclAt A.rows (lsqOut128 α A b R Xt D) j) ∧
        (∀ i : Fin A.rows, (b' - A' *ᵥ y) i ∈ lsqREncl α (lsqOut128 α A b R Xt D) i) := by
  simp only [lsqCheck128, Bool.and_eq_true] at h
  obtain ⟨hα, hl⟩ := h
  obtain ⟨hn, hi, hpos⟩ := alphaOK_finite hα
  have hB : ∀ i : Fin (A.rows + A.cols),
      (Fin.append b' (0 : Fin A.cols → ℝ) : Fin (A.rows + A.cols) → ℝ) i ∈
        toSet ((lsRhs128 A.rows A.cols b).get i 0) := by
    intro i
    induction i using Fin.addCases with
    | left i' =>
      have h1 := (Fin.castAdd A.cols i').isLt
      rw [Fin.append_left]
      simp only [lsRhs128]
      rw [get_ofFnRect128 h1 (by omega)]
      simpa [i'.isLt] using hb i'
    | right j' =>
      have h1 := (Fin.natAdd A.rows j').isLt
      rw [Fin.append_right]
      simp only [lsRhs128]
      rw [get_ofFnRect128 h1 (by omega)]
      simpa using mem_zero128
  obtain ⟨hdet, hs⟩ := aug_sound128 hn hi hl hA (lsRhs128_cols _ _ _) b' 0 hB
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

/-- **Soundness of the verified minimum-norm solution, double-double residual.** -/
theorem mnCheck128_sound {α : Float} {A b : IRect128} {R Xt : DDRect} {D : FloatArray}
    (h : mnCheck128 α A b R Xt D = true) {A' : Matrix (Fin A.rows) (Fin A.cols) ℝ}
    (hA : A.Mem (n := A.rows) A') {b' : Fin A.rows → ℝ}
    (hb : ∀ i : Fin A.rows, b' i ∈ toSet (b.get i 0)) :
    (∀ y, A'ᵀ *ᵥ y = 0 → y = 0) ∧
    ∃ z : Fin A.cols → ℝ, IsMinNorm A' b' z ∧ (∃ y : Fin A.rows → ℝ, z = A'ᵀ *ᵥ y) ∧
      (∀ w, IsMinNorm A' b' w → w = z) ∧
      ∀ w, IsMinNorm A' b' w → ∀ j : Fin A.cols, w j ∈ mnXEncl (mnOut128 α A b R Xt D) j := by
  simp only [mnCheck128, Bool.and_eq_true] at h
  obtain ⟨hα, hl⟩ := h
  obtain ⟨hn, hi, hpos⟩ := alphaOK_finite hα
  have hαr : 0 < α.toReal := toReal_pos hpos hn hi
  have hAt := transpose128_mem hA
  have hB : ∀ i : Fin (A.cols + A.rows),
      (Fin.append (0 : Fin A.cols → ℝ) b' : Fin (A.cols + A.rows) → ℝ) i ∈
        toSet ((mnRhs128 A.cols A.rows b).get i 0) := by
    intro i
    induction i using Fin.addCases with
    | left i' =>
      have h1 := (Fin.castAdd A.rows i').isLt
      rw [Fin.append_left]
      simp only [mnRhs128]
      rw [get_ofFnRect128 h1 (by omega)]
      have : (i' : ℕ) < A.cols := i'.isLt
      simpa [this] using mem_zero128
    | right j' =>
      have h1 := (Fin.natAdd A.cols j').isLt
      rw [Fin.append_right]
      simp only [mnRhs128]
      rw [get_ofFnRect128 h1 (by omega)]
      have h3 : ¬ (A.cols + (j' : ℕ) < A.cols) := by omega
      have h4 : A.cols + (j' : ℕ) - A.cols = j' := by omega
      simpa [h3, h4] using hb j'
  obtain ⟨hdet, hs⟩ := aug_sound128 (A := A.transpose) hn hi hl hAt (mnRhs128_cols _ _ _) 0 b'
    (by exact hB)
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

theorem lsq128_bounds_of_certWithin {α : Float} {A b : IRect128} {c : LinCert128}
    {bnds : List Bound} (h : lsqCertWithin128 α A b c bnds = true)
    {A' : Matrix (Fin A.rows) (Fin A.cols) ℝ} (hA : A.Mem (n := A.rows) A')
    {b' : Fin A.rows → ℝ} (hb : ∀ i : Fin A.rows, b' i ∈ toSet (b.get i 0)) :
    (∀ x, A' *ᵥ x = 0 → x = 0) ∧
    ∃ x : Fin A.cols → ℝ, IsLSQ A' b' x ∧ (∀ y, IsLSQ A' b' y → y = x) ∧
      ∀ y, IsLSQ A' b' y → ∀ (j : Fin A.cols) (lo hi : ℚ),
        ((j : ℕ), 0, lo, hi) ∈ bnds → (lo : ℝ) ≤ y j ∧ y j ≤ (hi : ℝ) := by
  simp only [lsqCertWithin128, Bool.and_eq_true] at h
  obtain ⟨hc, hbd⟩ := h
  obtain ⟨hr, x, hx, hu, hm⟩ := lsqCheck128_sound hc hA hb
  refine ⟨hr, x, hx, hu, fun y hy j lo hi hmem => ?_⟩
  have hyj := (hm y hy).1 j
  simp only [boundsOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hbd
  obtain ⟨⟨-, h1⟩, h2⟩ := hbd _ (List.mem_map.2 ⟨_, hmem, rfl⟩)
  exact ⟨ge_of_mem_loGe hyj h1, le_of_mem_hiLe hyj h2⟩

theorem lsq128_bounds_of_lsqWithin128 {A b : IRect128} {bnds : List Bound}
    (h : lsqWithin128 A b bnds = true) {A' : Matrix (Fin A.rows) (Fin A.cols) ℝ}
    (hA : A.Mem (n := A.rows) A') {b' : Fin A.rows → ℝ}
    (hb : ∀ i : Fin A.rows, b' i ∈ toSet (b.get i 0)) :
    (∀ x, A' *ᵥ x = 0 → x = 0) ∧
    ∃ x : Fin A.cols → ℝ, IsLSQ A' b' x ∧ (∀ y, IsLSQ A' b' y → y = x) ∧
      ∀ y, IsLSQ A' b' y → ∀ (j : Fin A.cols) (lo hi : ℚ),
        ((j : ℕ), 0, lo, hi) ∈ bnds → (lo : ℝ) ≤ y j ∧ y j ≤ (hi : ℝ) := by
  unfold lsqWithin128 at h
  dsimp only at h
  split at h <;> exact lsq128_bounds_of_certWithin h hA hb

theorem mn128_bounds_of_certWithin {α : Float} {A b : IRect128} {c : LinCert128}
    {bnds : List Bound} (h : mnCertWithin128 α A b c bnds = true)
    {A' : Matrix (Fin A.rows) (Fin A.cols) ℝ} (hA : A.Mem (n := A.rows) A')
    {b' : Fin A.rows → ℝ} (hb : ∀ i : Fin A.rows, b' i ∈ toSet (b.get i 0)) :
    (∀ y, A'ᵀ *ᵥ y = 0 → y = 0) ∧
    ∃ z : Fin A.cols → ℝ, IsMinNorm A' b' z ∧ (∀ w, IsMinNorm A' b' w → w = z) ∧
      ∀ w, IsMinNorm A' b' w → ∀ (j : Fin A.cols) (lo hi : ℚ),
        ((j : ℕ), 0, lo, hi) ∈ bnds → (lo : ℝ) ≤ w j ∧ w j ≤ (hi : ℝ) := by
  simp only [mnCertWithin128, Bool.and_eq_true] at h
  obtain ⟨hc, hbd⟩ := h
  obtain ⟨hr, z, hz, -, hu, hm⟩ := mnCheck128_sound hc hA hb
  refine ⟨hr, z, hz, hu, fun w hw j lo hi hmem => ?_⟩
  have hwj := hm w hw j
  simp only [boundsOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hbd
  obtain ⟨⟨-, h1⟩, h2⟩ := hbd _ hmem
  exact ⟨ge_of_mem_loGe hwj h1, le_of_mem_hiLe hwj h2⟩

theorem mn128_bounds_of_mnWithin128 {A b : IRect128} {bnds : List Bound}
    (h : mnWithin128 A b bnds = true) {A' : Matrix (Fin A.rows) (Fin A.cols) ℝ}
    (hA : A.Mem (n := A.rows) A') {b' : Fin A.rows → ℝ}
    (hb : ∀ i : Fin A.rows, b' i ∈ toSet (b.get i 0)) :
    (∀ y, A'ᵀ *ᵥ y = 0 → y = 0) ∧
    ∃ z : Fin A.cols → ℝ, IsMinNorm A' b' z ∧ (∀ w, IsMinNorm A' b' w → w = z) ∧
      ∀ w, IsMinNorm A' b' w → ∀ (j : Fin A.cols) (lo hi : ℚ),
        ((j : ℕ), 0, lo, hi) ∈ bnds → (lo : ℝ) ≤ w j ∧ w j ≤ (hi : ℝ) := by
  unfold mnWithin128 at h
  dsimp only at h
  split at h <;> exact mn128_bounds_of_certWithin h hA hb

/-! ### Rational data -/

theorem lsq_ratFit128 {m n : ℕ} {q : ℕ → ℕ → ℚ} {y sol : ℕ → ℚ} {ε : ℚ}
    (h : lsqWithin128 (ratRect128 m n q) (ratRect128 m 1 fun i _ => y i)
      ((List.range n).map fun j => (j, 0, sol j - ε, sol j + ε)) = true) :
    (∀ z : Fin n → ℝ, (Matrix.of fun (i : Fin m) (j : Fin n) => ((q i j : ℚ) : ℝ)) *ᵥ z = 0 →
        z = 0) ∧
    (∃ x : Fin n → ℝ, IsLSQ (Matrix.of fun (i : Fin m) (j : Fin n) => ((q i j : ℚ) : ℝ))
        (fun i => ((y i : ℚ) : ℝ)) x) ∧
    ∀ x : Fin n → ℝ, IsLSQ (Matrix.of fun (i : Fin m) (j : Fin n) => ((q i j : ℚ) : ℝ))
        (fun i => ((y i : ℚ) : ℝ)) x → ∀ j : Fin n, |x j - (sol j : ℝ)| ≤ (ε : ℝ) := by
  obtain ⟨hr, x, hx, -, hb⟩ := lsq128_bounds_of_lsqWithin128 h (ratRect128_mem m n q)
    (b' := fun i => ((y i : ℚ) : ℝ)) (fun i => by
      exact ratRect128_mem m 1 (fun i _ => y i) i ⟨0, Nat.one_pos⟩)
  refine ⟨hr, ⟨x, hx⟩, fun x' hx' j => ?_⟩
  have := hb x' hx' j (sol j - ε) (sol j + ε)
    (List.mem_map.2 ⟨j, List.mem_range.2 j.isLt, rfl⟩)
  push_cast at this
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

theorem mn_ratFit128 {m n : ℕ} {q : ℕ → ℕ → ℚ} {y sol : ℕ → ℚ} {ε : ℚ}
    (h : mnWithin128 (ratRect128 m n q) (ratRect128 m 1 fun i _ => y i)
      ((List.range n).map fun j => (j, 0, sol j - ε, sol j + ε)) = true) :
    (∀ z : Fin m → ℝ, (Matrix.of fun (i : Fin m) (j : Fin n) => ((q i j : ℚ) : ℝ))ᵀ *ᵥ z = 0 →
        z = 0) ∧
    (∃ x : Fin n → ℝ, IsMinNorm (Matrix.of fun (i : Fin m) (j : Fin n) => ((q i j : ℚ) : ℝ))
        (fun i => ((y i : ℚ) : ℝ)) x) ∧
    ∀ x : Fin n → ℝ, IsMinNorm (Matrix.of fun (i : Fin m) (j : Fin n) => ((q i j : ℚ) : ℝ))
        (fun i => ((y i : ℚ) : ℝ)) x → ∀ j : Fin n, |x j - (sol j : ℝ)| ≤ (ε : ℝ) := by
  obtain ⟨hr, x, hx, -, hb⟩ := mn128_bounds_of_mnWithin128 h (ratRect128_mem m n q)
    (b' := fun i => ((y i : ℚ) : ℝ)) (fun i => by
      exact ratRect128_mem m 1 (fun i _ => y i) i ⟨0, Nat.one_pos⟩)
  refine ⟨hr, ⟨x, hx⟩, fun x' hx' j => ?_⟩
  have := hb x' hx' j (sol j - ε) (sol j + ε)
    (List.mem_map.2 ⟨j, List.mem_range.2 j.isLt, rfl⟩)
  push_cast at this
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

end RealFP.Lin
