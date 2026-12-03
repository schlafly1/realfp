/-
Soundness of the sparse (CSR) interval-matrix computations (`Interval64.ISparse`,
`Interval64.Lin`, core file `Interval64/Sparse.lean`).

* `ISparse.Mem S A'` : `A'` is `S.rows × S.cols` and every entry lies in `S.get i j`
  (so entries outside the stored pattern are `0`).
* `mem_spmv`, `mem_spResidual` : the sparse product / residual enclose `A' X'`, `B' - A' X'`.
* `lowerSolve_sound`, `upperSolve_sound` : if `lowerOK S` (`upperOK S`), every real `A' ∈ S` is
  invertible and `A'⁻¹ B'` lies in the substitution enclosure.
* `linOf_sound` : the `linCheck` argument for any `C ∋ I - R A'`, `res ∋ B' - A' Xt`.
* `spLinCheck_sound` (and `mem_encl_of_spSolveCheck`, `bounds_of_spSolveWithin`, …).
* `mem_ofRatCSR` : the exact rational CSR matrix lies in `ofRatCSR …` (for any input).
-/
import RealFPMathlib.LinSolve
import Interval64.Sparse

open Interval64 Interval64.Mat Interval64.Lin Interval64.ISparse Matrix Finset RealFP.Mat

noncomputable section

namespace RealFP.Sparse

open RealFP.Lin

/-- The real `r × c` matrix `A'` lies in `S` (and has its shape). -/
def _root_.Interval64.ISparse.Mem (S : ISparse) {r c : ℕ} (A' : Matrix (Fin r) (Fin c) ℝ) : Prop :=
  r = S.rows ∧ c = S.cols ∧ ∀ (i : Fin r) (j : Fin c), A' i j ∈ S.get i j

theorem mem_zeroI_iff {x : ℝ} : x ∈ Interval64.Mat.zeroI ↔ x = 0 := by
  constructor
  · intro h
    obtain ⟨⟨-, h1⟩, ⟨-, h2⟩⟩ := mem_toSet_iff_toE.1 h
    change (0 : Float).toE ≤ _ at h1; change _ ≤ (0 : Float).toE at h2
    rw [toE_zero] at h1 h2
    exact le_antisymm (by exact_mod_cast h2) (by exact_mod_cast h1)
  · rintro rfl; exact RealFP.Mat.zeroI_mem

theorem neg_of_mem_hi {R : Interval64} {x : ℝ} (hx : x ∈ R) (h : R.hi < (0 : Float)) : x < 0 := by
  have h0 : (0 : Float).toReal = 0 := by
    have := toReal_mem_point (f := 0) isNaN_zero (by decide)
    exact (mem_zeroI_iff.1 this)
  have := lt_of_mem_hi_lt hx h isNaN_zero (by decide)
  rwa [h0] at this

theorem ne_zero_of_mem {d : Interval64} {x : ℝ} (hx : x ∈ d)
    (h : (decide (0 < d.lo) || decide (d.hi < 0)) = true) : x ≠ 0 := by
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact (pos_of_mem_lo hx h).ne'
  · exact (neg_of_mem_hi hx h).ne

/-! ### CSR layout -/

section Layout
variable (S : ISparse)

theorem rowOK_iff (i : ℕ) :
    S.rowOK i = true ↔ S.rp i ≤ S.rp (i + 1) ∧ ∀ t < S.rlen i,
      S.ci (S.rp i + t) < S.cols ∧ (t = 0 ∨ S.ci (S.rp i + t - 1) < S.ci (S.rp i + t)) := by
  simp [ISparse.rowOK, List.all_eq_true, List.mem_range]

theorem rowOK_of_wf (h : S.wf = true) {i : ℕ} (hi : i < S.rows) : S.rowOK i = true := by
  simp only [ISparse.wf, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  exact h.1.1.1.2 i hi

variable {S} {i : ℕ}

theorem ci_lt (h : S.rowOK i = true) {t : ℕ} (ht : t < S.rlen i) : S.ci (S.rp i + t) < S.cols :=
  ((rowOK_iff S i).1 h).2 t ht |>.1

theorem ci_mono (h : S.rowOK i = true) {t₁ t₂ : ℕ} (h12 : t₁ < t₂) (ht : t₂ < S.rlen i) :
    S.ci (S.rp i + t₁) < S.ci (S.rp i + t₂) := by
  induction t₂ with
  | zero => omega
  | succ t ih =>
    have hadj := (((rowOK_iff S i).1 h).2 (t + 1) ht).2
    have hadj' : S.ci (S.rp i + t) < S.ci (S.rp i + (t + 1)) := by
      rcases hadj with h0 | h0
      · omega
      · simpa [show S.rp i + (t + 1) - 1 = S.rp i + t by omega] using h0
    rcases Nat.lt_or_ge t₁ t with h1 | h1
    · exact (ih h1 (by omega)).trans hadj'
    · rw [show t₁ = t by omega]; exact hadj'

theorem ci_inj (h : S.rowOK i = true) {t₁ t₂ : ℕ} (h1 : t₁ < S.rlen i) (h2 : t₂ < S.rlen i)
    (he : S.ci (S.rp i + t₁) = S.ci (S.rp i + t₂)) : t₁ = t₂ := by
  rcases Nat.lt_trichotomy t₁ t₂ with h3 | h3 | h3
  · exact absurd he (ci_mono h h3 h2).ne
  · exact h3
  · exact absurd he (ci_mono h h3 h1).ne'

theorem findAux_none {j : ℕ} : ∀ (len p : ℕ), (∀ t < len, S.ci (p + t) ≠ j) →
    S.findAux j p len = none
  | 0, _, _ => rfl
  | len + 1, p, h => by
    have h0 := h 0 (by omega)
    simp only [Nat.add_zero] at h0
    simp only [ISparse.findAux, h0, ↓reduceIte]
    exact findAux_none len (p + 1) fun t ht => by
      simpa [Nat.add_assoc, Nat.add_comm 1 t] using h (t + 1) (by omega)

theorem findAux_some {j : ℕ} : ∀ (len p t : ℕ), t < len → S.ci (p + t) = j →
    (∀ t' < t, S.ci (p + t') ≠ j) → S.findAux j p len = some (p + t)
  | 0, _, _, ht, _, _ => absurd ht (by omega)
  | len + 1, p, t, ht, hj, hb => by
    rcases Nat.eq_zero_or_pos t with rfl | htp
    · simp only [Nat.add_zero] at hj
      simp [ISparse.findAux, hj]
    · have h0 := hb 0 htp
      simp only [Nat.add_zero] at h0
      simp only [ISparse.findAux, h0, ↓reduceIte]
      have := findAux_some (j := j) len (p + 1) (t - 1) (by omega)
        (by rw [show p + 1 + (t - 1) = p + t by omega]; exact hj)
        (fun t' ht' => by
          rw [show p + 1 + t' = p + (t' + 1) by omega]; exact hb (t' + 1) (by omega))
      rw [this, show p + 1 + (t - 1) = p + t by omega]

theorem get_ci (h : S.rowOK i = true) {t : ℕ} (ht : t < S.rlen i) :
    S.get i (S.ci (S.rp i + t)) = S.val (S.rp i + t) := by
  have : S.findK i (S.ci (S.rp i + t)) = some (S.rp i + t) :=
    findAux_some _ _ _ ht rfl fun t' ht' => (ci_mono h ht' ht).ne
  simp [ISparse.get, this]

theorem get_none {j : ℕ} (h : ∀ t < S.rlen i, S.ci (S.rp i + t) ≠ j) : S.get i j = zeroI := by
  have : S.findK i j = none := findAux_none _ _ h
  simp [ISparse.get, this]

theorem get_of_findK {j p : ℕ} (h : S.findK i j = some p) : S.get i j = S.val p := by
  simp [ISparse.get, h]

theorem get_of_findK_none {j : ℕ} (h : S.findK i j = none) : S.get i j = zeroI := by
  simp [ISparse.get, h]

/-- Sum over the columns of row `i` = sum over its stored positions. -/
theorem sum_row (h : S.rowOK i = true) (F : ℕ → ℝ)
    (hF : ∀ j < S.cols, (∀ t < S.rlen i, S.ci (S.rp i + t) ≠ j) → F j = 0) :
    ∑ j ∈ range S.cols, F j = ∑ t ∈ range (S.rlen i), F (S.ci (S.rp i + t)) := by
  have hinj : Set.InjOn (fun t => S.ci (S.rp i + t)) (range (S.rlen i)) := by
    intro a ha b hb he
    exact ci_inj h (by simpa using ha) (by simpa using hb) he
  rw [← Finset.sum_image (f := F) hinj]
  symm
  refine Finset.sum_subset (fun j hj => ?_) (fun j hj hn => ?_)
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hj
    exact Finset.mem_range.2 (ci_lt h (by simpa using ht))
  · refine hF j (by simpa using hj) fun t ht he => hn ?_
    exact Finset.mem_image.2 ⟨t, by simpa using ht, he⟩

end Layout

/-! ### Real entries -/

/-- Zero extension of `A'` to `ℕ × ℕ`. -/
def aE {r c : ℕ} (A' : Matrix (Fin r) (Fin c) ℝ) (i j : ℕ) : ℝ :=
  if h : i < r ∧ j < c then A' ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

section Entries
variable {S : ISparse} {r c : ℕ} {A' : Matrix (Fin r) (Fin c) ℝ} {i : ℕ}

theorem aE_fin (i : Fin r) (j : Fin c) : aE A' i j = A' i j := by
  simp [aE, i.isLt, j.isLt]

theorem aE_mem (hA : S.Mem A') {i j : ℕ} (hi : i < S.rows) (hj : j < S.cols) :
    aE A' i j ∈ S.get i j := by
  obtain ⟨hr, hc, h⟩ := hA
  subst hr hc
  simpa [aE, hi, hj] using h ⟨i, hi⟩ ⟨j, hj⟩

theorem aE_ci (hA : S.Mem A') (hi : i < S.rows) (h : S.rowOK i = true) {t : ℕ}
    (ht : t < S.rlen i) : aE A' i (S.ci (S.rp i + t)) ∈ S.val (S.rp i + t) := by
  rw [← get_ci h ht]; exact aE_mem hA hi (ci_lt h ht)

theorem aE_zero (hA : S.Mem A') {i j : ℕ} (h : ∀ t < S.rlen i, S.ci (S.rp i + t) ≠ j) :
    aE A' i j = 0 := by
  by_cases hij : i < S.rows ∧ j < S.cols
  · have := aE_mem hA hij.1 hij.2
    rw [get_none h] at this
    exact mem_zeroI_iff.1 this
  · obtain ⟨hr, hc, -⟩ := hA
    subst hr hc
    simp [aE, hij]

theorem aE_findK (hA : S.Mem A') {i j : ℕ} (hi : i < S.rows) (hj : j < S.cols) :
    match S.findK i j with
    | some p => aE A' i j ∈ S.val p
    | none => aE A' i j = 0 := by
  have := aE_mem hA hi hj
  split
  · rename_i p hp; rwa [get_of_findK hp] at this
  · rename_i hp; rw [get_of_findK_none hp] at this; exact mem_zeroI_iff.1 this

/-- Row `i` of `A' x` as a sum over the stored positions. -/
theorem row_sum (hA : S.Mem A') (h : S.rowOK i = true) (x : ℕ → ℝ) :
    ∑ j ∈ range c, aE A' i j * x j =
      ∑ t ∈ range (S.rlen i), aE A' i (S.ci (S.rp i + t)) * x (S.ci (S.rp i + t)) := by
  have hc : c = S.cols := hA.2.1
  subst hc
  exact sum_row h _ fun j _ hn => by rw [aE_zero hA hn, zero_mul]

theorem fin_sum (i : Fin r) (x : Fin c → ℝ) :
    ∑ j, A' i j * x j = ∑ j ∈ range c, aE A' i j * extV x j := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => aE A' i j * extV x j)]
  simp [aE, extV, i.isLt]

end Entries

/-! ### Sparse product and residual -/

section Spmv
variable {S : ISparse} {r c : ℕ} {A' : Matrix (Fin r) (Fin c) ℝ}

theorem mem_spEnt (hw : S.wf = true) (hA : S.Mem A') (i : Fin r) {X : IRect} {l : ℕ}
    (x : Fin c → ℝ) (hx : ∀ j : Fin c, x j ∈ X.get j l) :
    ∑ j, A' i j * x j ∈ spEnt S X i l := by
  have hr : r = S.rows := hA.1
  have hc : c = S.cols := hA.2.1
  have hi : (i : ℕ) < S.rows := hr ▸ i.isLt
  have hrow := rowOK_of_wf S hw hi
  rw [fin_sum, row_sum hA hrow, spEnt]
  refine mem_isum _ fun t ht => Iv.mem_mul (aE_ci hA hi hrow ht) ?_
  have hj := ci_lt hrow ht
  rw [← hc] at hj
  simpa [extV, hj] using hx ⟨_, hj⟩

theorem unpack_get {r c : ℕ} {o : FloatArray} {i l : ℕ} (hi : i < r) (hl : l < c) :
    (unpackRect r c o).get i l = ⟨fget o (2 * (i * c + l)), fget o (2 * (i * c + l) + 1)⟩ := by
  simp only [IRect.get, unpackRect]
  rw [fget_ofFn (idx_lt' hi hl), fget_ofFn (idx_lt' hi hl)]

theorem spmv_get {X : IRect} {i l : ℕ} (hi : i < S.rows) (hl : l < X.cols) :
    (spmv S X).get i l = spEnt S X i l := by
  have hp := idx_lt' hi hl
  rw [spmv, unpack_get hi hl]
  show (⟨fget (spmvSpec S X) _, fget (spmvSpec S X) _⟩ : Interval64) = _
  simp only [spmvSpec]
  rw [fget_ofFn (by omega), fget_ofFn (by omega)]
  have h1 : 2 * (i * X.cols + l) / 2 = i * X.cols + l := by omega
  have h2 : (2 * (i * X.cols + l) + 1) / 2 = i * X.cols + l := by omega
  simp only [h1, h2, idx_div hl, idx_mod hl, Nat.mul_mod_right, ↓reduceIte,
    show (2 * (i * X.cols + l) + 1) % 2 = 1 by omega, show (1 : ℕ) ≠ 0 by omega]

/-- **Sparse product**: `(A' X') i l ∈ (spmv S X).get i l` for `A' ∈ S`, `X' ∈ X`. -/
theorem mem_spmv (hw : S.wf = true) (hA : S.Mem A') {X : IRect}
    {X' : Matrix (Fin c) (Fin X.cols) ℝ} (hX : X.Mem X') (i : Fin r) (l : Fin X.cols) :
    (A' * X') i l ∈ (spmv S X).get i l := by
  have hi : (i : ℕ) < S.rows := hA.1 ▸ i.isLt
  rw [spmv_get hi l.isLt, Matrix.mul_apply]
  exact mem_spEnt hw hA i _ fun j => hX j l

/-- **Sparse residual**: `(B' - A' X') i l ∈ (spResidual S B Xt).get i l`. -/
theorem mem_spResidual (hw : S.wf = true) (hA : S.Mem A') {B Xt : IRect}
    {B' : Matrix (Fin r) (Fin B.cols) ℝ} (hB : B.Mem B') {X' : Matrix (Fin c) (Fin B.cols) ℝ}
    (hX : ∀ (j : Fin c) (l : Fin B.cols), X' j l ∈ Xt.get j l) (hl : B.cols ≤ Xt.cols)
    (i : Fin r) (l : Fin B.cols) :
    (B' - A' * X') i l ∈ (spResidual S B Xt).get i l := by
  have hi : (i : ℕ) < S.rows := hA.1 ▸ i.isLt
  simp only [spResidual]
  rw [rect_get_ofFn hi l.isLt, spmv_get hi (by omega), Matrix.sub_apply, Matrix.mul_apply]
  exact Iv.sub_mem (hB i l) (mem_spEnt hw hA i _ fun j => hX j l)

end Spmv

/-! ### Triangular solves -/

section Tri
variable {S : ISparse} {B : IRect} {i : ℕ}

theorem getD_append_left {a b : Array Interval64} {k : ℕ} (hk : k < a.size) (d : Interval64) :
    (a ++ b).getD k d = a.getD k d := by
  simp [Array.getD, hk, Array.getElem_append_left hk, show k < a.size + b.size by omega]

theorem getD_append_right {a b : Array Interval64} {k : ℕ} (hk : k < b.size) (d : Interval64) :
    (a ++ b).getD (a.size + k) d = b.getD k d := by
  simp [Array.getD, hk, Array.getElem_append_right]

theorem lowerArr_size (c : ℕ) : (lowerArr S B c).size = c * B.cols := by
  induction c with
  | zero => simp [lowerArr]
  | succ c ih => simp [lowerArr, ih, Nat.succ_mul]

theorem upperArr_size (c : ℕ) : (upperArr S B c).size = c * B.cols := by
  induction c with
  | zero => simp [upperArr]
  | succ c ih => simp [upperArr, ih, Nat.succ_mul]

theorem lowerOK_iff :
    lowerOK S = true ↔ S.wf = true ∧ S.rows = S.cols ∧ ∀ i < S.rows, lowerRowOK S i = true := by
  simp [lowerOK, List.all_eq_true, and_assoc]

theorem upperOK_iff :
    upperOK S = true ↔ S.wf = true ∧ S.rows = S.cols ∧ ∀ i < S.rows, upperRowOK S i = true := by
  simp [upperOK, List.all_eq_true, and_assoc]

/-- Facts about a lower-triangular row: the last stored column is `i`, the others are `< i`. -/
theorem lower_row (hrow : S.rowOK i = true) (hl : lowerRowOK S i = true) :
    0 < S.rlen i ∧ S.rp (i + 1) - 1 = S.rp i + (S.rlen i - 1) ∧
      S.ci (S.rp i + (S.rlen i - 1)) = i ∧
      (decide (0 < (S.val (S.rp i + (S.rlen i - 1))).lo) ||
        decide ((S.val (S.rp i + (S.rlen i - 1))).hi < 0)) = true ∧
      ∀ t < S.rlen i - 1, S.ci (S.rp i + t) < i := by
  simp only [lowerRowOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hl
  obtain ⟨⟨hpos, hci⟩, hd⟩ := hl
  have hle := ((rowOK_iff S i).1 hrow).1
  have he : S.rp (i + 1) - 1 = S.rp i + (S.rlen i - 1) := by
    simp only [ISparse.rlen] at hpos ⊢; omega
  rw [he] at hci hd
  refine ⟨hpos, he, hci, hd, fun t ht => ?_⟩
  have := ci_mono hrow (show t < S.rlen i - 1 by omega) (show S.rlen i - 1 < S.rlen i by omega)
  rwa [hci] at this

theorem upper_row (hrow : S.rowOK i = true) (hu : upperRowOK S i = true) :
    0 < S.rlen i ∧ S.ci (S.rp i) = i ∧
      (decide (0 < (S.val (S.rp i)).lo) || decide ((S.val (S.rp i)).hi < 0)) = true ∧
      ∀ t < S.rlen i - 1, i < S.ci (S.rp i + 1 + t) := by
  simp only [upperRowOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hu
  obtain ⟨⟨hpos, hci⟩, hd⟩ := hu
  refine ⟨hpos, hci, hd, fun t ht => ?_⟩
  have := ci_mono hrow (show 0 < t + 1 by omega) (show t + 1 < S.rlen i by omega)
  rw [Nat.add_zero, hci] at this
  rwa [Nat.add_assoc, Nat.add_comm 1 t]

variable {n : ℕ} {A' : Matrix (Fin n) (Fin n) ℝ} {B' : Matrix (Fin n) (Fin B.cols) ℝ}

theorem lower_zero (hw : S.wf = true) (hL : ∀ i < S.rows, lowerRowOK S i = true)
    (hA : S.Mem A') (i j : Fin n) (hij : i < j) : A' i j = 0 := by
  have hi : (i : ℕ) < S.rows := hA.1 ▸ i.isLt
  have hrow := rowOK_of_wf S hw hi
  obtain ⟨hpos, -, hci, -, hlt⟩ := lower_row hrow (hL i hi)
  rw [← aE_fin (A' := A') i j]
  refine aE_zero hA fun t ht he => ?_
  have : (j : ℕ) ≤ i := by
    rw [← he]
    rcases Nat.lt_or_ge t (S.rlen i - 1) with h1 | h1
    · exact (hlt t h1).le
    · rw [show t = S.rlen i - 1 by omega, hci]
  exact absurd (Fin.lt_def.1 hij) (by omega)

theorem upper_zero (hw : S.wf = true) (hU : ∀ i < S.rows, upperRowOK S i = true)
    (hA : S.Mem A') (i j : Fin n) (hij : j < i) : A' i j = 0 := by
  have hi : (i : ℕ) < S.rows := hA.1 ▸ i.isLt
  have hrow := rowOK_of_wf S hw hi
  obtain ⟨hpos, hci, -, hgt⟩ := upper_row hrow (hU i hi)
  rw [← aE_fin (A' := A') i j]
  refine aE_zero hA fun t ht he => ?_
  have : (i : ℕ) ≤ j := by
    rw [← he]
    rcases Nat.eq_zero_or_pos t with h1 | h1
    · rw [h1, Nat.add_zero, hci]
    · have := hgt (t - 1) (by omega)
      rw [show S.rp i + 1 + (t - 1) = S.rp i + t by omega] at this
      exact this.le
  exact absurd (Fin.lt_def.1 hij) (by omega)

theorem diag_ne_zero_lower (hw : S.wf = true) (hL : ∀ i < S.rows, lowerRowOK S i = true)
    (hA : S.Mem A') (i : Fin n) : A' i i ≠ 0 := by
  have hi : (i : ℕ) < S.rows := hA.1 ▸ i.isLt
  have hrow := rowOK_of_wf S hw hi
  obtain ⟨hpos, -, hci, hd, -⟩ := lower_row hrow (hL i hi)
  have := aE_ci hA hi hrow (show S.rlen i - 1 < S.rlen i by omega)
  rw [hci, aE_fin] at this
  exact ne_zero_of_mem this hd

theorem diag_ne_zero_upper (hw : S.wf = true) (hU : ∀ i < S.rows, upperRowOK S i = true)
    (hA : S.Mem A') (i : Fin n) : A' i i ≠ 0 := by
  have hi : (i : ℕ) < S.rows := hA.1 ▸ i.isLt
  have hrow := rowOK_of_wf S hw hi
  obtain ⟨hpos, hci, hd, -⟩ := upper_row hrow (hU i hi)
  have := aE_ci hA hi hrow (show 0 < S.rlen i by omega)
  rw [Nat.add_zero, hci, aE_fin] at this
  exact ne_zero_of_mem this hd

theorem det_ne_zero_of_lowerOK (h : lowerOK S = true) (hA : S.Mem A') : A'.det ≠ 0 := by
  obtain ⟨hw, -, hL⟩ := lowerOK_iff.1 h
  rw [Matrix.det_of_isLowerTriangular A'
    (fun i j hij => lower_zero hw hL hA i j (OrderDual.toDual_lt_toDual.1 hij))]
  exact Finset.prod_ne_zero_iff.2 fun i _ => diag_ne_zero_lower hw hL hA i

theorem det_ne_zero_of_upperOK (h : upperOK S = true) (hA : S.Mem A') : A'.det ≠ 0 := by
  obtain ⟨hw, -, hU⟩ := upperOK_iff.1 h
  rw [Matrix.det_of_isUpperTriangular (M := A') (fun i j hij => upper_zero hw hU hA i j hij)]
  exact Finset.prod_ne_zero_iff.2 fun i _ => diag_ne_zero_upper hw hU hA i

/-- Zero extension of a real `n × m` matrix. -/
def xE {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ) (i l : ℕ) : ℝ :=
  if h : i < n ∧ l < m then X ⟨i, h.1⟩ ⟨l, h.2⟩ else 0

/-- Row `i` of `A' X = B'` (real), as a sum over stored positions. -/
theorem row_eq (hw : S.wf = true) (hA : S.Mem A') {X : Matrix (Fin n) (Fin B.cols) ℝ}
    (hX : A' * X = B') (i : Fin n) (l : Fin B.cols) :
    B' i l = ∑ t ∈ range (S.rlen i),
      aE A' i (S.ci (S.rp i + t)) * xE X (S.ci (S.rp i + t)) l := by
  have hi : (i : ℕ) < S.rows := hA.1 ▸ i.isLt
  have hrow := rowOK_of_wf S hw hi
  rw [← hX, Matrix.mul_apply, fin_sum, row_sum hA hrow]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hj := ci_lt hrow (Finset.mem_range.1 ht)
  rw [← hA.2.1] at hj
  simp [extV, xE, hj, l.isLt]

theorem lower_inv (h : lowerOK S = true) (hA : S.Mem A') (hB : B.Mem B')
    {X : Matrix (Fin n) (Fin B.cols) ℝ} (hX : A' * X = B') :
    ∀ c ≤ n, ∀ i < c, ∀ l < B.cols, xE X i l ∈ (lowerArr S B c).getD (i * B.cols + l) zeroI := by
  obtain ⟨hw, -, hL⟩ := lowerOK_iff.1 h
  have hn : n = S.rows := hA.1
  intro c
  induction c with
  | zero => intro _ i hi; omega
  | succ c ih =>
    intro hc i hi l hl
    have hsz := lowerArr_size (S := S) (B := B) c
    simp only [lowerArr]
    rcases Nat.lt_or_ge i c with hic | hic
    · rw [getD_append_left (by rw [hsz]; exact idx_lt' hic hl)]
      exact ih (by omega) i hic l hl
    · have hie : i = c := by omega
      subst hie
      rw [show i * B.cols + l = (lowerArr S B i).size + l by rw [hsz],
        getD_append_right (by simpa using hl), getD_ofFn' (by simpa using hl)]
      have hiS : i < S.rows := by omega
      have hrow := rowOK_of_wf S hw hiS
      obtain ⟨hpos, hlast, hci, -, hlt⟩ := lower_row hrow (hL i hiS)
      set p := S.rp i
      set L := S.rlen i
      have hrw := row_eq hw hA hX ⟨i, by omega⟩ ⟨l, hl⟩
      change B' _ _ = ∑ t ∈ range L, aE A' i (S.ci (p + t)) * xE X (S.ci (p + t)) l at hrw
      rw [show L = (L - 1) + 1 by omega, Finset.sum_range_succ] at hrw
      rw [hci] at hrw
      have hd : A' ⟨i, by omega⟩ ⟨i, by omega⟩ ≠ 0 := diag_ne_zero_lower hw hL hA _
      have hdiag : aE A' i i = A' ⟨i, by omega⟩ ⟨i, by omega⟩ := aE_fin (i := ⟨i, by omega⟩) ⟨i, by omega⟩
      have hxi : xE X i l = X ⟨i, by omega⟩ ⟨l, hl⟩ := by simp [xE, show i < n by omega, hl]
      have hval : xE X i l = (B' ⟨i, by omega⟩ ⟨l, hl⟩ - ∑ t ∈ range (L - 1),
          aE A' i (S.ci (p + t)) * xE X (S.ci (p + t)) l) / aE A' i i := by
        rw [hdiag, eq_div_iff hd, hrw, hdiag, hxi]; ring
      rw [hval]
      simp only [lowRow]
      rw [hlast]
      refine Iv.mem_div (Iv.sub_mem (hB ⟨i, by omega⟩ ⟨l, hl⟩) ?_) ?_ (by rwa [hdiag])
      · refine mem_isum _ fun t ht => Iv.mem_mul (aE_ci hA hiS hrow (by omega)) ?_
        exact ih (by omega) _ (hlt t ht) l hl
      · have := aE_ci hA hiS hrow (show L - 1 < L by omega)
        rwa [hci] at this

theorem lowerSolve_get {i l : ℕ} (hi : i < S.rows) (hl : l < B.cols) :
    (lowerSolve S B).get i l = (lowerArr S B S.rows).getD (i * B.cols + l) zeroI := by
  have hp := idx_lt' hi hl
  rw [lowerSolve, unpack_get hi hl]
  show (⟨fget (lowerSpec S B) _, fget (lowerSpec S B) _⟩ : Interval64) = _
  simp only [lowerSpec]
  rw [fget_ofFn (by omega), fget_ofFn (by omega)]
  have h1 : 2 * (i * B.cols + l) / 2 = i * B.cols + l := by omega
  have h2 : (2 * (i * B.cols + l) + 1) / 2 = i * B.cols + l := by omega
  simp only [h1, h2, Nat.mul_mod_right, ↓reduceIte,
    show (2 * (i * B.cols + l) + 1) % 2 = 1 by omega, show (1 : ℕ) ≠ 0 by omega]

/-- **Forward substitution.** If `lowerOK S`, every real `A' ∈ S` is invertible and every
    solution of `A' X = B'` (`B' ∈ B`) lies in `lowerSolve S B`. -/
theorem mem_lowerSolve (h : lowerOK S = true) (hA : S.Mem A') (hB : B.Mem B')
    {X : Matrix (Fin n) (Fin B.cols) ℝ} (hX : A' * X = B') (i : Fin n) (l : Fin B.cols) :
    X i l ∈ (lowerSolve S B).get i l := by
  have hn : n = S.rows := hA.1
  have := lower_inv h hA hB hX n le_rfl i i.isLt l l.isLt
  rw [lowerSolve_get (hn ▸ i.isLt) l.isLt, ← hn]
  simpa [xE, i.isLt, l.isLt] using this

theorem lowerSolve_sound (h : lowerOK S = true) (hA : S.Mem A') (hB : B.Mem B') :
    A'.det ≠ 0 ∧ ∀ (i : Fin n) (l : Fin B.cols), (A'⁻¹ * B') i l ∈ (lowerSolve S B).get i l := by
  have hd := det_ne_zero_of_lowerOK h hA
  refine ⟨hd, mem_lowerSolve h hA hB ?_⟩
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hd), Matrix.one_mul]

theorem upper_inv (h : upperOK S = true) (hA : S.Mem A') (hB : B.Mem B')
    {X : Matrix (Fin n) (Fin B.cols) ℝ} (hX : A' * X = B') :
    ∀ c ≤ n, ∀ b < c, ∀ l < B.cols,
      xE X (n - 1 - b) l ∈ (upperArr S B c).getD (b * B.cols + l) zeroI := by
  obtain ⟨hw, -, hU⟩ := upperOK_iff.1 h
  have hn : n = S.rows := hA.1
  intro c
  induction c with
  | zero => intro _ b hb; omega
  | succ c ih =>
    intro hc b hb l hl
    have hsz := upperArr_size (S := S) (B := B) c
    simp only [upperArr]
    rcases Nat.lt_or_ge b c with hbc | hbc
    · rw [getD_append_left (by rw [hsz]; exact idx_lt' hbc hl)]
      exact ih (by omega) b hbc l hl
    · have hbe : b = c := by omega
      subst hbe
      rw [show b * B.cols + l = (upperArr S B b).size + l by rw [hsz],
        getD_append_right (by simpa using hl), getD_ofFn' (by simpa using hl)]
      set i := S.rows - 1 - b with hi_def
      have hiS : i < S.rows := by omega
      have hin : n - 1 - b = i := by omega
      rw [hin]
      have hrow := rowOK_of_wf S hw hiS
      obtain ⟨hpos, hci, hd0, hgt⟩ := upper_row hrow (hU i hiS)
      set p := S.rp i
      set L := S.rlen i
      have hrw := row_eq hw hA hX ⟨i, by omega⟩ ⟨l, hl⟩
      change B' _ _ = ∑ t ∈ range L, aE A' i (S.ci (p + t)) * xE X (S.ci (p + t)) l at hrw
      rw [show L = (L - 1) + 1 by omega, Finset.sum_range_succ', Nat.add_zero, hci] at hrw
      have hrw' : ∑ t ∈ range (L - 1), aE A' i (S.ci (p + (t + 1))) * xE X (S.ci (p + (t + 1))) l
          = ∑ t ∈ range (L - 1), aE A' i (S.ci (p + 1 + t)) * xE X (S.ci (p + 1 + t)) l :=
        Finset.sum_congr rfl fun t _ => by rw [show p + (t + 1) = p + 1 + t by omega]
      rw [hrw'] at hrw
      have hd : A' ⟨i, by omega⟩ ⟨i, by omega⟩ ≠ 0 := diag_ne_zero_upper hw hU hA _
      have hdiag : aE A' i i = A' ⟨i, by omega⟩ ⟨i, by omega⟩ :=
        aE_fin (i := ⟨i, by omega⟩) ⟨i, by omega⟩
      have hxi : xE X i l = X ⟨i, by omega⟩ ⟨l, hl⟩ := by simp [xE, show i < n by omega, hl]
      have hval : xE X i l = (B' ⟨i, by omega⟩ ⟨l, hl⟩ - ∑ t ∈ range (L - 1),
          aE A' i (S.ci (p + 1 + t)) * xE X (S.ci (p + 1 + t)) l) / aE A' i i := by
        rw [hdiag, eq_div_iff hd, hrw, hdiag, hxi]; ring
      rw [hval]
      simp only [upRow]
      refine Iv.mem_div (Iv.sub_mem (hB ⟨i, by omega⟩ ⟨l, hl⟩) ?_) ?_ (by rwa [hdiag])
      · refine mem_isum _ fun t ht => Iv.mem_mul ?_ ?_
        · have := aE_ci hA hiS hrow (show 1 + t < L by omega)
          rwa [← Nat.add_assoc] at this
        · have hj := hgt t ht
          have hjn : S.ci (p + 1 + t) < n := by
            have h2 : S.ci (p + 1 + t) < S.cols := by
              rw [Nat.add_assoc]; exact ci_lt hrow (show 1 + t < L by omega)
            have := hA.2.1
            omega
          have := ih (by omega) (n - 1 - S.ci (p + 1 + t)) (by omega) l hl
          rw [show n - 1 - (n - 1 - S.ci (p + 1 + t)) = S.ci (p + 1 + t) by omega] at this
          have e : S.rows - 1 - S.ci (S.rp i + 1 + t) = n - 1 - S.ci (p + 1 + t) := by rw [hn]
          rw [e]; exact this
      · have := aE_ci hA hiS hrow (show 0 < L by omega)
        rwa [Nat.add_zero, hci] at this

theorem upperSolve_get {i l : ℕ} (hi : i < S.rows) (hl : l < B.cols) :
    (upperSolve S B).get i l =
      (upperArr S B S.rows).getD ((S.rows - 1 - i) * B.cols + l) zeroI := by
  have hp := idx_lt' hi hl
  rw [upperSolve, unpack_get hi hl]
  show (⟨fget (upperSpec S B) _, fget (upperSpec S B) _⟩ : Interval64) = _
  simp only [upperSpec]
  rw [fget_ofFn (by omega), fget_ofFn (by omega)]
  have h1 : 2 * (i * B.cols + l) / 2 = i * B.cols + l := by omega
  have h2 : (2 * (i * B.cols + l) + 1) / 2 = i * B.cols + l := by omega
  simp only [h1, h2, Nat.mul_mod_right, ↓reduceIte, idx_div hl, idx_mod hl,
    show (2 * (i * B.cols + l) + 1) % 2 = 1 by omega, show (1 : ℕ) ≠ 0 by omega]

/-- **Back substitution.** If `upperOK S`, every real `A' ∈ S` is invertible and every
    solution of `A' X = B'` (`B' ∈ B`) lies in `upperSolve S B`. -/
theorem mem_upperSolve (h : upperOK S = true) (hA : S.Mem A') (hB : B.Mem B')
    {X : Matrix (Fin n) (Fin B.cols) ℝ} (hX : A' * X = B') (i : Fin n) (l : Fin B.cols) :
    X i l ∈ (upperSolve S B).get i l := by
  have hn : n = S.rows := hA.1
  have := upper_inv h hA hB hX n le_rfl (n - 1 - i) (by have := i.isLt; omega) l l.isLt
  rw [upperSolve_get (hn ▸ i.isLt) l.isLt, ← hn]
  rw [show n - 1 - (n - 1 - (i : ℕ)) = i by have := i.isLt; omega] at this
  simpa [xE, i.isLt, l.isLt] using this

theorem upperSolve_sound (h : upperOK S = true) (hA : S.Mem A') (hB : B.Mem B') :
    A'.det ≠ 0 ∧ ∀ (i : Fin n) (l : Fin B.cols), (A'⁻¹ * B') i l ∈ (upperSolve S B).get i l := by
  have hd := det_ne_zero_of_upperOK h hA
  refine ⟨hd, mem_upperSolve h hA hB ?_⟩
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hd), Matrix.one_mul]

theorem bounds_of_rectBoundsOK {Y : IRect} {bnds : List Bound} (h : rectBoundsOK Y bnds = true)
    {x : ℝ} {i l : ℕ} {lo hi : ℚ} (hx : x ∈ Y.get i l) (hm : (i, l, lo, hi) ∈ bnds) :
    (lo : ℝ) ≤ x ∧ x ≤ (hi : ℝ) := by
  simp only [rectBoundsOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨-, h1⟩, h2⟩ := h _ hm
  exact ⟨ge_of_mem_loGe hx h1, le_of_mem_hiLe hx h2⟩

/-- `lowerWithin S B bnds = true` (e.g. by `native_decide`) → for real `A' ∈ S`, `B' ∈ B`,
    `A'` is invertible and every solution of `A' X = B'` obeys the bounds. -/
theorem bounds_of_lowerWithin {bnds : List Bound} (h : lowerWithin S B bnds = true)
    (hA : S.Mem A') (hB : B.Mem B') {X : Matrix (Fin n) (Fin B.cols) ℝ} (hX : A' * X = B') :
    A'.det ≠ 0 ∧ ∀ (i : Fin n) (l : Fin B.cols) (lo hi : ℚ), ((i : ℕ), (l : ℕ), lo, hi) ∈ bnds →
      (lo : ℝ) ≤ X i l ∧ X i l ≤ (hi : ℝ) := by
  simp only [lowerWithin, Bool.and_eq_true] at h
  obtain ⟨⟨hok, -⟩, hb⟩ := h
  exact ⟨det_ne_zero_of_lowerOK hok hA, fun i l lo hi hm =>
    bounds_of_rectBoundsOK hb (mem_lowerSolve hok hA hB hX i l) hm⟩

theorem bounds_of_upperWithin {bnds : List Bound} (h : upperWithin S B bnds = true)
    (hA : S.Mem A') (hB : B.Mem B') {X : Matrix (Fin n) (Fin B.cols) ℝ} (hX : A' * X = B') :
    A'.det ≠ 0 ∧ ∀ (i : Fin n) (l : Fin B.cols) (lo hi : ℚ), ((i : ℕ), (l : ℕ), lo, hi) ∈ bnds →
      (lo : ℝ) ≤ X i l ∧ X i l ≤ (hi : ℝ) := by
  simp only [upperWithin, Bool.and_eq_true] at h
  obtain ⟨⟨hok, -⟩, hb⟩ := h
  exact ⟨det_ne_zero_of_upperOK hok hA, fun i l lo hi hm =>
    bounds_of_rectBoundsOK hb (mem_upperSolve hok hA hB hX i l) hm⟩

end Tri

/-! ### The generic `linCheck` argument -/

section LinOf
variable {n m : ℕ} {C res : Array Interval64} {R Xt D : FloatArray}

theorem linOf_out_t {i l : ℕ} (hi : i < n) (hl : l < m) :
    fget (linSpecOf n m C res R Xt D) (3 * (i * m + l)) =
      (tEnt (zEnt n m R res i l) (rho n C i) (fget D l)).hi := by
  have hp := idx_lt' hi hl
  simp only [linSpecOf]
  rw [fget_ofFn (by omega)]
  have h1 : 3 * (i * m + l) / 3 = i * m + l := by omega
  have h2 : 3 * (i * m + l) % 3 = 0 := by omega
  simp only [show 3 * (i * m + l) < 3 * (n * m) by omega, ↓reduceIte, h1, h2,
    idx_div hl, idx_mod hl]

theorem linOf_out_e {i l : ℕ} (hi : i < n) (hl : l < m) :
    enclOf m (linSpecOf n m C res R Xt D) i l =
      eEnt n C (zEnt n m R res i l) (fget Xt (i * m + l)) (fget D l) i := by
  have hp := idx_lt' hi hl
  simp only [enclOf, linSpecOf]
  rw [fget_ofFn (by omega), fget_ofFn (by omega)]
  have h1 : (3 * (i * m + l) + 1) / 3 = i * m + l := by omega
  have h2 : (3 * (i * m + l) + 1) % 3 = 1 := by omega
  have h3 : (3 * (i * m + l) + 2) / 3 = i * m + l := by omega
  have h4 : (3 * (i * m + l) + 2) % 3 = 2 := by omega
  simp only [show 3 * (i * m + l) + 1 < 3 * (n * m) by omega,
    show 3 * (i * m + l) + 2 < 3 * (n * m) by omega, ↓reduceIte, h1, h2, h3, h4,
    idx_div hl, idx_mod hl, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega,
    show (2 : ℕ) ≠ 1 by omega]

/-- **The `linCheck` argument for given enclosures** `C ∋ I - R A'`, `res ∋ B' - A' Xt`: the
    same conclusion as `RealFP.Lin.linCheck_sound`. -/
theorem linOf_sound {A' : Matrix (Fin n) (Fin n) ℝ} {B' : Matrix (Fin n) (Fin m) ℝ}
    (hm : 0 < m) (hR : allFinite R (n * n) = true) (hX : allFinite Xt (n * m) = true)
    (hD : allFinite D m = true) (ht : tOK n m (linSpecOf n m C res R Xt D) D = true)
    (hC : ∀ i j : Fin n, (1 - rmat n n R * A') i j ∈ cget n C i j)
    (hres : ∀ (k : Fin n) (l : Fin m), (B' - A' * rmat n m Xt) k l ∈ res.getD (k * m + l) zeroI) :
    A'.det ≠ 0 ∧ ∀ (i : Fin n) (l : Fin m),
      (A'⁻¹ * B') i l ∈ enclOf m (linSpecOf n m C res R Xt D) i l ∧
      |(A'⁻¹ * B') i l - (fget Xt (i * m + l)).toReal| < (fget D l).toReal := by
  simp only [tOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at ht
  obtain ⟨hDpos, ht⟩ := ht
  set R' := rmat n n R
  set Xt' := rmat n m Xt
  set C' := 1 - R' * A'
  set Z' := R' * (B' - A' * Xt')
  have hDf : ∀ l : Fin m, (fget D l).isNaN = false ∧ (fget D l).isInf = false :=
    fun l => fin_of_allFinite hD l.isLt
  have hδ : ∀ l : Fin m, 0 < (fget D l).toReal :=
    fun l => toReal_pos (hDpos l l.isLt) (hDf l).1 (hDf l).2
  have hz : ∀ (i : Fin n) (l : Fin m), Z' i l ∈ zEnt n m R res i l := by
    intro i l
    show (R' * (B' - A' * Xt')) i l ∈ _
    rw [Matrix.mul_apply, sum_fin_mul]
    refine mem_idot n (fun k hk => ?_) (fun k hk => ?_)
    · simp only [extV, hk, ↓reduceDIte, R', rmat]
      have := fin_of_allFinite hR (idx_lt i.isLt hk)
      exact toReal_mem_point this.1 this.2
    · simp only [extV, hk, ↓reduceDIte]
      exact hres ⟨k, hk⟩ l
  have hrho : ∀ i : Fin n, (∑ j, |C' i j|) ∈ rho n C i := by
    intro i
    rw [sum_fin, rho]
    refine mem_isum n fun j hj => ?_
    simp only [extV, hj, ↓reduceDIte]
    exact mem_abs (hC i ⟨j, hj⟩)
  have hc : ∀ (l : Fin m) (i : Fin n),
      |Z' i l| + (∑ j, |C' i j|) * (fget D l).toReal < (fget D l).toReal := by
    intro l i
    have hmem : |Z' i l| + (∑ j, |C' i j|) * (fget D l).toReal ∈
        tEnt (zEnt n m R res i l) (rho n C i) (fget D l) :=
      Iv.add_mem (mem_abs (hz i l)) (Iv.mem_mul (hrho i) (toReal_mem_point (hDf l).1 (hDf l).2))
    have hlt := ht i i.isLt l l.isLt
    rw [linOf_out_t i.isLt l.isLt] at hlt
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
  rw [linOf_out_e i.isLt l.isLt]
  have hx : X i l = Xt' i l + (Z' i l + ∑ j, C' i j * (X - Xt') j l) := by
    rw [← he i l, Matrix.sub_apply]; ring
  rw [hx]
  have hxf := fin_of_allFinite hX (idx_lt' i.isLt l.isLt)
  refine Iv.add_mem (toReal_mem_point hxf.1 hxf.2) (Iv.add_mem (hz i l) ?_)
  rw [sum_fin_mul]
  refine mem_idot n (fun j hj => ?_) (fun j hj => ?_)
  · simp only [extV, hj, ↓reduceDIte]
    exact hC i ⟨j, hj⟩
  · simp only [extV, hj, ↓reduceDIte]
    exact mem_dI (hDf l).1 (hDf l).2 (hb ⟨j, hj⟩).le

end LinOf

/-! ### Sparse `linCheck` -/

theorem mem_isumIf {f : ℕ → Interval64} {c : ℕ → Bool} {u : ℕ → ℝ} :
    ∀ len, (∀ k < len, c k = true → u k ∈ f k) → (∀ k < len, c k = false → u k = 0) →
      (∑ k ∈ range len, u k) ∈ isumIf f c len
  | 0, _, _ => by simpa [isumIf] using zeroI_mem
  | len + 1, h1, h0 => by
    rw [sum_range_succ]
    have ih := mem_isumIf len (fun k hk => h1 k (by omega)) (fun k hk => h0 k (by omega))
    cases hc : c len
    · simpa [isumIf, hc, h0 len (by omega) hc] using ih
    · simp only [isumIf, hc, ↓reduceIte]
      exact Iv.add_mem ih (h1 len (by omega) hc)

section SpLin
variable {S : ISparse} {B : IRect} {R Xt D : FloatArray}

theorem spC_mem (hR : allFinite R (S.rows * S.rows) = true)
    {A' : Matrix (Fin S.rows) (Fin S.rows) ℝ} (hA : S.Mem A') (i j : Fin S.rows) :
    (1 - rmat S.rows S.rows R * A') i j ∈ cget S.rows (spCArr S R) i j := by
  have hsq : S.rows = S.cols := hA.2.1
  rw [cget, spCArr, getD_ofFn' (idx_lt i.isLt j.isLt)]
  simp only [idx_div j.isLt, idx_mod j.isLt]
  rw [spCEnt, Matrix.sub_apply, Matrix.mul_apply, sum_fin_mul]
  refine Iv.sub_mem ?_ (mem_isumIf _ (fun k hk hc => ?_) (fun k hk hc => ?_))
  · by_cases hij : i = j
    · subst hij; simp only [Matrix.one_apply_eq, ↓reduceIte]; exact mem_one
    · have : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      simp only [Matrix.one_apply_ne hij, this, ↓reduceIte]; exact zeroI_mem
  · have hmatch := aE_findK hA (i := k) (j := j) hk (hsq ▸ j.isLt)
    have hAk : extV (fun k => A' k j) k = aE A' k j := by simp [extV, aE, hk, j.isLt]
    have hRk : extV (fun k => rmat S.rows S.rows R i k) k ∈ xent S.rows R i k := by
      simp only [extV, hk, ↓reduceDIte, rmat]
      have := fin_of_allFinite hR (idx_lt i.isLt hk)
      exact toReal_mem_point this.1 this.2
    rw [hAk]
    revert hmatch hc
    cases S.findK k j with
    | none => intro hc _; simp at hc
    | some p => intro _ hmatch; exact Iv.mem_mul hRk hmatch
  · have hmatch := aE_findK hA (i := k) (j := j) hk (hsq ▸ j.isLt)
    have hAk : extV (fun k => A' k j) k = aE A' k j := by simp [extV, aE, hk, j.isLt]
    rw [hAk]
    revert hmatch hc
    cases S.findK k j with
    | none => intro _ hmatch; rw [hmatch, mul_zero]
    | some p => intro hc _; simp at hc

theorem spRes_mem (hw : S.wf = true) (hX : allFinite Xt (S.rows * B.cols) = true)
    {A' : Matrix (Fin S.rows) (Fin S.rows) ℝ} (hA : S.Mem A')
    {B' : Matrix (Fin S.rows) (Fin B.cols) ℝ} (hB : B.Mem B') (k : Fin S.rows) (l : Fin B.cols) :
    (B' - A' * rmat S.rows B.cols Xt) k l ∈ (spResArr S B Xt).getD (k * B.cols + l) zeroI := by
  have hsq : S.rows = S.cols := hA.2.1
  rw [spResArr, getD_ofFn' (idx_lt' k.isLt l.isLt)]
  simp only [idx_div l.isLt, idx_mod l.isLt]
  have hrow := rowOK_of_wf S hw k.isLt
  rw [spResEnt, Matrix.sub_apply, Matrix.mul_apply, fin_sum, row_sum hA hrow]
  refine Iv.sub_mem (hB k l) (mem_isum _ fun t ht => Iv.mem_mul (aE_ci hA k.isLt hrow ht) ?_)
  have hj := ci_lt hrow ht
  rw [← hsq] at hj
  simp only [extV, hj, ↓reduceDIte, rmat, xtI]
  have := fin_of_allFinite hX (idx_lt' hj l.isLt)
  exact toReal_mem_point this.1 this.2

/-- **Soundness of the sparse certificate check**: as `linCheck_sound`, for every real
    `A' ∈ S` (`n × n`) and `B' ∈ B`. -/
theorem spLinCheck_sound (h : spLinCheck S B R Xt D = true) {n : ℕ}
    {A' : Matrix (Fin n) (Fin n) ℝ} (hA : S.Mem A') {B' : Matrix (Fin n) (Fin B.cols) ℝ}
    (hB : B.Mem B') :
    A'.det ≠ 0 ∧ ∀ (i : Fin n) (l : Fin B.cols),
      (A'⁻¹ * B') i l ∈ enclOf B.cols (spLinOut S B R Xt D) i l ∧
      |(A'⁻¹ * B') i l - (fget Xt (i * B.cols + l)).toReal| < (fget D l).toReal := by
  simp only [spLinCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hw, -⟩, hm⟩, -⟩, hR⟩, hX⟩, hD⟩, ht⟩ := h
  have hr : n = S.rows := hA.1
  subst hr
  have heq : spLinOut S B R Xt D =
      linSpecOf S.rows B.cols (spCArr S R) (spResArr S B Xt) R Xt D := rfl
  rw [heq] at ht ⊢
  exact linOf_sound hm hR hX hD ht (spC_mem hR hA) (spRes_mem hw hX hA hB)

theorem det_ne_zero_of_spLinCheck (h : spLinCheck S B R Xt D = true) {n : ℕ}
    {A' : Matrix (Fin n) (Fin n) ℝ} (hA : S.Mem A') {B' : Matrix (Fin n) (Fin B.cols) ℝ}
    (hB : B.Mem B') : A'.det ≠ 0 :=
  (spLinCheck_sound h hA hB).1

/-- Every solution of `A' X = B'` lies in the enclosure. -/
theorem mem_encl_of_spLinCheck (h : spLinCheck S B R Xt D = true) {n : ℕ}
    {A' : Matrix (Fin n) (Fin n) ℝ} (hA : S.Mem A') {B' X : Matrix (Fin n) (Fin B.cols) ℝ}
    (hB : B.Mem B') (hX : A' * X = B') (i : Fin n) (l : Fin B.cols) :
    X i l ∈ enclOf B.cols (spLinOut S B R Xt D) i l := by
  obtain ⟨hdet, hs⟩ := spLinCheck_sound h hA hB
  have : X = A'⁻¹ * B' := by
    rw [← hX, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet),
      Matrix.one_mul]
  rw [this]; exact (hs i l).1

/-- `spSolveCheck S B = true` (e.g. by `native_decide`) → every real `A' ∈ S` is invertible. -/
theorem det_ne_zero_of_spSolveCheck (h : spSolveCheck S B = true) {n : ℕ}
    {A' : Matrix (Fin n) (Fin n) ℝ} (hA : S.Mem A') {B' : Matrix (Fin n) (Fin B.cols) ℝ}
    (hB : B.Mem B') : A'.det ≠ 0 :=
  det_ne_zero_of_spLinCheck h hA hB

/-- `spSolveWithin S B bnds = true` (e.g. by `native_decide`) → for real `A' ∈ S`, `B' ∈ B`,
    `A'` is invertible and every solution of `A' X = B'` obeys the bounds. -/
theorem bounds_of_spSolveWithin {bnds : List Bound} (h : spSolveWithin S B bnds = true) {n : ℕ}
    {A' : Matrix (Fin n) (Fin n) ℝ} (hA : S.Mem A') {B' X : Matrix (Fin n) (Fin B.cols) ℝ}
    (hB : B.Mem B') (hX : A' * X = B') :
    A'.det ≠ 0 ∧ ∀ (i : Fin n) (l : Fin B.cols) (lo hi : ℚ), ((i : ℕ), (l : ℕ), lo, hi) ∈ bnds →
      (lo : ℝ) ≤ X i l ∧ X i l ≤ (hi : ℝ) := by
  simp only [spSolveWithin, Bool.and_eq_true] at h
  obtain ⟨hc, hb⟩ := h
  refine ⟨det_ne_zero_of_spLinCheck hc hA hB, fun i l lo hi hmem => ?_⟩
  have hx := mem_encl_of_spLinCheck hc hA hB hX i l
  have hn : n = S.rows := hA.1
  simp only [boundsOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨-, h1⟩, h2⟩ := hb _ hmem
  exact ⟨ge_of_mem_loGe hx h1, le_of_mem_hiLe hx h2⟩

end SpLin

/-! ### Exact rational CSR data -/

/-- Entry `(i, j)` of exact CSR data `q` laid out as `S` (`q[k]` at a stored position `k`). -/
def ratCSRQ (S : ISparse) (q : Array ℚ) (i j : ℕ) : ℚ :=
  match S.findK i j with
  | some k => q.getD k 0
  | none => 0

/-- The real matrix of exact CSR data `q` (entry `q[k]` at a stored position `k`, else `0`). -/
def ratCSR (nr nc : ℕ) (rowPtr colIdx : Array ℕ) (q : Array ℚ) : Matrix (Fin nr) (Fin nc) ℝ :=
  fun i j => (ratCSRQ (ofRatCSR nr nc rowPtr colIdx q) q i j : ℝ)

/-- Identify `ratCSR …` with a matrix given by a rational entry function (the check is
    decidable: use `by decide`). -/
theorem ratCSR_eq_of {nr nc : ℕ} {rowPtr colIdx : Array ℕ} {q : Array ℚ} {f : ℕ → ℕ → ℚ}
    (h : ((List.range nr).all fun i => (List.range nc).all fun j =>
      decide (ratCSRQ (ofRatCSR nr nc rowPtr colIdx q) q i j = f i j)) = true) :
    ratCSR nr nc rowPtr colIdx q = Matrix.of fun (i : Fin nr) (j : Fin nc) => ((f i j : ℚ) : ℝ) := by
  ext i j
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  simp [ratCSR, h i i.isLt j j.isLt]

theorem mem_ofRatCSR (nr nc : ℕ) (rowPtr colIdx : Array ℕ) (q : Array ℚ) :
    (ofRatCSR nr nc rowPtr colIdx q).Mem (ratCSR nr nc rowPtr colIdx q) := by
  refine ⟨rfl, rfl, fun i j => ?_⟩
  simp only [ratCSR, ratCSRQ, ISparse.get]
  cases (ofRatCSR nr nc rowPtr colIdx q).findK i j with
  | none => rw [Rat.cast_zero]; exact zeroI_mem
  | some k =>
    simp only [ISparse.val, ofRatCSR]
    by_cases hk : k < q.size
    · rw [fget_ofFn hk, fget_ofFn hk]
      exact ratCoe_mem _
    · have h0 : q.getD k 0 = 0 := by simp [Array.getD, hk]
      have hs : ¬ k < (Interval64.FloatArray.ofFn q.size fun k => (q.getD k 0 : Interval64).lo).size := by
        simpa [Interval64.FloatArray.ofFn, FloatArray.size] using hk
      have hs' : ¬ k < (Interval64.FloatArray.ofFn q.size fun k => (q.getD k 0 : Interval64).hi).size := by
        simpa [Interval64.FloatArray.ofFn, FloatArray.size] using hk
      simp only [fget, hs, hs', ↓reduceDIte, h0, Rat.cast_zero]
      exact zeroI_mem

end RealFP.Sparse
