/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Soundness proofs over `ℝ` and `ℂ` for the scaled-integer kernel linear algebra checkers
(`Interval64/Kernel/LinAlgInt.lean`).

Every theorem uses only the standard three axioms (`propext`, `Classical.choice`, `Quot.sound`)
with no `sorry` and no `native_decide`.
-/
import Interval64.Kernel.LinAlgInt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Matrix.Spectrum

open Interval64.KLinInt Matrix Finset BigOperators

noncomputable section

namespace RealFP.KLinInt

/-! ### List-to-Matrix decoding and exact arithmetic bridges -/

/-- Decode a `List (List Int)` scaled by `S` into an `m × n` real matrix. -/
def matOfList (m n S : ℕ) (M : List (List Int)) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => ((M.getD i.1 []).getD j.1 0 : ℝ) / (S : ℝ)

/-- Decode a `List Int` scaled by `S` into a real vector of length `n`. -/
def vecOfList (n S : ℕ) (v : List Int) : Fin n → ℝ :=
  fun i => (v.getD i.1 0 : ℝ) / (S : ℝ)

/-- Decode a complex `List (List Int) × List (List Int)` scaled by `S` into a complex matrix. -/
def cmatOfList (m n S : ℕ) (Mre Mim : List (List Int)) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun i j =>
    (((Mre.getD i.1 []).getD j.1 0 : ℝ) / (S : ℝ) : ℂ) +
    (((Mim.getD i.1 []).getD j.1 0 : ℝ) / (S : ℝ) : ℂ) * Complex.I

/-- Lookup column `j` in a sparse row `List (Nat × Int)`. -/
lemma cmatOfList_re (m n S : ℕ) (Mre Mim : List (List Int)) (i : Fin m) (j : Fin n) :
    (cmatOfList m n S Mre Mim i j).re = ((Mre.getD i.1 []).getD j.1 0 : ℝ) / (S : ℝ) := by
  simp [cmatOfList, ← Complex.ofReal_div]

lemma cmatOfList_im (m n S : ℕ) (Mre Mim : List (List Int)) (i : Fin m) (j : Fin n) :
    (cmatOfList m n S Mre Mim i j).im = ((Mim.getD i.1 []).getD j.1 0 : ℝ) / (S : ℝ) := by
  simp [cmatOfList, ← Complex.ofReal_div]

def spLookup : List (Nat × Int) → Nat → Int
  | [], _ => 0
  | (c, v) :: rs, j => if c == j then v else spLookup rs j

/-- Decode a sparse row-list matrix scaled by `S` into an `m × n` real matrix. -/
def spMatOfList (m n S : ℕ) (A : List (List (Nat × Int))) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => (spLookup (A.getD i.1 []) j.1 : ℝ) / (S : ℝ)

lemma natAbs_cast_real (a : Int) : (a.natAbs : ℝ) = |(a : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

lemma getD_eq_getElem {α : Type*} {l : List α} {i : ℕ} (hi : i < l.length) (d : α) :
    l.getD i d = l[i] := by
  simp [List.getD, List.getElem?_eq_getElem hi]

lemma hasShape_iff {m n : ℕ} {M : List (List Int)} :
    hasShape m n M = true ↔ M.length = m ∧ ∀ i < m, (M.getD i []).length = n := by
  simp only [hasShape, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  constructor
  · rintro ⟨hlen, hrows⟩
    refine ⟨hlen, fun i hi => ?_⟩
    have hi' : i < M.length := hlen ▸ hi
    have hmem : M[i] ∈ M := List.getElem_mem hi'
    have hget : M.getD i [] = M[i] := by simp [List.getD, hi']
    rw [hget]
    exact hrows _ hmem
  · rintro ⟨hlen, hrows⟩
    refine ⟨hlen, fun r hr => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    have hget : M.getD i [] = M[i] := by simp [List.getD, hi]
    rw [← hget]
    exact hrows i (hlen ▸ hi)

lemma getD_cons_succ {α : Type*} (x : α) (xs : List α) (i : ℕ) (d : α) :
    (x :: xs).getD (i + 1) d = xs.getD i d := by
  simp [List.getD]

lemma getD_cons_zero {α : Type*} (x : α) (xs : List α) (d : α) :
    (x :: xs).getD 0 d = x := by
  simp [List.getD]

lemma dotInt_eq_sum : ∀ (n : ℕ) (xs ys : List Int) (acc : Int),
    xs.length = n → ys.length = n →
    (dotInt xs ys acc : ℝ) = (acc : ℝ) + ∑ k : Fin n, (xs.getD k.1 0 : ℝ) * (ys.getD k.1 0 : ℝ)
  | 0, [], [], acc, _, _ => by simp [dotInt]
  | n + 1, x :: xs, y :: ys, acc, hx, hy => by
    simp only [List.length_cons, Nat.succ.injEq] at hx hy
    rw [dotInt, dotInt_eq_sum n xs ys (acc + x * y) hx hy]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, getD_cons_zero, Fin.val_succ, getD_cons_succ, Int.cast_add,
      Int.cast_mul]
    ring

lemma absSumInt_eq_sum : ∀ (n : ℕ) (xs : List Int) (acc : ℕ),
    xs.length = n →
    (absSumInt xs acc : ℝ) = (acc : ℝ) + ∑ k : Fin n, |(xs.getD k.1 0 : ℝ)|
  | 0, [], acc, _ => by simp [absSumInt]
  | n + 1, x :: xs, acc, hx => by
    simp only [List.length_cons, Nat.succ.injEq] at hx
    rw [absSumInt, absSumInt_eq_sum n xs (acc + x.natAbs) hx]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, getD_cons_zero, Fin.val_succ, getD_cons_succ, Nat.cast_add,
      natAbs_cast_real]
    ring

lemma transposeGo_length (n : ℕ) (rows : List (List Int)) :
    (transposeGo n rows).length = n := by
  induction n generalizing rows with
  | zero => rfl
  | succ n ih => simp [transposeGo, ih]

lemma transposeGo_getD_getD : ∀ (n : ℕ) (rows : List (List Int)) (j i : ℕ),
    j < n → i < rows.length →
    ((transposeGo n rows).getD j []).getD i 0 = (rows.getD i []).getD j 0
  | 0, _, _, _, hj, _ => by omega
  | n + 1, rows, 0, i, _, hi => by
    rw [transposeGo, getD_cons_zero, getD_eq_getElem (by simpa using hi), getD_eq_getElem hi,
      List.getElem_map]
    cases h : rows[i] with
    | nil => simp [List.getD]
    | cons x xs => simp [getD_cons_zero]
  | n + 1, rows, j + 1, i, hj, hi => by
    rw [transposeGo, getD_cons_succ]
    rw [transposeGo_getD_getD n _ j i (by omega) (by simpa using hi)]
    rw [getD_eq_getElem (l := rows.map _) (by simpa using hi), getD_eq_getElem hi, List.getElem_map]
    cases h : rows[i] with
    | nil => simp [List.getD]
    | cons x xs => simp [getD_cons_succ]

lemma isTranspose_spec {m n : ℕ} {A AT : List (List Int)}
    (h : isTranspose m n A AT = true) :
    hasShape m n A = true ∧ hasShape n m AT = true ∧
    ∀ (i : Fin m) (j : Fin n), (AT.getD j.1 []).getD i.1 0 = (A.getD i.1 []).getD j.1 0 := by
  simp only [isTranspose, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨hA, hAT⟩, hEq⟩
  refine ⟨hA, hAT, fun i j => ?_⟩
  rw [hEq]
  have hAlen := (hasShape_iff.mp hA).1
  exact transposeGo_getD_getD n A j.1 i.1 j.2 (hAlen.symm ▸ i.2)

lemma isSymMat_spec {n : ℕ} {A : List (List Int)} (h : isSymMat n A = true) :
    hasShape n n A = true ∧
    (∀ (i j : Fin n), (A.getD j.1 []).getD i.1 0 = (A.getD i.1 []).getD j.1 0) := by
  simp only [isSymMat, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨h.1, fun i j => ?_⟩
  have hAlen := (hasShape_iff.mp h.1).1
  conv_lhs => rw [h.2]
  exact transposeGo_getD_getD n A j.1 i.1 j.2 (hAlen.symm ▸ i.2)

lemma matOfList_transpose_of_isSymMat {n SA : ℕ} {A : List (List Int)} (h : isSymMat n A = true) :
    (matOfList n n SA A)ᵀ = matOfList n n SA A := by
  ext i j
  simp only [transpose_apply, matOfList, of_apply]
  rw [(isSymMat_spec h).2 j i]

lemma mulMatT_hasShape {m k n : ℕ} {A BT : List (List Int)}
    (hA : hasShape m k A = true) (hBT : hasShape n k BT = true) :
    hasShape m n (mulMatT A BT) = true := by
  rw [hasShape_iff] at hA hBT ⊢
  refine ⟨by simp [mulMatT, hA.1], fun i hi => ?_⟩
  have hi' : i < A.length := hA.1 ▸ hi
  rw [getD_eq_getElem (by simpa [mulMatT] using hi')]; simp [mulMatT, hBT.1]

lemma mulMatT_getD {m k n : ℕ} {A BT : List (List Int)}
    (hA : hasShape m k A = true) (hBT : hasShape n k BT = true)
    (i : Fin m) (j : Fin n) :
    ((mulMatT A BT).getD i.1 []).getD j.1 0 = dotInt (A.getD i.1 []) (BT.getD j.1 []) 0 := by
  have hAlen := (hasShape_iff.mp hA).1
  have hBTlen := (hasShape_iff.mp hBT).1
  have hi : i.1 < A.length := hAlen ▸ i.2
  have hj : j.1 < BT.length := hBTlen ▸ j.2
  simp [mulMatT, List.getD, hi, hj]

lemma mulMatT_real {m k n SA SB : ℕ} (hSA : 0 < SA) (hSB : 0 < SB)
    {A BT : List (List Int)} (hA : hasShape m k A = true) (hBT : hasShape n k BT = true) :
    matOfList m n (SA * SB) (mulMatT A BT) =
      matOfList m k SA A * (matOfList n k SB BT)ᵀ := by
  ext i j
  simp only [matOfList, of_apply, mul_apply, transpose_apply]
  rw [mulMatT_getD hA hBT i j]
  have hrA := (hasShape_iff.mp hA).2 i.1 i.2
  have hrB := (hasShape_iff.mp hBT).2 j.1 j.2
  rw [dotInt_eq_sum k _ _ 0 hrA hrB]
  simp only [Int.cast_zero, zero_add, Nat.cast_mul]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [matOfList, of_apply, transpose_apply]
  have hSA' : (SA : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hSB' : (SB : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ring

lemma mulVecInt_length {m n : ℕ} {A : List (List Int)} {v : List Int}
    (hA : hasShape m n A = true) : (mulVecInt A v).length = m := by
  simp [mulVecInt, (hasShape_iff.mp hA).1]

lemma mulVecInt_getD {m n : ℕ} {A : List (List Int)} {v : List Int}
    (hA : hasShape m n A = true) (i : Fin m) :
    (mulVecInt A v).getD i.1 0 = dotInt (A.getD i.1 []) v 0 := by
  have hi : i.1 < A.length := (hasShape_iff.mp hA).1 ▸ i.2
  simp [mulVecInt, List.getD, hi]

lemma mulVecInt_real {m n SA SV : ℕ} (hSA : 0 < SA) (hSV : 0 < SV)
    {A : List (List Int)} {v : List Int}
    (hA : hasShape m n A = true) (hv : v.length = n) :
    vecOfList m (SA * SV) (mulVecInt A v) =
      (matOfList m n SA A) *ᵥ (vecOfList n SV v) := by
  ext i
  simp only [vecOfList, mulVec, dotProduct, matOfList, of_apply]
  rw [mulVecInt_getD hA i]
  rw [dotInt_eq_sum n _ _ 0 ((hasShape_iff.mp hA).2 i.1 i.2) hv]
  simp only [Int.cast_zero, zero_add, Nat.cast_mul]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hSA' : (SA : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hSV' : (SV : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hSA', hSV']

lemma ratMatExactOK_spec {m n S : ℕ} {A : List (List Int)} {f : ℕ → ℕ → Int × ℕ}
    (h : ratMatExactOK m n S A f = true) :
    0 < S ∧ hasShape m n A = true ∧
    ∀ (i : Fin m) (j : Fin n),
      let (p, q) := f i.1 j.1
      0 < q ∧ ((p : ℝ) / (q : ℝ)) = matOfList m n S A i j := by
  unfold ratMatExactOK at h
  split_ifs at h with hcond
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', not_or] at hcond
  have hS : 0 < S := Nat.pos_of_ne_zero hcond.1
  have hSh : hasShape m n A = true := by
    cases hsh : hasShape m n A
    · exfalso; exact hcond.2 hsh
    · rfl
  refine ⟨hS, hSh, ?_⟩
  have hgoRows : ∀ (base : ℕ) (rows : List (List Int)),
      ratMatExactOK.goRows S f base rows = true →
      ∀ (k : ℕ) (hk : k < rows.length) (j : ℕ) (hj : j < (rows.getD k []).length),
        let (p, q) := f (base + k) j
        0 < q ∧ p * (S : Int) = ((rows.getD k []).getD j 0) * (q : Int) := by
    intro base rows hrows
    induction rows generalizing base with
    | nil => intro k hk; simp at hk
    | cons r rs ih =>
      unfold ratMatExactOK.goRows at hrows
      split_ifs at hrows with hcols
      · have hgoCols : ∀ (j0 : ℕ) (cs : List Int),
            ratMatExactOK.goRows.goCols S f base j0 cs = true →
            ∀ (t : ℕ) (ht : t < cs.length),
              let (p, q) := f base (j0 + t)
              0 < q ∧ p * (S : Int) = (cs.getD t 0) * (q : Int) := by
          intro j0 cs hcs
          induction cs generalizing j0 with
          | nil => intro t ht; simp at ht
          | cons a as ihc =>
            unfold ratMatExactOK.goRows.goCols at hcs
            dsimp only at hcs
            split_ifs at hcs with hcell
            · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcell
              intro t ht
              cases t with
              | zero =>
                simpa [getD_cons_zero] using hcell
              | succ t' =>
                have := ihc (j0 + 1) hcs t' (by simpa using ht)
                simpa [getD_cons_succ, Nat.add_assoc, Nat.add_comm 1 t'] using this
        intro k hk j hj
        cases k with
        | zero =>
          simpa [getD_cons_zero] using hgoCols 0 r hcols j (by simpa [getD_cons_zero] using hj)
        | succ k' =>
          have := ih (base + 1) hrows k' (by simpa using hk) j (by simpa [getD_cons_succ] using hj)
          simpa [getD_cons_succ, Nat.add_assoc, Nat.add_comm 1 k'] using this
  intro i j
  have hAlen := (hasShape_iff.mp hSh).1
  have hRlen := (hasShape_iff.mp hSh).2 i.1 i.2
  have hcell := hgoRows 0 A h i.1 (hAlen.symm ▸ i.2) j.1 (hRlen.symm ▸ j.2)
  simp only [Nat.zero_add] at hcell
  dsimp only at hcell ⊢
  rcases hf : f i.1 j.1 with ⟨p, q⟩
  simp only [hf] at hcell ⊢
  refine ⟨hcell.1, ?_⟩
  simp only [matOfList, of_apply]
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hSR : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_eq_div_iff hqR hSR]
  exact_mod_cast hcell.2

/-! ### Core algebraic lemmas: row-sum contraction & generalized Gershgorin -/

/-- If `‖E‖_∞ ≤ ρ < 1`, then `(1 - E) *ᵥ v = 0 → v = 0`. -/
lemma mulVec_sub_one_injective {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    (hρ : ρ < 1) (hE : ∀ i : Fin n, ∑ j : Fin n, |E i j| ≤ ρ) :
    Function.Injective (1 - E).mulVec := by
  intro u v huv
  have h0 : (1 - E) *ᵥ (u - v) = 0 := by rw [mulVec_sub, huv, sub_self]
  by_contra hne
  have hex : ∃ i : Fin n, (u - v) i ≠ 0 := by
    by_contra hall; push_neg at hall
    exact hne (sub_eq_zero.mp (funext hall))
  obtain ⟨i₀, _⟩ := hex
  have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₀, Finset.mem_univ _⟩
  obtain ⟨i, -, himax⟩ := Finset.exists_max_image Finset.univ (fun k => |(u - v) k|) hne_univ
  have hpos : 0 < |(u - v) i| := by
    have := himax i₀ (Finset.mem_univ _)
    exact lt_of_lt_of_le (abs_pos.mpr ‹(u - v) i₀ ≠ 0›) this
  have hrow : (u - v) i = (E *ᵥ (u - v)) i := by
    have := congrFun h0 i
    simp only [sub_mulVec, one_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
    exact this
  have hle : |(u - v) i| ≤ ρ * |(u - v) i| := by
    calc |(u - v) i|
        = |∑ j : Fin n, E i j * (u - v) j| := by rw [hrow]; rfl
      _ ≤ ∑ j : Fin n, |E i j * (u - v) j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, |E i j| * |(u - v) j| := by simp only [abs_mul]
      _ ≤ ∑ j : Fin n, |E i j| * |(u - v) i| :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (himax j (Finset.mem_univ _)) (abs_nonneg _)
      _ = (∑ j : Fin n, |E i j|) * |(u - v) i| := by rw [Finset.sum_mul]
      _ ≤ ρ * |(u - v) i| := mul_le_mul_of_nonneg_right (hE i) (le_of_lt hpos)
  nlinarith

/-- If `‖E‖_∞ ≤ ρ < 1`, then `det (1 - E) ≠ 0`. -/
lemma det_one_sub_ne_zero {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    (hρ : ρ < 1) (hE : ∀ i : Fin n, ∑ j : Fin n, |E i j| ≤ ρ) :
    (1 - E).det ≠ 0 := by
  have hinj := mulVec_sub_one_injective hρ hE
  intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hv_ne (hinj (by rw [hv0, mulVec_zero]))

/-- Residual error bound: if `‖E‖_∞ ≤ ρ < 1` and `(1 - E) *ᵥ v = w`, then
    `∀ i, |v i| * (1 - ρ) ≤ M` whenever `∀ k, |w k| ≤ M`. -/
lemma mulVec_error_bound {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} {ρ M : ℝ}
    (hρ : ρ < 1) (hE : ∀ i : Fin n, ∑ j : Fin n, |E i j| ≤ ρ)
    {v w : Fin n → ℝ} (hvw : (1 - E) *ᵥ v = w) (hM : ∀ k : Fin n, |w k| ≤ M) :
    ∀ i : Fin n, |v i| * (1 - ρ) ≤ M := by
  intro i₀
  have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₀, Finset.mem_univ _⟩
  obtain ⟨i, -, himax⟩ := Finset.exists_max_image Finset.univ (fun k => |v k|) hne_univ
  have hrow : v i = w i + (E *ᵥ v) i := by
    have := congrFun hvw i
    simp only [sub_mulVec, one_mulVec, Pi.sub_apply] at this
    linarith
  have hle : |v i| ≤ M + ρ * |v i| := by
    calc |v i|
        = |w i + ∑ j : Fin n, E i j * v j| := by rw [hrow]; rfl
      _ ≤ |w i| + |∑ j : Fin n, E i j * v j| := abs_add_le _ _
      _ ≤ M + ∑ j : Fin n, |E i j * v j| :=
          add_le_add (hM i) (Finset.abs_sum_le_sum_abs _ _)
      _ = M + ∑ j : Fin n, |E i j| * |v j| := by simp only [abs_mul]
      _ ≤ M + ∑ j : Fin n, |E i j| * |v i| :=
          add_le_add le_rfl (Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (himax j (Finset.mem_univ _)) (abs_nonneg _))
      _ = M + (∑ j : Fin n, |E i j|) * |v i| := by rw [Finset.sum_mul]
      _ ≤ M + ρ * |v i| := by
          gcongr; exact hE i
  have h1 : |v i| * (1 - ρ) ≤ M := by linarith
  have h2 : |v i₀| ≤ |v i| := himax i₀ (Finset.mem_univ _)
  nlinarith

/-- Generalized Gershgorin over any `NormedField 𝕂` (used for both `ℝ` and `ℂ`):
    if `G = R * Q` is strictly diagonally dominant, then `Q` is invertible and every
    eigenvalue `μ` of `A` satisfies `∃ i, ‖μ - λ i‖ * (‖G i i‖ - ∑_{j≠i} ‖G i j‖) ≤ ∑_j ‖(R*A*Q) i j - λ i * G i j‖`. -/
lemma generalized_gershgorin {𝕂 : Type*} [NormedField 𝕂] {n : ℕ}
    (A Q R : Matrix (Fin n) (Fin n) 𝕂) (lams : Fin n → 𝕂)
    (hGdom : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, ‖(R * Q) i j‖ < ‖(R * Q) i i‖)
    {μ : 𝕂} (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) μ) :
    ∃ i : Fin n,
      ‖μ - lams i‖ * (‖(R * Q) i i‖ - ∑ j ∈ Finset.univ.erase i, ‖(R * Q) i j‖) ≤
      ∑ j : Fin n, ‖(R * A * Q) i j - lams i * (R * Q) i j‖ := by
  -- 1. G = R * Q has trivial kernel, hence Q is invertible
  have hGinj : Function.Injective (R * Q).mulVec := by
    intro u v huv
    have h0 : (R * Q) *ᵥ (u - v) = 0 := by rw [mulVec_sub, huv, sub_self]
    by_contra hne
    have hex : ∃ i : Fin n, (u - v) i ≠ 0 := by
      by_contra hall; push_neg at hall
      exact hne (sub_eq_zero.mp (funext hall))
    obtain ⟨i₀, _⟩ := hex
    obtain ⟨i, -, himax⟩ := Finset.exists_max_image Finset.univ (fun k => ‖(u - v) k‖)
      ⟨i₀, Finset.mem_univ _⟩
    have hpos : 0 < ‖(u - v) i‖ := lt_of_lt_of_le (norm_pos_iff.mpr ‹_›) (himax i₀ (Finset.mem_univ _))
    have hrow : (R * Q) i i * (u - v) i = - ∑ j ∈ Finset.univ.erase i, (R * Q) i j * (u - v) j := by
      have := congrFun h0 i
      simp only [mulVec, dotProduct, Pi.zero_apply] at this
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at this
      exact eq_neg_of_add_eq_zero_left this
    have hle : ‖(R * Q) i i‖ * ‖(u - v) i‖ ≤ (∑ j ∈ Finset.univ.erase i, ‖(R * Q) i j‖) * ‖(u - v) i‖ := by
      calc ‖(R * Q) i i‖ * ‖(u - v) i‖
          = ‖(R * Q) i i * (u - v) i‖ := (norm_mul _ _).symm
        _ = ‖- ∑ j ∈ Finset.univ.erase i, (R * Q) i j * (u - v) j‖ := by rw [hrow]
        _ = ‖∑ j ∈ Finset.univ.erase i, (R * Q) i j * (u - v) j‖ := norm_neg _
        _ ≤ ∑ j ∈ Finset.univ.erase i, ‖(R * Q) i j * (u - v) j‖ := norm_sum_le _ _
        _ = ∑ j ∈ Finset.univ.erase i, ‖(R * Q) i j‖ * ‖(u - v) j‖ := by simp only [norm_mul]
        _ ≤ ∑ j ∈ Finset.univ.erase i, ‖(R * Q) i j‖ * ‖(u - v) i‖ :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (himax j (Finset.mem_univ _)) (norm_nonneg _)
        _ = (∑ j ∈ Finset.univ.erase i, ‖(R * Q) i j‖) * ‖(u - v) i‖ := by rw [Finset.sum_mul]
    have := hGdom i
    nlinarith
  have hQinj : Function.Injective Q.mulVec := by
    intro u v huv
    apply hGinj
    rw [← mulVec_mulVec, ← mulVec_mulVec, huv]
  have hQdet : Q.det ≠ 0 := by
    intro hdet
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    exact hv_ne (hQinj (by rw [hv0, mulVec_zero]))
  -- 2. Get eigenvector v of A, write v = Q *ᵥ w with w ≠ 0
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv_ne : v ≠ 0 := hv.2
  have hAv : A *ᵥ v = μ • v := by
    have := hv.apply_eq_smul
    simpa [Matrix.toLin'_apply] using this
  let w : Fin n → 𝕂 := Q⁻¹ *ᵥ v
  have hQw : Q *ᵥ w = v := by
    simp only [w, mulVec_mulVec, Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr hQdet), one_mulVec]
  have hw_ne : w ≠ 0 := by
    intro hw0; apply hv_ne; rw [← hQw, hw0, mulVec_zero]
  have hex : ∃ i : Fin n, w i ≠ 0 := by
    by_contra hall; push_neg at hall; exact hw_ne (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  obtain ⟨i, -, himax⟩ := Finset.exists_max_image Finset.univ (fun k => ‖w k‖)
    ⟨i₀, Finset.mem_univ _⟩
  have hpos : 0 < ‖w i‖ := lt_of_lt_of_le (norm_pos_iff.mpr hi₀) (himax i₀ (Finset.mem_univ _))
  -- 3. (R * A * Q) *ᵥ w = μ • ((R * Q) *ᵥ w)
  have hMw : (R * A * Q) *ᵥ w = μ • ((R * Q) *ᵥ w) := by
    calc (R * A * Q) *ᵥ w = R *ᵥ (A *ᵥ (Q *ᵥ w)) := by simp [Matrix.mul_assoc, mulVec_mulVec]
      _ = R *ᵥ (μ • v) := by rw [hQw, hAv]
      _ = μ • (R *ᵥ (Q *ᵥ w)) := by rw [mulVec_smul, hQw]
      _ = μ • ((R * Q) *ᵥ w) := by rw [mulVec_mulVec]
  -- 4. Row i: (μ - λ i) * G i i * w i = ∑_j (M i j - λ i * G i j) * w j - (μ - λ i) * ∑_{j≠i} G i j * w j
  have hrow : (μ - lams i) * (R * Q) i i * w i =
      (∑ j : Fin n, ((R * A * Q) i j - lams i * (R * Q) i j) * w j) -
      (μ - lams i) * ∑ j ∈ Finset.univ.erase i, (R * Q) i j * w j := by
    have h1 : ∑ j : Fin n, (R * A * Q) i j * w j = μ * ∑ j : Fin n, (R * Q) i j * w j := by
      have := congrFun hMw i
      simpa [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using this
    have hsplit : ∑ j : Fin n, (R * Q) i j * w j =
        (R * Q) i i * w i + ∑ j ∈ Finset.univ.erase i, (R * Q) i j * w j :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have h2 : ∑ j : Fin n, ((R * A * Q) i j - lams i * (R * Q) i j) * w j =
        (∑ j : Fin n, (R * A * Q) i j * w j) - lams i * (∑ j : Fin n, (R * Q) i j * w j) := by
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    rw [h2, h1, hsplit]
    ring
  refine ⟨i, ?_⟩
  have hle : ‖μ - lams i‖ * ‖(R * Q) i i‖ * ‖w i‖ ≤
      (∑ j : Fin n, ‖(R * A * Q) i j - lams i * (R * Q) i j‖) * ‖w i‖ +
      ‖μ - lams i‖ * (∑ j ∈ Finset.univ.erase i, ‖(R * Q) i j‖) * ‖w i‖ := by
    calc ‖μ - lams i‖ * ‖(R * Q) i i‖ * ‖w i‖
        = ‖(μ - lams i) * (R * Q) i i * w i‖ := by simp only [norm_mul]
      _ = ‖(∑ j : Fin n, ((R * A * Q) i j - lams i * (R * Q) i j) * w j) -
           (μ - lams i) * ∑ j ∈ Finset.univ.erase i, (R * Q) i j * w j‖ := by rw [hrow]
      _ ≤ ‖∑ j : Fin n, ((R * A * Q) i j - lams i * (R * Q) i j) * w j‖ +
          ‖(μ - lams i) * ∑ j ∈ Finset.univ.erase i, (R * Q) i j * w j‖ := norm_sub_le _ _
      _ ≤ (∑ j : Fin n, ‖((R * A * Q) i j - lams i * (R * Q) i j) * w j‖) +
          ‖μ - lams i‖ * (∑ j ∈ Finset.univ.erase i, ‖(R * Q) i j * w j‖) := by
            refine add_le_add (norm_sum_le _ _) ?_
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
      _ ≤ (∑ j : Fin n, ‖(R * A * Q) i j - lams i * (R * Q) i j‖ * ‖w i‖) +
          ‖μ - lams i‖ * (∑ j ∈ Finset.univ.erase i, ‖(R * Q) i j‖ * ‖w i‖) := by
            refine add_le_add
              (Finset.sum_le_sum fun j _ => by
                rw [norm_mul]; exact mul_le_mul_of_nonneg_left (himax j (Finset.mem_univ _)) (norm_nonneg _))
              (mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun j _ => by
                  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (himax j (Finset.mem_univ _)) (norm_nonneg _))
                (norm_nonneg _))
      _ = (∑ j : Fin n, ‖(R * A * Q) i j - lams i * (R * Q) i j‖) * ‖w i‖ +
          ‖μ - lams i‖ * (∑ j ∈ Finset.univ.erase i, ‖(R * Q) i j‖) * ‖w i‖ := by
            rw [← Finset.sum_mul, ← Finset.sum_mul, ← mul_assoc]
  have hsub : ‖μ - lams i‖ * (‖(R * Q) i i‖ - ∑ j ∈ Finset.univ.erase i, ‖(R * Q) i j‖) * ‖w i‖ ≤
      (∑ j : Fin n, ‖(R * A * Q) i j - lams i * (R * Q) i j‖) * ‖w i‖ := by
    have hmul : ‖μ - lams i‖ * (‖(R * Q) i i‖ - ∑ j ∈ Finset.univ.erase i, ‖(R * Q) i j‖) * ‖w i‖ =
        ‖μ - lams i‖ * ‖(R * Q) i i‖ * ‖w i‖ -
        ‖μ - lams i‖ * (∑ j ∈ Finset.univ.erase i, ‖(R * Q) i j‖) * ‖w i‖ := by ring
    linarith
  exact le_of_mul_le_mul_right hsub hpos

/-! ### 1. Soundness of `invIntCheck`, `linSolveVecIntCheck`, `linSolveMatIntCheck` -/

lemma rowErrIminusRA_eq {n : ℕ} (S : Int) (rowIdx : ℕ) (rRow : List Int) (AT : List (List Int))
    (hr : rRow.length = n) (hAT : hasShape n n AT = true) :
    (rowErrIminusRA S rowIdx rRow AT : ℝ) =
      ∑ j : Fin n, |(if j.1 = rowIdx then (S : ℝ) else 0) -
        ∑ k : Fin n, (rRow.getD k.1 0 : ℝ) * ((AT.getD j.1 []).getD k.1 0 : ℝ)| := by
  have hgo : ∀ (j0 : ℕ) (cols : List (List Int)) (acc : ℕ),
      (∀ c ∈ cols, c.length = n) →
      (rowErrIminusRA.go S rowIdx rRow j0 cols acc : ℝ) =
        (acc : ℝ) + ∑ j : Fin cols.length,
          |(if j0 + j.1 = rowIdx then (S : ℝ) else 0) -
            ∑ k : Fin n, (rRow.getD k.1 0 : ℝ) * ((cols.getD j.1 []).getD k.1 0 : ℝ)| := by
    intro j0 cols
    induction cols generalizing j0 with
    | nil => intro acc _; simp [rowErrIminusRA.go]
    | cons c cs ih =>
      intro acc hlen
      unfold rowErrIminusRA.go
      have hc : c.length = n := hlen c (List.mem_cons_self ..)
      have hcs : ∀ c' ∈ cs, c'.length = n := fun c' hc' => hlen c' (List.mem_cons_of_mem _ hc')
      rw [ih (j0 + 1) _ hcs, List.length_cons, Fin.sum_univ_succ]
      simp only [Nat.cast_add, natAbs_cast_real, Fin.val_zero, Nat.add_zero, getD_cons_zero,
        Fin.val_succ, getD_cons_succ, Nat.add_assoc, Nat.add_comm 1]
      have hdot := dotInt_eq_sum n rRow c 0 hr hc
      simp only [Int.cast_zero, zero_add] at hdot
      by_cases hji : j0 = rowIdx
      · simp only [hji, beq_self_eq_true, ↓reduceIte, Int.cast_sub, hdot]
        ring
      · have hb : (j0 == rowIdx) = false := beq_false_of_ne hji
        simp only [hb, Bool.false_eq_true, ↓reduceIte, hji, zero_sub, abs_neg, Int.cast_neg, hdot]
        ring
  have hATlen := (hasShape_iff.mp hAT).1
  have hATrows : ∀ c ∈ AT, c.length = n := by
    intro c hc
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    have := (hasShape_iff.mp hAT).2 j (hATlen ▸ hj)
    simpa [List.getD, hj] using this
  have h := hgo 0 AT 0 hATrows
  simp only [Nat.cast_zero, zero_add, Nat.zero_add] at h
  rw [rowErrIminusRA, h]
  refine Finset.sum_bij (fun (j : Fin AT.length) _ => (⟨j.1, hATlen ▸ j.2⟩ : Fin n))
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun b _ => ⟨⟨b.1, hATlen.symm ▸ b.2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

lemma normIminusRA_ge {n : ℕ} (S : Int) (R AT : List (List Int))
    (hR : hasShape n n R = true) (hAT : hasShape n n AT = true) (i : Fin n) :
    rowErrIminusRA S i.1 (R.getD i.1 []) AT ≤ normIminusRA S R AT := by
  have hgo : ∀ (i0 : ℕ) (rows : List (List Int)) (acc : ℕ),
      acc ≤ normIminusRA.go S AT i0 rows acc ∧
      ∀ (k : ℕ) (_ : k < rows.length),
        rowErrIminusRA S (i0 + k) (rows.getD k []) AT ≤ normIminusRA.go S AT i0 rows acc := by
    intro i0 rows
    induction rows generalizing i0 with
    | nil =>
      intro acc
      exact ⟨le_rfl, fun k hk => by simp at hk⟩
    | cons r rs ih =>
      intro acc
      unfold normIminusRA.go
      set v := rowErrIminusRA S i0 r AT
      set acc' := if v > acc then v else acc
      have hacc_le : acc ≤ acc' := by dsimp [acc']; split_ifs <;> omega
      have hv_le : v ≤ acc' := by dsimp [acc']; split_ifs <;> omega
      obtain ⟨h1, h2⟩ := ih (i0 + 1) acc'
      refine ⟨le_trans hacc_le h1, fun k hk => ?_⟩
      cases k with
      | zero => simpa [getD_cons_zero] using le_trans hv_le h1
      | succ k' =>
        have := h2 k' (by simpa using hk)
        simpa [getD_cons_succ, Nat.add_assoc, Nat.add_comm 1 k'] using this
  have hRlen := (hasShape_iff.mp hR).1
  have := (hgo 0 R 0).2 i.1 (hRlen.symm ▸ i.2)
  simpa [normIminusRA] using this

/-- From `invIntCheck`, `‖I - R * A‖_∞ ≤ rhoNum / (SR * SA) < 1`. -/
lemma invIntCheck_rowSum {n SA SR rhoNum : ℕ} {A AT R : List (List Int)}
    (h : invIntCheck n SA SR A AT R rhoNum = true) :
    0 < SA ∧ 0 < SR ∧ hasShape n n A = true ∧ hasShape n n R = true ∧
    (rhoNum : ℝ) / ((SR * SA : ℕ) : ℝ) < 1 ∧
    ∀ i : Fin n,
      ∑ j : Fin n, |(1 - matOfList n n SR R * matOfList n n SA A) i j| ≤
        (rhoNum : ℝ) / ((SR * SA : ℕ) : ℝ) := by
  simp only [invIntCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hSA, hSR⟩, hTr⟩, hR⟩, hrhoLt⟩, hNormLe⟩
  obtain ⟨hA, hAT, hATget⟩ := isTranspose_spec hTr
  have hSpos : (0 : ℝ) < ((SR * SA : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hSR hSA)
  refine ⟨hSA, hSR, hA, hR, (div_lt_one hSpos).mpr (Nat.cast_lt.mpr hrhoLt), fun i => ?_⟩
  have hrow := rowErrIminusRA_eq (SR * SA : Int) i.1 (R.getD i.1 []) AT
    ((hasShape_iff.mp hR).2 i.1 i.2) hAT
  have hle : (rowErrIminusRA (SR * SA : Int) i.1 (R.getD i.1 []) AT : ℝ) ≤ (rhoNum : ℝ) :=
    Nat.cast_le.mpr (le_trans (normIminusRA_ge _ R AT hR hAT i) hNormLe)
  rw [le_div_iff₀ hSpos]
  calc (∑ j : Fin n, |(1 - matOfList n n SR R * matOfList n n SA A) i j|) * ((SR * SA : ℕ) : ℝ)
      = ∑ j : Fin n, |(1 - matOfList n n SR R * matOfList n n SA A) i j| * ((SR * SA : ℕ) : ℝ) := by
          rw [Finset.sum_mul]
    _ = ∑ j : Fin n, |(if j.1 = i.1 then ((SR * SA : ℕ) : ℝ) else 0) -
          ∑ k : Fin n, ((R.getD i.1 []).getD k.1 0 : ℝ) * ((AT.getD j.1 []).getD k.1 0 : ℝ)| := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hmulAbs : |(1 - matOfList n n SR R * matOfList n n SA A) i j| * ((SR * SA : ℕ) : ℝ) =
              |(1 - matOfList n n SR R * matOfList n n SA A) i j * ((SR * SA : ℕ) : ℝ)| := by
            rw [abs_mul, abs_of_pos hSpos]
          rw [hmulAbs]
          congr 1
          simp only [sub_apply, one_apply, mul_apply, matOfList, of_apply, Nat.cast_mul]
          have hSA' : (SA : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hSR' : (SR : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hsum : (∑ k : Fin n, ((R.getD i.1 []).getD k.1 0 : ℝ) / (SR : ℝ) *
              (((A.getD k.1 []).getD j.1 0 : ℝ) / (SA : ℝ))) * ((SR : ℝ) * (SA : ℝ)) =
              ∑ k : Fin n, ((R.getD i.1 []).getD k.1 0 : ℝ) * ((AT.getD j.1 []).getD k.1 0 : ℝ) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hATget k j]
            field_simp [hSA', hSR']
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, matOfList, of_apply,
              ↓reduceIte, sub_mul, one_mul, hsum, Nat.cast_mul]
          · have hij' : j.1 ≠ i.1 := fun h => hij (Fin.ext h.symm)
            simp only [Matrix.sub_apply, Matrix.one_apply_ne hij, Matrix.mul_apply, matOfList, of_apply,
              hij', ↓reduceIte, sub_mul, zero_mul, hsum, Nat.cast_mul]
    _ = (rowErrIminusRA (SR * SA : Int) i.1 (R.getD i.1 []) AT : ℝ) := by
          rw [hrow]; simp
    _ ≤ (rhoNum : ℝ) := hle

/-- **Invertibility**: if `invIntCheck` passes, `det A ≠ 0` (and `IsUnit A`). -/
theorem det_ne_zero_of_invIntCheck {n SA SR rhoNum : ℕ} {A AT R : List (List Int)}
    (h : invIntCheck n SA SR A AT R rhoNum = true) :
    (matOfList n n SA A).det ≠ 0 := by
  obtain ⟨_, _, _, _, hρ, hE⟩ := invIntCheck_rowSum h
  have h1 : (matOfList n n SR R * matOfList n n SA A).det ≠ 0 := by
    have := det_one_sub_ne_zero hρ hE
    simpa [sub_sub_cancel] using this
  rw [Matrix.det_mul] at h1
  exact right_ne_zero_of_mul h1

lemma maxAbsVec_ge : ∀ (xs : List Int) (acc : ℕ),
    acc ≤ maxAbsVec xs acc ∧ ∀ (k : ℕ) (_ : k < xs.length), (xs.getD k 0).natAbs ≤ maxAbsVec xs acc
  | [], acc => ⟨le_rfl, fun _ hk => by simp at hk⟩
  | x :: xs, acc => by
    unfold maxAbsVec
    set v := x.natAbs
    set acc' := if v > acc then v else acc
    have hacc_le : acc ≤ acc' := by dsimp [acc']; split_ifs <;> omega
    have hv_le : v ≤ acc' := by dsimp [acc']; split_ifs <;> omega
    obtain ⟨h1, h2⟩ := maxAbsVec_ge xs acc'
    refine ⟨le_trans hacc_le h1, fun k hk => ?_⟩
    cases k with
    | zero => simpa [getD_cons_zero] using le_trans hv_le h1
    | succ k' => simpa [getD_cons_succ] using h2 k' (by simpa using hk)

lemma residualVecInt_spec {n SA SB SX : ℕ} (hSA : 0 < SA) (hSB : 0 < SB) (hSX : 0 < SX)
    {A : List (List Int)} {b x : List Int}
    (hA : hasShape n n A = true) (hb : b.length = n) (hx : x.length = n) :
    (residualVecInt SA SB SX A b x).length = n ∧
    vecOfList n (SA * SX * SB) (residualVecInt SA SB SX A b x) =
      vecOfList n SB b - (matOfList n n SA A) *ᵥ (vecOfList n SX x) := by
  have hgo : ∀ (k : ℕ) (bs axs : List Int), bs.length = k → axs.length = k →
      (residualVecInt.go SB (SA * SX) bs axs).length = k ∧
      ∀ (i : ℕ) (_ : i < k),
        (residualVecInt.go SB (SA * SX) bs axs).getD i 0 =
          ((SA * SX : ℕ) : Int) * bs.getD i 0 - (SB : Int) * axs.getD i 0 := by
    intro k
    induction k with
    | zero =>
      intro bs axs hbs haxs
      cases bs <;> cases axs <;> simp_all [residualVecInt.go]
    | succ k ih =>
      intro bs axs hbs haxs
      cases bs with
      | nil => simp at hbs
      | cons bi bs' =>
        cases axs with
        | nil => simp at haxs
        | cons axi axs' =>
          simp only [List.length_cons, Nat.succ.injEq] at hbs haxs
          obtain ⟨hl, hg⟩ := ih bs' axs' hbs haxs
          refine ⟨by simp [residualVecInt.go, hl], fun i hi => ?_⟩
          cases i with
          | zero => simp [residualVecInt.go, getD_cons_zero]
          | succ i' => simpa [residualVecInt.go, getD_cons_succ] using hg i' (by omega)
  have haxLen : (mulVecInt A x).length = n := mulVecInt_length hA
  obtain ⟨hl, hg⟩ := hgo n b (mulVecInt A x) hb haxLen
  refine ⟨hl, ?_⟩
  ext i
  simp only [vecOfList, Pi.sub_apply]
  rw [show residualVecInt SA SB SX A b x = residualVecInt.go SB (SA * SX) b (mulVecInt A x) from rfl]
  rw [hg i.1 i.2]
  have hmv := congrFun (mulVecInt_real hSA hSX hA hx) i
  simp only [vecOfList] at hmv
  rw [← hmv]
  have hSA' : (SA : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hSB' : (SB : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hSX' : (SX : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  field_simp [hSA', hSB', hSX']

/-- **Linear system solve soundness**: if `linSolveVecIntCheck` passes, then `A` is invertible
    and the unique solution `x* = A⁻¹ *ᵥ b` satisfies `∀ i, |x* i - x̃ i| ≤ errNum / errDen`. -/
theorem linSolveVecIntCheck_sound {n SA SB SR SX rhoNum zMax errNum errDen : ℕ}
    {A AT R : List (List Int)} {b x : List Int}
    (h : linSolveVecIntCheck n SA SB SR SX A AT R b x rhoNum zMax errNum errDen = true) :
    (matOfList n n SA A).det ≠ 0 ∧
    ∀ i : Fin n,
      |((matOfList n n SA A)⁻¹ *ᵥ vecOfList n SB b) i - vecOfList n SX x i| ≤
        (errNum : ℝ) / (errDen : ℝ) := by
  simp only [linSolveVecIntCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hSA, hSB⟩, hSR⟩, hSX⟩, hED⟩, hbLen⟩, hxLen⟩, hInv⟩, ⟨hZm, hBound⟩⟩
  have hdet := det_ne_zero_of_invIntCheck hInv
  refine ⟨hdet, ?_⟩
  obtain ⟨_, _, hA, hR, hρ, hE⟩ := invIntCheck_rowSum hInv
  obtain ⟨hResLen, hResReal⟩ := residualVecInt_spec hSA hSB hSX hA hbLen hxLen
  set AM := matOfList n n SA A
  set RM := matOfList n n SR R
  set bV := vecOfList n SB b
  set xV := vecOfList n SX x
  set xStar := AM⁻¹ *ᵥ bV
  have hAxStar : AM *ᵥ xStar = bV := by
    simp only [xStar, mulVec_mulVec, Matrix.mul_nonsing_inv AM (isUnit_iff_ne_zero.mpr hdet), one_mulVec]
  have hvw : (1 - (1 - RM * AM)) *ᵥ (xStar - xV) = RM *ᵥ (bV - AM *ᵥ xV) := by
    rw [sub_sub_cancel, ← mulVec_mulVec, mulVec_sub, hAxStar]
  have hZreal := mulVecInt_real hSR (Nat.mul_pos (Nat.mul_pos hSA hSX) hSB) hR hResLen
  rw [hResReal] at hZreal
  have hZbound : ∀ k : Fin n, |(RM *ᵥ (bV - AM *ᵥ xV)) k| ≤
      (zMax : ℝ) / ((SR * (SA * SX * SB) : ℕ) : ℝ) := by
    intro k
    rw [← hZreal]
    simp only [vecOfList, abs_div, Nat.abs_cast]
    have hZlen : (mulVecInt R (residualVecInt SA SB SX A b x)).length = n := mulVecInt_length hR
    have hk : ((mulVecInt R (residualVecInt SA SB SX A b x)).getD k.1 0).natAbs ≤ zMax :=
      le_trans ((maxAbsVec_ge _ 0).2 k.1 (hZlen.symm ▸ k.2)) hZm
    have hk' : |((mulVecInt R (residualVecInt SA SB SX A b x)).getD k.1 0 : ℝ)| ≤ (zMax : ℝ) := by
      rw [← natAbs_cast_real]; exact_mod_cast hk
    exact div_le_div_of_nonneg_right hk' (Nat.cast_nonneg _)
  have herr := mulVec_error_bound hρ hE hvw hZbound
  intro i
  have hi := herr i
  have h1mρ : 0 < 1 - (rhoNum : ℝ) / ((SR * SA : ℕ) : ℝ) := by linarith
  have hEDpos : (0 : ℝ) < (errDen : ℝ) := Nat.cast_pos.mpr hED
  have hSA' : (0 : ℝ) < (SA : ℝ) := Nat.cast_pos.mpr hSA
  have hSB' : (0 : ℝ) < (SB : ℝ) := Nat.cast_pos.mpr hSB
  have hSR' : (0 : ℝ) < (SR : ℝ) := Nat.cast_pos.mpr hSR
  have hSX' : (0 : ℝ) < (SX : ℝ) := Nat.cast_pos.mpr hSX
  have hRhoLt : rhoNum < SR * SA := by
    have := (div_lt_one (Nat.cast_pos.mpr (Nat.mul_pos hSR hSA))).mp hρ
    exact Nat.cast_lt.mp this
  have hBreal : (zMax : ℝ) * (errDen : ℝ) ≤
      (errNum : ℝ) * ((SX : ℝ) * (SB : ℝ) * ((SR : ℝ) * (SA : ℝ) - (rhoNum : ℝ))) := by
    have hNat : ((zMax * errDen : ℕ) : ℝ) ≤ ((errNum * (SX * SB * (SR * SA - rhoNum)) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hBound
    push_cast [Nat.cast_sub (le_of_lt hRhoLt)] at hNat
    linarith
  have hstep : |xStar i - xV i| * (1 - (rhoNum : ℝ) / ((SR * SA : ℕ) : ℝ)) ≤
      (zMax : ℝ) / ((SR * (SA * SX * SB) : ℕ) : ℝ) := hi
  have hdiv : (zMax : ℝ) / ((SR * (SA * SX * SB) : ℕ) : ℝ) /
      (1 - (rhoNum : ℝ) / ((SR * SA : ℕ) : ℝ)) ≤ (errNum : ℝ) / (errDen : ℝ) := by
    rw [div_le_iff₀ h1mρ, div_le_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos hSR (Nat.mul_pos (Nat.mul_pos hSA hSX) hSB)))]
    have hsimp : (errNum : ℝ) / (errDen : ℝ) * (1 - (rhoNum : ℝ) / ((SR * SA : ℕ) : ℝ)) *
        ((SR * (SA * SX * SB) : ℕ) : ℝ) =
        (errNum : ℝ) * ((SX : ℝ) * (SB : ℝ) * ((SR : ℝ) * (SA : ℝ) - (rhoNum : ℝ))) / (errDen : ℝ) := by
      push_cast
      field_simp [hSA'.ne', hSB'.ne', hSR'.ne', hSX'.ne', hEDpos.ne']
    rw [hsimp, le_div_iff₀ hEDpos]
    exact hBreal
  exact le_trans ((le_div_iff₀ h1mρ).mpr hstep) hdiv

/-- **Multi-RHS / Matrix inverse soundness**: if `linSolveMatIntCheck` passes, then `A` is invertible
    and for every entry `(i, l)`, `|(A⁻¹ * B) i l - X i l| ≤ errNum / errDen`. -/
theorem linSolveMatIntCheck_sound {n m SA SB SR SX rhoNum zMax errNum errDen : ℕ}
    {A AT R BT XT : List (List Int)}
    (h : linSolveMatIntCheck n m SA SB SR SX A AT R BT XT rhoNum zMax errNum errDen = true) :
    (matOfList n n SA A).det ≠ 0 ∧
    ∀ (i : Fin n) (l : Fin m),
      |((matOfList n n SA A)⁻¹ * (matOfList m n SB BT)ᵀ) i l -
        ((matOfList m n SX XT)ᵀ) i l| ≤ (errNum : ℝ) / (errDen : ℝ) := by
  simp only [linSolveMatIntCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hSA, hSB⟩, hSR⟩, hSX⟩, hED⟩, hBT⟩, hXT⟩, hInv⟩, ⟨hCols, hBound⟩⟩
  have hdet := det_ne_zero_of_invIntCheck hInv
  refine ⟨hdet, fun i l => ?_⟩
  have hgo : ∀ (bs xs : List (List Int)),
      linSolveMatIntCheck.goCols SA SB SX A R zMax bs xs = true →
      ∀ (k : ℕ) (_ : k < bs.length) (_ : k < xs.length),
        maxAbsVec (mulVecInt R (residualVecInt SA SB SX A (bs.getD k []) (xs.getD k []))) 0 ≤ zMax := by
    intro bs xs
    induction bs generalizing xs with
    | nil => intro _ k hk; simp at hk
    | cons b bs' ih =>
      cases xs with
      | nil => intro h; exact absurd h (by simp [linSolveMatIntCheck.goCols])
      | cons x xs' =>
        intro hc k hkb hkx
        unfold linSolveMatIntCheck.goCols at hc
        dsimp only at hc
        split_ifs at hc with hle
        cases k with
        | zero => simpa [getD_cons_zero] using hle
        | succ k' => simpa [getD_cons_succ] using ih xs' hc k' (by simpa using hkb) (by simpa using hkx)
  have hBTlen := (hasShape_iff.mp hBT).1
  have hXTlen := (hasShape_iff.mp hXT).1
  have hcolLe := hgo BT XT hCols l.1 (hBTlen.symm ▸ l.2) (hXTlen.symm ▸ l.2)
  have hvec : linSolveVecIntCheck n SA SB SR SX A AT R (BT.getD l.1 []) (XT.getD l.1 [])
      rhoNum zMax errNum errDen = true := by
    simp only [linSolveVecIntCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨hSA, hSB⟩, hSR⟩, hSX⟩, hED⟩,
      (hasShape_iff.mp hBT).2 l.1 l.2⟩, (hasShape_iff.mp hXT).2 l.1 l.2⟩, hInv⟩, ⟨hcolLe, hBound⟩⟩
  have hs := (linSolveVecIntCheck_sound hvec).2 i
  have h1 : ((matOfList n n SA A)⁻¹ * (matOfList m n SB BT)ᵀ) i l =
      ((matOfList n n SA A)⁻¹ *ᵥ vecOfList n SB (BT.getD l.1 [])) i := by
    rfl
  have h2 : ((matOfList m n SX XT)ᵀ) i l = vecOfList n SX (XT.getD l.1 []) i := by
    simp [matOfList, vecOfList, transpose_apply]
  rw [h1, h2]; exact hs

/-! ### 2. Soundness of `detIntCheck` -/

lemma isUnitLowerScaled_spec {n SL : ℕ} (hSL : 0 < SL) {L : List (List Int)}
    (h : isUnitLowerScaled n (SL : Int) L = true) :
    hasShape n n L = true ∧
    (matOfList n n SL L).BlockTriangular (OrderDual.toDual : Fin n → (Fin n)ᵒᵈ) ∧
    ∀ i : Fin n, matOfList n n SL L i i = 1 := by
  unfold isUnitLowerScaled at h
  split_ifs at h with hSh
  have hSh' : hasShape n n L = true := by
    cases hs : hasShape n n L
    · exfalso; exact hSh (by simp [hs])
    · rfl
  have hgoRows : ∀ (i0 : ℕ) (rows : List (List Int)),
      isUnitLowerScaled.goRows (SL : Int) i0 rows = true →
      ∀ (k : ℕ) (_ : k < rows.length) (j : ℕ) (_ : j < (rows.getD k []).length),
        (j = i0 + k → (rows.getD k []).getD j 0 = (SL : Int)) ∧
        (j > i0 + k → (rows.getD k []).getD j 0 = 0) := by
    intro i0 rows
    induction rows generalizing i0 with
    | nil => intro _ k hk; simp at hk
    | cons r rs ih =>
      intro hr
      unfold isUnitLowerScaled.goRows at hr
      split_ifs at hr with hcols
      · have hgoCols : ∀ (j0 : ℕ) (cs : List Int),
            isUnitLowerScaled.goRows.goCols (SL : Int) i0 j0 cs = true →
            ∀ (t : ℕ) (_ : t < cs.length),
              (j0 + t = i0 → cs.getD t 0 = (SL : Int)) ∧
              (j0 + t > i0 → cs.getD t 0 = 0) := by
          intro j0 cs
          induction cs generalizing j0 with
          | nil => intro _ t ht; simp at ht
          | cons a as ihc =>
            intro hcs t ht
            unfold isUnitLowerScaled.goRows.goCols at hcs
            by_cases hji : j0 = i0
            · subst hji
              simp only [beq_self_eq_true, ↓reduceIte] at hcs
              split_ifs at hcs with ha
              simp only [beq_iff_eq] at ha
              cases t with
              | zero => exact ⟨fun _ => by simpa [getD_cons_zero] using ha, fun h => by omega⟩
              | succ t' =>
                have := ihc (j0 + 1) hcs t' (by simpa using ht)
                simpa [getD_cons_succ, Nat.add_assoc, Nat.add_comm 1 t'] using this
            · have hb : (j0 == i0) = false := beq_false_of_ne hji
              simp only [hb, Bool.false_eq_true, ↓reduceIte] at hcs
              by_cases hgt : j0 > i0
              · simp only [hgt, ↓reduceIte] at hcs
                split_ifs at hcs with ha
                simp only [beq_iff_eq] at ha
                cases t with
                | zero => exact ⟨fun h => by omega, fun _ => by simpa [getD_cons_zero] using ha⟩
                | succ t' =>
                  have := ihc (j0 + 1) hcs t' (by simpa using ht)
                  simpa [getD_cons_succ, Nat.add_assoc, Nat.add_comm 1 t'] using this
              · simp only [hgt, ↓reduceIte] at hcs
                cases t with
                | zero => exact ⟨fun h => by omega, fun h => by omega⟩
                | succ t' =>
                  have := ihc (j0 + 1) hcs t' (by simpa using ht)
                  simpa [getD_cons_succ, Nat.add_assoc, Nat.add_comm 1 t'] using this
        intro k hk j hj
        cases k with
        | zero =>
          simpa [getD_cons_zero] using hgoCols 0 r hcols j (by simpa [getD_cons_zero] using hj)
        | succ k' =>
          have := ih (i0 + 1) hr k' (by simpa using hk) j (by simpa [getD_cons_succ] using hj)
          simpa [getD_cons_succ, Nat.add_assoc, Nat.add_comm 1 k'] using this
  have hLlen := (hasShape_iff.mp hSh').1
  refine ⟨hSh', ?_, ?_⟩
  · intro i j hij
    have hij' : j.1 > i.1 := hij
    have hcell := (hgoRows 0 L h i.1 (by omega) j.1
      (by have := (hasShape_iff.mp hSh').2 i.1 i.2; omega)).2 (by simpa using hij')
    simp only [matOfList, of_apply, hcell, Int.cast_zero, zero_div]
  · intro i
    have hcell := (hgoRows 0 L h i.1 (by omega) i.1
      (by have := (hasShape_iff.mp hSh').2 i.1 i.2; omega)).1 (by simp)
    have hSL' : (SL : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [matOfList, of_apply, hcell, Int.cast_natCast, div_self hSL']

lemma det_of_isUnitLowerScaled {n SL : ℕ} (hSL : 0 < SL) {L : List (List Int)}
    (h : isUnitLowerScaled n (SL : Int) L = true) :
    (matOfList n n SL L).det = 1 := by
  obtain ⟨_, htri, hdiag⟩ := isUnitLowerScaled_spec hSL h
  rw [Matrix.det_of_lowerTriangular _ htri]
  exact Finset.prod_eq_one fun i _ => hdiag i

lemma isUpperTri_spec {n SU : ℕ} {U : List (List Int)} (h : isUpperTri n U = true) :
    hasShape n n U = true ∧
    (matOfList n n SU U).BlockTriangular id := by
  unfold isUpperTri at h
  split_ifs at h with hSh
  have hSh' : hasShape n n U = true := by
    cases hs : hasShape n n U
    · exfalso; exact hSh (by simp [hs])
    · rfl
  have hgoRows : ∀ (i0 : ℕ) (rows : List (List Int)),
      isUpperTri.goRows i0 rows = true →
      ∀ (k : ℕ) (_ : k < rows.length) (j : ℕ) (_ : j < (rows.getD k []).length),
        j < i0 + k → (rows.getD k []).getD j 0 = 0 := by
    intro i0 rows
    induction rows generalizing i0 with
    | nil => intro _ k hk; simp at hk
    | cons r rs ih =>
      intro hr
      unfold isUpperTri.goRows at hr
      split_ifs at hr with hcols
      · have hgoCols : ∀ (j0 : ℕ) (cs : List Int),
            isUpperTri.goRows.goCols i0 j0 cs = true →
            ∀ (t : ℕ) (_ : t < cs.length), j0 + t < i0 → cs.getD t 0 = 0 := by
          intro j0 cs
          induction cs generalizing j0 with
          | nil => intro _ t ht; simp at ht
          | cons a as ihc =>
            intro hcs t ht hlt
            unfold isUpperTri.goRows.goCols at hcs
            by_cases hji : j0 < i0
            · simp only [hji, ↓reduceIte] at hcs
              split_ifs at hcs with ha
              simp only [beq_iff_eq] at ha
              cases t with
              | zero => simpa [getD_cons_zero] using ha
              | succ t' =>
                have := ihc (j0 + 1) hcs t' (by simpa using ht) (by omega)
                simpa [getD_cons_succ] using this
            · simp only [hji, ↓reduceIte] at hcs
              cases t with
              | zero => omega
              | succ t' =>
                have := ihc (j0 + 1) hcs t' (by simpa using ht) (by omega)
                simpa [getD_cons_succ] using this
        intro k hk j hj hlt
        cases k with
        | zero =>
          simpa [getD_cons_zero] using hgoCols 0 r hcols j (by simpa [getD_cons_zero] using hj) (by omega)
        | succ k' =>
          have := ih (i0 + 1) hr k' (by simpa using hk) j (by simpa [getD_cons_succ] using hj) (by omega)
          simpa [getD_cons_succ] using this
  have hUlen := (hasShape_iff.mp hSh').1
  refine ⟨hSh', fun i j hij => ?_⟩
  have hcell := hgoRows 0 U h i.1 (by omega) j.1
    (by have := (hasShape_iff.mp hSh').2 i.1 i.2; omega) (by simpa using hij)
  simp only [matOfList, of_apply, hcell, Int.cast_zero, zero_div]

lemma diagProdInt_eq {n : ℕ} {U : List (List Int)} (hU : hasShape n n U = true) :
    (diagProdInt U : ℝ) = ∏ i : Fin n, ((U.getD i.1 []).getD i.1 0 : ℝ) := by
  have hgo : ∀ (i0 : ℕ) (rows : List (List Int)) (acc : Int),
      (diagProdInt.go i0 rows acc : ℝ) =
        (acc : ℝ) * ∏ k : Fin rows.length, ((rows.getD k.1 []).getD (i0 + k.1) 0 : ℝ) := by
    intro i0 rows
    induction rows generalizing i0 with
    | nil => intro acc; simp [diagProdInt.go]
    | cons r rs ih =>
      intro acc
      rw [diagProdInt.go, ih (i0 + 1) (acc * r.getD i0 0), List.length_cons, Fin.prod_univ_succ]
      simp only [Int.cast_mul, Fin.val_zero, Nat.add_zero, getD_cons_zero,
        Fin.val_succ, getD_cons_succ, Nat.add_assoc, Nat.add_comm 1]
      ring
  have hUlen := (hasShape_iff.mp hU).1
  rw [diagProdInt, hgo 0 U 1]
  simp only [Int.cast_one, one_mul, Nat.zero_add]
  refine Finset.prod_bij (fun (k : Fin U.length) _ => (⟨k.1, hUlen ▸ k.2⟩ : Fin n))
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun b _ => ⟨⟨b.1, hUlen.symm ▸ b.2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

lemma det_of_isUpperTri {n SU : ℕ} {U : List (List Int)} (h : isUpperTri n U = true) :
    (matOfList n n SU U).det = (diagProdInt U : ℝ) / ((SU : ℝ) ^ n) := by
  obtain ⟨hSh, htri⟩ := isUpperTri_spec (SU := SU) h
  rw [Matrix.det_of_upperTriangular htri]
  simp only [matOfList, of_apply, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [diagProdInt_eq hSh]

/-- If `M = 1 - E` over `ℝ` with `‖E‖_∞ ≤ ρ < 1`, then `(1 - ρ)^n ≤ M.det ≤ (1 + ρ)^n`. -/
lemma det_one_sub_bounds {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (hE : ∀ i : Fin n, ∑ j : Fin n, |E i j| ≤ ρ) :
    (1 - ρ) ^ n ≤ (1 - E).det ∧ (1 - E).det ≤ (1 + ρ) ^ n := by
  -- 1. Positivity of det (1 - E) via IVT on f(t) = det (1 - t • E)
  have hpos : 0 < (1 - E).det := by
    let f : ℝ → ℝ := fun t => (1 - t • E).det
    have hcont : ContinuousOn f (Set.Icc 0 1) := by
      have hfun : Continuous fun t : ℝ => (1 - t • E) :=
        continuous_const.sub (continuous_id.smul continuous_const)
      exact hfun.matrix_det.continuousOn
    have hf0 : f 0 = 1 := by simp [f]
    have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 0 := by
      intro t ⟨ht0, ht1⟩
      apply det_one_sub_ne_zero (ρ := ρ) hρ
      intro i
      calc ∑ j : Fin n, |(t • E) i j|
          = ∑ j : Fin n, |t| * |E i j| := by simp [abs_mul]
        _ = t * ∑ j : Fin n, |E i j| := by rw [abs_of_nonneg ht0, ← Finset.mul_sum]
        _ ≤ 1 * ρ := mul_le_mul ht1 (hE i) (Finset.sum_nonneg fun _ _ => abs_nonneg _) zero_le_one
        _ = ρ := one_mul ρ
    by_contra hle
    push_neg at hle
    have hf1 : f 1 = (1 - E).det := by simp [f]
    have hlt : f 1 < 0 := lt_of_le_of_ne (hf1 ▸ hle) (hne 1 ⟨zero_le_one, le_rfl⟩)
    have h0mem : (0 : ℝ) ∈ Set.Icc (f 1) (f 0) := ⟨le_of_lt hlt, by linarith⟩
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' zero_le_one hcont h0mem
    exact hne t ht hft
  -- 2. Bound |det (1 - E)| via complex eigenvalues (roots of charpoly over ℂ)
  let MC : Matrix (Fin n) (Fin n) ℂ := (1 - E).map Complex.ofReal
  have hdetC : (MC.det : ℂ) = ((1 - E).det : ℂ) := (RingHom.map_det Complex.ofRealHom (1 - E)).symm
  have hprod : MC.det = MC.charpoly.roots.prod := Matrix.det_eq_prod_roots_charpoly_of_splits
    (IsAlgClosed.splits _)
  have hcard : MC.charpoly.roots.card = n := by
    rw [Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _), Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  have hrootBound : ∀ μ ∈ MC.charpoly.roots, 1 - ρ ≤ ‖μ‖ ∧ ‖μ‖ ≤ 1 + ρ := by
    intro μ hμ
    have hrt : Polynomial.IsRoot MC.charpoly μ := (Polynomial.mem_roots (Matrix.charpoly_monic MC).ne_zero).mp hμ
    have hdet0 : (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - MC).det = 0 := by
      have hev : (MC.charmatrix.map (Polynomial.evalRingHom μ)).det = 0 := by
        change ((RingHom.mapMatrix (Polynomial.evalRingHom μ)) MC.charmatrix).det = 0
        rw [← RingHom.map_det]
        exact hrt
      have hmat : MC.charmatrix.map (Polynomial.evalRingHom μ) = μ • (1 : Matrix (Fin n) (Fin n) ℂ) - MC := by
        ext r c
        by_cases hrc : r = c
        · subst hrc; simp [Matrix.charmatrix_apply]
        · simp [Matrix.charmatrix_apply, hrc]
      rwa [← hmat]
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hex : ∃ i : Fin n, v i ≠ 0 := by
      by_contra hall; push_neg at hall; exact hv_ne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    obtain ⟨i, -, himax⟩ := Finset.exists_max_image Finset.univ (fun k => ‖v k‖) ⟨i₀, Finset.mem_univ _⟩
    have hvpos : 0 < ‖v i‖ := lt_of_lt_of_le (norm_pos_iff.mpr hi₀) (himax i₀ (Finset.mem_univ _))
    have hrow : (μ - 1) * v i = - ∑ j : Fin n, (E i j : ℂ) * v j := by
      have := congrFun hv0 i
      simp only [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, sub_eq_zero] at this
      have hsum : (MC *ᵥ v) i = v i - ∑ j : Fin n, (E i j : ℂ) * v j := by
        simp only [mulVec, dotProduct, MC, map_apply, sub_apply, one_apply, Complex.ofReal_sub,
          sub_mul, Finset.sum_sub_distrib]
        have hsplit : ∑ j : Fin n, (((1 - E) i j : ℝ) : ℂ) * v j =
            (∑ j : Fin n, ((if i = j then (1 : ℝ) else 0) : ℂ) * v j) - ∑ j : Fin n, (E i j : ℂ) * v j := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Matrix.sub_apply, Matrix.one_apply, Complex.ofReal_sub, sub_mul]
          by_cases hij : i = j <;> simp [hij]
        have h1 : ∑ j : Fin n, ((if i = j then (1 : ℝ) else 0) : ℂ) * v j = v i := by
          trans ∑ j : Fin n, if i = j then v j else 0
          · refine Finset.sum_congr rfl fun j _ => by by_cases hij : i = j <;> simp [hij]
          · simp
        rw [hsplit, h1]
      rw [hsum] at this
      linear_combination this
    have hdist : ‖μ - 1‖ ≤ ρ := by
      have h1 : ‖μ - 1‖ * ‖v i‖ ≤ ρ * ‖v i‖ := by
        calc ‖μ - 1‖ * ‖v i‖
            = ‖(μ - 1) * v i‖ := (norm_mul _ _).symm
          _ = ‖- ∑ j : Fin n, (E i j : ℂ) * v j‖ := by rw [hrow]
          _ = ‖∑ j : Fin n, (E i j : ℂ) * v j‖ := norm_neg _
          _ ≤ ∑ j : Fin n, ‖(E i j : ℂ) * v j‖ := norm_sum_le _ _
          _ = ∑ j : Fin n, |E i j| * ‖v j‖ := by simp [norm_mul, Complex.norm_real]
          _ ≤ ∑ j : Fin n, |E i j| * ‖v i‖ :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (himax j (Finset.mem_univ _)) (abs_nonneg _)
          _ = (∑ j : Fin n, |E i j|) * ‖v i‖ := by rw [Finset.sum_mul]
          _ ≤ ρ * ‖v i‖ := mul_le_mul_of_nonneg_right (hE i) (le_of_lt hvpos)
      exact le_of_mul_le_mul_right h1 hvpos
    constructor
    · have := norm_sub_norm_le (1 : ℂ) μ
      rw [norm_one, norm_sub_rev] at this
      linarith
    · have := norm_add_le (1 : ℂ) (μ - 1)
      simp only [add_sub_cancel, norm_one] at this
      linarith
  have hnormDet : ‖MC.det‖ = (1 - E).det := by
    rw [hdetC, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  have hnormProd : ∀ s : Multiset ℂ, ‖s.prod‖ = (s.map norm).prod := by
    intro s; induction s using Multiset.induction with
    | empty => simp
    | cons a t ih => simp [norm_mul, ih]
  rw [← hnormDet, hprod, hnormProd]
  have hloAux : ∀ (s : Multiset ℂ), (∀ μ ∈ s, 1 - ρ ≤ ‖μ‖) → (1 - ρ) ^ s.card ≤ (s.map norm).prod := by
    intro s; induction s using Multiset.induction with
    | empty => intro _; simp
    | cons a t ih =>
      intro hs
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
      exact mul_le_mul (hs a (Multiset.mem_cons_self a t))
        (ih fun μ hμ => hs μ (Multiset.mem_cons_of_mem hμ))
        (pow_nonneg (by linarith) _) (norm_nonneg _)
  have hhiAux : ∀ (s : Multiset ℂ), (∀ μ ∈ s, ‖μ‖ ≤ 1 + ρ) → (s.map norm).prod ≤ (1 + ρ) ^ s.card := by
    intro s; induction s using Multiset.induction with
    | empty => intro _; simp
    | cons a t ih =>
      intro hs
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
      exact mul_le_mul (hs a (Multiset.mem_cons_self a t))
        (ih fun μ hμ => hs μ (Multiset.mem_cons_of_mem hμ))
        (Multiset.prod_nonneg fun x hx => by obtain ⟨μ, _, rfl⟩ := Multiset.mem_map.mp hx; exact norm_nonneg _)
        (by linarith)
  have hlo := hloAux MC.charpoly.roots (fun μ hμ => (hrootBound μ hμ).1)
  have hhi := hhiAux MC.charpoly.roots (fun μ hμ => (hrootBound μ hμ).2)
  rw [hcard] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- **Determinant bounds soundness**: if `detIntCheck` passes, then `det A ≠ 0` and
    `(1 - ρ)^n ≤ (diagProdInt Uinv / SU^n) * det A ≤ (1 + ρ)^n` where `ρ = rhoNum / (SU * SL * SA)`. -/
theorem detIntCheck_sound {n SA SL SU rhoNum : ℕ} {A AT Linv Uinv : List (List Int)}
    (h : detIntCheck n SA SL SU A AT Linv Uinv rhoNum = true) :
    let ρ : ℝ := (rhoNum : ℝ) / ((SU * SL * SA : ℕ) : ℝ)
    let uDet : ℝ := (diagProdInt Uinv : ℝ) / ((SU : ℝ) ^ n)
    (1 - ρ) ^ n ≤ uDet * (matOfList n n SA A).det ∧
    uDet * (matOfList n n SA A).det ≤ (1 + ρ) ^ n := by
  simp only [detIntCheck, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hSA, hSL⟩, hSU⟩, hTr⟩, hLinv⟩, hUinv⟩, _⟩, ⟨hRhoLt, hNormLe⟩⟩
  obtain ⟨hA, hAT, hATget⟩ := isTranspose_spec hTr
  obtain ⟨hLsh, _, _⟩ := isUnitLowerScaled_spec hSL hLinv
  obtain ⟨hUsh, _⟩ := isUpperTri_spec (SU := SU) hUinv
  set W := mulMatT Linv AT
  set WT := transposeGo n W
  have hWsh : hasShape n n W = true := mulMatT_hasShape hLsh hAT
  have hWTsh : hasShape n n WT = true := by
    rw [hasShape_iff]
    refine ⟨transposeGo_length n W, fun j hj => ?_⟩
    -- Prove every row of transposeGo n W has length n
    have hrowLen : ∀ (k : ℕ) (rs : List (List Int)) (t : ℕ), t < k →
        ((transposeGo k rs).getD t []).length = rs.length := by
      intro k
      induction k with
      | zero => intro _ _ ht; omega
      | succ k ih =>
        intro rs t ht
        cases t with
        | zero => simp [transposeGo, getD_cons_zero]
        | succ t' =>
          rw [transposeGo, getD_cons_succ, ih _ t' (by omega), List.length_map]
    rw [hrowLen n W j hj, (hasShape_iff.mp hWsh).1]
  have hTrW : isTranspose n n W WT = true := by
    simp [isTranspose, hWsh, hWTsh, WT]
  have hInv : invIntCheck n (SL * SA) SU W WT Uinv rhoNum = true := by
    simp only [invIntCheck, Bool.and_eq_true, decide_eq_true_eq]
    have hS : SU * (SL * SA) = SU * SL * SA := by ring
    exact ⟨⟨⟨⟨⟨Nat.mul_pos hSL hSA, hSU⟩, hTrW⟩, hUsh⟩, hS ▸ hRhoLt⟩, by
      convert hNormLe using 2; push_cast; ring⟩
  obtain ⟨_, _, _, _, hρ, hE⟩ := invIntCheck_rowSum hInv
  have hS : SU * (SL * SA) = SU * SL * SA := by ring
  have hρ0 : (0 : ℝ) ≤ (rhoNum : ℝ) / ((SU * (SL * SA) : ℕ) : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hB := det_one_sub_bounds hρ0 hρ hE
  have hWreal : matOfList n n (SL * SA) W = matOfList n n SL Linv * matOfList n n SA A := by
    have h1 := mulMatT_real hSL hSA hLsh hAT
    have hATreal : (matOfList n n SA AT)ᵀ = matOfList n n SA A := by
      ext i j; simp only [transpose_apply, matOfList, of_apply, hATget i j]
    rw [hATreal] at h1
    exact h1
  have hprodDet : (1 - (1 - matOfList n n SU Uinv * matOfList n n (SL * SA) W)).det =
      ((diagProdInt Uinv : ℝ) / ((SU : ℝ) ^ n)) * (matOfList n n SA A).det := by
    rw [sub_sub_cancel, hWreal, Matrix.det_mul, Matrix.det_mul,
      det_of_isUnitLowerScaled hSL hLinv, det_of_isUpperTri hUinv, one_mul]
  rw [hprodDet] at hB
  simpa [hS] using hB

/-! ### 3. Soundness of `posDefGershIntCheck`, `posDefCongrIntCheck`, `symEigIntCheck` -/

/-- A real symmetric strictly diagonally dominant matrix with positive diagonal is positive definite. -/
lemma posDef_of_strictDiagDom {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hsym : Mᵀ = M) (hdom : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, |M i j| < M i i) :
    M.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by simpa [Matrix.IsHermitian] using hsym, fun x hx => ?_⟩
  have hquad : star x ⬝ᵥ (M *ᵥ x) =
      ∑ i : Fin n, M i i * x i ^ 2 +
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, M i j * x i * x j := by
    simp only [star_trivial, dotProduct, mulVec, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ => by ring
  have hoff : -(∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, |M i j|) * x i ^ 2) ≤
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, M i j * x i * x j := by
    have hstep : ∀ i : Fin n, ∀ j ∈ Finset.univ.erase i,
        -(|M i j| * (x i ^ 2 + x j ^ 2) / 2) ≤ M i j * x i * x j := by
      intro i j _
      have h1 : |M i j * x i * x j| ≤ |M i j| * (x i ^ 2 + x j ^ 2) / 2 := by
        rw [abs_mul, abs_mul]
        have hsq : 2 * (|x i| * |x j|) ≤ x i ^ 2 + x j ^ 2 := by
          have : 0 ≤ (|x i| - |x j|) ^ 2 := sq_nonneg _
          nlinarith [sq_abs (x i), sq_abs (x j)]
        nlinarith [abs_nonneg (M i j)]
      linarith [neg_abs_le (M i j * x i * x j)]
    have hsum1 : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, -(|M i j| * (x i ^ 2 + x j ^ 2) / 2) ≤
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, M i j * x i * x j :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => hstep i j hj
    have hsymSum : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |M i j| * x j ^ 2 =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |M i j| * x i ^ 2 := by
      have hrewrite : ∀ f : Fin n → Fin n → ℝ,
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, f i j =
          ∑ i : Fin n, ∑ j : Fin n, if j = i then 0 else f i j := by
        intro f; refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
      rw [hrewrite, hrewrite, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        have hm : M j i = M i j := by
          have := congrFun (congrFun hsym i) j
          simpa using this
        simp [hij, hji, hm]
    have hcomb : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, -(|M i j| * (x i ^ 2 + x j ^ 2) / 2) =
        -(∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, |M i j|) * x i ^ 2) := by
      have h1 : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, -(|M i j| * (x i ^ 2 + x j ^ 2) / 2) =
          -((∑ j ∈ Finset.univ.erase i, |M i j| * x i ^ 2) / 2) -
          (∑ j ∈ Finset.univ.erase i, |M i j| * x j ^ 2) / 2 := by
        intro i
        rw [← neg_div, ← Finset.sum_neg_distrib, ← sub_div, ← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp only [h1, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_neg_distrib, hsymSum]
      simp only [← Finset.sum_mul]
      ring
    linarith
  have hge : ∑ i : Fin n, (M i i - ∑ j ∈ Finset.univ.erase i, |M i j|) * x i ^ 2 ≤
      star x ⬝ᵥ (M *ᵥ x) := by
    rw [hquad]
    have : ∑ i : Fin n, (M i i - ∑ j ∈ Finset.univ.erase i, |M i j|) * x i ^ 2 =
        (∑ i : Fin n, M i i * x i ^ 2) - ∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, |M i j|) * x i ^ 2 := by
      simp only [sub_mul, Finset.sum_sub_distrib]
    linarith
  have hpos : 0 < ∑ i : Fin n, (M i i - ∑ j ∈ Finset.univ.erase i, |M i j|) * x i ^ 2 := by
    have hex : ∃ i : Fin n, x i ≠ 0 := by
      by_contra hall; push_neg at hall; exact hx (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.sum_pos' (fun i _ => mul_nonneg (by linarith [hdom i]) (sq_nonneg _))
      ⟨i₀, Finset.mem_univ _, mul_pos (by linarith [hdom i₀]) (sq_pos_of_ne_zero hi₀)⟩
  linarith


lemma sum_erase_eq_sum_ite {n m : ℕ} (hm : m = n) (i : Fin n) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.univ.erase i, f j.1 = ∑ t : Fin m, if t.1 = i.1 then 0 else f t.1 := by
  subst hm
  symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun j hj => by
    have hne : j.1 ≠ i.1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
    simp [hne]

lemma sum_fin_eq_of_eq {n m : ℕ} (hm : m = n) (f : ℕ → ℝ) :
    ∑ j : Fin n, f j.1 = ∑ t : Fin m, f t.1 := by
  subst hm; rfl

lemma isStrictlyDiagDomPos_goCols (i : ℕ) :
    ∀ (j0 : ℕ) (cs : List Int) (diag : Int) (off : ℕ),
      isStrictlyDiagDomPos.goRows.goCols i j0 diag off cs = true →
      (if j0 ≤ i ∧ i < j0 + cs.length then (cs.getD (i - j0) 0 : ℝ) else (diag : ℝ)) >
      (off : ℝ) + ∑ t : Fin cs.length, if j0 + t.1 = i then 0 else |(cs.getD t.1 0 : ℝ)|
  | j0, [], dVal, off, h => by
    simp only [isStrictlyDiagDomPos.goRows.goCols, decide_eq_true_eq] at h
    simp only [List.length_nil, Nat.add_zero, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    have hnot : ¬ (j0 ≤ i ∧ i < j0) := by omega
    simp only [hnot, ↓reduceIte]
    exact_mod_cast h
  | j0, a :: as, dVal, off, h => by
    unfold isStrictlyDiagDomPos.goRows.goCols at h
    by_cases hji : j0 = i
    · subst hji
      simp only [beq_self_eq_true, ↓reduceIte] at h
      have ih := isStrictlyDiagDomPos_goCols j0 (j0 + 1) as a off h
      have hnot : ¬ (j0 + 1 ≤ j0 ∧ j0 < j0 + 1 + as.length) := by omega
      simp only [hnot, ↓reduceIte] at ih
      have hcond : j0 ≤ j0 ∧ j0 < j0 + (a :: as).length := by simp
      simp only [hcond, ↓reduceIte, Nat.sub_self, getD_cons_zero]
      rw [List.length_cons, Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.add_zero, ↓reduceIte, zero_add, Fin.val_succ, getD_cons_succ]
      have hsum : ∑ x : Fin as.length, (if j0 + (x.1 + 1) = j0 then (0 : ℝ) else |(as.getD x.1 0 : ℝ)|) =
          ∑ x : Fin as.length, (if j0 + 1 + x.1 = j0 then (0 : ℝ) else |(as.getD x.1 0 : ℝ)|) :=
        Finset.sum_congr rfl fun x _ => by simp [Nat.add_assoc, Nat.add_comm 1]
      rw [hsum]; exact ih
    · have hb : (j0 == i) = false := beq_false_of_ne hji
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      have ih := isStrictlyDiagDomPos_goCols i (j0 + 1) as dVal (off + a.natAbs) h
      have hsum : ∑ t : Fin (a :: as).length, (if j0 + t.1 = i then (0 : ℝ) else |((a :: as).getD t.1 0 : ℝ)|) =
          |(a : ℝ)| + ∑ x : Fin as.length, (if j0 + 1 + x.1 = i then (0 : ℝ) else |(as.getD x.1 0 : ℝ)|) := by
        rw [List.length_cons, Fin.sum_univ_succ]
        simp only [Fin.val_zero, Nat.add_zero, hji, ↓reduceIte, getD_cons_zero, Fin.val_succ, getD_cons_succ]
        congr 1; refine Finset.sum_congr rfl fun x _ => by simp [Nat.add_assoc, Nat.add_comm 1]
      rw [hsum]
      simp only [Nat.cast_add, natAbs_cast_real] at ih
      have hiff : (j0 ≤ i ∧ i < j0 + (a :: as).length) ↔ (j0 + 1 ≤ i ∧ i < j0 + 1 + as.length) := by
        simp only [List.length_cons]; omega
      by_cases hc : j0 + 1 ≤ i ∧ i < j0 + 1 + as.length
      · have hc' : j0 ≤ i ∧ i < j0 + (a :: as).length := hiff.mpr hc
        simp only [hc, hc', ↓reduceIte] at ih ⊢
        have hsub : i - j0 = (i - (j0 + 1)) + 1 := by omega
        rw [hsub, getD_cons_succ]; linarith
      · have hc' : ¬ (j0 ≤ i ∧ i < j0 + (a :: as).length) := fun hx => hc (hiff.mp hx)
        simp only [hc, hc', ↓reduceIte] at ih ⊢; linarith

lemma isStrictlyDiagDomPos_spec {n S : ℕ} (hS : 0 < S) {M : List (List Int)}
    (h : isStrictlyDiagDomPos n M = true) :
    hasShape n n M = true ∧
    ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, |matOfList n n S M i j| < matOfList n n S M i i := by
  unfold isStrictlyDiagDomPos at h
  split_ifs at h with hSh
  have hSh' : hasShape n n M = true := by
    cases hs : hasShape n n M
    · exfalso; exact hSh (by simp [hs])
    · rfl
  have hgoRows : ∀ (i0 : ℕ) (rows : List (List Int)),
      isStrictlyDiagDomPos.goRows i0 rows = true →
      ∀ (k : ℕ) (_ : k < rows.length),
        isStrictlyDiagDomPos.goRows.goCols (i0 + k) 0 0 0 (rows.getD k []) = true := by
    intro i0 rows
    induction rows generalizing i0 with
    | nil => intro _ k hk; simp at hk
    | cons r rs ih =>
      intro hr k hk
      unfold isStrictlyDiagDomPos.goRows at hr
      split_ifs at hr with hcols
      · cases k with
        | zero => simpa [getD_cons_zero] using hcols
        | succ k' =>
          have := ih (i0 + 1) hr k' (by simpa using hk)
          simpa [getD_cons_succ, Nat.add_assoc, Nat.add_comm 1 k'] using this
  refine ⟨hSh', fun i => ?_⟩
  have hMlen := (hasShape_iff.mp hSh').1
  have hRlen := (hasShape_iff.mp hSh').2 i.1 i.2
  have hcol := hgoRows 0 M h i.1 (hMlen.symm ▸ i.2)
  simp only [Nat.zero_add] at hcol
  have hgt := isStrictlyDiagDomPos_goCols i.1 0 (M.getD i.1 []) 0 0 hcol
  have hiLt : i.1 < (M.getD i.1 []).length := by omega
  simp only [Nat.zero_add, Nat.zero_le, true_and, hiLt, ↓reduceIte, Nat.sub_zero, Nat.cast_zero, zero_add] at hgt
  have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hsum : ∑ j ∈ Finset.univ.erase i, |matOfList n n S M i j| =
      (∑ t : Fin (M.getD i.1 []).length,
        if t.1 = i.1 then 0 else |((M.getD i.1 []).getD t.1 0 : ℝ)|) / (S : ℝ) := by
    rw [← sum_erase_eq_sum_ite hRlen i (fun j => |((M.getD i.1 []).getD j 0 : ℝ)|), Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => by simp [matOfList, abs_div, abs_of_pos hSpos]
  rw [hsum]
  simp only [matOfList, of_apply]
  exact div_lt_div_of_pos_right hgt hSpos

/-- **Gershgorin positive-definiteness soundness** (`O(n²)`). -/
theorem posDefGershIntCheck_sound {n SA : ℕ} (hSA : 0 < SA) {A : List (List Int)}
    (h : posDefGershIntCheck n A = true) :
    (matOfList n n SA A).PosDef := by
  simp only [posDefGershIntCheck, Bool.and_eq_true] at h
  exact posDef_of_strictDiagDom (matOfList_transpose_of_isSymMat h.1)
    (isStrictlyDiagDomPos_spec hSA h.2).2

/-- **Congruence LDLᵀ positive-definiteness soundness** (`O(n³)`). -/
theorem posDefCongrIntCheck_sound {n SA SR : ℕ} (hSA : 0 < SA) {A R : List (List Int)}
    (h : posDefCongrIntCheck n SR A R = true) :
    (matOfList n n SA A).PosDef := by
  simp only [posDefCongrIntCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hSR, hSym⟩, hRLower⟩, hDom⟩
  have hAsh : hasShape n n A = true := (isSymMat_spec hSym).1
  obtain ⟨hRsh, _, _⟩ := isUnitLowerScaled_spec hSR hRLower
  have hRAsh : hasShape n n (mulMatT R A) = true := mulMatT_hasShape hRsh hAsh
  have hMreal : matOfList n n (SR * SA * SR) (mulMatT (mulMatT R A) R) =
      matOfList n n SR R * matOfList n n SA A * (matOfList n n SR R)ᵀ := by
    rw [mulMatT_real (Nat.mul_pos hSR hSA) hSR hRAsh hRsh,
      mulMatT_real hSR hSA hRsh hAsh, matOfList_transpose_of_isSymMat hSym]
  have hMsym : (matOfList n n (SR * SA * SR) (mulMatT (mulMatT R A) R))ᵀ =
      matOfList n n (SR * SA * SR) (mulMatT (mulMatT R A) R) := by
    rw [hMreal, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      matOfList_transpose_of_isSymMat hSym, Matrix.mul_assoc]
  have hMPD : (matOfList n n SR R * matOfList n n SA A * (matOfList n n SR R)ᵀ).PosDef := by
    rw [← hMreal]
    exact posDef_of_strictDiagDom hMsym (isStrictlyDiagDomPos_spec (Nat.mul_pos (Nat.mul_pos hSR hSA) hSR) hDom).2
  have hRdet : (matOfList n n SR R).det ≠ 0 := by
    rw [det_of_isUnitLowerScaled hSR hRLower]; exact one_ne_zero
  have hRTdet : (matOfList n n SR R)ᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨by simpa [Matrix.IsHermitian] using matOfList_transpose_of_isSymMat hSym, fun x hx => ?_⟩
  let RM := matOfList n n SR R
  let AM := matOfList n n SA A
  let y : Fin n → ℝ := RMᵀ⁻¹ *ᵥ x
  have hRTy : RMᵀ *ᵥ y = x := by
    simp only [y, mulVec_mulVec, Matrix.mul_nonsing_inv RMᵀ (isUnit_iff_ne_zero.mpr hRTdet), one_mulVec]
  have hy_ne : y ≠ 0 := by
    intro hy0; apply hx; rw [← hRTy, hy0, mulVec_zero]
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hMPD).2 hy_ne
  have heq : star x ⬝ᵥ (AM *ᵥ x) = star y ⬝ᵥ ((RM * AM * RMᵀ) *ᵥ y) := by
    rw [← hRTy]
    simp only [star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    calc (RMᵀ *ᵥ y) ⬝ᵥ (AM *ᵥ (RMᵀ *ᵥ y))
        = (y ᵥ* RM) ⬝ᵥ (AM *ᵥ (RMᵀ *ᵥ y)) := by rw [Matrix.mulVec_transpose]
      _ = y ⬝ᵥ (RM *ᵥ (AM *ᵥ (RMᵀ *ᵥ y))) := by rw [← Matrix.dotProduct_mulVec]
  rw [heq]; exact hpos

/-! ### Soundness of `symEigIntCheck` -/

lemma symEigIntCheck_goCols (SA SLam i : ℕ) (lam : Int) :
    ∀ (j0 : ℕ) (gs ms : List Int) (gDiag : Int) (gOff resSum radDen rNum : ℕ),
      gs.length = ms.length →
      symEigIntCheck.goRows.goCols SA SLam radDen (SA : Int) (SLam : Int) i lam rNum j0 gDiag gOff resSum gs ms = true →
      let gD : ℝ := if j0 ≤ i ∧ i < j0 + gs.length then (gs.getD (i - j0) 0 : ℝ) else (gDiag : ℝ)
      let gO : ℝ := (gOff : ℝ) + ∑ t : Fin gs.length, if j0 + t.1 = i then 0 else |(gs.getD t.1 0 : ℝ)|
      let rS : ℝ := (resSum : ℝ) + ∑ t : Fin gs.length,
        |(SLam : ℝ) * (ms.getD t.1 0 : ℝ) - (SA : ℝ) * (lam : ℝ) * (gs.getD t.1 0 : ℝ)|
      gO < gD ∧ rS * (radDen : ℝ) ≤ (rNum : ℝ) * ((SLam : ℝ) * (SA : ℝ) * (gD - gO))
  | j0, [], [], gDiag, gOff, resSum, radDen, rNum, _, h => by
    unfold symEigIntCheck.goRows.goCols at h
    split_ifs at h with hle
    simp only [decide_eq_true_eq, not_le] at h hle
    have hnot : ¬ (j0 ≤ i ∧ i < j0) := by omega
    simp only [List.length_nil, Nat.add_zero, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rw [if_neg hnot]
    have hlt : (gOff : ℝ) < (gDiag : ℝ) := by exact_mod_cast hle
    refine ⟨hlt, ?_⟩
    have hsub : ((gDiag - (gOff : Int)).toNat : ℝ) = (gDiag : ℝ) - (gOff : ℝ) := by
      have hpos : 0 ≤ gDiag - (gOff : Int) := by omega
      have := Int.toNat_of_nonneg hpos
      exact_mod_cast congrArg (Int.cast (R := ℝ)) this
    have hR : ((resSum * radDen : ℕ) : ℝ) ≤ ((rNum * (SLam * SA * (gDiag - (gOff : Int)).toNat) : ℕ) : ℝ) :=
      Nat.cast_le.mpr h
    push_cast [hsub] at hR
    linarith
  | j0, g :: gs, m :: ms, gDiag, gOff, resSum, radDen, rNum, hlen, h => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    unfold symEigIntCheck.goRows.goCols at h
    set r := ((SLam : Int) * m - (SA : Int) * lam * g).natAbs
    have hrR : (r : ℝ) = |(SLam : ℝ) * (m : ℝ) - (SA : ℝ) * (lam : ℝ) * (g : ℝ)| := by
      simp only [r, natAbs_cast_real, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    by_cases hji : j0 = i
    · subst hji
      simp only [beq_self_eq_true, ↓reduceIte] at h
      obtain ⟨h1, h2⟩ := symEigIntCheck_goCols SA SLam j0 lam (j0 + 1) gs ms g gOff (resSum + r) radDen rNum hlen h
      have hnot : ¬ (j0 + 1 ≤ j0 ∧ j0 < j0 + 1 + gs.length) := by omega
      have hcond : j0 ≤ j0 ∧ j0 < j0 + (g :: gs).length := by simp
      simp only [hnot, ↓reduceIte] at h1 h2
      simp only [hcond, ↓reduceIte, Nat.sub_self, getD_cons_zero]
      have hsumO : ∑ t : Fin (g :: gs).length, (if j0 + t.1 = j0 then (0 : ℝ) else |((g :: gs).getD t.1 0 : ℝ)|) =
          ∑ t : Fin gs.length, (if j0 + 1 + t.1 = j0 then (0 : ℝ) else |(gs.getD t.1 0 : ℝ)|) := by
        rw [List.length_cons, Fin.sum_univ_succ]
        simp only [Fin.val_zero, Nat.add_zero, ↓reduceIte, zero_add, Fin.val_succ, getD_cons_succ]
        refine Finset.sum_congr rfl fun t _ => by simp [Nat.add_assoc, Nat.add_comm 1]
      have hsumR : ∑ t : Fin (g :: gs).length,
            |(SLam : ℝ) * ((m :: ms).getD t.1 0 : ℝ) - (SA : ℝ) * (lam : ℝ) * ((g :: gs).getD t.1 0 : ℝ)| =
          (r : ℝ) + ∑ t : Fin gs.length,
            |(SLam : ℝ) * (ms.getD t.1 0 : ℝ) - (SA : ℝ) * (lam : ℝ) * (gs.getD t.1 0 : ℝ)| := by
        rw [List.length_cons, Fin.sum_univ_succ]
        simp only [Fin.val_zero, getD_cons_zero, Fin.val_succ, getD_cons_succ, hrR]
      rw [hsumO, hsumR]
      simp only [Nat.cast_add] at h2
      have h2' : ((resSum : ℝ) + ((r : ℝ) + ∑ t : Fin gs.length,
            |(SLam : ℝ) * (ms.getD t.1 0 : ℝ) - (SA : ℝ) * (lam : ℝ) * (gs.getD t.1 0 : ℝ)|)) * (radDen : ℝ) ≤
          (rNum : ℝ) * ((SLam : ℝ) * (SA : ℝ) * ((g : ℝ) - ((gOff : ℝ) +
            ∑ t : Fin gs.length, if j0 + 1 + t.1 = j0 then (0 : ℝ) else |(gs.getD t.1 0 : ℝ)|))) := by
        linarith
      exact ⟨h1, h2'⟩
    · have hb : (j0 == i) = false := beq_false_of_ne hji
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨h1, h2⟩ := symEigIntCheck_goCols SA SLam i lam (j0 + 1) gs ms gDiag (gOff + g.natAbs) (resSum + r) radDen rNum hlen h
      have hiff : (j0 ≤ i ∧ i < j0 + (g :: gs).length) ↔ (j0 + 1 ≤ i ∧ i < j0 + 1 + gs.length) := by
        simp only [List.length_cons]; omega
      have hsumO : ∑ t : Fin (g :: gs).length, (if j0 + t.1 = i then (0 : ℝ) else |((g :: gs).getD t.1 0 : ℝ)|) =
          |(g : ℝ)| + ∑ t : Fin gs.length, (if j0 + 1 + t.1 = i then (0 : ℝ) else |(gs.getD t.1 0 : ℝ)|) := by
        rw [List.length_cons, Fin.sum_univ_succ]
        simp only [Fin.val_zero, Nat.add_zero, hji, ↓reduceIte, getD_cons_zero, Fin.val_succ, getD_cons_succ]
        congr 1; refine Finset.sum_congr rfl fun t _ => by simp [Nat.add_assoc, Nat.add_comm 1]
      have hsumR : ∑ t : Fin (g :: gs).length,
            |(SLam : ℝ) * ((m :: ms).getD t.1 0 : ℝ) - (SA : ℝ) * (lam : ℝ) * ((g :: gs).getD t.1 0 : ℝ)| =
          (r : ℝ) + ∑ t : Fin gs.length,
            |(SLam : ℝ) * (ms.getD t.1 0 : ℝ) - (SA : ℝ) * (lam : ℝ) * (gs.getD t.1 0 : ℝ)| := by
        rw [List.length_cons, Fin.sum_univ_succ]
        simp only [Fin.val_zero, getD_cons_zero, Fin.val_succ, getD_cons_succ, hrR]
      rw [hsumO, hsumR]
      simp only [Nat.cast_add, natAbs_cast_real] at h1 h2
      by_cases hc : j0 + 1 ≤ i ∧ i < j0 + 1 + gs.length
      · have hc' : j0 ≤ i ∧ i < j0 + (g :: gs).length := hiff.mpr hc
        simp only [hc, hc', ↓reduceIte] at h1 h2 ⊢
        have hsub : i - j0 = (i - (j0 + 1)) + 1 := by omega
        rw [hsub, getD_cons_succ]
        exact ⟨by linarith, by linarith⟩
      · have hc' : ¬ (j0 ≤ i ∧ i < j0 + (g :: gs).length) := fun hx => hc (hiff.mp hx)
        simp only [hc, hc', ↓reduceIte] at h1 h2 ⊢
        exact ⟨by linarith, by linarith⟩
  | _, [], _ :: _, _, _, _, _, _, hlen, _ => by simp at hlen
  | _, _ :: _, [], _, _, _, _, _, hlen, _ => by simp at hlen

/-- **Symmetric eigenvalue enclosures soundness**: if `symEigIntCheck` passes, every real
    eigenvalue `μ` of `A/SA` satisfies `∃ i, |μ - lams[i]/SLam| ≤ radNums[i]/radDen`. -/
theorem symEigIntCheck_sound {n SA SQ SLam radDen : ℕ}
    {A QT : List (List Int)} {lams : List Int} {radNums : List ℕ}
    (h : symEigIntCheck n SA SQ SLam radDen A QT lams radNums = true)
    {μ : ℝ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' (matOfList n n SA A)) μ) :
    ∃ i : Fin n,
      |μ - (lams.getD i.1 0 : ℝ) / (SLam : ℝ)| ≤ (radNums.getD i.1 0 : ℝ) / (radDen : ℝ) := by
  simp only [symEigIntCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hSA, hSQ⟩, hSLam⟩, hRD⟩, hSym⟩, hQT⟩, hlLen⟩, hrLen⟩, hRows⟩
  have hAsh : hasShape n n A = true := (isSymMat_spec hSym).1
  set G := mulMatT QT QT
  set M := mulMatT (mulMatT QT A) QT
  have hGsh : hasShape n n G = true := mulMatT_hasShape hQT hQT
  have hQTAsh : hasShape n n (mulMatT QT A) = true := mulMatT_hasShape hQT hAsh
  have hMsh : hasShape n n M = true := mulMatT_hasShape hQTAsh hQT
  have hgoRows : ∀ (i0 : ℕ) (gs ms : List (List Int)) (ls : List Int) (rs : List ℕ),
      symEigIntCheck.goRows SA SLam radDen (SA : Int) (SLam : Int) i0 gs ms ls rs = true →
      ∀ (k : ℕ) (_ : k < gs.length) (_ : k < ms.length) (_ : k < ls.length) (_ : k < rs.length),
        symEigIntCheck.goRows.goCols SA SLam radDen (SA : Int) (SLam : Int) (i0 + k) (ls.getD k 0) (rs.getD k 0)
          0 0 0 0 (gs.getD k []) (ms.getD k []) = true := by
    intro i0 gs
    induction gs generalizing i0 with
    | nil => intro _ _ _ _ k hk; simp at hk
    | cons gRow gs' ih =>
      intro ms ls rs hr
      cases ms with
      | nil => contradiction
      | cons mRow ms' =>
        cases ls with
        | nil => contradiction
        | cons lam ls' =>
          cases rs with
          | nil => contradiction
          | cons rNum rs' =>
            unfold symEigIntCheck.goRows at hr
            split_ifs at hr with hc
            intro k hkg hkm hkl hkr
            cases k with
            | zero => simpa [getD_cons_zero] using hc
            | succ k' =>
              have := ih (i0 + 1) ms' ls' rs' hr k' (by simpa using hkg) (by simpa using hkm)
                (by simpa using hkl) (by simpa using hkr)
              simpa [getD_cons_succ, Nat.add_assoc, Nat.add_comm 1 k'] using this
  have hGreal : matOfList n n (SQ * SQ) G = (matOfList n n SQ QT) * (matOfList n n SQ QT)ᵀ :=
    mulMatT_real hSQ hSQ hQT hQT
  have hMreal : matOfList n n (SQ * SA * SQ) M =
      (matOfList n n SQ QT) * matOfList n n SA A * (matOfList n n SQ QT)ᵀ := by
    rw [mulMatT_real (Nat.mul_pos hSQ hSA) hSQ hQTAsh hQT,
      mulMatT_real hSQ hSA hQT hAsh, matOfList_transpose_of_isSymMat hSym]
  have hSQ2pos : (0 : ℝ) < ((SQ * SQ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hSQ hSQ)
  have hSApos : (0 : ℝ) < (SA : ℝ) := Nat.cast_pos.mpr hSA
  have hSLampos : (0 : ℝ) < (SLam : ℝ) := Nat.cast_pos.mpr hSLam
  have hRDpos : (0 : ℝ) < (radDen : ℝ) := Nat.cast_pos.mpr hRD
  have hRowData : ∀ i : Fin n,
      (∑ j ∈ Finset.univ.erase i, |((G.getD i.1 []).getD j.1 0 : ℝ)|) <
        ((G.getD i.1 []).getD i.1 0 : ℝ) ∧
      (∑ j : Fin n, |(SLam : ℝ) * ((M.getD i.1 []).getD j.1 0 : ℝ) -
        (SA : ℝ) * (lams.getD i.1 0 : ℝ) * ((G.getD i.1 []).getD j.1 0 : ℝ)|) * (radDen : ℝ) ≤
      (radNums.getD i.1 0 : ℝ) * ((SLam : ℝ) * (SA : ℝ) *
        (((G.getD i.1 []).getD i.1 0 : ℝ) -
          ∑ j ∈ Finset.univ.erase i, |((G.getD i.1 []).getD j.1 0 : ℝ)|)) := by
    intro i
    have hGlen := (hasShape_iff.mp hGsh).1
    have hMlen := (hasShape_iff.mp hMsh).1
    have hGrlen := (hasShape_iff.mp hGsh).2 i.1 i.2
    have hMrlen := (hasShape_iff.mp hMsh).2 i.1 i.2
    have hcol := hgoRows 0 G M lams radNums hRows i.1
      (hGlen.symm ▸ i.2) (hMlen.symm ▸ i.2) (hlLen.symm ▸ i.2) (hrLen.symm ▸ i.2)
    simp only [Nat.zero_add] at hcol
    obtain ⟨h1, h2⟩ := symEigIntCheck_goCols SA SLam i.1 (lams.getD i.1 0) 0
      (G.getD i.1 []) (M.getD i.1 []) 0 0 0 radDen (radNums.getD i.1 0) (by omega) hcol
    have hiLt : i.1 < (G.getD i.1 []).length := by omega
    simp only [Nat.zero_add, Nat.zero_le, true_and, hiLt, ↓reduceIte, Nat.sub_zero,
      Nat.cast_zero, zero_add] at h1 h2
    rw [sum_erase_eq_sum_ite hGrlen i (fun j => |((G.getD i.1 []).getD j 0 : ℝ)|)]
    rw [sum_fin_eq_of_eq hGrlen (fun j => |(SLam : ℝ) * ((M.getD i.1 []).getD j 0 : ℝ) -
      (SA : ℝ) * (lams.getD i.1 0 : ℝ) * ((G.getD i.1 []).getD j 0 : ℝ)|)]
    exact ⟨h1, h2⟩
  have hGdom : ∀ i : Fin n,
      ∑ j ∈ Finset.univ.erase i, ‖((matOfList n n SQ QT) * (matOfList n n SQ QT)ᵀ) i j‖ <
        ‖((matOfList n n SQ QT) * (matOfList n n SQ QT)ᵀ) i i‖ := by
    intro i
    rw [← hGreal]
    have h1 := (hRowData i).1
    have hdiag_pos : 0 < ((G.getD i.1 []).getD i.1 0 : ℝ) :=
      lt_of_le_of_lt (Finset.sum_nonneg fun _ _ => abs_nonneg _) h1
    simp only [Real.norm_eq_abs, matOfList, of_apply, abs_div, abs_of_pos hSQ2pos, abs_of_pos hdiag_pos]
    rw [← Finset.sum_div]
    exact div_lt_div_of_pos_right h1 hSQ2pos
  obtain ⟨i, hi⟩ := generalized_gershgorin (matOfList n n SA A) (matOfList n n SQ QT)ᵀ
    (matOfList n n SQ QT) (fun k => (lams.getD k.1 0 : ℝ) / (SLam : ℝ)) hGdom hμ
  refine ⟨i, ?_⟩
  rw [← hGreal, ← hMreal] at hi
  obtain ⟨hdomI, hresI⟩ := hRowData i
  have hdiag_pos : 0 < ((G.getD i.1 []).getD i.1 0 : ℝ) :=
    lt_of_le_of_lt (Finset.sum_nonneg fun _ _ => abs_nonneg _) hdomI
  have hMargPos : 0 < ((G.getD i.1 []).getD i.1 0 : ℝ) -
      ∑ j ∈ Finset.univ.erase i, |((G.getD i.1 []).getD j.1 0 : ℝ)| := by linarith
  have hLHS : ‖matOfList n n (SQ * SQ) G i i‖ -
      ∑ j ∈ Finset.univ.erase i, ‖matOfList n n (SQ * SQ) G i j‖ =
      (((G.getD i.1 []).getD i.1 0 : ℝ) -
        ∑ j ∈ Finset.univ.erase i, |((G.getD i.1 []).getD j.1 0 : ℝ)|) / ((SQ * SQ : ℕ) : ℝ) := by
    simp only [Real.norm_eq_abs, matOfList, of_apply, abs_div, abs_of_pos hSQ2pos, abs_of_pos hdiag_pos]
    rw [← Finset.sum_div, sub_div]
  have hRHS : ∑ j : Fin n, ‖matOfList n n (SQ * SA * SQ) M i j -
        (lams.getD i.1 0 : ℝ) / (SLam : ℝ) * matOfList n n (SQ * SQ) G i j‖ =
      (∑ j : Fin n, |(SLam : ℝ) * ((M.getD i.1 []).getD j.1 0 : ℝ) -
        (SA : ℝ) * (lams.getD i.1 0 : ℝ) * ((G.getD i.1 []).getD j.1 0 : ℝ)|) /
        ((SLam : ℝ) * (SA : ℝ) * ((SQ * SQ : ℕ) : ℝ)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Real.norm_eq_abs, matOfList, of_apply]
    have hdenPos : (0 : ℝ) < (SLam : ℝ) * (SA : ℝ) * ((SQ * SQ : ℕ) : ℝ) := by positivity
    rw [← abs_of_pos hdenPos, ← abs_div]
    congr 1
    push_cast
    field_simp [hSLampos.ne', hSApos.ne', (Nat.cast_pos.mpr hSQ).ne']
  rw [hLHS, hRHS, Real.norm_eq_abs] at hi
  rw [le_div_iff₀ hRDpos]
  have hmul : |μ - (lams.getD i.1 0 : ℝ) / (SLam : ℝ)| *
      ((SLam : ℝ) * (SA : ℝ) * (((G.getD i.1 []).getD i.1 0 : ℝ) -
        ∑ j ∈ Finset.univ.erase i, |((G.getD i.1 []).getD j.1 0 : ℝ)|)) ≤
      ∑ j : Fin n, |(SLam : ℝ) * ((M.getD i.1 []).getD j.1 0 : ℝ) -
        (SA : ℝ) * (lams.getD i.1 0 : ℝ) * ((G.getD i.1 []).getD j.1 0 : ℝ)| := by
    have h1 := mul_le_mul_of_nonneg_right hi (le_of_lt (show (0 : ℝ) < (SLam : ℝ) * (SA : ℝ) * ((SQ * SQ : ℕ) : ℝ) by positivity))
    have h2 : |μ - (lams.getD i.1 0 : ℝ) / (SLam : ℝ)| *
        ((((G.getD i.1 []).getD i.1 0 : ℝ) -
          ∑ j ∈ Finset.univ.erase i, |((G.getD i.1 []).getD j.1 0 : ℝ)|) / ((SQ * SQ : ℕ) : ℝ)) *
        ((SLam : ℝ) * (SA : ℝ) * ((SQ * SQ : ℕ) : ℝ)) =
        |μ - (lams.getD i.1 0 : ℝ) / (SLam : ℝ)| *
        ((SLam : ℝ) * (SA : ℝ) * (((G.getD i.1 []).getD i.1 0 : ℝ) -
          ∑ j ∈ Finset.univ.erase i, |((G.getD i.1 []).getD j.1 0 : ℝ)|)) := by
      field_simp [hSQ2pos.ne']
    rw [h2, div_mul_cancel₀ _ (by positivity)] at h1
    exact h1
  have hposFac : 0 < (SLam : ℝ) * (SA : ℝ) * (((G.getD i.1 []).getD i.1 0 : ℝ) -
      ∑ j ∈ Finset.univ.erase i, |((G.getD i.1 []).getD j.1 0 : ℝ)|) := by positivity
  nlinarith

/-! ### 4. Soundness of `lsqIntCheck` (Least Squares) -/

/-- **Least squares soundness**: if `lsqIntCheck` passes for `m × n` matrix `A` and `b`, then:
    1. `A` has full column rank (`Function.Injective A.mulVec` and `(Aᵀ * A).det ≠ 0`).
    2. There exists a unique least-squares solution `x* = (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ b)` satisfying
       the normal equations `Aᵀ *ᵥ (A *ᵥ x* - b) = 0` and minimizing `∑ i, (A *ᵥ x - b) i ^ 2`.
    3. Every coordinate satisfies `|x* j - x̃ j| ≤ errNum / errDen`. -/
theorem lsqIntCheck_sound {m n SA SB SR SX rhoNum zMax errNum errDen : ℕ}
    {A AT R : List (List Int)} {b x : List Int}
    (h : lsqIntCheck m n SA SB SR SX A AT b R x rhoNum zMax errNum errDen = true) :
    let AM := matOfList m n SA A
    let bV := vecOfList m SB b
    Function.Injective AM.mulVec ∧
    (AMᵀ * AM).det ≠ 0 ∧
    let xStar := (AMᵀ * AM)⁻¹ *ᵥ (AMᵀ *ᵥ bV)
    AMᵀ *ᵥ (AM *ᵥ xStar - bV) = 0 ∧
    (∀ y : Fin n → ℝ, ∑ i : Fin m, (AM *ᵥ xStar - bV) i ^ 2 ≤ ∑ i : Fin m, (AM *ᵥ y - bV) i ^ 2) ∧
    (∀ j : Fin n, |xStar j - vecOfList n SX x j| ≤ (errNum : ℝ) / (errDen : ℝ)) := by
  simp only [lsqIntCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hSA, hSB⟩, _⟩, _⟩, _⟩, hTr⟩, hbLen⟩, _⟩, hLin⟩
  obtain ⟨hA, hAT, hATget⟩ := isTranspose_spec hTr
  obtain ⟨hNdet, hBounds⟩ := linSolveVecIntCheck_sound hLin
  have hATreal : matOfList n m SA AT = (matOfList m n SA A)ᵀ := by
    ext i j; simp only [matOfList, transpose_apply, of_apply, hATget j i]
  have hNreal : matOfList n n (SA * SA) (mulMatT AT AT) = (matOfList m n SA A)ᵀ * (matOfList m n SA A) := by
    rw [mulMatT_real hSA hSA hAT hAT, hATreal, Matrix.transpose_transpose]
  have hCreal : vecOfList n (SA * SB) (mulVecInt AT b) = (matOfList m n SA A)ᵀ *ᵥ vecOfList m SB b := by
    rw [mulVecInt_real hSA hSB hAT hbLen, hATreal]
  rw [hNreal] at hNdet hBounds
  rw [hCreal] at hBounds
  set AM := matOfList m n SA A
  set bV := vecOfList m SB b
  set xStar := (AMᵀ * AM)⁻¹ *ᵥ (AMᵀ *ᵥ bV)
  have hInj : Function.Injective AM.mulVec := by
    intro u v huv
    have h0 : (AMᵀ * AM) *ᵥ (u - v) = 0 := by
      rw [← mulVec_mulVec, mulVec_sub, huv, sub_self, mulVec_zero]
    have h1 : (AMᵀ * AM)⁻¹ *ᵥ ((AMᵀ * AM) *ᵥ (u - v)) = 0 := by rw [h0, mulVec_zero]
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hNdet), one_mulVec] at h1
    exact sub_eq_zero.mp h1
  have hNormEq : AMᵀ *ᵥ (AM *ᵥ xStar - bV) = 0 := by
    rw [mulVec_sub, mulVec_mulVec]
    have hNx : (AMᵀ * AM) *ᵥ xStar = AMᵀ *ᵥ bV := by
      simp only [xStar, mulVec_mulVec, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hNdet), Matrix.one_mul]
    rw [hNx, sub_self]
  have hMin : ∀ y : Fin n → ℝ, ∑ i : Fin m, (AM *ᵥ xStar - bV) i ^ 2 ≤ ∑ i : Fin m, (AM *ᵥ y - bV) i ^ 2 := by
    intro y
    set r := AM *ᵥ xStar - bV
    set d := AM *ᵥ (y - xStar)
    have hsplit : AM *ᵥ y - bV = r + d := by
      simp only [r, d, mulVec_sub]; abel
    have horth : ∑ i : Fin m, r i * d i = 0 := by
      have : r ⬝ᵥ (AM *ᵥ (y - xStar)) = (AMᵀ *ᵥ r) ⬝ᵥ (y - xStar) := by
        rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      change r ⬝ᵥ d = 0
      rw [this, hNormEq, zero_dotProduct]
    have hsq : ∑ i : Fin m, (AM *ᵥ y - bV) i ^ 2 =
        (∑ i : Fin m, r i ^ 2) + 2 * (∑ i : Fin m, r i * d i) + ∑ i : Fin m, d i ^ 2 := by
      rw [hsplit]
      simp only [Pi.add_apply, add_sq, Finset.sum_add_distrib]
      have h2 : ∑ i : Fin m, 2 * r i * d i = 2 * ∑ i : Fin m, r i * d i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [h2]
    rw [hsq, horth, mul_zero, add_zero]
    linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ => sq_nonneg (d i)]
  exact ⟨hInj, hNdet, hNormEq, hMin, hBounds⟩

lemma getD_append_lt {α : Type*} (l l' : List α) (d : α) (n : ℕ) (h : n < l.length) :
    (l ++ l').getD n d = l.getD n d := by
  induction l generalizing n with
  | nil => simp at h
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [List.cons_append, getD_cons_succ]
      exact ih n (by simpa using h)

lemma getD_append_ge {α : Type*} (l l' : List α) (d : α) (n : ℕ) (h : l.length ≤ n) :
    (l ++ l').getD n d = l'.getD (n - l.length) d := by
  induction l generalizing n with
  | nil => simp
  | cons x xs ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      simp only [List.cons_append, getD_cons_succ, List.length_cons, Nat.succ_sub_succ]
      exact ih n (by simpa using h)

lemma getD_replicate_int_zero (n k : ℕ) : (List.replicate n (0 : ℤ)).getD k 0 = 0 := by
  induction n generalizing k with
  | zero =>
    cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k

/-! ### 4b. Soundness of `lsqAugIntCheck` (augmented-system least squares) -/

lemma range_getD {m i : ℕ} (hi : i < m) : (List.range m).getD i 0 = i := by
  rw [getD_eq_getElem (by simpa using hi)]
  simp

/-- Left block index `i < m` inside `Fin (m + n)`. -/
def augL (m n : ℕ) (i : Fin m) : Fin (m + n) := Fin.castAdd n i

/-- Right block index `m + j` inside `Fin (m + n)`. -/
def augR (m n : ℕ) (j : Fin n) : Fin (m + n) := Fin.natAdd m j

lemma augL_val (m n : ℕ) (i : Fin m) : (augL m n i).1 = i.1 := rfl
lemma augR_val (m n : ℕ) (j : Fin n) : (augR m n j).1 = m + j.1 := rfl

section AugEntries

variable {m n SA : ℕ} {A AT : List (List Int)}

lemma augTop_length (m SA i : ℕ) (r : List Int) : (augTopRowInt m SA i r).length = m + r.length := by
  simp [augTopRowInt]

lemma aug_top_row (hAT : hasShape n m AT = true) (i : ℕ) (hi : i < m) :
    (augMatInt m n SA A AT).getD i [] = augTopRowInt m SA i (A.getD i []) := by
  have hlen : ((List.range m).map (fun i => augTopRowInt m SA i (A.getD i []))).length = m := by
    simp
  unfold augMatInt
  rw [getD_append_lt _ _ _ _ (by rw [hlen]; exact hi)]
  rw [getD_eq_getElem (l := (List.range m).map _) (by rw [hlen]; exact hi), List.getElem_map]
  simp [range_getD hi]

lemma aug_bot_row (hAT : hasShape n m AT = true) (k : ℕ) (hk : k < n) :
    (augMatInt m n SA A AT).getD (m + k) [] = augBotRowInt n (AT.getD k []) := by
  have hlen : ((List.range m).map (fun i => augTopRowInt m SA i (A.getD i []))).length = m := by
    simp
  have hATlen := (hasShape_iff.mp hAT).1
  unfold augMatInt
  rw [getD_append_ge _ _ _ _ (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left]
  rw [getD_eq_getElem (l := AT.map _) (by rw [List.length_map, hATlen]; exact hk), List.getElem_map]
  rw [getD_eq_getElem (l := AT) (by rw [hATlen]; exact hk)]

lemma aug_top_left (hAT : hasShape n m AT = true) (i j : ℕ) (hi : i < m) (hj : j < m) :
    ((augMatInt m n SA A AT).getD i []).getD j 0 = if i = j then (SA : Int) else 0 := by
  rw [aug_top_row hAT i hi]
  unfold augTopRowInt
  rw [getD_append_lt _ _ _ _ (by simp; exact hj)]
  rw [getD_eq_getElem (l := (List.range m).map _) (by simp; exact hj), List.getElem_map]
  simp [range_getD hj]

lemma aug_top_right (hAT : hasShape n m AT = true) (i l : ℕ) (hi : i < m) :
    ((augMatInt m n SA A AT).getD i []).getD (m + l) 0 = (A.getD i []).getD l 0 := by
  rw [aug_top_row hAT i hi]
  unfold augTopRowInt
  rw [getD_append_ge _ _ _ _ (by simp), List.length_map, List.length_range,
    Nat.add_sub_cancel_left]

lemma aug_bot_left (hAT : hasShape n m AT = true) (k j : ℕ) (hk : k < n) (hj : j < m) :
    ((augMatInt m n SA A AT).getD (m + k) []).getD j 0 = (AT.getD k []).getD j 0 := by
  rw [aug_bot_row hAT k hk]
  unfold augBotRowInt
  have hrow := (hasShape_iff.mp hAT).2 k hk
  rw [getD_append_lt _ _ _ _ (by rw [hrow]; exact hj)]

lemma aug_bot_right (hAT : hasShape n m AT = true) (k l : ℕ) (hk : k < n) :
    ((augMatInt m n SA A AT).getD (m + k) []).getD (m + l) 0 = 0 := by
  rw [aug_bot_row hAT k hk]
  unfold augBotRowInt
  have hrow := (hasShape_iff.mp hAT).2 k hk
  rw [getD_append_ge _ _ _ _ (by rw [hrow]; omega), hrow, Nat.add_sub_cancel_left]
  exact getD_replicate_int_zero n l

end AugEntries

lemma augRhs_left {m n : ℕ} {b : List Int} (hb : b.length = m) (i : ℕ) (hi : i < m) :
    (augRhsInt n b).getD i 0 = b.getD i 0 := by
  unfold augRhsInt
  exact getD_append_lt _ _ _ _ (by rw [hb]; exact hi)

lemma augRhs_right {m n : ℕ} {b : List Int} (hb : b.length = m) (k : ℕ) :
    (augRhsInt n b).getD (m + k) 0 = 0 := by
  unfold augRhsInt
  rw [getD_append_ge _ _ _ _ (by rw [hb]; omega), hb, Nat.add_sub_cancel_left]
  exact getD_replicate_int_zero n k

/-- **Augmented-system least squares soundness**: if `lsqAugIntCheck` passes for the `m × n`
    matrix `A` and right-hand side `b`, with augmented certificate `z ≈ [r; x]`, then the same
    conclusions as `lsqIntCheck_sound` hold:
    1. `A` has full column rank (`Function.Injective A.mulVec` and `(Aᵀ * A).det ≠ 0`).
    2. The least-squares solution `x* = (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ b)` satisfies the normal equations and
       globally minimizes `∑ i, (A *ᵥ x - b) i ^ 2`.
    3. Every coordinate satisfies `|x* j - z̃ (m + j)| ≤ errNum / errDen`, where `z̃ = z / SX`. -/
theorem lsqAugIntCheck_sound {m n SA SB SR SX rhoNum zMax errNum errDen : ℕ}
    {A AT R : List (List Int)} {b z : List Int}
    (h : lsqAugIntCheck m n SA SB SR SX A AT b R z rhoNum zMax errNum errDen = true) :
    let AM := matOfList m n SA A
    let bV := vecOfList m SB b
    Function.Injective AM.mulVec ∧
    (AMᵀ * AM).det ≠ 0 ∧
    let xStar := (AMᵀ * AM)⁻¹ *ᵥ (AMᵀ *ᵥ bV)
    AMᵀ *ᵥ (AM *ᵥ xStar - bV) = 0 ∧
    (∀ y : Fin n → ℝ, ∑ i : Fin m, (AM *ᵥ xStar - bV) i ^ 2 ≤ ∑ i : Fin m, (AM *ᵥ y - bV) i ^ 2) ∧
    (∀ j : Fin n, |xStar j - vecOfList (m + n) SX z (augR m n j)| ≤ (errNum : ℝ) / (errDen : ℝ)) := by
  simp only [lsqAugIntCheck, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hTr, hbLen⟩, hzLen⟩, hLin⟩
  obtain ⟨hA, hAT, hATget⟩ := isTranspose_spec hTr
  obtain ⟨hKdet, hBounds⟩ := linSolveVecIntCheck_sound hLin
  have hSA : 0 < SA := Nat.pos_of_ne_zero (by
    intro h0
    have hL := hLin
    simp [linSolveVecIntCheck, h0] at hL)
  have hSB : 0 < SB := Nat.pos_of_ne_zero (by
    intro h0
    have hL := hLin
    simp [linSolveVecIntCheck, h0] at hL)
  have hSA' : (SA : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hSB' : (SB : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set AM := matOfList m n SA A
  set bV := vecOfList m SB b
  set KM := matOfList (m + n) (m + n) SA (augMatInt m n SA A AT)
  set rhsV := vecOfList (m + n) SB (augRhsInt n b)
  -- Block entries of the augmented matrix.
  have hLL : ∀ i j : Fin m, KM (augL m n i) (augL m n j) = if i = j then 1 else 0 := by
    intro i j
    simp only [KM, matOfList, of_apply, augL_val]
    rw [aug_top_left hAT i.1 j.1 i.2 j.2]
    by_cases hij : i = j
    · subst hij; simp [hSA']
    · have : i.1 ≠ j.1 := fun e => hij (Fin.ext e)
      simp [hij, this]
  have hLR : ∀ (i : Fin m) (j : Fin n), KM (augL m n i) (augR m n j) = AM i j := by
    intro i j
    simp only [KM, AM, matOfList, of_apply, augL_val, augR_val]
    rw [aug_top_right hAT i.1 j.1 i.2]
  have hRL : ∀ (k : Fin n) (i : Fin m), KM (augR m n k) (augL m n i) = AM i k := by
    intro k i
    simp only [KM, AM, matOfList, of_apply, augR_val, augL_val]
    rw [aug_bot_left hAT k.1 i.1 k.2 i.2, hATget i k]
  have hRR : ∀ k j : Fin n, KM (augR m n k) (augR m n j) = 0 := by
    intro k j
    simp only [KM, matOfList, of_apply, augR_val]
    rw [aug_bot_right hAT k.1 j.1 k.2]
    simp
  have hbL : ∀ i : Fin m, rhsV (augL m n i) = bV i := by
    intro i
    simp only [rhsV, bV, vecOfList, augL_val]
    rw [augRhs_left hbLen i.1 i.2]
  have hbR : ∀ k : Fin n, rhsV (augR m n k) = 0 := by
    intro k
    simp only [rhsV, vecOfList, augR_val]
    rw [augRhs_right hbLen k.1]
    simp
  -- Block action of the augmented matrix.
  have hactL : ∀ (w : Fin (m + n) → ℝ) (i : Fin m),
      (KM *ᵥ w) (augL m n i) = w (augL m n i) + (AM *ᵥ fun j => w (augR m n j)) i := by
    intro w i
    simp only [mulVec, dotProduct]
    rw [Fin.sum_univ_add]
    congr 1
    · rw [Finset.sum_eq_single i]
      · rw [show (Fin.castAdd n i) = augL m n i from rfl, hLL, if_pos rfl, one_mul]
      · intro j _ hj
        rw [show (Fin.castAdd n j) = augL m n j from rfl, hLL, if_neg (Ne.symm hj), zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (Fin.natAdd m j) = augR m n j from rfl, hLR]
  have hactR : ∀ (w : Fin (m + n) → ℝ) (k : Fin n),
      (KM *ᵥ w) (augR m n k) = (AMᵀ *ᵥ fun i => w (augL m n i)) k := by
    intro w k
    simp only [mulVec, dotProduct]
    rw [Fin.sum_univ_add]
    have h2 : ∑ j : Fin n, KM (augR m n k) (Fin.natAdd m j) * w (Fin.natAdd m j) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [show (Fin.natAdd m j) = augR m n j from rfl, hRR, zero_mul]
    rw [h2, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (Fin.castAdd n i) = augL m n i from rfl, hRL, transpose_apply]
  -- The augmented solution.
  set zStar := KM⁻¹ *ᵥ rhsV
  have hKz : KM *ᵥ zStar = rhsV := by
    simp only [zStar, mulVec_mulVec, Matrix.mul_nonsing_inv KM (isUnit_iff_ne_zero.mpr hKdet),
      one_mulVec]
  set rS : Fin m → ℝ := fun i => zStar (augL m n i)
  set xS : Fin n → ℝ := fun j => zStar (augR m n j)
  have hTop : rS + AM *ᵥ xS = bV := by
    funext i
    have := congrFun hKz (augL m n i)
    rw [hactL, hbL] at this
    exact this
  have hBot : AMᵀ *ᵥ rS = 0 := by
    funext k
    have := congrFun hKz (augR m n k)
    rw [hactR, hbR] at this
    exact this
  -- Full column rank.
  have hInj : Function.Injective AM.mulVec := by
    intro u v huv
    set w : Fin (m + n) → ℝ := Fin.addCases (fun _ => (0 : ℝ)) (u - v)
    have hwL : ∀ i : Fin m, w (augL m n i) = 0 := fun i => by
      simp [w, augL]
    have hwR : ∀ j : Fin n, w (augR m n j) = (u - v) j := fun j => by
      simp [w, augR]
    have hKw : KM *ᵥ w = 0 := by
      funext p
      refine Fin.addCases (fun i => ?_) (fun k => ?_) p
      · show (KM *ᵥ w) (augL m n i) = 0
        rw [hactL, hwL]
        have : (fun j => w (augR m n j)) = u - v := funext hwR
        rw [this, zero_add, mulVec_sub, huv, sub_self]
        rfl
      · show (KM *ᵥ w) (augR m n k) = 0
        rw [hactR]
        have : (fun i => w (augL m n i)) = 0 := funext hwL
        rw [this, mulVec_zero]
        rfl
    have hw0 : w = 0 := by
      have := congrArg (fun t => KM⁻¹ *ᵥ t) hKw
      simp only [mulVec_mulVec, Matrix.nonsing_inv_mul KM (isUnit_iff_ne_zero.mpr hKdet),
        one_mulVec, mulVec_zero] at this
      exact this
    funext j
    have := congrFun hw0 (augR m n j)
    rw [hwR] at this
    have h2 : u j - v j = 0 := this
    exact sub_eq_zero.mp h2
  have hGram : Function.Injective (AMᵀ * AM).mulVec := by
    intro u v huv
    apply hInj
    have h0 : (AMᵀ * AM) *ᵥ (u - v) = 0 := by
      rw [mulVec_sub, huv, sub_self]
    have hdot : (u - v) ⬝ᵥ ((AMᵀ * AM) *ᵥ (u - v)) = 0 := by
      rw [h0, dotProduct_zero]
    have hsq : (AM *ᵥ (u - v)) ⬝ᵥ (AM *ᵥ (u - v)) = 0 := by
      rw [← hdot, ← mulVec_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, dotProduct_comm]
    have hsum : ∑ i : Fin m, (AM *ᵥ (u - v)) i ^ 2 = 0 := by
      rw [← hsq]
      simp [dotProduct, sq]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ((AM *ᵥ (u - v)) i)).mp hsum
    have hAv : AM *ᵥ (u - v) = 0 := by
      funext i
      have := hall i (Finset.mem_univ i)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    rw [mulVec_sub] at hAv
    exact sub_eq_zero.mp hAv
  have hNdet : (AMᵀ * AM).det ≠ 0 := by
    intro hd
    obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    apply hv
    have hvv : (AMᵀ * AM) *ᵥ v = (AMᵀ * AM) *ᵥ 0 := by rw [hMv, mulVec_zero]
    exact hGram hvv
  -- The tail of the augmented solution is the least-squares solution.
  set xStar := (AMᵀ * AM)⁻¹ *ᵥ (AMᵀ *ᵥ bV)
  have hNormal : AMᵀ *ᵥ (AM *ᵥ xS - bV) = 0 := by
    have hr : rS = bV - AM *ᵥ xS := by
      rw [← hTop]; abel
    rw [hr] at hBot
    rw [show AM *ᵥ xS - bV = -(bV - AM *ᵥ xS) by abel, mulVec_neg, hBot, neg_zero]
  have hxEq : xS = xStar := by
    have hNx : (AMᵀ * AM) *ᵥ xS = AMᵀ *ᵥ bV := by
      have := hNormal
      rw [mulVec_sub, mulVec_mulVec] at this
      exact sub_eq_zero.mp this
    calc xS = (AMᵀ * AM)⁻¹ *ᵥ ((AMᵀ * AM) *ᵥ xS) := by
          rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hNdet), one_mulVec]
      _ = xStar := by rw [hNx]
  have hNormEq : AMᵀ *ᵥ (AM *ᵥ xStar - bV) = 0 := by rw [← hxEq]; exact hNormal
  have hMin : ∀ y : Fin n → ℝ, ∑ i : Fin m, (AM *ᵥ xStar - bV) i ^ 2 ≤ ∑ i : Fin m, (AM *ᵥ y - bV) i ^ 2 := by
    intro y
    set r := AM *ᵥ xStar - bV
    set d := AM *ᵥ (y - xStar)
    have hsplit : AM *ᵥ y - bV = r + d := by
      simp only [r, d, mulVec_sub]; abel
    have horth : ∑ i : Fin m, r i * d i = 0 := by
      have : r ⬝ᵥ (AM *ᵥ (y - xStar)) = (AMᵀ *ᵥ r) ⬝ᵥ (y - xStar) := by
        rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      change r ⬝ᵥ d = 0
      rw [this, hNormEq, zero_dotProduct]
    have hsq : ∑ i : Fin m, (AM *ᵥ y - bV) i ^ 2 =
        (∑ i : Fin m, r i ^ 2) + 2 * (∑ i : Fin m, r i * d i) + ∑ i : Fin m, d i ^ 2 := by
      rw [hsplit]
      simp only [Pi.add_apply, add_sq, Finset.sum_add_distrib]
      have h2 : ∑ i : Fin m, 2 * r i * d i = 2 * ∑ i : Fin m, r i * d i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [h2]
    rw [hsq, horth, mul_zero, add_zero]
    linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ => sq_nonneg (d i)]
  refine ⟨hInj, hNdet, hNormEq, hMin, ?_⟩
  intro j
  have hb := hBounds (augR m n j)
  have hxj : xS j = ((AMᵀ * AM)⁻¹ *ᵥ AMᵀ *ᵥ bV) j := congrFun hxEq j
  rw [← hxj]
  exact hb

/-! ### 5. Soundness of `nsEigIntCheck` (Nonsymmetric / Complex Eigenvalues) -/

lemma mulCMatT_hasShape {m k n : ℕ} {Are Aim BreT BimT : List (List Int)}
    (h1 : hasShape m k Are = true) (h2 : hasShape m k Aim = true)
    (h3 : hasShape n k BreT = true) (h4 : hasShape n k BimT = true) :
    hasShape m n (mulCMatT Are Aim BreT BimT).1 = true ∧
    hasShape m n (mulCMatT Are Aim BreT BimT).2 = true := by
  rw [hasShape_iff] at h1 h2 h3 h4
  constructor <;> rw [hasShape_iff]
  · refine ⟨by simp [mulCMatT, h1.1, h2.1], fun i hi => ?_⟩
    have hi1 : i < Are.length := h1.1 ▸ hi
    have hi2 : i < Aim.length := h2.1 ▸ hi
    simp [mulCMatT, List.getD, hi1, hi2, h3.1, h4.1]
  · refine ⟨by simp [mulCMatT, h1.1, h2.1], fun i hi => ?_⟩
    have hi1 : i < Are.length := h1.1 ▸ hi
    have hi2 : i < Aim.length := h2.1 ▸ hi
    simp [mulCMatT, List.getD, hi1, hi2, h3.1, h4.1]

lemma mulCMatT_complex {m k n SA SB : ℕ} (hSA : 0 < SA) (hSB : 0 < SB)
    {Are Aim BreT BimT : List (List Int)}
    (h1 : hasShape m k Are = true) (h2 : hasShape m k Aim = true)
    (h3 : hasShape n k BreT = true) (h4 : hasShape n k BimT = true) :
    cmatOfList m n (SA * SB) (mulCMatT Are Aim BreT BimT).1 (mulCMatT Are Aim BreT BimT).2 =
      cmatOfList m k SA Are Aim * (cmatOfList n k SB BreT BimT)ᵀ := by
  ext i j
  have hi1 : i.1 < Are.length := (hasShape_iff.mp h1).1 ▸ i.2
  have hi2 : i.1 < Aim.length := (hasShape_iff.mp h2).1 ▸ i.2
  have hj3 : j.1 < BreT.length := (hasShape_iff.mp h3).1 ▸ j.2
  have hj4 : j.1 < BimT.length := (hasShape_iff.mp h4).1 ▸ j.2
  have hre : ((mulCMatT Are Aim BreT BimT).1.getD i.1 []).getD j.1 0 =
      dotInt (Are.getD i.1 []) (BreT.getD j.1 []) 0 - dotInt (Aim.getD i.1 []) (BimT.getD j.1 []) 0 := by
    simp [mulCMatT, List.getD, hi1, hi2, hj3, hj4]
  have him : ((mulCMatT Are Aim BreT BimT).2.getD i.1 []).getD j.1 0 =
      dotInt (Are.getD i.1 []) (BimT.getD j.1 []) 0 + dotInt (Aim.getD i.1 []) (BreT.getD j.1 []) 0 := by
    simp [mulCMatT, List.getD, hi1, hi2, hj3, hj4]
  have hd1 := dotInt_eq_sum k _ _ 0 ((hasShape_iff.mp h1).2 i.1 i.2) ((hasShape_iff.mp h3).2 j.1 j.2)
  have hd2 := dotInt_eq_sum k _ _ 0 ((hasShape_iff.mp h2).2 i.1 i.2) ((hasShape_iff.mp h4).2 j.1 j.2)
  have hd3 := dotInt_eq_sum k _ _ 0 ((hasShape_iff.mp h1).2 i.1 i.2) ((hasShape_iff.mp h4).2 j.1 j.2)
  have hd4 := dotInt_eq_sum k _ _ 0 ((hasShape_iff.mp h2).2 i.1 i.2) ((hasShape_iff.mp h3).2 j.1 j.2)
  simp only [Int.cast_zero, zero_add] at hd1 hd2 hd3 hd4
  have hSA' : (SA : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hSB' : (SB : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply Complex.ext
  · rw [cmatOfList_re, hre, Int.cast_sub, hd1, hd2, Nat.cast_mul, Matrix.mul_apply, Complex.re_sum]
    rw [sub_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [transpose_apply, Complex.mul_re, cmatOfList_re, cmatOfList_im]
    ring
  · rw [cmatOfList_im, him, Int.cast_add, hd3, hd4, Nat.cast_mul, Matrix.mul_apply, Complex.im_sum]
    rw [add_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [transpose_apply, Complex.mul_im, cmatOfList_re, cmatOfList_im]
    ring

lemma nsEigIntCheck_goCols (SA SLam i : ℕ) (lr li : Int) :
    ∀ (j0 : ℕ) (gres gims mres mims : List Int) (gDiag gOff resSum radDen rNum : ℕ),
      gres.length = gims.length → gres.length = mres.length → gres.length = mims.length →
      nsEigIntCheck.goRows.goCols SA SLam radDen (SA : Int) (SLam : Int) i lr li rNum j0 gDiag gOff resSum gres gims mres mims = true →
      let gD : ℝ := if j0 ≤ i ∧ i < j0 + gres.length then |(gres.getD (i - j0) 0 : ℝ)| else (gDiag : ℝ)
      let gO : ℝ := (gOff : ℝ) + ∑ t : Fin gres.length,
        if j0 + t.1 = i then 0 else |(gres.getD t.1 0 : ℝ)| + |(gims.getD t.1 0 : ℝ)|
      let rS : ℝ := (resSum : ℝ) + ∑ t : Fin gres.length,
        (|(SLam : ℝ) * (mres.getD t.1 0 : ℝ) - (SA : ℝ) * ((lr : ℝ) * (gres.getD t.1 0 : ℝ) - (li : ℝ) * (gims.getD t.1 0 : ℝ))| +
         |(SLam : ℝ) * (mims.getD t.1 0 : ℝ) - (SA : ℝ) * ((lr : ℝ) * (gims.getD t.1 0 : ℝ) + (li : ℝ) * (gres.getD t.1 0 : ℝ))|)
      gO < gD ∧ rS * (radDen : ℝ) ≤ (rNum : ℝ) * ((SLam : ℝ) * (SA : ℝ) * (gD - gO))
  | j0, [], [], [], [], gDiag, gOff, resSum, radDen, rNum, _, _, _, h => by
    unfold nsEigIntCheck.goRows.goCols at h
    split_ifs at h with hle
    simp only [decide_eq_true_eq, not_le] at h hle
    have hnot : ¬ (j0 ≤ i ∧ i < j0) := by omega
    simp only [List.length_nil, Nat.add_zero, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rw [if_neg hnot]
    have hlt : (gOff : ℝ) < (gDiag : ℝ) := Nat.cast_lt.mpr hle
    refine ⟨hlt, ?_⟩
    have hR : ((resSum * radDen : ℕ) : ℝ) ≤ ((rNum * (SLam * SA * (gDiag - gOff)) : ℕ) : ℝ) := Nat.cast_le.mpr h
    have hsub : ((gDiag - gOff : ℕ) : ℝ) = (gDiag : ℝ) - (gOff : ℝ) := Nat.cast_sub (le_of_lt hle)
    push_cast [hsub] at hR
    linarith
  | j0, gr :: grs, gi :: gis, mr :: mrs, mi :: mis, gDiag, gOff, resSum, radDen, rNum, h1, h2, h3, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h1 h2 h3
    unfold nsEigIntCheck.goRows.goCols at h
    set rRe := ((SLam : Int) * mr - (SA : Int) * (lr * gr - li * gi)).natAbs
    set rIm := ((SLam : Int) * mi - (SA : Int) * (lr * gi + li * gr)).natAbs
    have hrReR : (rRe : ℝ) = |(SLam : ℝ) * (mr : ℝ) - (SA : ℝ) * ((lr : ℝ) * (gr : ℝ) - (li : ℝ) * (gi : ℝ))| := by
      simp only [rRe, natAbs_cast_real, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    have hrImR : (rIm : ℝ) = |(SLam : ℝ) * (mi : ℝ) - (SA : ℝ) * ((lr : ℝ) * (gi : ℝ) + (li : ℝ) * (gr : ℝ))| := by
      simp only [rIm, natAbs_cast_real, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    by_cases hji : j0 = i
    · subst hji
      simp only [beq_self_eq_true, ↓reduceIte] at h
      obtain ⟨ha, hb⟩ := nsEigIntCheck_goCols SA SLam j0 lr li (j0 + 1) grs gis mrs mis
        gr.natAbs gOff (resSum + rRe + rIm) radDen rNum h1 h2 h3 h
      have hnot : ¬ (j0 + 1 ≤ j0 ∧ j0 < j0 + 1 + grs.length) := by omega
      have hcond : j0 ≤ j0 ∧ j0 < j0 + (gr :: grs).length := by simp
      simp only [hnot, ↓reduceIte, natAbs_cast_real] at ha hb
      simp only [hcond, ↓reduceIte, Nat.sub_self, getD_cons_zero]
      have hsumO : ∑ t : Fin (gr :: grs).length, (if j0 + t.1 = j0 then (0 : ℝ) else
            |((gr :: grs).getD t.1 0 : ℝ)| + |((gi :: gis).getD t.1 0 : ℝ)|) =
          ∑ t : Fin grs.length, (if j0 + 1 + t.1 = j0 then (0 : ℝ) else
            |(grs.getD t.1 0 : ℝ)| + |(gis.getD t.1 0 : ℝ)|) := by
        rw [List.length_cons, Fin.sum_univ_succ]
        simp only [Fin.val_zero, Nat.add_zero, ↓reduceIte, zero_add, Fin.val_succ, getD_cons_succ]
        refine Finset.sum_congr rfl fun t _ => by simp [Nat.add_assoc, Nat.add_comm 1]
      have hsumR : ∑ t : Fin (gr :: grs).length,
            (|(SLam : ℝ) * ((mr :: mrs).getD t.1 0 : ℝ) - (SA : ℝ) * ((lr : ℝ) * ((gr :: grs).getD t.1 0 : ℝ) - (li : ℝ) * ((gi :: gis).getD t.1 0 : ℝ))| +
             |(SLam : ℝ) * ((mi :: mis).getD t.1 0 : ℝ) - (SA : ℝ) * ((lr : ℝ) * ((gi :: gis).getD t.1 0 : ℝ) + (li : ℝ) * ((gr :: grs).getD t.1 0 : ℝ))|) =
          ((rRe : ℝ) + (rIm : ℝ)) + ∑ t : Fin grs.length,
            (|(SLam : ℝ) * (mrs.getD t.1 0 : ℝ) - (SA : ℝ) * ((lr : ℝ) * (grs.getD t.1 0 : ℝ) - (li : ℝ) * (gis.getD t.1 0 : ℝ))| +
             |(SLam : ℝ) * (mis.getD t.1 0 : ℝ) - (SA : ℝ) * ((lr : ℝ) * (gis.getD t.1 0 : ℝ) + (li : ℝ) * (grs.getD t.1 0 : ℝ))|) := by
        rw [List.length_cons, Fin.sum_univ_succ]
        simp only [Fin.val_zero, getD_cons_zero, Fin.val_succ, getD_cons_succ, hrReR, hrImR]
      rw [hsumO, hsumR]
      simp only [Nat.cast_add] at hb
      have hb' : ((resSum : ℝ) + (((rRe : ℝ) + (rIm : ℝ)) + ∑ t : Fin grs.length,
            (|(SLam : ℝ) * (mrs.getD t.1 0 : ℝ) - (SA : ℝ) * ((lr : ℝ) * (grs.getD t.1 0 : ℝ) - (li : ℝ) * (gis.getD t.1 0 : ℝ))| +
             |(SLam : ℝ) * (mis.getD t.1 0 : ℝ) - (SA : ℝ) * ((lr : ℝ) * (gis.getD t.1 0 : ℝ) + (li : ℝ) * (grs.getD t.1 0 : ℝ))|))) * (radDen : ℝ) ≤
          (rNum : ℝ) * ((SLam : ℝ) * (SA : ℝ) * (|(gr : ℝ)| - ((gOff : ℝ) +
            ∑ t : Fin grs.length, if j0 + 1 + t.1 = j0 then (0 : ℝ) else |(grs.getD t.1 0 : ℝ)| + |(gis.getD t.1 0 : ℝ)|))) := by
        linarith
      exact ⟨ha, hb'⟩
    · have hbf : (j0 == i) = false := beq_false_of_ne hji
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨ha, hb⟩ := nsEigIntCheck_goCols SA SLam i lr li (j0 + 1) grs gis mrs mis
        gDiag (gOff + gr.natAbs + gi.natAbs) (resSum + rRe + rIm) radDen rNum h1 h2 h3 h
      have hiff : (j0 ≤ i ∧ i < j0 + (gr :: grs).length) ↔ (j0 + 1 ≤ i ∧ i < j0 + 1 + grs.length) := by
        simp only [List.length_cons]; omega
      have hsumO : ∑ t : Fin (gr :: grs).length, (if j0 + t.1 = i then (0 : ℝ) else
            |((gr :: grs).getD t.1 0 : ℝ)| + |((gi :: gis).getD t.1 0 : ℝ)|) =
          (|(gr : ℝ)| + |(gi : ℝ)|) + ∑ t : Fin grs.length, (if j0 + 1 + t.1 = i then (0 : ℝ) else
            |(grs.getD t.1 0 : ℝ)| + |(gis.getD t.1 0 : ℝ)|) := by
        rw [List.length_cons, Fin.sum_univ_succ]
        simp only [Fin.val_zero, Nat.add_zero, hji, ↓reduceIte, getD_cons_zero, Fin.val_succ, getD_cons_succ]
        congr 1; refine Finset.sum_congr rfl fun t _ => by simp [Nat.add_assoc, Nat.add_comm 1]
      have hsumR : ∑ t : Fin (gr :: grs).length,
            (|(SLam : ℝ) * ((mr :: mrs).getD t.1 0 : ℝ) - (SA : ℝ) * ((lr : ℝ) * ((gr :: grs).getD t.1 0 : ℝ) - (li : ℝ) * ((gi :: gis).getD t.1 0 : ℝ))| +
             |(SLam : ℝ) * ((mi :: mis).getD t.1 0 : ℝ) - (SA : ℝ) * ((lr : ℝ) * ((gi :: gis).getD t.1 0 : ℝ) + (li : ℝ) * ((gr :: grs).getD t.1 0 : ℝ))|) =
          ((rRe : ℝ) + (rIm : ℝ)) + ∑ t : Fin grs.length,
            (|(SLam : ℝ) * (mrs.getD t.1 0 : ℝ) - (SA : ℝ) * ((lr : ℝ) * (grs.getD t.1 0 : ℝ) - (li : ℝ) * (gis.getD t.1 0 : ℝ))| +
             |(SLam : ℝ) * (mis.getD t.1 0 : ℝ) - (SA : ℝ) * ((lr : ℝ) * (gis.getD t.1 0 : ℝ) + (li : ℝ) * (grs.getD t.1 0 : ℝ))|) := by
        rw [List.length_cons, Fin.sum_univ_succ]
        simp only [Fin.val_zero, getD_cons_zero, Fin.val_succ, getD_cons_succ, hrReR, hrImR]
      rw [hsumO, hsumR]
      simp only [Nat.cast_add, natAbs_cast_real] at ha hb
      have hrSum : (resSum : ℝ) + ((rRe : ℝ) + (rIm : ℝ)) = (resSum : ℝ) + (rRe : ℝ) + (rIm : ℝ) := by ring
      by_cases hc : j0 + 1 ≤ i ∧ i < j0 + 1 + grs.length
      · have hc' : j0 ≤ i ∧ i < j0 + (gr :: grs).length := hiff.mpr hc
        simp only [hc, hc', ↓reduceIte] at ha hb ⊢
        have hsub : i - j0 = (i - (j0 + 1)) + 1 := by omega
        rw [hsub, getD_cons_succ]
        exact ⟨by linarith, by linarith⟩
      · have hc' : ¬ (j0 ≤ i ∧ i < j0 + (gr :: grs).length) := fun hx => hc (hiff.mp hx)
        simp only [hc, hc', ↓reduceIte] at ha hb ⊢
        exact ⟨by linarith, by linarith⟩
  | _, [], _ :: _, _, _, _, _, _, _, _, h1, _, _, _ => by simp at h1
  | _, _ :: _, [], _, _, _, _, _, _, _, h1, _, _, _ => by simp at h1
  | _, _ :: _, _ :: _, [], _, _, _, _, _, _, _, h2, _, _ => by simp at h2
  | _, _ :: _, _ :: _, _ :: _, [], _, _, _, _, _, _, _, h3, _ => by simp at h3

lemma complex_norm_le_abs_re_add_abs_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  have h : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  calc ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖ := by rw [← h]
    _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |z.re| + |z.im| := by simp [Complex.norm_real]

/-- **Nonsymmetric / complex eigenvalue enclosures soundness**: if `nsEigIntCheck` passes,
    every complex eigenvalue `μ : ℂ` of `(matOfList n n SA A).map Complex.ofReal` lies in
    one of the certified complex discs `‖μ - (lamRe[i] + i*lamIm[i])/SLam‖ ≤ radNums[i]/radDen`. -/
theorem nsEigIntCheck_sound {n SA SQ SR SLam radDen : ℕ}
    {A QreT QimT Rre Rim : List (List Int)} {lamRe lamIm : List Int} {radNums : List ℕ}
    (h : nsEigIntCheck n SA SQ SR SLam radDen A QreT QimT Rre Rim lamRe lamIm radNums = true)
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' ((matOfList n n SA A).map Complex.ofReal)) μ) :
    ∃ i : Fin n,
      ‖μ - (((lamRe.getD i.1 0 : ℝ) / (SLam : ℝ) : ℂ) +
            ((lamIm.getD i.1 0 : ℝ) / (SLam : ℝ) : ℂ) * Complex.I)‖ ≤
        (radNums.getD i.1 0 : ℝ) / (radDen : ℝ) := by
  simp only [nsEigIntCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hSA, hSQ⟩, hSR⟩, hSLam⟩, hRD⟩, hA⟩, hQre⟩, hQim⟩, hRre⟩, hRim⟩,
    hlrLen⟩, hliLen⟩, hrLen⟩, hRows⟩
  set Gre := (mulCMatT Rre Rim QreT QimT).1
  set Gim := (mulCMatT Rre Rim QreT QimT).2
  set AT := transposeGo n A
  have hATsh : hasShape n n AT = true := by
    rw [hasShape_iff]
    refine ⟨transposeGo_length n A, fun j hj => ?_⟩
    have hrowLen : ∀ (k : ℕ) (rs : List (List Int)) (t : ℕ), t < k →
        ((transposeGo k rs).getD t []).length = rs.length := by
      intro k; induction k with
      | zero => intro _ _ ht; omega
      | succ k ih =>
        intro rs t ht; cases t with
        | zero => simp [transposeGo, getD_cons_zero]
        | succ t' => rw [transposeGo, getD_cons_succ, ih _ t' (by omega), List.length_map]
    rw [hrowLen n A j hj, (hasShape_iff.mp hA).1]
  set AQreT := mulMatT QreT A
  set AQimT := mulMatT QimT A
  have hAQreSh : hasShape n n AQreT = true := mulMatT_hasShape hQre hA
  have hAQimSh : hasShape n n AQimT = true := mulMatT_hasShape hQim hA
  set Mre := (mulCMatT Rre Rim AQreT AQimT).1
  set Mim := (mulCMatT Rre Rim AQreT AQimT).2
  obtain ⟨hGreSh, hGimSh⟩ := mulCMatT_hasShape hRre hRim hQre hQim
  obtain ⟨hMreSh, hMimSh⟩ := mulCMatT_hasShape hRre hRim hAQreSh hAQimSh
  set AC : Matrix (Fin n) (Fin n) ℂ := (matOfList n n SA A).map Complex.ofReal
  set QC : Matrix (Fin n) (Fin n) ℂ := (cmatOfList n n SQ QreT QimT)ᵀ
  set RC : Matrix (Fin n) (Fin n) ℂ := cmatOfList n n SR Rre Rim
  have hGeq : cmatOfList n n (SR * SQ) Gre Gim = RC * QC :=
    mulCMatT_complex hSR hSQ hRre hRim hQre hQim
  have hAQeq : (cmatOfList n n (SQ * SA) AQreT AQimT)ᵀ = AC * QC := by
    ext i j
    have h1 := mulMatT_real hSQ hSA hQre hA
    have h2 := mulMatT_real hSQ hSA hQim hA
    have h1e := congrFun (congrFun h1 j) i
    have h2e := congrFun (congrFun h2 j) i
    simp only [matOfList, of_apply, mul_apply] at h1e h2e
    apply Complex.ext
    · rw [transpose_apply, cmatOfList_re, h1e, Matrix.mul_apply]
      conv_rhs => rw [Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [AC, QC, map_apply, transpose_apply, matOfList, of_apply, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, cmatOfList_re, cmatOfList_im, zero_mul, sub_zero]
      ring
    · rw [transpose_apply, cmatOfList_im, h2e, Matrix.mul_apply]
      conv_rhs => rw [Matrix.mul_apply, Complex.im_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [AC, QC, map_apply, transpose_apply, matOfList, of_apply, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, cmatOfList_re, cmatOfList_im, zero_mul, add_zero]
      ring
  have hMeq : cmatOfList n n (SR * (SQ * SA)) Mre Mim = RC * AC * QC := by
    rw [mulCMatT_complex hSR (Nat.mul_pos hSQ hSA) hRre hRim hAQreSh hAQimSh, hAQeq, Matrix.mul_assoc]
  -- Extract row checks from goRows
  have hgoRows : ∀ (i0 : ℕ) (gres gims mres mims : List (List Int)) (lrs lis : List Int) (rns : List ℕ),
      nsEigIntCheck.goRows SA SLam radDen (SA : Int) (SLam : Int) i0 gres gims mres mims lrs lis rns = true →
      ∀ (k : ℕ) (_ : k < gres.length) (_ : k < gims.length) (_ : k < mres.length) (_ : k < mims.length)
        (_ : k < lrs.length) (_ : k < lis.length) (_ : k < rns.length),
        nsEigIntCheck.goRows.goCols SA SLam radDen (SA : Int) (SLam : Int) (i0 + k) (lrs.getD k 0) (lis.getD k 0)
          (rns.getD k 0) 0 0 0 0 (gres.getD k []) (gims.getD k []) (mres.getD k []) (mims.getD k []) = true := by
    intro i0 gres
    induction gres generalizing i0 with
    | nil => intro _ _ _ _ _ _ _ k hk; simp at hk
    | cons greR gres' ih =>
      intro gims mres mims lrs lis rns hr
      cases gims with | nil => contradiction | cons gimR gims' =>
      cases mres with | nil => contradiction | cons mreR mres' =>
      cases mims with | nil => contradiction | cons mimR mims' =>
      cases lrs with | nil => contradiction | cons lr lrs' =>
      cases lis with | nil => contradiction | cons li lis' =>
      cases rns with | nil => contradiction | cons rn rns' =>
      unfold nsEigIntCheck.goRows at hr
      split_ifs at hr with hc
      intro k h1 h2 h3 h4 h5 h6 h7
      cases k with
      | zero => simpa [getD_cons_zero] using hc
      | succ k' =>
        have := ih (i0 + 1) gims' mres' mims' lrs' lis' rns' hr k'
          (by simpa using h1) (by simpa using h2) (by simpa using h3) (by simpa using h4)
          (by simpa using h5) (by simpa using h6) (by simpa using h7)
        simpa [getD_cons_succ, Nat.add_assoc, Nat.add_comm 1 k'] using this
  have hSRQpos : (0 : ℝ) < ((SR * SQ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hSR hSQ)
  have hSApos : (0 : ℝ) < (SA : ℝ) := Nat.cast_pos.mpr hSA
  have hSLampos : (0 : ℝ) < (SLam : ℝ) := Nat.cast_pos.mpr hSLam
  have hRDpos : (0 : ℝ) < (radDen : ℝ) := Nat.cast_pos.mpr hRD
  have hRowData : ∀ i : Fin n,
      (∑ j ∈ Finset.univ.erase i, (|((Gre.getD i.1 []).getD j.1 0 : ℝ)| + |((Gim.getD i.1 []).getD j.1 0 : ℝ)|)) <
        |((Gre.getD i.1 []).getD i.1 0 : ℝ)| ∧
      (∑ j : Fin n,
        (|(SLam : ℝ) * ((Mre.getD i.1 []).getD j.1 0 : ℝ) -
            (SA : ℝ) * ((lamRe.getD i.1 0 : ℝ) * ((Gre.getD i.1 []).getD j.1 0 : ℝ) -
              (lamIm.getD i.1 0 : ℝ) * ((Gim.getD i.1 []).getD j.1 0 : ℝ))| +
         |(SLam : ℝ) * ((Mim.getD i.1 []).getD j.1 0 : ℝ) -
            (SA : ℝ) * ((lamRe.getD i.1 0 : ℝ) * ((Gim.getD i.1 []).getD j.1 0 : ℝ) +
              (lamIm.getD i.1 0 : ℝ) * ((Gre.getD i.1 []).getD j.1 0 : ℝ))|)) * (radDen : ℝ) ≤
      (radNums.getD i.1 0 : ℝ) * ((SLam : ℝ) * (SA : ℝ) *
        (|((Gre.getD i.1 []).getD i.1 0 : ℝ)| -
          ∑ j ∈ Finset.univ.erase i, (|((Gre.getD i.1 []).getD j.1 0 : ℝ)| + |((Gim.getD i.1 []).getD j.1 0 : ℝ)|))) := by
    intro i
    have hcol := hgoRows 0 Gre Gim Mre Mim lamRe lamIm radNums hRows i.1
      ((hasShape_iff.mp hGreSh).1.symm ▸ i.2) ((hasShape_iff.mp hGimSh).1.symm ▸ i.2)
      ((hasShape_iff.mp hMreSh).1.symm ▸ i.2) ((hasShape_iff.mp hMimSh).1.symm ▸ i.2)
      (hlrLen.symm ▸ i.2) (hliLen.symm ▸ i.2) (hrLen.symm ▸ i.2)
    simp only [Nat.zero_add] at hcol
    have hGrL : (Gre.getD i.1 []).length = n := (hasShape_iff.mp hGreSh).2 i.1 i.2
    have hGiL : (Gim.getD i.1 []).length = n := (hasShape_iff.mp hGimSh).2 i.1 i.2
    have hMrL : (Mre.getD i.1 []).length = n := (hasShape_iff.mp hMreSh).2 i.1 i.2
    have hMiL : (Mim.getD i.1 []).length = n := (hasShape_iff.mp hMimSh).2 i.1 i.2
    obtain ⟨h1, h2⟩ := nsEigIntCheck_goCols SA SLam i.1 (lamRe.getD i.1 0) (lamIm.getD i.1 0) 0
      (Gre.getD i.1 []) (Gim.getD i.1 []) (Mre.getD i.1 []) (Mim.getD i.1 [])
      0 0 0 radDen (radNums.getD i.1 0) (by omega) (by omega) (by omega) hcol
    have hiLt : i.1 < (Gre.getD i.1 []).length := by omega
    simp only [Nat.zero_add, Nat.zero_le, true_and, hiLt, ↓reduceIte, Nat.sub_zero,
      Nat.cast_zero, zero_add] at h1 h2
    rw [sum_erase_eq_sum_ite hGrL i (fun j => |((Gre.getD i.1 []).getD j 0 : ℝ)| + |((Gim.getD i.1 []).getD j 0 : ℝ)|)]
    rw [sum_fin_eq_of_eq hGrL (fun j =>
      |(SLam : ℝ) * ((Mre.getD i.1 []).getD j 0 : ℝ) -
          (SA : ℝ) * ((lamRe.getD i.1 0 : ℝ) * ((Gre.getD i.1 []).getD j 0 : ℝ) -
            (lamIm.getD i.1 0 : ℝ) * ((Gim.getD i.1 []).getD j 0 : ℝ))| +
      |(SLam : ℝ) * ((Mim.getD i.1 []).getD j 0 : ℝ) -
          (SA : ℝ) * ((lamRe.getD i.1 0 : ℝ) * ((Gim.getD i.1 []).getD j 0 : ℝ) +
            (lamIm.getD i.1 0 : ℝ) * ((Gre.getD i.1 []).getD j 0 : ℝ))|)]
    exact ⟨h1, h2⟩
  have hGdom : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, ‖(RC * QC) i j‖ < ‖(RC * QC) i i‖ := by
    intro i
    rw [← hGeq]
    have hoff : ∑ j ∈ Finset.univ.erase i, ‖cmatOfList n n (SR * SQ) Gre Gim i j‖ ≤
        (∑ j ∈ Finset.univ.erase i, (|((Gre.getD i.1 []).getD j.1 0 : ℝ)| + |((Gim.getD i.1 []).getD j.1 0 : ℝ)|)) /
          ((SR * SQ : ℕ) : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun j _ => ?_
      have hb := complex_norm_le_abs_re_add_abs_im (cmatOfList n n (SR * SQ) Gre Gim i j)
      rw [cmatOfList_re, cmatOfList_im, abs_div, abs_div, abs_of_pos hSRQpos, ← add_div] at hb
      exact hb
    have hdiag : |((Gre.getD i.1 []).getD i.1 0 : ℝ)| / ((SR * SQ : ℕ) : ℝ) ≤
        ‖cmatOfList n n (SR * SQ) Gre Gim i i‖ := by
      have hb := Complex.abs_re_le_norm (cmatOfList n n (SR * SQ) Gre Gim i i)
      rw [cmatOfList_re, abs_div, abs_of_pos hSRQpos] at hb
      exact hb
    exact lt_of_le_of_lt hoff (lt_of_lt_of_le (div_lt_div_of_pos_right (hRowData i).1 hSRQpos) hdiag)
  let lamsC : Fin n → ℂ := fun k =>
    (((lamRe.getD k.1 0 : ℝ) / (SLam : ℝ) : ℂ) + ((lamIm.getD k.1 0 : ℝ) / (SLam : ℝ) : ℂ) * Complex.I)
  obtain ⟨i, hi⟩ := generalized_gershgorin AC QC RC lamsC hGdom hμ
  refine ⟨i, ?_⟩
  rw [← hGeq, ← hMeq] at hi
  obtain ⟨hdomI, hresI⟩ := hRowData i
  have hMargLow : (|((Gre.getD i.1 []).getD i.1 0 : ℝ)| -
        ∑ j ∈ Finset.univ.erase i, (|((Gre.getD i.1 []).getD j.1 0 : ℝ)| + |((Gim.getD i.1 []).getD j.1 0 : ℝ)|)) /
        ((SR * SQ : ℕ) : ℝ) ≤
      ‖cmatOfList n n (SR * SQ) Gre Gim i i‖ -
        ∑ j ∈ Finset.univ.erase i, ‖cmatOfList n n (SR * SQ) Gre Gim i j‖ := by
    rw [sub_div, Finset.sum_div]
    have hdiag : |((Gre.getD i.1 []).getD i.1 0 : ℝ)| / ((SR * SQ : ℕ) : ℝ) ≤
        ‖cmatOfList n n (SR * SQ) Gre Gim i i‖ := by
      have hb := Complex.abs_re_le_norm (cmatOfList n n (SR * SQ) Gre Gim i i)
      rw [cmatOfList_re, abs_div, abs_of_pos hSRQpos] at hb
      exact hb
    have hoff : ∑ j ∈ Finset.univ.erase i, ‖cmatOfList n n (SR * SQ) Gre Gim i j‖ ≤
        ∑ j ∈ Finset.univ.erase i, (|((Gre.getD i.1 []).getD j.1 0 : ℝ)| + |((Gim.getD i.1 []).getD j.1 0 : ℝ)|) /
          ((SR * SQ : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hb := complex_norm_le_abs_re_add_abs_im (cmatOfList n n (SR * SQ) Gre Gim i j)
      rw [cmatOfList_re, cmatOfList_im, abs_div, abs_div, abs_of_pos hSRQpos, ← add_div] at hb
      exact hb
    linarith
  have hResUp : ∑ j : Fin n, ‖cmatOfList n n (SR * (SQ * SA)) Mre Mim i j -
        lamsC i * cmatOfList n n (SR * SQ) Gre Gim i j‖ ≤
      (∑ j : Fin n,
        (|(SLam : ℝ) * ((Mre.getD i.1 []).getD j.1 0 : ℝ) -
            (SA : ℝ) * ((lamRe.getD i.1 0 : ℝ) * ((Gre.getD i.1 []).getD j.1 0 : ℝ) -
              (lamIm.getD i.1 0 : ℝ) * ((Gim.getD i.1 []).getD j.1 0 : ℝ))| +
         |(SLam : ℝ) * ((Mim.getD i.1 []).getD j.1 0 : ℝ) -
            (SA : ℝ) * ((lamRe.getD i.1 0 : ℝ) * ((Gim.getD i.1 []).getD j.1 0 : ℝ) +
              (lamIm.getD i.1 0 : ℝ) * ((Gre.getD i.1 []).getD j.1 0 : ℝ))|)) /
        ((SLam : ℝ) * (SA : ℝ) * ((SR * SQ : ℕ) : ℝ)) := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun j _ => ?_
    have hb := complex_norm_le_abs_re_add_abs_im
      (cmatOfList n n (SR * (SQ * SA)) Mre Mim i j - lamsC i * cmatOfList n n (SR * SQ) Gre Gim i j)
    have hdenPos : (0 : ℝ) < (SLam : ℝ) * (SA : ℝ) * ((SR * SQ : ℕ) : ℝ) := by positivity
    have hreEq : (cmatOfList n n (SR * (SQ * SA)) Mre Mim i j - lamsC i * cmatOfList n n (SR * SQ) Gre Gim i j).re =
        ((SLam : ℝ) * ((Mre.getD i.1 []).getD j.1 0 : ℝ) -
          (SA : ℝ) * ((lamRe.getD i.1 0 : ℝ) * ((Gre.getD i.1 []).getD j.1 0 : ℝ) -
            (lamIm.getD i.1 0 : ℝ) * ((Gim.getD i.1 []).getD j.1 0 : ℝ))) /
        ((SLam : ℝ) * (SA : ℝ) * ((SR * SQ : ℕ) : ℝ)) := by
      have hlr : (lamsC i).re = (lamRe.getD i.1 0 : ℝ) / (SLam : ℝ) := by simp [lamsC, ← Complex.ofReal_div]
      have hli : (lamsC i).im = (lamIm.getD i.1 0 : ℝ) / (SLam : ℝ) := by simp [lamsC, ← Complex.ofReal_div]
      rw [Complex.sub_re, Complex.mul_re, cmatOfList_re, cmatOfList_re, cmatOfList_im, hlr, hli]
      push_cast
      field_simp [hSLampos.ne', hSApos.ne', (Nat.cast_pos.mpr hSR).ne', (Nat.cast_pos.mpr hSQ).ne']
    have himEq : (cmatOfList n n (SR * (SQ * SA)) Mre Mim i j - lamsC i * cmatOfList n n (SR * SQ) Gre Gim i j).im =
        ((SLam : ℝ) * ((Mim.getD i.1 []).getD j.1 0 : ℝ) -
          (SA : ℝ) * ((lamRe.getD i.1 0 : ℝ) * ((Gim.getD i.1 []).getD j.1 0 : ℝ) +
            (lamIm.getD i.1 0 : ℝ) * ((Gre.getD i.1 []).getD j.1 0 : ℝ))) /
        ((SLam : ℝ) * (SA : ℝ) * ((SR * SQ : ℕ) : ℝ)) := by
      have hlr : (lamsC i).re = (lamRe.getD i.1 0 : ℝ) / (SLam : ℝ) := by simp [lamsC, ← Complex.ofReal_div]
      have hli : (lamsC i).im = (lamIm.getD i.1 0 : ℝ) / (SLam : ℝ) := by simp [lamsC, ← Complex.ofReal_div]
      rw [Complex.sub_im, Complex.mul_im, cmatOfList_im, cmatOfList_re, cmatOfList_im, hlr, hli]
      push_cast
      field_simp [hSLampos.ne', hSApos.ne', (Nat.cast_pos.mpr hSR).ne', (Nat.cast_pos.mpr hSQ).ne']
    rw [hreEq, himEq, abs_div, abs_div, abs_of_pos hdenPos, ← add_div] at hb
    exact hb
  have hcomb : ‖μ - lamsC i‖ * ((|((Gre.getD i.1 []).getD i.1 0 : ℝ)| -
        ∑ j ∈ Finset.univ.erase i, (|((Gre.getD i.1 []).getD j.1 0 : ℝ)| + |((Gim.getD i.1 []).getD j.1 0 : ℝ)|)) /
        ((SR * SQ : ℕ) : ℝ)) ≤
      (∑ j : Fin n,
        (|(SLam : ℝ) * ((Mre.getD i.1 []).getD j.1 0 : ℝ) -
            (SA : ℝ) * ((lamRe.getD i.1 0 : ℝ) * ((Gre.getD i.1 []).getD j.1 0 : ℝ) -
              (lamIm.getD i.1 0 : ℝ) * ((Gim.getD i.1 []).getD j.1 0 : ℝ))| +
         |(SLam : ℝ) * ((Mim.getD i.1 []).getD j.1 0 : ℝ) -
            (SA : ℝ) * ((lamRe.getD i.1 0 : ℝ) * ((Gim.getD i.1 []).getD j.1 0 : ℝ) +
              (lamIm.getD i.1 0 : ℝ) * ((Gre.getD i.1 []).getD j.1 0 : ℝ))|)) /
        ((SLam : ℝ) * (SA : ℝ) * ((SR * SQ : ℕ) : ℝ)) :=
    le_trans (mul_le_mul_of_nonneg_left hMargLow (norm_nonneg _)) (le_trans hi hResUp)
  have hmul := mul_le_mul_of_nonneg_right hcomb
    (le_of_lt (show (0 : ℝ) < (SLam : ℝ) * (SA : ℝ) * ((SR * SQ : ℕ) : ℝ) by positivity))
  have hsimpL : ‖μ - lamsC i‖ * ((|((Gre.getD i.1 []).getD i.1 0 : ℝ)| -
        ∑ j ∈ Finset.univ.erase i, (|((Gre.getD i.1 []).getD j.1 0 : ℝ)| + |((Gim.getD i.1 []).getD j.1 0 : ℝ)|)) /
        ((SR * SQ : ℕ) : ℝ)) * ((SLam : ℝ) * (SA : ℝ) * ((SR * SQ : ℕ) : ℝ)) =
      ‖μ - lamsC i‖ * ((SLam : ℝ) * (SA : ℝ) * (|((Gre.getD i.1 []).getD i.1 0 : ℝ)| -
        ∑ j ∈ Finset.univ.erase i, (|((Gre.getD i.1 []).getD j.1 0 : ℝ)| + |((Gim.getD i.1 []).getD j.1 0 : ℝ)|))) := by
    field_simp [hSRQpos.ne']
  rw [hsimpL, div_mul_cancel₀ _ (by positivity)] at hmul
  rw [le_div_iff₀ hRDpos]
  have hposFac : 0 < (SLam : ℝ) * (SA : ℝ) * (|((Gre.getD i.1 []).getD i.1 0 : ℝ)| -
      ∑ j ∈ Finset.univ.erase i, (|((Gre.getD i.1 []).getD j.1 0 : ℝ)| + |((Gim.getD i.1 []).getD j.1 0 : ℝ)|)) := by
    have : 0 < |((Gre.getD i.1 []).getD i.1 0 : ℝ)| -
        ∑ j ∈ Finset.univ.erase i, (|((Gre.getD i.1 []).getD j.1 0 : ℝ)| + |((Gim.getD i.1 []).getD j.1 0 : ℝ)|) := by
      linarith
    positivity
  nlinarith

/-! ### 7. Soundness of Sparse Matrix Checkers (`spDiagDomSolveCheck`, `spPosDefCheck`, `spLinSolveVecCheck`) -/

lemma spRowWF_strict {cols : ℕ} :
    ∀ (row : List (Nat × Int)), spRowWF cols row = true →
      (∀ p ∈ row, p.1 < cols) ∧ row.Pairwise (fun a b => a.1 < b.1)
  | [], _ => ⟨fun _ h => by simp at h, List.Pairwise.nil⟩
  | (c, v) :: rest, h => by
    simp only [spRowWF, Bool.and_eq_true, decide_eq_true_eq] at h
    have hgo : ∀ (prev : ℕ) (rs : List (Nat × Int)),
        spRowWF.go cols prev rs = true →
        (∀ p ∈ rs, prev < p.1 ∧ p.1 < cols) ∧ rs.Pairwise (fun a b => a.1 < b.1) := by
      intro prev rs
      induction rs generalizing prev with
      | nil => intro _; exact ⟨fun _ h => by simp at h, List.Pairwise.nil⟩
      | cons q qs ih =>
        intro hq
        unfold spRowWF.go at hq
        split_ifs at hq with hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨h1, h2⟩ := ih q.1 hq
        refine ⟨fun p hp => ?_, List.Pairwise.cons (fun p hp => (h1 p hp).1) h2⟩
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hc
        · exact ⟨lt_trans hc.1 (h1 p hp').1, (h1 p hp').2⟩
    obtain ⟨h1, h2⟩ := hgo c rest h.2
    refine ⟨fun p hp => ?_, List.Pairwise.cons (fun p hp => (h1 p hp).1) h2⟩
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact h.1
    · exact (h1 p hp').2

lemma spLookup_of_gt {row : List (Nat × Int)} {j : ℕ}
    (h : ∀ p ∈ row, j < p.1) : spLookup row j = 0 := by
  induction row with
  | nil => rfl
  | cons p ps ih =>
    have hlt : j < p.1 := h p (List.mem_cons_self ..)
    have hne : (p.1 == j) = false := beq_false_of_ne (by omega)
    simp only [spLookup, hne, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))

lemma spDotDense_go_eq {n : ℕ} (idx : ℕ) (r : List (Nat × Int)) (xs : List Int) (acc : Int)
    (hlen : idx + xs.length = n)
    (hbounds : ∀ p ∈ r, idx ≤ p.1 ∧ p.1 < n)
    (hpw : r.Pairwise (fun a b => a.1 < b.1)) :
    (spDotDense.go idx r acc xs : ℝ) =
      (acc : ℝ) + ∑ t : Fin xs.length, (spLookup r (idx + t.1) : ℝ) * (xs.getD t.1 0 : ℝ) := by
  induction xs generalizing idx r acc with
  | nil =>
    simp [spDotDense.go]
  | cons xh xts ih =>
    cases r with
    | nil =>
      simp [spDotDense.go, spLookup]
    | cons p rs =>
      rcases p with ⟨c, v⟩
      unfold spDotDense.go
      have hcB := hbounds (c, v) (List.mem_cons_self ..)
      have hpw' := List.pairwise_cons.mp hpw
      by_cases hci : c = idx
      · subst hci
        simp only [beq_self_eq_true, ↓reduceIte]
        have hrsB : ∀ q ∈ rs, c + 1 ≤ q.1 ∧ q.1 < n := fun q hq =>
          ⟨by have := hpw'.1 q hq; omega, (hbounds q (List.mem_cons_of_mem _ hq)).2⟩
        rw [ih (c + 1) rs (acc + v * xh) (by simp at hlen; omega) hrsB hpw'.2]
        rw [List.length_cons, Fin.sum_univ_succ]
        simp only [Fin.val_zero, Nat.add_zero, getD_cons_zero, spLookup, beq_self_eq_true,
          ↓reduceIte, Int.cast_add, Int.cast_mul, Fin.val_succ, getD_cons_succ]
        have htail : ∑ x : Fin xts.length, (spLookup rs (c + 1 + x.1) : ℝ) * (xts.getD x.1 0 : ℝ) =
            ∑ x : Fin xts.length, (spLookup ((c, v) :: rs) (c + (x.1 + 1)) : ℝ) * (xts.getD x.1 0 : ℝ) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          have hne : (c == c + (x.1 + 1)) = false := beq_false_of_ne (by omega)
          simp only [spLookup, hne, Bool.false_eq_true, ↓reduceIte]
          have hidx : c + 1 + x.1 = c + (x.1 + 1) := by omega
          rw [hidx]
        rw [htail]; simp only [spLookup]; ring
      · have hbf : (c == idx) = false := beq_false_of_ne hci
        have hlt : idx < c := by omega
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, hlt]
        have hAllB : ∀ q ∈ (c, v) :: rs, idx + 1 ≤ q.1 ∧ q.1 < n := fun q hq => by
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact ⟨by omega, hcB.2⟩
          · exact ⟨by have := hpw'.1 q hq'; omega, (hbounds q (List.mem_cons_of_mem _ hq')).2⟩
        rw [ih (idx + 1) ((c, v) :: rs) acc (by simp at hlen; omega) hAllB hpw]
        rw [List.length_cons, Fin.sum_univ_succ]
        simp only [Fin.val_zero, Nat.add_zero, getD_cons_zero, Fin.val_succ, getD_cons_succ]
        have hlu0 : spLookup ((c, v) :: rs) idx = 0 :=
          spLookup_of_gt fun q hq => by
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact hlt
            · have := hpw'.1 q hq'; omega
        have htail : ∑ x : Fin xts.length, (spLookup ((c, v) :: rs) (idx + 1 + x.1) : ℝ) * (xts.getD x.1 0 : ℝ) =
            ∑ x : Fin xts.length, (spLookup ((c, v) :: rs) (idx + (x.1 + 1)) : ℝ) * (xts.getD x.1 0 : ℝ) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          have hidx : idx + 1 + x.1 = idx + (x.1 + 1) := by omega
          rw [hidx]
        rw [hlu0, htail]; simp

lemma spDotDense_eq_sum {n : ℕ} {row : List (Nat × Int)} {x : List Int}
    (hrow : spRowWF n row = true) (hx : x.length = n) :
    (spDotDense row x : ℝ) = ∑ j : Fin n, (spLookup row j.1 : ℝ) * (x.getD j.1 0 : ℝ) := by
  obtain ⟨hB, hpw⟩ := spRowWF_strict row hrow
  have h := spDotDense_go_eq (n := n) 0 row x 0 (by omega)
    (fun p hp => ⟨Nat.zero_le _, hB p hp⟩) hpw
  simp only [Int.cast_zero, zero_add, Nat.zero_add] at h
  rw [spDotDense, h]
  exact (sum_fin_eq_of_eq hx (fun j => (spLookup row j : ℝ) * (x.getD j 0 : ℝ))).symm

lemma spMulVec_real {m n SA SX : ℕ} (hSA : 0 < SA) (hSX : 0 < SX)
    {A : List (List (Nat × Int))} {x : List Int}
    (hA : spMatWF m n A = true) (hx : x.length = n) :
    (spMulVec A x).length = m ∧
    vecOfList m (SA * SX) (spMulVec A x) = spMatOfList m n SA A *ᵥ vecOfList n SX x := by
  simp only [spMatWF, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hA
  refine ⟨by simp [spMulVec, hA.1], ?_⟩
  ext i
  have hi : i.1 < A.length := hA.1 ▸ i.2
  have hrowWF : spRowWF n (A.getD i.1 []) = true := by
    have : A.getD i.1 [] = A[i.1] := by simp [List.getD, hi]
    rw [this]; exact hA.2 _ (List.getElem_mem hi)
  simp only [vecOfList, mulVec, dotProduct, spMatOfList, of_apply]
  rw [getD_eq_getElem (l := spMulVec A x) (by simpa [spMulVec] using hi)]
  simp only [spMulVec, List.getElem_map]
  have hget : A.getD i.1 [] = A[i.1] := getD_eq_getElem hi []
  rw [← hget, spDotDense_eq_sum hrowWF hx, Nat.cast_mul, Finset.sum_div]
  have hSA' : (SA : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hSX' : (SX : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine Finset.sum_congr rfl fun j _ => by field_simp [hSA', hSX']

lemma spRowDiagOff_spec {n : ℕ} {i : Fin n} {row : List (Nat × Int)}
    (hrow : spRowWF n row = true) :
    (spRowDiagOff i.1 row).1 = spLookup row i.1 ∧
    ((spRowDiagOff i.1 row).2 : ℝ) = ∑ j ∈ Finset.univ.erase i, |(spLookup row j.1 : ℝ)| := by
  obtain ⟨hB, hpw⟩ := spRowWF_strict row hrow
  have hgo : ∀ (diag : Int) (off : ℕ) (rs : List (Nat × Int)),
      (∀ p ∈ rs, p.1 < n) → rs.Pairwise (fun a b => a.1 < b.1) →
      (spRowDiagOff.go i.1 diag off rs).1 = (if spLookup rs i.1 = 0 ∧ ∀ p ∈ rs, p.1 ≠ i.1 then diag else spLookup rs i.1) ∧
      ((spRowDiagOff.go i.1 diag off rs).2 : ℝ) =
        (off : ℝ) + ∑ j ∈ Finset.univ.erase i, |(spLookup rs j.1 : ℝ)| := by
    intro diag off rs
    induction rs generalizing diag off with
    | nil =>
      intro _ _
      simp [spRowDiagOff.go, spLookup]
    | cons p rs' ih =>
      rcases p with ⟨c, v⟩
      intro hB' hpw'
      have hpwC := List.pairwise_cons.mp hpw'
      have hB'' : ∀ q ∈ rs', q.1 < n := fun q hq => hB' q (List.mem_cons_of_mem _ hq)
      have hnotIn : ∀ q ∈ rs', q.1 ≠ c := fun q hq => ne_of_gt (hpwC.1 q hq)
      unfold spRowDiagOff.go
      by_cases hci : c = i.1
      · simp only [hci, beq_self_eq_true, ↓reduceIte]
        obtain ⟨hd, ho⟩ := ih v off hB'' hpwC.2
        have hnotI : ∀ q ∈ rs', q.1 ≠ i.1 := fun q hq => hci ▸ hnotIn q hq
        have hlu0 : spLookup rs' i.1 = 0 := spLookup_of_gt fun q hq => hci ▸ hpwC.1 q hq
        rw [hd, ho]
        refine ⟨?_, ?_⟩
        · rw [hlu0]
          have hcond : (0 : Int) = 0 ∧ ∀ q ∈ rs', q.1 ≠ i.1 := ⟨rfl, hnotI⟩
          rw [if_pos hcond]
          have hnotC : ¬ (spLookup ((i.1, v) :: rs') i.1 = 0 ∧ ∀ p ∈ (i.1, v) :: rs', p.1 ≠ i.1) :=
            fun hc => hc.2 (i.1, v) (List.mem_cons_self ..) rfl
          rw [if_neg hnotC]
          simp [spLookup, hci]
        · congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          have hji : i.1 ≠ j.1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h.symm)
          have hne : (c == j.1) = false := beq_false_of_ne (by omega)
          simp [spLookup, hne, hji]
      · have hbf : (c == i.1) = false := beq_false_of_ne hci
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hd, ho⟩ := ih diag (off + v.natAbs) hB'' hpwC.2
        rw [hd, ho]
        refine ⟨?_, ?_⟩
        · simp only [spLookup, hbf, Bool.false_eq_true, ↓reduceIte]
          by_cases hcond : spLookup rs' i.1 = 0 ∧ ∀ q ∈ rs', q.1 ≠ i.1
          · have hcond' : spLookup rs' i.1 = 0 ∧ ∀ p ∈ (c, v) :: rs', p.1 ≠ i.1 :=
              ⟨hcond.1, fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact hci; exact hcond.2 p hp'⟩
            rw [if_pos hcond, if_pos hcond']
          · have hcond' : ¬ (spLookup rs' i.1 = 0 ∧ ∀ p ∈ (c, v) :: rs', p.1 ≠ i.1) :=
              fun ⟨a, b⟩ => hcond ⟨a, fun q hq => b q (List.mem_cons_of_mem _ hq)⟩
            rw [if_neg hcond, if_neg hcond']
        · have hcFin : (⟨c, hB' (c, v) (List.mem_cons_self ..)⟩ : Fin n) ∈ Finset.univ.erase i :=
            Finset.mem_erase.mpr ⟨fun h => hci (congrArg Fin.val h), Finset.mem_univ _⟩
          have hsplit : ∑ j ∈ Finset.univ.erase i, |(spLookup ((c, v) :: rs') j.1 : ℝ)| =
              |(v : ℝ)| + ∑ j ∈ Finset.univ.erase i, |(spLookup rs' j.1 : ℝ)| := by
            rw [← Finset.add_sum_erase (Finset.univ.erase i) _ hcFin,
              ← Finset.add_sum_erase (Finset.univ.erase i) (fun j : Fin n => |(spLookup rs' j.1 : ℝ)|) hcFin]
            have hzeroC : spLookup rs' c = 0 := spLookup_of_gt fun q hq => hpwC.1 q hq
            simp only [spLookup, beq_self_eq_true, ↓reduceIte, hzeroC, Int.cast_zero, abs_zero, zero_add]
            congr 1
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjc : j.1 ≠ c := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
            have hne : (c == j.1) = false := beq_false_of_ne (Ne.symm hjc)
            simp [spLookup, hne]
          rw [hsplit]
          simp only [Nat.cast_add, natAbs_cast_real]
          ring
  obtain ⟨hd, ho⟩ := hgo 0 0 row hB hpw
  rw [spRowDiagOff]
  refine ⟨?_, by simpa using ho⟩
  rw [hd]
  split_ifs with hc
  · exact hc.1.symm
  · rfl

/-- **Sparse PosDef soundness** (`O(nnz)`): for any symmetric real matrix matching `spA`,
    if `spPosDefCheck` passes, `spMatOfList n n SA spA` is positive definite. -/
theorem spPosDefCheck_sound {n SA : ℕ} (hSA : 0 < SA) {spA : List (List (Nat × Int))}
    (hsym : (spMatOfList n n SA spA)ᵀ = spMatOfList n n SA spA)
    (h : spPosDefCheck n spA = true) :
    (spMatOfList n n SA spA).PosDef := by
  unfold spPosDefCheck at h
  split_ifs at h with hwf
  have hwf' : spMatWF n n spA = true := by
    cases hw : spMatWF n n spA
    · exfalso; exact hwf (by simp [hw])
    · rfl
  have hgo : ∀ (i0 : ℕ) (rows : List (List (Nat × Int))),
      spPosDefCheck.go i0 rows = true →
      ∀ (k : ℕ) (_ : k < rows.length),
        (spRowDiagOff (i0 + k) (rows.getD k [])).1 > ((spRowDiagOff (i0 + k) (rows.getD k [])).2 : Int) := by
    intro i0 rows
    induction rows generalizing i0 with
    | nil => intro _ k hk; simp at hk
    | cons r rs ih =>
      intro hr k hk
      unfold spPosDefCheck.go at hr
      dsimp only at hr
      split_ifs at hr with hgt
      · cases k with
        | zero => simpa [getD_cons_zero] using hgt
        | succ k' =>
          have := ih (i0 + 1) hr k' (by simpa using hk)
          simpa [getD_cons_succ, Nat.add_assoc, Nat.add_comm 1 k'] using this
  apply posDef_of_strictDiagDom hsym
  intro i
  simp only [spMatWF, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hwf'
  have hi : i.1 < spA.length := hwf'.1 ▸ i.2
  have hrowWF : spRowWF n (spA.getD i.1 []) = true := by
    have : spA.getD i.1 [] = spA[i.1] := by simp [List.getD, hi]
    rw [this]; exact hwf'.2 _ (List.getElem_mem hi)
  have hgt := hgo 0 spA h i.1 hi
  simp only [Nat.zero_add] at hgt
  obtain ⟨hd, ho⟩ := spRowDiagOff_spec (i := i) hrowWF
  rw [hd] at hgt
  have hgtR : ((spRowDiagOff i.1 (spA.getD i.1 [])).2 : ℝ) < (spLookup (spA.getD i.1 []) i.1 : ℝ) := by
    exact_mod_cast hgt
  rw [ho] at hgtR
  have hSApos : (0 : ℝ) < (SA : ℝ) := Nat.cast_pos.mpr hSA
  have hsum : ∑ j ∈ Finset.univ.erase i, |spMatOfList n n SA spA i j| =
      (∑ j ∈ Finset.univ.erase i, |(spLookup (spA.getD i.1 []) j.1 : ℝ)|) / (SA : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => by simp [spMatOfList, abs_div, abs_of_pos hSApos]
  rw [hsum]
  simp only [spMatOfList, of_apply]
  exact div_lt_div_of_pos_right hgtR hSApos

/-- **Sparse diagonally-dominant linear solve soundness** (`O(n * nnz)`, no dense `R`):
    if `spDiagDomSolveCheck` passes, then `A` is invertible and
    `∀ i, |(A⁻¹ *ᵥ b) i - x̃ i| ≤ errNum / errDen`. -/
theorem spDiagDomSolveCheck_sound {n SA SB SX rhoNum rhoDen errNum errDen : ℕ}
    {spA : List (List (Nat × Int))} {b x : List Int}
    (h : spDiagDomSolveCheck n SA SB SX spA b x rhoNum rhoDen errNum errDen = true) :
    (spMatOfList n n SA spA).det ≠ 0 ∧
    ∀ i : Fin n,
      |((spMatOfList n n SA spA)⁻¹ *ᵥ vecOfList n SB b) i - vecOfList n SX x i| ≤
        (errNum : ℝ) / (errDen : ℝ) := by
  simp only [spDiagDomSolveCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hSA, hSB⟩, hSX⟩, hRD⟩, hED⟩, hRhoLt⟩, hWF⟩, hbLen⟩, hxLen⟩, hGo⟩
  obtain ⟨hAxLen, hAxReal⟩ := spMulVec_real hSA hSX hWF hxLen
  have hgo : ∀ (i0 : ℕ) (rows : List (List (Nat × Int))) (bs axs : List Int),
      spDiagDomSolveCheck.go SB SX rhoNum rhoDen errNum errDen (SA * SX) SB i0 rows bs axs = true →
      ∀ (k : ℕ) (_ : k < rows.length) (_ : k < bs.length) (_ : k < axs.length),
        let (dVal, off) := spRowDiagOff (i0 + k) (rows.getD k [])
        let ri := (((SA * SX : ℕ) : Int) * bs.getD k 0 - (SB : Int) * axs.getD k 0).natAbs
        dVal.natAbs > 0 ∧
        off * rhoDen ≤ rhoNum * dVal.natAbs ∧
        ri * rhoDen * errDen ≤ errNum * SX * SB * dVal.natAbs * (rhoDen - rhoNum) := by
    intro i0 rows
    induction rows generalizing i0 with
    | nil => intro _ _ _ k hk; simp at hk
    | cons r rs ih =>
      intro bs axs hr
      cases bs with | nil => contradiction | cons bi bs' =>
      cases axs with | nil => contradiction | cons axi axs' =>
      unfold spDiagDomSolveCheck.go at hr
      dsimp only at hr
      split_ifs at hr with hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      intro k hk1 hk2 hk3
      cases k with
      | zero => simpa [getD_cons_zero] using ⟨Int.natAbs_ne_zero.mp (Nat.ne_of_gt hc.1.1), hc.1.2, hc.2⟩
      | succ k' =>
        have := ih (i0 + 1) bs' axs' hr k' (by simpa using hk1) (by simpa using hk2) (by simpa using hk3)
        simpa [getD_cons_succ, Nat.add_assoc, Nat.add_comm 1 k'] using this
  set AM := spMatOfList n n SA spA
  set bV := vecOfList n SB b
  set xV := vecOfList n SX x
  -- Precondition with diagonal D⁻¹
  let Dinv : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i => (AM i i)⁻¹
  have hRowProps : ∀ i : Fin n,
      AM i i ≠ 0 ∧
      ∑ j : Fin n, |(1 - Dinv * AM) i j| ≤ (rhoNum : ℝ) / (rhoDen : ℝ) ∧
      |(Dinv *ᵥ (bV - AM *ᵥ xV)) i| ≤
        ((errNum : ℝ) / (errDen : ℝ)) * (1 - (rhoNum : ℝ) / (rhoDen : ℝ)) := by
    intro i
    have hWF' := hWF
    simp only [spMatWF, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hWF'
    have hi : i.1 < spA.length := hWF'.1 ▸ i.2
    have hrowWF : spRowWF n (spA.getD i.1 []) = true := by
      have : spA.getD i.1 [] = spA[i.1] := by simp [List.getD, hi]
      rw [this]; exact hWF'.2 _ (List.getElem_mem hi)
    have hc := hgo 0 spA b (spMulVec spA x) hGo i.1 hi (hbLen.symm ▸ i.2) (hAxLen.symm ▸ i.2)
    simp only [Nat.zero_add] at hc
    obtain ⟨hd, ho⟩ := spRowDiagOff_spec (i := i) hrowWF
    rcases hpair : spRowDiagOff i.1 (spA.getD i.1 []) with ⟨dVal, off⟩
    rw [hpair] at hd ho hc
    dsimp only at hd ho hc
    subst hd
    obtain ⟨hdPos, hoffLe, hresLe⟩ := hc
    have hSApos : (0 : ℝ) < (SA : ℝ) := Nat.cast_pos.mpr hSA
    have hSBpos : (0 : ℝ) < (SB : ℝ) := Nat.cast_pos.mpr hSB
    have hSXpos : (0 : ℝ) < (SX : ℝ) := Nat.cast_pos.mpr hSX
    have hRDpos : (0 : ℝ) < (rhoDen : ℝ) := Nat.cast_pos.mpr hRD
    have hEDpos : (0 : ℝ) < (errDen : ℝ) := Nat.cast_pos.mpr hED
    have hdAbsPos : (0 : ℝ) < |(spLookup (spA.getD i.1 []) i.1 : ℝ)| := by
      rw [← natAbs_cast_real]; exact Nat.cast_pos.mpr hdPos
    have hAMii : AM i i ≠ 0 := by
      simp only [AM, spMatOfList, of_apply]
      exact div_ne_zero (abs_pos.mp hdAbsPos) hSApos.ne'
    refine ⟨hAMii, ?_, ?_⟩
    · have hsum : ∑ j : Fin n, |(1 - Dinv * AM) i j| =
          (∑ j ∈ Finset.univ.erase i, |(spLookup (spA.getD i.1 []) j.1 : ℝ)|) /
            |(spLookup (spA.getD i.1 []) i.1 : ℝ)| := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hdiag0 : (1 - Dinv * AM) i i = 0 := by
          simp [Dinv, Matrix.diagonal_mul, inv_mul_cancel₀ hAMii]
        rw [hdiag0, abs_zero, zero_add, Finset.sum_div]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        simp only [Matrix.sub_apply, Matrix.one_apply_ne hji, zero_sub, abs_neg, Dinv,
          Matrix.diagonal_mul, AM, spMatOfList, of_apply, abs_mul, abs_inv, abs_div,
          abs_of_pos hSApos]
        have hne : |(spLookup (spA.getD i.1 []) i.1 : ℝ)| ≠ 0 := hdAbsPos.ne'
        field_simp [hSApos.ne', hne]
      rw [hsum, div_le_div_iff₀ hdAbsPos hRDpos, ← ho]
      have hNat : ((off * rhoDen : ℕ) : ℝ) ≤ ((rhoNum * (spLookup (spA.getD i.1 []) i.1).natAbs : ℕ) : ℝ) :=
        Nat.cast_le.mpr hoffLe
      push_cast [natAbs_cast_real] at hNat
      linarith
    · have hmv := congrFun hAxReal i
      simp only [vecOfList] at hmv
      have hval : (Dinv *ᵥ (bV - AM *ᵥ xV)) i =
          (((SA * SX : ℕ) : ℝ) * (b.getD i.1 0 : ℝ) - (SB : ℝ) * ((spMulVec spA x).getD i.1 0 : ℝ)) /
          ((SX : ℝ) * (SB : ℝ) * (spLookup (spA.getD i.1 []) i.1 : ℝ)) := by
        have hmv' : (AM *ᵥ xV) i = ((spMulVec spA x).getD i.1 0 : ℝ) / ((SA * SX : ℕ) : ℝ) := hmv.symm
        rw [show (Dinv *ᵥ (bV - AM *ᵥ xV)) i = (AM i i)⁻¹ * (bV i - (AM *ᵥ xV) i) by
          simp [Dinv, Matrix.mulVec_diagonal]]
        rw [hmv']
        simp only [bV, AM, vecOfList, spMatOfList, of_apply]
        push_cast
        have hLne : (spLookup (spA.getD i.1 []) i.1 : ℝ) ≠ 0 := abs_pos.mp hdAbsPos
        have hSAne : (SA : ℝ) ≠ 0 := hSApos.ne'
        have hSBne : (SB : ℝ) ≠ 0 := hSBpos.ne'
        have hSXne : (SX : ℝ) ≠ 0 := hSXpos.ne'
        field_simp [hSAne, hSBne, hSXne, hLne]
      rw [hval, abs_div, abs_mul, abs_mul, abs_of_pos hSXpos, abs_of_pos hSBpos]
      have hNat : ((((((SA * SX : ℕ) : Int) * b.getD i.1 0 - (SB : Int) * (spMulVec spA x).getD i.1 0).natAbs *
            rhoDen * errDen : ℕ) : ℝ)) ≤
          ((errNum * SX * SB * (spLookup (spA.getD i.1 []) i.1).natAbs * (rhoDen - rhoNum) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hresLe
      push_cast [natAbs_cast_real, Nat.cast_sub (le_of_lt hRhoLt)] at hNat
      have hDenPos : (0 : ℝ) < (SX : ℝ) * (SB : ℝ) * |(spLookup (spA.getD i.1 []) i.1 : ℝ)| := by positivity
      rw [div_le_iff₀ hDenPos]
      have hsimp : (errNum : ℝ) / (errDen : ℝ) * (1 - (rhoNum : ℝ) / (rhoDen : ℝ)) *
          ((SX : ℝ) * (SB : ℝ) * |(spLookup (spA.getD i.1 []) i.1 : ℝ)|) =
          ((errNum : ℝ) * (SX : ℝ) * (SB : ℝ) * |(spLookup (spA.getD i.1 []) i.1 : ℝ)| *
            ((rhoDen : ℝ) - (rhoNum : ℝ))) / ((rhoDen : ℝ) * (errDen : ℝ)) := by
        field_simp [hRDpos.ne', hEDpos.ne']
      rw [hsimp, le_div_iff₀ (mul_pos hRDpos hEDpos)]
      have hcast : ((SA * SX : ℕ) : ℝ) = (SA : ℝ) * (SX : ℝ) := Nat.cast_mul SA SX
      rw [← hcast] at hNat
      linarith
  have hρ : (rhoNum : ℝ) / (rhoDen : ℝ) < 1 :=
    (div_lt_one (Nat.cast_pos.mpr hRD)).mpr (Nat.cast_lt.mpr hRhoLt)
  have hdetDA : (Dinv * AM).det ≠ 0 := by
    have := det_one_sub_ne_zero hρ (fun i => (hRowProps i).2.1)
    simpa [sub_sub_cancel] using this
  have hdetA : AM.det ≠ 0 := right_ne_zero_of_mul (Matrix.det_mul Dinv AM ▸ hdetDA)
  refine ⟨hdetA, fun i => ?_⟩
  set xStar := AM⁻¹ *ᵥ bV
  have hAxStar : AM *ᵥ xStar = bV := by
    simp only [xStar, mulVec_mulVec, Matrix.mul_nonsing_inv AM (isUnit_iff_ne_zero.mpr hdetA), one_mulVec]
  have hvw : (1 - (1 - Dinv * AM)) *ᵥ (xStar - xV) = Dinv *ᵥ (bV - AM *ᵥ xV) := by
    rw [sub_sub_cancel, ← mulVec_mulVec, mulVec_sub, hAxStar]
  have herr := mulVec_error_bound hρ (fun k => (hRowProps k).2.1) hvw (fun k => (hRowProps k).2.2) i
  have h1mρ : 0 < 1 - (rhoNum : ℝ) / (rhoDen : ℝ) := by linarith
  exact le_of_mul_le_mul_right herr h1mρ

/-- **General sparse linear solve soundness** (sparse `A` with dense approximate inverse `R`,
    `O(n * nnz)`): requires `spAT` to represent `Aᵀ`. -/
theorem spLinSolveVecCheck_sound {n SA SB SR SX rhoNum zMax errNum errDen : ℕ}
    {spA spAT : List (List (Nat × Int))} {R : List (List Int)} {b x : List Int}
    (hTr : (spMatOfList n n SA spAT)ᵀ = spMatOfList n n SA spA)
    (h : spLinSolveVecCheck n SA SB SR SX spA spAT R b x rhoNum zMax errNum errDen = true) :
    (spMatOfList n n SA spA).det ≠ 0 ∧
    ∀ i : Fin n,
      |((spMatOfList n n SA spA)⁻¹ *ᵥ vecOfList n SB b) i - vecOfList n SX x i| ≤
        (errNum : ℝ) / (errDen : ℝ) := by
  simp only [spLinSolveVecCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hSA, hSB⟩, hSR⟩, hSX⟩, hED⟩, hWFA⟩, hWFAT⟩, hR⟩, hbLen⟩, hxLen⟩, hRhoLt⟩, ⟨hCheckR, ⟨hZm, hBound⟩⟩⟩
  have hSpos : (0 : ℝ) < ((SR * SA : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hSR hSA)
  have hρ : (rhoNum : ℝ) / ((SR * SA : ℕ) : ℝ) < 1 := (div_lt_one hSpos).mpr (Nat.cast_lt.mpr hRhoLt)
  -- Row sum bound from checkR
  have hCheckRgo : ∀ (i0 : ℕ) (rows : List (List Int)),
      spLinSolveVecCheck.checkR SA SR spAT rhoNum i0 rows = true →
      ∀ (k : ℕ) (_ : k < rows.length), spRowErrIminusRA (SR * SA : Int) (i0 + k) (rows.getD k []) spAT ≤ rhoNum := by
    intro i0 rows
    induction rows generalizing i0 with
    | nil => intro _ k hk; simp at hk
    | cons r rs ih =>
      intro hr k hk
      unfold spLinSolveVecCheck.checkR at hr
      split_ifs at hr with hle
      cases k with
      | zero => simpa [getD_cons_zero] using hle
      | succ k' =>
        have := ih (i0 + 1) hr k' (by simpa using hk)
        simpa [getD_cons_succ, Nat.add_assoc, Nat.add_comm 1 k'] using this
  have hSpRowErr : ∀ (i : Fin n),
      (spRowErrIminusRA (SR * SA : Int) i.1 (R.getD i.1 []) spAT : ℝ) =
        ∑ j : Fin n, |(if j.1 = i.1 then ((SR * SA : ℕ) : ℝ) else 0) -
          ∑ k : Fin n, ((R.getD i.1 []).getD k.1 0 : ℝ) * (spLookup (spAT.getD j.1 []) k.1 : ℝ)| := by
    intro i
    have hRlen := (hasShape_iff.mp hR).2 i.1 i.2
    have hWFAT' := hWFAT
    simp only [spMatWF, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hWFAT'
    have hgo : ∀ (j0 : ℕ) (cols : List (List (Nat × Int))) (acc : ℕ),
        (∀ c ∈ cols, spRowWF n c = true) →
        (spRowErrIminusRA.go (SR * SA : Int) i.1 (R.getD i.1 []) j0 cols acc : ℝ) =
          (acc : ℝ) + ∑ j : Fin cols.length,
            |(if j0 + j.1 = i.1 then ((SR * SA : ℕ) : ℝ) else 0) -
              ∑ k : Fin n, ((R.getD i.1 []).getD k.1 0 : ℝ) * (spLookup (cols.getD j.1 []) k.1 : ℝ)| := by
      intro j0 cols
      induction cols generalizing j0 with
      | nil => intro acc _; simp [spRowErrIminusRA.go]
      | cons c cs ih =>
        intro acc hcWF
        unfold spRowErrIminusRA.go
        have hdot := spDotDense_eq_sum (hcWF c (List.mem_cons_self ..)) hRlen
        have hcomm : ∑ k : Fin n, (spLookup c k.1 : ℝ) * ((R.getD i.1 []).getD k.1 0 : ℝ) =
            ∑ k : Fin n, ((R.getD i.1 []).getD k.1 0 : ℝ) * (spLookup c k.1 : ℝ) :=
          Finset.sum_congr rfl fun k _ => mul_comm _ _
        rw [hcomm] at hdot
        rw [ih (j0 + 1) _ (fun c' hc' => hcWF c' (List.mem_cons_of_mem _ hc')), List.length_cons, Fin.sum_univ_succ]
        simp only [Nat.cast_add, natAbs_cast_real, Fin.val_zero, Nat.add_zero, getD_cons_zero,
          Fin.val_succ, getD_cons_succ]
        have htail : ∑ t : Fin cs.length,
            |(if j0 + 1 + t.1 = i.1 then ((SR * SA : ℕ) : ℝ) else 0) -
              ∑ k : Fin n, ((R.getD i.1 []).getD k.1 0 : ℝ) * (spLookup (cs.getD t.1 []) k.1 : ℝ)| =
            ∑ t : Fin cs.length,
            |(if j0 + (t.1 + 1) = i.1 then ((SR * SA : ℕ) : ℝ) else 0) -
              ∑ k : Fin n, ((R.getD i.1 []).getD k.1 0 : ℝ) * (spLookup (cs.getD t.1 []) k.1 : ℝ)| := by
          refine Finset.sum_congr rfl fun t _ => ?_
          have : j0 + 1 + t.1 = j0 + (t.1 + 1) := by omega
          rw [this]
        rw [htail]
        by_cases hji : j0 = i.1
        · subst hji
          simp only [beq_self_eq_true, ↓reduceIte, Int.cast_sub, Int.cast_mul, Int.cast_natCast, hdot]
          push_cast; ring
        · have hbf : (j0 == i.1) = false := beq_false_of_ne hji
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, hji, zero_sub, abs_neg, Int.cast_neg, hdot]
          ring
    have h := hgo 0 spAT 0 hWFAT'.2
    simp only [Nat.cast_zero, zero_add, Nat.zero_add] at h
    rw [spRowErrIminusRA, h]
    exact (sum_fin_eq_of_eq hWFAT'.1 (fun j =>
      |(if j = i.1 then ((SR * SA : ℕ) : ℝ) else 0) -
        ∑ k : Fin n, ((R.getD i.1 []).getD k.1 0 : ℝ) * (spLookup (spAT.getD j []) k.1 : ℝ)|)).symm
  set AM := spMatOfList n n SA spA
  set RM := matOfList n n SR R
  have hE : ∀ i : Fin n, ∑ j : Fin n, |(1 - RM * AM) i j| ≤ (rhoNum : ℝ) / ((SR * SA : ℕ) : ℝ) := by
    intro i
    have hle : (spRowErrIminusRA (SR * SA : Int) i.1 (R.getD i.1 []) spAT : ℝ) ≤ (rhoNum : ℝ) :=
      Nat.cast_le.mpr (by
        have hlenR : R.length = n := (hasShape_iff.mp hR).1
        have := hCheckRgo 0 R hCheckR i.1 (by omega)
        simpa using this)
    rw [le_div_iff₀ hSpos]
    calc (∑ j : Fin n, |(1 - RM * AM) i j|) * ((SR * SA : ℕ) : ℝ)
        = ∑ j : Fin n, |(1 - RM * AM) i j| * ((SR * SA : ℕ) : ℝ) := Finset.sum_mul ..
      _ = (spRowErrIminusRA (SR * SA : Int) i.1 (R.getD i.1 []) spAT : ℝ) := by
            rw [hSpRowErr i]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← abs_of_pos hSpos, ← abs_mul]
            congr 1
            have hRAij : (RM * AM) i j * ((SR * SA : ℕ) : ℝ) =
                ∑ k : Fin n, ((R.getD i.1 []).getD k.1 0 : ℝ) * (spLookup (spAT.getD j.1 []) k.1 : ℝ) := by
              rw [Matrix.mul_apply, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => ?_
              have hATe : AM k j = (spLookup (spAT.getD j.1 []) k.1 : ℝ) / (SA : ℝ) := by
                have := congrFun (congrFun hTr k) j
                simpa [AM, spMatOfList, transpose_apply, of_apply] using this.symm
              rw [hATe]
              simp only [RM, matOfList, of_apply, Nat.cast_mul]
              field_simp [(Nat.cast_pos.mpr hSR).ne', (Nat.cast_pos.mpr hSA).ne']
            by_cases hij : i = j
            · subst hij
              simp only [Matrix.sub_apply, Matrix.one_apply_eq, ↓reduceIte, sub_mul, one_mul, hRAij, abs_of_pos hSpos]
            · have hij' : j.1 ≠ i.1 := fun h => hij (Fin.ext h.symm)
              simp only [Matrix.sub_apply, Matrix.one_apply_ne hij, hij', ↓reduceIte, sub_mul, zero_mul, hRAij]
      _ ≤ (rhoNum : ℝ) := hle
  have hInv : AM.det ≠ 0 := by
    have h1 := det_one_sub_ne_zero (E := 1 - RM * AM) hρ hE
    rw [sub_sub_cancel, Matrix.det_mul] at h1
    exact right_ne_zero_of_mul h1
  refine ⟨hInv, ?_⟩
  set bV := vecOfList n SB b
  set xV := vecOfList n SX x
  set xStar := AM⁻¹ *ᵥ bV
  have hxStar : AM *ᵥ xStar = bV := by
    simp only [xStar, mulVec_mulVec, Matrix.mul_nonsing_inv AM (isUnit_iff_ne_zero.mpr hInv), one_mulVec]
  have hWFA' : spA.length = n ∧ ∀ r ∈ spA, spRowWF n r = true := by
    simpa [spMatWF, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] using hWFA
  set rInt := spLinSolveVecCheck.mkRes ((SA : Int) * (SX : Int)) (SB : Int) b (spMulVec spA x)
  have hAxLen : (spMulVec spA x).length = n := by
    simp only [spMulVec, List.length_map, hWFA'.1]
  have hResLen : rInt.length = n := by
    have hgoLen : ∀ bs axs : List Int, bs.length = axs.length →
        (spLinSolveVecCheck.mkRes ((SA : Int) * (SX : Int)) (SB : Int) bs axs).length = bs.length := by
      intro bs
      induction bs with
      | nil => intro axs h; cases axs <;> simp [spLinSolveVecCheck.mkRes] at h ⊢
      | cons b0 bt ih =>
        intro axs h; cases axs with
        | nil => simp at h
        | cons a0 at' => simp only [spLinSolveVecCheck.mkRes, List.length_cons] at h ⊢; exact congrArg (· + 1) (ih at' (by omega))
    exact (hgoLen b (spMulVec spA x) (by omega)).trans hbLen
  have hResEntry : ∀ j : Fin n, (rInt.getD j.1 0 : ℝ) =
      ((SA : ℝ) * (SX : ℝ) * (SB : ℝ)) * (bV j - (AM *ᵥ xV) j) := by
    intro j
    have hgoE : ∀ (bs axs : List Int) (k : ℕ), bs.length = axs.length → k < bs.length →
        (spLinSolveVecCheck.mkRes ((SA : Int) * (SX : Int)) (SB : Int) bs axs).getD k 0 =
        ((SA : Int) * (SX : Int)) * bs.getD k 0 - (SB : Int) * axs.getD k 0 := by
      intro bs
      induction bs with
      | nil => intro _ _ _ hk; simp at hk
      | cons b0 bt ih =>
        intro axs k hlen hk
        cases axs with
        | nil => simp at hlen
        | cons a0 at' =>
          cases k with
          | zero => simp [spLinSolveVecCheck.mkRes]
          | succ k' => simp only [spLinSolveVecCheck.mkRes, getD_cons_succ]; exact ih at' k' (by simp at hlen; omega) (by simp at hk; omega)
    have hrj := hgoE b (spMulVec spA x) j.1 (by omega) (by omega)
    have haxj : (spMulVec spA x).getD j.1 0 = spDotDense (spA.getD j.1 []) x := by
      have hj' : j.1 < spA.length := by omega
      simp only [spMulVec, getD_eq_getElem (show j.1 < (spA.map (fun r => spDotDense r x)).length by simp [hj']),
        List.getElem_map, getD_eq_getElem hj']
    have hAj : (AM *ᵥ xV) j = (spDotDense (spA.getD j.1 []) x : ℝ) / ((SA : ℝ) * (SX : ℝ)) := by
      have hdot := spDotDense_eq_sum (hWFA'.2 (spA.getD j.1 []) (by rw [getD_eq_getElem (by omega)]; exact List.getElem_mem _)) hxLen
      rw [Matrix.mulVec, dotProduct]
      have hsum : ∑ k : Fin n, AM j k * xV k =
          (∑ k : Fin n, (spLookup (spA.getD j.1 []) k.1 : ℝ) * (x.getD k.1 0 : ℝ)) / ((SA : ℝ) * (SX : ℝ)) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [AM, xV, spMatOfList, vecOfList, of_apply]; ring
      rw [hsum, hdot]
    rw [hrj, haxj, hAj]
    simp only [bV, vecOfList, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    field_simp [(Nat.cast_pos.mpr hSA).ne', (Nat.cast_pos.mpr hSX).ne', (Nat.cast_pos.mpr hSB).ne']
  have hZ : ∀ i : Fin n, |(RM *ᵥ (bV - AM *ᵥ xV)) i| ≤
      (zMax : ℝ) / ((SR : ℝ) * (SA : ℝ) * (SX : ℝ) * (SB : ℝ)) := by
    intro i
    have hmul : (RM *ᵥ (bV - AM *ᵥ xV)) i =
        ((mulVecInt R rInt).getD i.1 0 : ℝ) / ((SR : ℝ) * (SA : ℝ) * (SX : ℝ) * (SB : ℝ)) := by
      have hmi := congrFun (mulVecInt_real hSR (Nat.mul_pos (Nat.mul_pos hSA hSX) hSB) hR hResLen) i
      simp only [vecOfList] at hmi
      rw [Matrix.mulVec, dotProduct]
      have hsum : ∑ j : Fin n, RM i j * (bV - AM *ᵥ xV) j =
          (∑ j : Fin n, ((R.getD i.1 []).getD j.1 0 : ℝ) * (rInt.getD j.1 0 : ℝ)) /
            ((SR : ℝ) * (SA : ℝ) * (SX : ℝ) * (SB : ℝ)) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Pi.sub_apply, hResEntry j]
        simp only [RM, matOfList, of_apply]
        field_simp [(Nat.cast_pos.mpr hSR).ne', (Nat.cast_pos.mpr hSA).ne',
          (Nat.cast_pos.mpr hSX).ne', (Nat.cast_pos.mpr hSB).ne']
      rw [hsum]
      have hdot : (mulVecInt R rInt).getD i.1 0 = dotInt (R.getD i.1 []) rInt 0 := by
        have hi' : i.1 < R.length := by rw [(hasShape_iff.mp hR).1]; exact i.2
        simp only [mulVecInt, getD_eq_getElem (show i.1 < (R.map (fun r => dotInt r rInt 0)).length by simp [hi']),
          List.getElem_map, getD_eq_getElem hi']
      rw [hdot, dotInt_eq_sum n (R.getD i.1 []) rInt 0 ((hasShape_iff.mp hR).2 i.1 i.2) hResLen]
      simp only [Int.cast_zero, zero_add]
    rw [hmul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (SR : ℝ) * (SA : ℝ) * (SX : ℝ) * (SB : ℝ))]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hle := (maxAbsVec_ge (mulVecInt R rInt) 0).2 i.1 (by simp [mulVecInt, (hasShape_iff.mp hR).1, i.2])
    have hle' : ((mulVecInt R rInt).getD i.1 0).natAbs ≤ zMax := le_trans hle hZm
    rw [← natAbs_cast_real]
    exact_mod_cast hle'
  have hvw : (1 - (1 - RM * AM)) *ᵥ (xStar - xV) = RM *ᵥ (bV - AM *ᵥ xV) := by
    rw [sub_sub_cancel, ← mulVec_mulVec, mulVec_sub, hxStar]
  intro i
  have herr := mulVec_error_bound hρ hE hvw hZ i
  have h1mPos : 0 < 1 - (rhoNum : ℝ) / ((SR * SA : ℕ) : ℝ) := by linarith
  have hle1 : |xStar i - xV i| ≤
      ((zMax : ℝ) / ((SR : ℝ) * (SA : ℝ) * (SX : ℝ) * (SB : ℝ))) /
        (1 - (rhoNum : ℝ) / ((SR * SA : ℕ) : ℝ)) :=
    (le_div_iff₀ h1mPos).mpr herr
  calc |xStar i - xV i|
      ≤ ((zMax : ℝ) / ((SR : ℝ) * (SA : ℝ) * (SX : ℝ) * (SB : ℝ))) /
          (1 - (rhoNum : ℝ) / ((SR * SA : ℕ) : ℝ)) := hle1
    _ ≤ (errNum : ℝ) / (errDen : ℝ) := by
          have hdenPos : (0 : ℝ) < (SR : ℝ) * (SA : ℝ) * (SX : ℝ) * (SB : ℝ) := by positivity
          rw [div_le_div_iff₀ h1mPos (Nat.cast_pos.mpr hED)]
          rw [div_mul_eq_mul_div, div_le_iff₀ hdenPos]
          have hErr' : ((zMax * errDen : ℕ) : ℝ) ≤ ((errNum * (SX * SB * (SR * SA - rhoNum)) : ℕ) : ℝ) :=
            Nat.cast_le.mpr hBound
          have hsub : ((SR * SA - rhoNum : ℕ) : ℝ) = ((SR * SA : ℕ) : ℝ) - (rhoNum : ℝ) :=
            Nat.cast_sub (le_of_lt hRhoLt)
          push_cast [hsub] at hErr' ⊢
          have h1m : 1 - (rhoNum : ℝ) / ((SR : ℝ) * (SA : ℝ)) =
              ((SR : ℝ) * (SA : ℝ) - (rhoNum : ℝ)) / ((SR : ℝ) * (SA : ℝ)) := by
            field_simp [(Nat.cast_pos.mpr hSR).ne', (Nat.cast_pos.mpr hSA).ne']
          rw [h1m]
          have hfac : ((SR : ℝ) * (SA : ℝ) - (rhoNum : ℝ)) / ((SR : ℝ) * (SA : ℝ)) *
              ((SR : ℝ) * (SA : ℝ) * (SX : ℝ) * (SB : ℝ)) =
              ((SR : ℝ) * (SA : ℝ) - (rhoNum : ℝ)) * (SX : ℝ) * (SB : ℝ) := by
            field_simp [(Nat.cast_pos.mpr hSR).ne', (Nat.cast_pos.mpr hSA).ne']
          nlinarith

end RealFP.KLinInt
