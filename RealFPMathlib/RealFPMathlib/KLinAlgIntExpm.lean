/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Roger Schlafly
-/
/-
Kernel-checked soundness for scaled-integer matrix exponential
(`Interval64.Kernel.LinAlgInt.expmIntCompute` and `expmIntCheck`).

Everything is proved against Mathlib's `NormedSpace.exp ℝ` on `Matrix (Fin n) (Fin n) ℝ`
with the standard three axioms only, zero `sorry`, and no `native_decide`.
-/
import RealFPMathlib.KLinAlgInt
import RealFPMathlib.LinExpm

open Interval64.KLinInt Matrix Finset NormedSpace

noncomputable section

namespace RealFP.KLinInt

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ### 1. Basic integer / natural arithmetic helpers -/

lemma factNat_eq (k : ℕ) : factNat k = k.factorial := by
  induction k with
  | zero => rfl
  | succ k ih => simp [factNat, Nat.factorial_succ, ih]

lemma ceilDivNat_ge {a b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (ceilDivNat a b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [div_le_iff₀ hbR]
  have hnat : a ≤ ceilDivNat a b * b := by
    unfold ceilDivNat
    have hdiv : ((a + b - 1) / b) * b + (a + b - 1) % b = a + b - 1 := by
      rw [mul_comm]; exact Nat.div_add_mod (a + b - 1) b
    have hmod : (a + b - 1) % b < b := Nat.mod_lt _ hb
    omega
  exact_mod_cast hnat

lemma tdivInt_err (a : Int) {d : ℕ} (hd : 0 < d) :
    |((tdivInt a (d : Int) : Int) : ℝ) - (a : ℝ) / (d : ℝ)| ≤ 1 := by
  unfold tdivInt
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hmod : (a.tmod (d : Int)).natAbs < d := by
    have h1 := Int.tmod_lt_of_pos a (Int.natCast_pos.mpr hd)
    have h2 : -(d : Int) < a.tmod (d : Int) := by
      have hneg := Int.neg_tmod a (d : Int)
      have h3 := Int.tmod_lt_of_pos (-a) (Int.natCast_pos.mpr hd)
      omega
    omega
  have hdiv : (d : Int) * a.tdiv (d : Int) + a.tmod (d : Int) = a := Int.mul_tdiv_add_tmod a (d : Int)
  have hdivR : (d : ℝ) * (a.tdiv (d : Int) : ℝ) + (a.tmod (d : Int) : ℝ) = (a : ℝ) := by
    exact_mod_cast hdiv
  have hdiff : ((a.tdiv (d : Int) : Int) : ℝ) - (a : ℝ) / (d : ℝ) =
      -((a.tmod (d : Int) : ℝ) / (d : ℝ)) := by
    field_simp [hdR.ne']
    linarith
  rw [hdiff, abs_neg, abs_div, abs_of_pos hdR, div_le_one hdR, ← natAbs_cast_real]
  exact Nat.cast_le.mpr (le_of_lt hmod)

/-! ### 2. Matrix ∞-norm and identity helpers -/

lemma absSumInt_eq (r : List Int) (acc : ℕ) :
    (absSumInt r acc : ℝ) = (acc : ℝ) + ∑ j : Fin r.length, |(r.getD j.1 0 : ℝ)| := by
  induction r generalizing acc with
  | nil => simp [absSumInt]
  | cons a as ih =>
    rw [absSumInt, ih (acc + a.natAbs), List.length_cons, Fin.sum_univ_succ]
    simp only [Nat.cast_add, natAbs_cast_real, Fin.val_zero, getD_cons_zero, Fin.val_succ, getD_cons_succ]
    ring

lemma matInfNormInt_ge (M : List (List Int)) (i : ℕ) (hi : i < M.length) :
    absSumInt (M.getD i []) 0 ≤ matInfNormInt M := by
  have hfold : ∀ (ls : List (List Int)) (init : ℕ),
      init ≤ ls.foldl (fun acc r => let v := absSumInt r 0; if v > acc then v else acc) init ∧
      ∀ k < ls.length, absSumInt (ls.getD k []) 0 ≤
        ls.foldl (fun acc r => let v := absSumInt r 0; if v > acc then v else acc) init := by
    intro ls
    induction ls with
    | nil => intro init; exact ⟨le_rfl, fun _ hk => by simp at hk⟩
    | cons r rs ih =>
      intro init
      simp only [List.foldl_cons]
      set init' := if absSumInt r 0 > init then absSumInt r 0 else init
      have h1 : init ≤ init' := by dsimp [init']; split_ifs <;> omega
      have h2 : absSumInt r 0 ≤ init' := by dsimp [init']; split_ifs <;> omega
      obtain ⟨ha, hb⟩ := ih init'
      refine ⟨le_trans h1 ha, fun k hk => ?_⟩
      cases k with
      | zero => simpa [getD_cons_zero] using le_trans h2 ha
      | succ k' => simpa [getD_cons_succ] using hb k' (by simpa using hk)
  exact (hfold M 0).2 i hi

lemma norm_matOfList_le_matInfNormInt {n S : ℕ} (hS : 0 < S) {M : List (List Int)}
    (hM : hasShape n n M = true) :
    ‖matOfList n n S M‖ ≤ (matInfNormInt M : ℝ) / (S : ℝ) := by
  have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  apply RealFP.Lin.norm_le_of_rows _ (by positivity)
  intro i
  have hSh := hasShape_iff.mp hM
  have hRlen : (M.getD i.1 []).length = n := hSh.2 i.1 i.2
  have hsum : ∑ j : Fin n, |matOfList n n S M i j| =
      (absSumInt (M.getD i.1 []) 0 : ℝ) / (S : ℝ) := by
    rw [absSumInt_eq, Nat.cast_zero, zero_add]
    have hfin := sum_fin_eq_of_eq hRlen (fun j => |((M.getD i.1 []).getD j 0 : ℝ)|)
    rw [← hfin, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [matOfList, of_apply, abs_div, abs_of_pos hSpos]
  rw [hsum]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (matInfNormInt_ge M i.1 (by omega))) hSpos.le

lemma eyeScaledInt_hasShape (n : ℕ) (S : Int) : hasShape n n (eyeScaledInt n S) = true := by
  rw [hasShape_iff]
  refine ⟨by simp [eyeScaledInt], fun i hi => ?_⟩
  have hi' : i < (eyeScaledInt n S).length := by simp [eyeScaledInt, hi]
  rw [getD_eq_getElem hi']
  simp [eyeScaledInt]

lemma eyeScaledInt_real {n S : ℕ} (hS : 0 < S) :
    matOfList n n S (eyeScaledInt n (S : Int)) = 1 := by
  have hSne : (S : ℝ) ≠ 0 := (Nat.cast_pos.mpr hS).ne'
  ext i j
  have hi' : i.1 < (eyeScaledInt n (S : Int)).length := by simp [eyeScaledInt, i.2]
  have hj' : j.1 < ((eyeScaledInt n (S : Int)).getD i.1 []).length := by
    rw [getD_eq_getElem hi']; simp [eyeScaledInt, j.2]
  simp only [matOfList, of_apply, getD_eq_getElem hi', getD_eq_getElem hj']
  simp only [eyeScaledInt, List.getElem_ofFn, Fin.eta]
  by_cases hij : i = j
  · subst hij; simp [Matrix.one_apply_eq, div_self hSne]
  · simp [hij, Matrix.one_apply_ne hij]

lemma transposeGo_hasShape_sq {n : ℕ} {M : List (List Int)} (hM : hasShape n n M = true) :
    hasShape n n (transposeGo n M) = true := by
  rw [hasShape_iff]
  refine ⟨transposeGo_length n M, fun j hj => ?_⟩
  have hrowLen : ∀ (k : ℕ) (rs : List (List Int)) (t : ℕ), t < k →
      ((transposeGo k rs).getD t []).length = rs.length := by
    intro k; induction k with
    | zero => intro _ _ ht; omega
    | succ k ih =>
      intro rs t ht; cases t with
      | zero => simp [transposeGo, getD_cons_zero]
      | succ t' => rw [transposeGo, getD_cons_succ, ih _ t' (by omega), List.length_map]
  rw [hrowLen n M j hj, (hasShape_iff.mp hM).1]

/-! ### 3. Horner step and evaluation soundness -/

lemma hornerStep_spec {n S denom bNorm k : ℕ}
    (hS : 0 < S) (hdenom : 0 < denom) (hk : 0 < k)
    {B P : List (List Int)} {err : ℕ} {E : Matrix (Fin n) (Fin n) ℝ}
    (hB : hasShape n n B = true) (hP : hasShape n n P = true)
    (hbNorm : matInfNormInt B ≤ bNorm)
    (hE : ‖E - matOfList n n S P‖ ≤ (err : ℝ) / (S : ℝ)) :
    let res := hornerStep n S denom bNorm B k P err
    hasShape n n res.1 = true ∧
    ‖(1 + ((k : ℝ)⁻¹ • matOfList n n denom B) * E) - matOfList n n S res.1‖ ≤
      (res.2 : ℝ) / (S : ℝ) := by
  dsimp only [hornerStep]
  set PT := transposeGo n P
  set BP := mulMatT B PT
  have hPT : hasShape n n PT = true := transposeGo_hasShape_sq hP
  have hBP : hasShape n n BP = true := mulMatT_hasShape hB hPT
  have hBPsh := hasShape_iff.mp hBP
  have hAddRow : ∀ (i0 j0 : ℕ) (r : List Int),
      (hornerStep.addEyeDiv.goRow ((denom : Int) * (k : Int)) (S : Int) i0 j0 r).length = r.length ∧
      ∀ t < r.length,
        (hornerStep.addEyeDiv.goRow ((denom : Int) * (k : Int)) (S : Int) i0 j0 r).getD t 0 =
          let q := tdivInt (r.getD t 0) ((denom : Int) * (k : Int))
          if j0 + t == i0 then (S : Int) + q else q := by
    intro i0 j0 r
    induction r generalizing j0 with
    | nil => exact ⟨rfl, fun _ ht => by simp at ht⟩
    | cons v vs ih =>
      obtain ⟨hlen, hent⟩ := ih (j0 + 1)
      refine ⟨by simp [hornerStep.addEyeDiv.goRow, hlen], fun t ht => ?_⟩
      cases t with
      | zero => simp only [hornerStep.addEyeDiv.goRow, getD_cons_zero, Nat.add_zero]
      | succ t' =>
        simp only [hornerStep.addEyeDiv.goRow, getD_cons_succ]
        rw [hent t' (by simpa using ht)]
        have : j0 + 1 + t' = j0 + (t' + 1) := by omega
        rw [this]
  have hAddMat : ∀ (i0 : ℕ) (rs : List (List Int)),
      (hornerStep.addEyeDiv ((denom : Int) * (k : Int)) (S : Int) i0 rs).length = rs.length ∧
      ∀ rIdx < rs.length,
        ((hornerStep.addEyeDiv ((denom : Int) * (k : Int)) (S : Int) i0 rs).getD rIdx []).length =
          (rs.getD rIdx []).length ∧
        ∀ cIdx < (rs.getD rIdx []).length,
          ((hornerStep.addEyeDiv ((denom : Int) * (k : Int)) (S : Int) i0 rs).getD rIdx []).getD cIdx 0 =
            let q := tdivInt ((rs.getD rIdx []).getD cIdx 0) ((denom : Int) * (k : Int))
            if cIdx == i0 + rIdx then (S : Int) + q else q := by
    intro i0 rs
    induction rs generalizing i0 with
    | nil => exact ⟨rfl, fun _ hr => by simp at hr⟩
    | cons r rs' ih =>
      obtain ⟨hlen, hent⟩ := ih (i0 + 1)
      refine ⟨by simp [hornerStep.addEyeDiv, hlen], fun rIdx hr => ?_⟩
      cases rIdx with
      | zero =>
        simp only [hornerStep.addEyeDiv, getD_cons_zero, Nat.add_zero]
        have ⟨h1, h2⟩ := hAddRow i0 0 r
        exact ⟨h1, fun c hc => by simpa using h2 c hc⟩
      | succ rIdx' =>
        simp only [hornerStep.addEyeDiv, getD_cons_succ]
        obtain ⟨h1, h2⟩ := hent rIdx' (by simpa using hr)
        refine ⟨h1, fun c hc => ?_⟩
        rw [h2 c hc]
        have : i0 + 1 + rIdx' = i0 + (rIdx' + 1) := by omega
        rw [this]
  obtain ⟨hPnextLen, hPnextRows⟩ := hAddMat 0 BP
  set Pnext := hornerStep.addEyeDiv ((denom : Int) * (k : Int)) (S : Int) 0 BP
  have hPnextSh : hasShape n n Pnext = true := by
    rw [hasShape_iff]
    refine ⟨by omega, fun i hi => ?_⟩
    rw [(hPnextRows i (by omega)).1, hBPsh.2 i hi]
  refine ⟨hPnextSh, ?_⟩
  set BM := matOfList n n denom B
  set PM := matOfList n n S P
  set PnextM := matOfList n n S Pnext
  have hBPreal : matOfList n n (denom * S) BP = BM * PM := by
    have h1 := mulMatT_real hdenom hS hB hPT
    have hPTreal : (matOfList n n S PT)ᵀ = PM := by
      ext r c; simp only [transpose_apply, PM, matOfList, of_apply, PT]
      rw [transposeGo_getD_getD n P c.1 r.1 c.2 (by rw [(hasShape_iff.mp hP).1]; exact r.2)]
    rw [hPTreal] at h1
    exact h1
  have hdkPos : 0 < denom * k := Nat.mul_pos hdenom hk
  have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hRound : ‖(1 + ((k : ℝ)⁻¹ • BM) * PM) - PnextM‖ ≤ (n : ℝ) / (S : ℝ) := by
    apply RealFP.Lin.norm_le_of_rows _ (by positivity)
    intro i
    calc ∑ j : Fin n, |((1 + ((k : ℝ)⁻¹ • BM) * PM) - PnextM) i j|
        ≤ ∑ _j : Fin n, (1 : ℝ) / (S : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hcell := (hPnextRows i.1 (by omega)).2 j.1 (by rw [hBPsh.2 i.1 i.2]; exact j.2)
          simp only [Nat.zero_add] at hcell
          have hBPij : (BM * PM) i j = ((BP.getD i.1 []).getD j.1 0 : ℝ) / ((denom * S : ℕ) : ℝ) := by
            have := congrFun (congrFun hBPreal i) j
            simpa [matOfList, of_apply] using this.symm
          have hEntry : ((1 + ((k : ℝ)⁻¹ • BM) * PM) - PnextM) i j =
              (((BP.getD i.1 []).getD j.1 0 : ℝ) / ((denom * k : ℕ) : ℝ) -
                ((tdivInt ((BP.getD i.1 []).getD j.1 0) ((denom * k : ℕ) : Int) : Int) : ℝ)) / (S : ℝ) := by
            simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_mul, Matrix.smul_apply,
              smul_eq_mul, hBPij, PnextM, matOfList, of_apply, hcell]
            have hdkeq : ((denom : Int) * (k : Int)) = ((denom * k : ℕ) : Int) := by push_cast; rfl
            rw [hdkeq]
            by_cases hij : i = j
            · subst hij
              simp only [Matrix.one_apply_eq, beq_self_eq_true, ↓reduceIte, Int.cast_add, Int.cast_natCast]
              push_cast
              field_simp [hSpos.ne', (Nat.cast_pos.mpr hdenom).ne', (Nat.cast_pos.mpr hk).ne']
              ring
            · have hbf : (j.1 == i.1) = false := beq_false_of_ne (fun h => hij (Fin.ext h.symm))
              simp only [Matrix.one_apply_ne hij, hbf, Bool.false_eq_true, ↓reduceIte, zero_add]
              push_cast
              field_simp [hSpos.ne', (Nat.cast_pos.mpr hdenom).ne', (Nat.cast_pos.mpr hk).ne']
          rw [hEntry, abs_div, abs_of_pos hSpos, abs_sub_comm]
          exact div_le_div_of_nonneg_right (tdivInt_err _ hdkPos) hSpos.le
      _ = (n : ℝ) / (S : ℝ) := by simp [div_eq_mul_inv]
  have hBnorm : ‖BM‖ ≤ (bNorm : ℝ) / (denom : ℝ) :=
    (norm_matOfList_le_matInfNormInt hdenom hB).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hbNorm) (Nat.cast_pos.mpr hdenom).le)
  have hProp : ‖(((k : ℝ)⁻¹ • BM) * E) - (((k : ℝ)⁻¹ • BM) * PM)‖ ≤
      (ceilDivNat (bNorm * err) (denom * k) : ℝ) / (S : ℝ) := by
    rw [← mul_sub]
    calc ‖((k : ℝ)⁻¹ • BM) * (E - PM)‖
        ≤ ‖(k : ℝ)⁻¹ • BM‖ * ‖E - PM‖ := norm_mul_le _ _
      _ = (k : ℝ)⁻¹ * ‖BM‖ * ‖E - PM‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hk))]
      _ ≤ (k : ℝ)⁻¹ * ((bNorm : ℝ) / (denom : ℝ)) * ((err : ℝ) / (S : ℝ)) := by
            gcongr
      _ = (((bNorm * err : ℕ) : ℝ) / ((denom * k : ℕ) : ℝ)) / (S : ℝ) := by
            push_cast; field_simp [hSpos.ne', (Nat.cast_pos.mpr hdenom).ne', (Nat.cast_pos.mpr hk).ne']
      _ ≤ (ceilDivNat (bNorm * err) (denom * k) : ℝ) / (S : ℝ) :=
            div_le_div_of_nonneg_right (ceilDivNat_ge hdkPos) hSpos.le
  have hTri : (1 + ((k : ℝ)⁻¹ • BM) * E) - PnextM =
      ((((k : ℝ)⁻¹ • BM) * E) - (((k : ℝ)⁻¹ • BM) * PM)) + ((1 + ((k : ℝ)⁻¹ • BM) * PM) - PnextM) := by
    abel
  rw [hTri]
  calc ‖((((k : ℝ)⁻¹ • BM) * E) - (((k : ℝ)⁻¹ • BM) * PM)) + ((1 + ((k : ℝ)⁻¹ • BM) * PM) - PnextM)‖
      ≤ ‖(((k : ℝ)⁻¹ • BM) * E) - (((k : ℝ)⁻¹ • BM) * PM)‖ + ‖(1 + ((k : ℝ)⁻¹ • BM) * PM) - PnextM‖ :=
        norm_add_le _ _
    _ ≤ (ceilDivNat (bNorm * err) (denom * k) : ℝ) / (S : ℝ) + (n : ℝ) / (S : ℝ) :=
        add_le_add hProp hRound
    _ = ((n + ceilDivNat (bNorm * err) (denom * k) : ℕ) : ℝ) / (S : ℝ) := by
        push_cast; ring

/-- Exact Horner polynomial: `hornerPoly B k E = 1 + B/1 * (1 + B/2 * (... (1 + B/k * E)))`. -/
def hornerPoly {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    ℕ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ
  | 0, E => E
  | k + 1, E => hornerPoly B k (1 + (((k + 1 : ℕ) : ℝ)⁻¹ • B) * E)

lemma hornerPoly_eq_sum {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (E : Matrix (Fin n) (Fin n) ℝ) :
    hornerPoly B k E =
      (∑ j ∈ range k, ((j.factorial : ℝ)⁻¹) • B ^ j) + (((k.factorial : ℝ)⁻¹) • B ^ k) * E := by
  induction k generalizing E with
  | zero => simp [hornerPoly]
  | succ k ih =>
    rw [hornerPoly, ih]
    rw [Finset.sum_range_succ, add_assoc]
    congr 1
    rw [mul_add, mul_one]
    congr 1
    simp only [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, smul_smul, ← pow_succ,
      Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm]

lemma hornerPoly_one {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (p : ℕ) :
    hornerPoly B p 1 = ∑ j ∈ range (p + 1), ((j.factorial : ℝ)⁻¹) • B ^ j := by
  rw [hornerPoly_eq_sum, mul_one, Finset.sum_range_succ]

lemma hornerEval_spec {n S denom bNorm : ℕ} (hS : 0 < S) (hdenom : 0 < denom)
    {B : List (List Int)} (hB : hasShape n n B = true) (hbNorm : matInfNormInt B ≤ bNorm) :
    ∀ (k : ℕ) (P : List (List Int)) (err : ℕ) (E : Matrix (Fin n) (Fin n) ℝ),
      hasShape n n P = true →
      ‖E - matOfList n n S P‖ ≤ (err : ℝ) / (S : ℝ) →
      let res := hornerEval n S denom bNorm B k P err
      hasShape n n res.1 = true ∧
      ‖hornerPoly (matOfList n n denom B) k E - matOfList n n S res.1‖ ≤ (res.2 : ℝ) / (S : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro P err E hP hE
    exact ⟨hP, hE⟩
  | succ k ih =>
    intro P err E hP hE
    dsimp only [hornerEval, hornerPoly]
    obtain ⟨hP', hE'⟩ := hornerStep_spec hS hdenom (Nat.succ_pos k) hB hP hbNorm hE
    exact ih _ _ _ hP' hE'

/-! ### 4. Squaring step and repeated squaring soundness -/

lemma squareStep_spec {n S : ℕ} (hS : 0 < S)
    {M : List (List Int)} {err : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hM : hasShape n n M = true)
    (hX : ‖X - matOfList n n S M‖ ≤ (err : ℝ) / (S : ℝ)) :
    let res := squareStep n S M err
    hasShape n n res.1 = true ∧
    ‖X * X - matOfList n n S res.1‖ ≤ (res.2 : ℝ) / (S : ℝ) := by
  dsimp only [squareStep]
  set MT := transposeGo n M
  set M2 := mulMatT M MT
  set Mnext := M2.map (fun r => r.map (fun v => tdivInt v (S : Int)))
  have hMT : hasShape n n MT = true := transposeGo_hasShape_sq hM
  have hM2 : hasShape n n M2 = true := mulMatT_hasShape hM hMT
  have hM2sh := hasShape_iff.mp hM2
  have hMnextSh : hasShape n n Mnext = true := by
    rw [hasShape_iff]
    refine ⟨by simp [Mnext, hM2sh.1], fun i hi => ?_⟩
    have hi' : i < M2.length := by omega
    have hiM : i < Mnext.length := by simp [Mnext, hi']
    rw [getD_eq_getElem hiM]
    simp only [Mnext, List.getElem_map, List.length_map]
    rw [← getD_eq_getElem hi', hM2sh.2 i hi]
  refine ⟨hMnextSh, ?_⟩
  set MM := matOfList n n S M
  set MnextM := matOfList n n S Mnext
  have hM2real : matOfList n n (S * S) M2 = MM * MM := by
    have h1 := mulMatT_real hS hS hM hMT
    have hMTreal : (matOfList n n S MT)ᵀ = MM := by
      ext r c; simp only [transpose_apply, MM, matOfList, of_apply, MT]
      rw [transposeGo_getD_getD n M c.1 r.1 c.2 (by rw [(hasShape_iff.mp hM).1]; exact r.2)]
    rw [hMTreal] at h1
    exact h1
  have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hRound : ‖MM * MM - MnextM‖ ≤ (n : ℝ) / (S : ℝ) := by
    apply RealFP.Lin.norm_le_of_rows _ (by positivity)
    intro i
    calc ∑ j : Fin n, |(MM * MM - MnextM) i j|
        ≤ ∑ _j : Fin n, (1 : ℝ) / (S : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hM2ij : (MM * MM) i j = ((M2.getD i.1 []).getD j.1 0 : ℝ) / ((S * S : ℕ) : ℝ) := by
            have := congrFun (congrFun hM2real i) j
            simpa [matOfList, of_apply] using this.symm
          have hi' : i.1 < M2.length := by omega
          have hj' : j.1 < (M2.getD i.1 []).length := by rw [hM2sh.2 i.1 i.2]; exact j.2
          have hMnextij : (Mnext.getD i.1 []).getD j.1 0 = tdivInt ((M2.getD i.1 []).getD j.1 0) (S : Int) := by
            have hiM : i.1 < Mnext.length := by simp [Mnext, hi']
            have hj'' : j.1 < M2[i.1].length := by rwa [← getD_eq_getElem hi']
            rw [getD_eq_getElem hiM]
            simp only [Mnext, List.getElem_map]
            have hjM : j.1 < (M2[i.1].map (fun v => tdivInt v (S : Int))).length := by
              simp only [List.length_map]; exact hj''
            rw [getD_eq_getElem hjM, List.getElem_map]
            congr 1
            rw [getD_eq_getElem hi', getD_eq_getElem hj'']
          have hEntry : (MM * MM - MnextM) i j =
              (((M2.getD i.1 []).getD j.1 0 : ℝ) / (S : ℝ) -
                ((tdivInt ((M2.getD i.1 []).getD j.1 0) (S : Int) : Int) : ℝ)) / (S : ℝ) := by
            simp only [Matrix.sub_apply, hM2ij, MnextM, matOfList, of_apply, hMnextij]
            push_cast; field_simp [hSpos.ne']
          rw [hEntry, abs_div, abs_of_pos hSpos, abs_sub_comm]
          exact div_le_div_of_nonneg_right (tdivInt_err _ hS) hSpos.le
      _ = (n : ℝ) / (S : ℝ) := by simp [div_eq_mul_inv]
  have hMnorm : ‖MM‖ ≤ (matInfNormInt M : ℝ) / (S : ℝ) := norm_matOfList_le_matInfNormInt hS hM
  set D := X - MM
  have hSplit : X * X - MM * MM = D * MM + MM * D + D * D := by
    simp only [D]; noncomm_ring
  have hSqErr : ‖X * X - MM * MM‖ ≤
      (ceilDivNat (2 * matInfNormInt M * err + err * err) S : ℝ) / (S : ℝ) := by
    rw [hSplit]
    calc ‖D * MM + MM * D + D * D‖
        ≤ ‖D * MM + MM * D‖ + ‖D * D‖ := norm_add_le _ _
      _ ≤ ‖D * MM‖ + ‖MM * D‖ + ‖D * D‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖D‖ * ‖MM‖ + ‖MM‖ * ‖D‖ + ‖D‖ * ‖D‖ := by
            gcongr <;> exact norm_mul_le _ _
      _ ≤ ((err : ℝ) / (S : ℝ)) * ((matInfNormInt M : ℝ) / (S : ℝ)) +
          ((matInfNormInt M : ℝ) / (S : ℝ)) * ((err : ℝ) / (S : ℝ)) +
          ((err : ℝ) / (S : ℝ)) * ((err : ℝ) / (S : ℝ)) := by
            gcongr
      _ = (((2 * matInfNormInt M * err + err * err : ℕ) : ℝ) / (S : ℝ)) / (S : ℝ) := by
            push_cast; field_simp [hSpos.ne']; ring
      _ ≤ (ceilDivNat (2 * matInfNormInt M * err + err * err) S : ℝ) / (S : ℝ) :=
            div_le_div_of_nonneg_right (ceilDivNat_ge hS) hSpos.le
  have hTri : X * X - MnextM = (X * X - MM * MM) + (MM * MM - MnextM) := by abel
  rw [hTri]
  calc ‖(X * X - MM * MM) + (MM * MM - MnextM)‖
      ≤ ‖X * X - MM * MM‖ + ‖MM * MM - MnextM‖ := norm_add_le _ _
    _ ≤ (ceilDivNat (2 * matInfNormInt M * err + err * err) S : ℝ) / (S : ℝ) + (n : ℝ) / (S : ℝ) :=
        add_le_add hSqErr hRound
    _ = ((n + ceilDivNat (2 * matInfNormInt M * err + err * err) S : ℕ) : ℝ) / (S : ℝ) := by
        push_cast; ring

lemma exp_two_smul {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    NormedSpace.exp ((2 : ℝ) • X) = NormedSpace.exp X * NormedSpace.exp X := by
  have h2 : (2 : ℝ) • X = X + X := two_smul ℝ X
  rw [h2]; exact NormedSpace.exp_add_of_commute (Commute.refl X)

lemma squareRepeat_spec {n S : ℕ} (hS : 0 < S) :
    ∀ (s : ℕ) (M : List (List Int)) (err : ℕ) (B : Matrix (Fin n) (Fin n) ℝ),
      hasShape n n M = true →
      ‖NormedSpace.exp B - matOfList n n S M‖ ≤ (err : ℝ) / (S : ℝ) →
      let res := squareRepeat n S s M err
      hasShape n n res.1 = true ∧
      ‖NormedSpace.exp (((2 ^ s : ℕ) : ℝ) • B) - matOfList n n S res.1‖ ≤ (res.2 : ℝ) / (S : ℝ) := by
  intro s
  induction s with
  | zero =>
    intro M err B hM hB
    simpa [squareRepeat] using And.intro hM hB
  | succ s ih =>
    intro M err B hM hB
    dsimp only [squareRepeat]
    obtain ⟨hM', hB'⟩ := squareStep_spec hS hM hB
    rw [← exp_two_smul B] at hB'
    obtain ⟨hM'', hB''⟩ := ih _ _ ((2 : ℝ) • B) hM' hB'
    refine ⟨hM'', ?_⟩
    have hpow : (((2 ^ (s + 1) : ℕ) : ℝ) • B) = (((2 ^ s : ℕ) : ℝ) • ((2 : ℝ) • B)) := by
      rw [smul_smul]; congr 1; push_cast [pow_succ]; ring
    rw [hpow]
    exact hB''

/-! ### 5. Main theorems: `expmIntCompute_sound` and `expmIntCheck_sound` -/

/-- **Matrix exponential computation soundness**: if `expmIntCompute n SA s p S A = some (Ms, errs)`,
    then `‖NormedSpace.NormedSpace.exp (matOfList n n SA A) - matOfList n n S Ms‖_∞ ≤ errs / S`. -/
theorem expmIntCompute_sound {n SA s p S : ℕ} {A Ms : List (List Int)} {errs : ℕ}
    (h : expmIntCompute n SA s p S A = some (Ms, errs)) :
    0 < S ∧ hasShape n n Ms = true ∧
    ‖NormedSpace.exp (matOfList n n SA A) - matOfList n n S Ms‖ ≤ (errs : ℝ) / (S : ℝ) := by
  unfold expmIntCompute at h
  split_ifs at h with hbad
  dsimp only at h
  split_ifs at h with hnorm
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', not_or, not_and] at hbad
  have hSA : 0 < SA := Nat.pos_of_ne_zero (by intro h0; exact hbad.1.1.1 h0)
  have hS : 0 < S := Nat.pos_of_ne_zero (by intro h0; exact hbad.1.1.2 h0)
  have hp : 0 < p := Nat.pos_of_ne_zero (by intro h0; exact hbad.1.2 h0)
  have hA : hasShape n n A = true := by
    cases hs : hasShape n n A
    · exfalso; exact hbad.2 hs
    · rfl
  have hdenomPos : 0 < SA * 2 ^ s := Nat.mul_pos hSA (Nat.pow_pos (by omega))
  have hbLe : matInfNormInt A ≤ SA * 2 ^ s := Nat.le_of_not_lt hnorm
  set denom := SA * 2 ^ s
  set bNorm := matInfNormInt A
  set B := matOfList n n denom A
  have hBnorm : ‖B‖ ≤ (bNorm : ℝ) / (denom : ℝ) := norm_matOfList_le_matInfNormInt hdenomPos hA
  have hBnorm1 : ‖B‖ ≤ 1 := hBnorm.trans ((div_le_one (Nat.cast_pos.mpr hdenomPos)).mpr (Nat.cast_le.mpr hbLe))
  have hEyeSh : hasShape n n (eyeScaledInt n (S : Int)) = true := eyeScaledInt_hasShape n (S : Int)
  have hEyeErr : ‖(1 : Matrix (Fin n) (Fin n) ℝ) - matOfList n n S (eyeScaledInt n (S : Int))‖ ≤ (0 : ℝ) / (S : ℝ) := by
    rw [eyeScaledInt_real hS, sub_self, norm_zero, zero_div]
  obtain ⟨hP0Sh, hP0Err⟩ := hornerEval_spec hS hdenomPos hA le_rfl p (eyeScaledInt n (S : Int)) 0 1 hEyeSh hEyeErr
  rw [hornerPoly_one] at hP0Err
  set N := p + 1
  set tailErr := ceilDivNat (S * bNorm ^ N * (N + 1)) (denom ^ N * factNat N * N)
  have hTail : ‖NormedSpace.exp B - ∑ k ∈ range N, ((k.factorial : ℝ)⁻¹) • B ^ k‖ ≤ (tailErr : ℝ) / (S : ℝ) := by
    have ht1 := RealFP.Lin.exp_tail_le B hBnorm1 (Nat.succ_pos p)
    have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
    have hdenN : 0 < denom ^ N * factNat N * N := by
      have hf : 0 < factNat N := by rw [factNat_eq]; exact Nat.factorial_pos N
      exact Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hdenomPos) hf) (Nat.succ_pos p)
    calc ‖NormedSpace.exp B - ∑ k ∈ range N, ((k.factorial : ℝ)⁻¹) • B ^ k‖
        ≤ ‖B‖ ^ N * ((N.succ : ℝ) / ((N.factorial : ℝ) * (N : ℝ))) := ht1
      _ ≤ ((bNorm : ℝ) / (denom : ℝ)) ^ N * ((N.succ : ℝ) / ((N.factorial : ℝ) * (N : ℝ))) := by
            gcongr
      _ = (((S * bNorm ^ N * (N + 1) : ℕ) : ℝ) / ((denom ^ N * factNat N * N : ℕ) : ℝ)) / (S : ℝ) := by
            rw [factNat_eq]
            push_cast
            have hdne : (denom : ℝ) ≠ 0 := (Nat.cast_pos.mpr hdenomPos).ne'
            have hfne : (N.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos N)).ne'
            have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.succ_pos p)).ne'
            rw [div_pow]
            field_simp [hSpos.ne', hdne, hfne, hNne]
      _ ≤ (tailErr : ℝ) / (S : ℝ) :=
            div_le_div_of_nonneg_right (ceilDivNat_ge hdenN) hSpos.le
  set P0 := (hornerEval n S denom bNorm A p (eyeScaledInt n (S : Int)) 0).1
  set errH := (hornerEval n S denom bNorm A p (eyeScaledInt n (S : Int)) 0).2
  have hExpB : ‖NormedSpace.exp B - matOfList n n S P0‖ ≤ ((errH + tailErr : ℕ) : ℝ) / (S : ℝ) := by
    have hsplit : NormedSpace.exp B - matOfList n n S P0 =
        (NormedSpace.exp B - ∑ k ∈ range N, ((k.factorial : ℝ)⁻¹) • B ^ k) +
        ((∑ k ∈ range N, ((k.factorial : ℝ)⁻¹) • B ^ k) - matOfList n n S P0) := by abel
    rw [hsplit]
    calc ‖(NormedSpace.exp B - ∑ k ∈ range N, ((k.factorial : ℝ)⁻¹) • B ^ k) +
            ((∑ k ∈ range N, ((k.factorial : ℝ)⁻¹) • B ^ k) - matOfList n n S P0)‖
        ≤ ‖NormedSpace.exp B - ∑ k ∈ range N, ((k.factorial : ℝ)⁻¹) • B ^ k‖ +
          ‖(∑ k ∈ range N, ((k.factorial : ℝ)⁻¹) • B ^ k) - matOfList n n S P0‖ := norm_add_le _ _
      _ ≤ (tailErr : ℝ) / (S : ℝ) + (errH : ℝ) / (S : ℝ) := add_le_add hTail hP0Err
      _ = ((errH + tailErr : ℕ) : ℝ) / (S : ℝ) := by push_cast; ring
  obtain ⟨hMsSh, hMsErr⟩ := squareRepeat_spec hS s P0 (errH + tailErr) B hP0Sh hExpB
  have hPair : squareRepeat n S s P0 (errH + tailErr) = (Ms, errs) := by
    simpa [P0, errH, tailErr, N, denom, bNorm] using h
  rw [hPair] at hMsSh hMsErr
  have hScaled : (((2 ^ s : ℕ) : ℝ) • B) = matOfList n n SA A := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, B, matOfList, of_apply, denom]
    push_cast
    have h2ne : ((2 : ℝ) ^ s) ≠ 0 := by positivity
    have hSAne : (SA : ℝ) ≠ 0 := (Nat.cast_pos.mpr hSA).ne'
    field_simp [h2ne, hSAne]
  rw [hScaled] at hMsErr
  exact ⟨hS, hMsSh, hMsErr⟩

/-- **Matrix exponential checker soundness**: if `expmIntCheck` returns `true`, then every
    entry `(i, j)` of `NormedSpace.NormedSpace.exp (matOfList n n SA A)` is within `errNum / errDen`
    of `matOfList n n S Mcert i j`. -/
theorem expmIntCheck_sound {n SA s p S errNum errDen : ℕ} {A Mcert : List (List Int)}
    (h : expmIntCheck n SA s p S A Mcert errNum errDen = true) :
    ∀ i j : Fin n,
      |NormedSpace.exp (matOfList n n SA A) i j - matOfList n n S Mcert i j| ≤
        (errNum : ℝ) / (errDen : ℝ) := by
  unfold expmIntCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hED, hMatch⟩ := h
  cases hcomp : expmIntCompute n SA s p S A with
  | none => rw [hcomp] at hMatch; exact absurd hMatch Bool.false_ne_true
  | some pair =>
    rcases pair with ⟨Ms, errs⟩
    rw [hcomp] at hMatch
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hMatch
    obtain ⟨hMeq, hBound⟩ := hMatch
    subst hMeq
    obtain ⟨hS, _, hNorm⟩ := expmIntCompute_sound hcomp
    intro i j
    have hent : |NormedSpace.exp (matOfList n n SA A) i j - matOfList n n S Ms i j| ≤
        ‖NormedSpace.exp (matOfList n n SA A) - matOfList n n S Ms‖ := by
      have := RealFP.Lin.abs_entry_le_norm (NormedSpace.exp (matOfList n n SA A) - matOfList n n S Ms) i j
      simpa [Matrix.sub_apply] using this
    refine hent.trans (hNorm.trans ?_)
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hS) (Nat.cast_pos.mpr hED)]
    exact_mod_cast hBound

end RealFP.KLinInt
