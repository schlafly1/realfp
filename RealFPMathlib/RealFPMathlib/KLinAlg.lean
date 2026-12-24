/-
Soundness of the kernel linear-algebra certificates (`Interval64/Kernel/LinAlg.lean`):

* **Linear solve**: `linCheck_of_linCheckL`, `det_ne_zero_of_linCheckL`,
  `bounds_of_solveWithinL`, `vec_bounds_of_solveWithinL`, `inv_bounds_of_solveWithinL`.
* **Determinant**: `detCheck_of_detCheckL`, `det_mem_of_detCheckL`,
  `det_bounds_of_detWithinL`.
* **Symmetric eigenvalues**: `eigCheck_of_eigCheckL`, `ev_mem_of_eigCheckL`,
  `lamMin_ge_of_lamMinGeL`, `lamMax_le_of_lamMaxLeL`, `posDef_of_eigIsPDL`,
  `ev_bounds_of_eigWithinL`, `bounds_of_eigWithinL`.

Every theorem reflects the `KI` / `KF` bit-pattern check via `toI` / `toF` directly into
`RealFP.Lin`, with zero duplicated linear-algebra proofs over `ℝ` and standard axioms only.
-/
import RealFPMathlib.KMatrix
import RealFPMathlib.LinSolve
import RealFPMathlib.LinDet
import RealFPMathlib.LinEig
import Interval64.Kernel.LinAlgCert

open Interval64 Interval64.KF Interval64.KF.KM Interval64.KF.KLin Interval64.Mat Interval64.Lin
open Interval64Proofs.FloatBits Interval64.Spec Matrix

namespace RealFP.KLin

open RealFP.Mat RealFP.Lin RealFP.KM

/-! ### Shared reflection helpers -/

/-- The `FloatArray` decoded from a `Nat` bit-pattern array. -/
noncomputable def arrF (len : ℕ) (a : Array ℕ) : FloatArray :=
  Interval64.FloatArray.ofFn len fun k => toF (a.getD k 0)

theorem floatArray_ofFn_congr {m : ℕ} {f g : ℕ → Float} (h : ∀ k < m, f k = g k) :
    Interval64.FloatArray.ofFn m f = Interval64.FloatArray.ofFn m g := by
  unfold Interval64.FloatArray.ofFn
  congr 1
  exact congrArg Array.ofFn (funext fun k => h k.val k.isLt)

theorem fget_arrF {len k : ℕ} {a : Array ℕ} (hk : k < len) :
    fget (arrF len a) k = toF (a.getD k 0) := by
  rw [arrF, fget_ofFn hk]

theorem wf_of_allFiniteK {len k : ℕ} {a : Array ℕ} (h : allFiniteK a len = true) (hk : k < len) :
    a.getD k 0 < 2 ^ 64 ∧ isNaN (a.getD k 0) = false ∧ isInf (a.getD k 0) = false := by
  simp only [allFiniteK, List.all_eq_true, List.mem_range, Bool.and_eq_true, Nat.blt_eq,
    Bool.not_eq_true'] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h k hk
  exact ⟨h1, h2, h3⟩

theorem allFinite_arrF {len : ℕ} {a : Array ℕ} (h : allFiniteK a len = true) :
    allFinite (arrF len a) len = true := by
  simp only [allFinite, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true']
  intro k hk
  obtain ⟨h1, h2, h3⟩ := wf_of_allFiniteK h hk
  rw [fget_arrF hk, isNaN_toF h1, isInf_toF h1, h2, h3]
  simp

theorem rget_wf {m : ℕ} {B : Array KI} (hB : wfA B = true) (i l : ℕ) : WF (rget m B i l) := by
  unfold rget Array.getD
  split
  · rename_i h
    simp only [wfA, Array.all_eq_true] at hB
    have := hB _ h
    simp only [Bool.and_eq_true, Nat.blt_eq] at this
    exact ⟨this.1, this.2⟩
  · exact wf_zeroK

theorem toIRect_get {n m i l : ℕ} {B : Array KI} (hi : i < n) (hl : l < m) :
    (toIRect n m B).get i l = toI (rget m B i l) := by
  rw [toIRect, rect_get_ofFn hi hl]; rfl

theorem toIMat_n (n : ℕ) (A : Array KI) : (toIMat n A).n = n := rfl
theorem toIRect_rows (n m : ℕ) (B : Array KI) : (toIRect n m B).rows = n := rfl
theorem toIRect_cols (n m : ℕ) (B : Array KI) : (toIRect n m B).cols = m := rfl

theorem toI_one' : toI KI.one = point 1 := toI_one

theorem dIK_toI {d : ℕ} (hd : d < 2 ^ 64) : WF (dIK d) ∧ toI (dIK d) = dI (toF d) := by
  refine ⟨⟨negBits_lt hd, hd⟩, ?_⟩
  show (⟨toF (negBits d), toF d⟩ : Interval64) = ⟨-toF d, toF d⟩
  rw [neg_toF hd]

theorem isumK_toI {f : ℕ → KI} {F : ℕ → Interval64} :
    ∀ len, (∀ k < len, WF (f k) ∧ toI (f k) = F k) →
      WF (isumK f len) ∧ toI (isumK f len) = isum F len
  | 0, _ => ⟨wf_zeroK, toI_zeroK'⟩
  | k + 1, hf => by
    obtain ⟨h1, h2⟩ := isumK_toI k (fun j hj => hf j (by omega))
    obtain ⟨hf1, hf2⟩ := hf k (by omega)
    simp only [isumK, isum]
    exact ⟨add_wf h1 hf1, by rw [add_toI h1 hf1, h2, hf2]⟩

theorem iprodK_toI {f : ℕ → KI} {F : ℕ → Interval64} :
    ∀ len, (∀ k < len, WF (f k) ∧ toI (f k) = F k) →
      WF (iprodK f len) ∧ toI (iprodK f len) = iprod F len
  | 0, _ => ⟨wf_one, toI_one'⟩
  | k + 1, hf => by
    obtain ⟨h1, h2⟩ := iprodK_toI k (fun j hj => hf j (by omega))
    obtain ⟨hf1, hf2⟩ := hf k (by omega)
    simp only [iprodK, iprod]
    exact ⟨mul_wf h1 hf1, by rw [mul_toI h1 hf1, h2, hf2]⟩

theorem loGe_of_loGeK {a : KI} {q : ℚ} (h : loGeK a q = true) : (toI a).loGe q = true := by
  simp only [loGeK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨h1, hn⟩, h2⟩ := h
  unfold Interval64.loGe
  show (match Spec.bitsToRat? (toF a.lo).toBits with | some l => decide (q ≤ l) | none => false) = true
  rw [toBits_toF_of_not_nan h1 hn]
  exact h2

theorem hiLe_of_hiLeK {a : KI} {q : ℚ} (h : hiLeK a q = true) : (toI a).hiLe q = true := by
  simp only [hiLeK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨h1, hn⟩, h2⟩ := h
  unfold Interval64.hiLe
  show (match Spec.bitsToRat? (toF a.hi).toBits with | some h => decide (h ≤ q) | none => false) = true
  rw [toBits_toF_of_not_nan h1 hn]
  exact h2

theorem boxEntryOK_sound {lo hi : ℚ} {a : KI} (h : boxEntryOK lo hi a = true)
    {x : ℝ} (h1 : (lo : ℝ) ≤ x) (h2 : x ≤ (hi : ℝ)) : x ∈ toI a := by
  simp only [boxEntryOK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨ha1, ha2⟩, hn1⟩, hn2⟩, h3⟩ := h
  split at h3
  · rename_i l u hl hu
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
    have hl' : bitsToRat? (toF a.lo).toBits = some l := by rw [toBits_toF_of_not_nan ha1 hn1]; exact hl
    have hu' : bitsToRat? (toF a.hi).toBits = some u := by rw [toBits_toF_of_not_nan ha2 hn2]; exact hu
    refine mem_toSet_of_toE (I := toI a) ((isNaN_toF ha1).trans hn1) ((isNaN_toF ha2).trans hn2) ?_ ?_
    · show (toF a.lo).toE ≤ _
      rw [toE_of_bitsToRat? hl']
      exact EReal.coe_le_coe_iff.2 ((by exact_mod_cast h3.1 : (l : ℝ) ≤ (lo : ℝ)).trans h1)
    · show _ ≤ (toF a.hi).toE
      rw [toE_of_bitsToRat? hu']
      exact EReal.coe_le_coe_iff.2 (h2.trans (by exact_mod_cast h3.2 : (hi : ℝ) ≤ (u : ℝ)))
  · simp at h3

/-! ### Membership helpers for `toIMat` and `toIRect` -/

theorem toIMat_mem_of_ratMatOK {n : ℕ} {A : Array KI} {f : ℕ → ℕ → ℚ}
    (hf : ratMatOK n A f = true) :
    (toIMat n A).Mem (Matrix.of fun i j : Fin n => (f i j : ℝ)) := by
  intro i j
  show (f i j : ℝ) ∈ (toIMat n A).get i j
  rw [toIMat_get (n := n) (A := A) i.isLt j.isLt]
  simp only [ratMatOK, List.all_eq_true, List.mem_range] at hf
  exact memQK_sound (hf i i.isLt j j.isLt)

theorem toIMat_mem_of_boxMatOK {n : ℕ} {A : Array KI} {lo hi : ℕ → ℕ → ℚ}
    (h : boxMatOK n A lo hi = true) {A' : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j : Fin n, (lo i j : ℝ) ≤ A' i j ∧ A' i j ≤ (hi i j : ℝ)) :
    (toIMat n A).Mem A' := by
  intro i j
  have hi' : (i : ℕ) < n := i.isLt
  have hj' : (j : ℕ) < n := j.isLt
  show A' ⟨i, hi'⟩ ⟨j, hj'⟩ ∈ (toIMat n A).get i j
  rw [toIMat_get (n := n) (A := A) hi' hj']
  simp only [boxMatOK, List.all_eq_true, List.mem_range] at h
  exact boxEntryOK_sound (h i hi' j hj') (hA ⟨i, hi'⟩ ⟨j, hj'⟩).1 (hA ⟨i, hi'⟩ ⟨j, hj'⟩).2

theorem toIRect_mem_of_ratRectOK {n m : ℕ} {B : Array KI} {f : ℕ → ℕ → ℚ}
    (hf : ratRectOK n m B f = true) :
    (toIRect n m B).Mem (Matrix.of fun (i : Fin n) (j : Fin m) => (f i j : ℝ)) := by
  intro i j
  show (f i j : ℝ) ∈ (toIRect n m B).get i j
  rw [toIRect_get (n := n) (m := m) (B := B) i.isLt j.isLt]
  simp only [ratRectOK, List.all_eq_true, List.mem_range] at hf
  exact memQK_sound (hf i i.isLt j j.isLt)

theorem toIRect_mem_of_boxRectOK {n m : ℕ} {B : Array KI} {lo hi : ℕ → ℕ → ℚ}
    (h : boxRectOK n m B lo hi = true) {B' : Matrix (Fin n) (Fin m) ℝ}
    (hB : ∀ i : Fin n, ∀ l : Fin m, (lo i l : ℝ) ≤ B' i l ∧ B' i l ≤ (hi i l : ℝ)) :
    (toIRect n m B).Mem B' := by
  intro i l
  have hl' : (l : ℕ) < m := l.isLt
  show B' i ⟨l, hl'⟩ ∈ (toIRect n m B).get i l
  rw [toIRect_get (n := n) (m := m) (B := B) i.isLt hl']
  simp only [boxRectOK, List.all_eq_true, List.mem_range] at h
  exact boxEntryOK_sound (h i i.isLt l hl') (hB i ⟨l, hl'⟩).1 (hB i ⟨l, hl'⟩).2

theorem toIRect_vec_mem_of_ratRectOK {n : ℕ} {B : Array KI} {f : ℕ → ℕ → ℚ}
    (hf : ratRectOK n 1 B f = true) (i : Fin n) :
    ((f i 0 : ℚ) : ℝ) ∈ (toIRect n 1 B).get i 0 := by
  rw [toIRect_get i.isLt (by omega : 0 < 1)]
  simp only [ratRectOK, List.all_eq_true, List.mem_range] at hf
  exact memQK_sound (hf i i.isLt 0 (by omega))

theorem toIRect_vec_mem_of_boxRectOK {n : ℕ} {B : Array KI} {lo hi : ℕ → ℕ → ℚ}
    (h : boxRectOK n 1 B lo hi = true) {b : Fin n → ℝ}
    (hb : ∀ i : Fin n, (lo i 0 : ℝ) ≤ b i ∧ b i ≤ (hi i 0 : ℝ)) (i : Fin n) :
    b i ∈ (toIRect n 1 B).get i 0 := by
  rw [toIRect_get i.isLt (by omega : 0 < 1)]
  simp only [boxRectOK, List.all_eq_true, List.mem_range] at h
  exact boxEntryOK_sound (h i i.isLt 0 (by omega)) (hb i).1 (hb i).2

theorem one_mem_toIRect_eyeK (n : ℕ) :
    (toIRect n n (eyeK n)).Mem (1 : Matrix (Fin n) (Fin n) ℝ) := by
  intro i j
  show (1 : Matrix (Fin n) (Fin n) ℝ) i j ∈ (toIRect n n (eyeK n)).get i j
  rw [toIRect_get (n := n) (m := n) (B := eyeK n) i.isLt j.isLt]
  unfold rget eyeK
  have hj : (j : ℕ) < n := j.isLt
  rw [getD_ofFnK (idx_lt i.isLt hj)]
  dsimp only
  rw [idx_div hj, idx_mod hj]
  by_cases h : i = j
  · subst h; simp only [↓reduceIte, toI_one', Matrix.one_apply_eq]; exact mem_one
  · have h' : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
    simp only [h', ↓reduceIte, toI_zeroK', Matrix.one_apply_ne h]; exact zero_mem_zeroI

/-! ### 1. Kernel linear solve soundness -/

section Solve
variable {n m : ℕ} {A B : Array KI} {c : LinCertK}

private theorem cEntK_toI (hA : wfA A = true) (hR : allFiniteK c.R (n * n) = true)
    {i j : ℕ} (hi : i < n) (hj : j < n) :
    WF (cEntK n A c.R i j) ∧
      toI (cEntK n A c.R i j) = cEnt (toIMat n A) (arrF (n * n) c.R) i j := by
  have hd := idotK_toI n
    (f := fun k => ptK (c.R.getD (i * n + k) 0))
    (g := fun k => aget n A k j)
    (F := fun k => xent (toIMat n A).n (arrF (n * n) c.R) i k)
    (G := fun k => (toIMat n A).get k j)
    (fun k hk => by
      have hlt := (wf_of_allFiniteK hR (idx_lt hi hk)).1
      refine ⟨⟨hlt, hlt⟩, ?_⟩
      show toI (ptK (c.R.getD (i * n + k) 0)) = point (fget (arrF (n * n) c.R) (i * n + k))
      rw [fget_arrF (idx_lt hi hk)]; rfl)
    (fun k hk => ⟨aget_wf hA k j, (toIMat_get hk hj).symm⟩)
  unfold cEntK cEnt
  split
  · exact ⟨sub_wf wf_one hd.1, by rw [sub_toI wf_one hd.1, toI_one', hd.2]; rfl⟩
  · exact ⟨sub_wf wf_zeroK hd.1, by rw [sub_toI wf_zeroK hd.1, toI_zeroK', hd.2]; rfl⟩

private theorem c_toI (hA : wfA A = true) (hR : allFiniteK c.R (n * n) = true)
    (hC : cOK n A c.R c.C = true) {i j : ℕ} (hi : i < n) (hj : j < n) :
    WF (c.C.getD (i * n + j) zeroK) ∧
      toI (c.C.getD (i * n + j) zeroK) = cget n (cArr (toIMat n A) (arrF (n * n) c.R)) i j := by
  simp only [cOK, List.all_eq_true, List.mem_range, beq_iff_eq] at hC
  rw [hC i hi j hj]
  have hc := cget_cArr (A := toIMat n A) (R := arrF (n * n) c.R) hi hj
  change WF _ ∧ toI _ = cget (toIMat n A).n (cArr (toIMat n A) (arrF (n * n) c.R)) i j
  rw [hc]
  exact cEntK_toI hA hR hi hj

private theorem rho_toI (hA : wfA A = true) (hR : allFiniteK c.R (n * n) = true)
    (hC : cOK n A c.R c.C = true) (hrho : rhoOK n c.C c.rho = true)
    {i : ℕ} (hi : i < n) :
    WF (c.rho.getD i zeroK) ∧
      toI (c.rho.getD i zeroK) = rho n (cArr (toIMat n A) (arrF (n * n) c.R)) i := by
  simp only [rhoOK, List.all_eq_true, List.mem_range, beq_iff_eq] at hrho
  rw [hrho i hi]
  exact isumK_toI n fun j hj => by
    obtain ⟨h1, h2⟩ := c_toI hA hR hC hi hj
    exact ⟨abs_wf h1, by rw [abs_toI h1, h2]⟩

private theorem res_toI (hA : wfA A = true) (hB : wfA B = true)
    (hXt : allFiniteK c.Xt (n * m) = true) (hres : resOK n m A B c.Xt c.res = true)
    {k l : ℕ} (hk : k < n) (hl : l < m) :
    WF (c.res.getD (k * m + l) zeroK) ∧
      toI (c.res.getD (k * m + l) zeroK) =
        (resArr (toIMat n A) (toIRect n m B) (arrF (n * m) c.Xt)).getD (k * m + l) Mat.zeroI := by
  simp only [resOK, List.all_eq_true, List.mem_range, beq_iff_eq] at hres
  rw [hres k hk l hl]
  have hr := resArr_getD (A := toIMat n A) (B := toIRect n m B) (Xt := arrF (n * m) c.Xt) hk hl
  change WF _ ∧ toI _ = (resArr (toIMat n A) (toIRect n m B) (arrF (n * m) c.Xt)).getD (k * (toIRect n m B).cols + l) Mat.zeroI
  rw [hr]
  have hd := idotK_toI n
    (f := fun j => aget n A k j)
    (g := fun j => ptK (c.Xt.getD (j * m + l) 0))
    (F := fun j => (toIMat n A).get k j)
    (G := fun j => xtI (toIRect n m B).cols (arrF (n * m) c.Xt) j l)
    (fun j hj => ⟨aget_wf hA k j, (toIMat_get hk hj).symm⟩)
    (fun j hj => by
      have hlt := (wf_of_allFiniteK hXt (idx_lt' hj hl)).1
      refine ⟨⟨hlt, hlt⟩, ?_⟩
      show toI (ptK (c.Xt.getD (j * m + l) 0)) = point (fget (arrF (n * m) c.Xt) (j * m + l))
      rw [fget_arrF (idx_lt' hj hl)]; rfl)
  unfold resEntK resEnt
  have hb := rget_wf (m := m) hB k l
  exact ⟨sub_wf hb hd.1, by rw [sub_toI hb hd.1, toIRect_get hk hl, hd.2]; rfl⟩

private theorem z_toI (hA : wfA A = true) (hB : wfA B = true)
    (hR : allFiniteK c.R (n * n) = true) (hXt : allFiniteK c.Xt (n * m) = true)
    (hres : resOK n m A B c.Xt c.res = true) (hZ : zOK n m c.R c.res c.Z = true)
    {i l : ℕ} (hi : i < n) (hl : l < m) :
    WF (c.Z.getD (i * m + l) zeroK) ∧
      toI (c.Z.getD (i * m + l) zeroK) =
        zEnt n m (arrF (n * n) c.R) (resArr (toIMat n A) (toIRect n m B) (arrF (n * m) c.Xt)) i l := by
  simp only [zOK, List.all_eq_true, List.mem_range, beq_iff_eq] at hZ
  rw [hZ i hi l hl]
  exact idotK_toI n
    (fun k hk => by
      have hlt := (wf_of_allFiniteK hR (idx_lt hi hk)).1
      refine ⟨⟨hlt, hlt⟩, ?_⟩
      show toI (ptK (c.R.getD (i * n + k) 0)) = point (fget (arrF (n * n) c.R) (i * n + k))
      rw [fget_arrF (idx_lt hi hk)]; rfl)
    (fun k hk => res_toI hA hB hXt hres hk hl)

theorem linCheck_of_linCheckL (h : linCheckL n m A B c = true) :
    linCheck (toIMat n A) (toIRect n m B)
      (arrF (n * n) c.R) (arrF (n * m) c.Xt) (arrF m c.D) = true := by
  simp only [linCheckL, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm, hA⟩, hB⟩, hR⟩, hXt⟩, hD⟩, hC⟩, hres⟩, hZ⟩, hrho⟩, ht⟩ := h
  simp only [tOKK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at ht
  obtain ⟨hdpos, htlt⟩ := ht
  simp only [linCheck, toIMat_n, toIRect_cols, toIRect_rows, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨⟨⟨decide_eq_true hm, trivial⟩, allFinite_arrF hR⟩, allFinite_arrF hXt⟩, allFinite_arrF hD⟩, ?_⟩
  simp only [Lin.tOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro l hl
    have hlt := (wf_of_allFiniteK hD hl).1
    rw [fget_arrF hl, ← toF_zero]
    have h1 := lt_toF zero_lt hlt
    rw [hdpos l hl] at h1
    exact of_decide_eq_true h1
  · intro i hi l hl
    have hdl := (wf_of_allFiniteK hD hl).1
    obtain ⟨hz1, hz2⟩ := z_toI hA hB hR hXt hres hZ hi hl
    obtain ⟨hr1, hr2⟩ := rho_toI hA hR hC hrho hi
    have hte_wf : WF (tEntK (c.Z.getD (i * m + l) zeroK) (c.rho.getD i zeroK) (c.D.getD l 0)) :=
      add_wf (abs_wf hz1) (mul_wf hr1 ⟨hdl, hdl⟩)
    have hte_toI : toI (tEntK (c.Z.getD (i * m + l) zeroK) (c.rho.getD i zeroK) (c.D.getD l 0)) =
        tEnt (zEnt n m (arrF (n * n) c.R) (resArr (toIMat n A) (toIRect n m B) (arrF (n * m) c.Xt)) i l)
          (rho n (cArr (toIMat n A) (arrF (n * n) c.R)) i) (fget (arrF m c.D) l) := by
      unfold tEntK tEnt
      rw [add_toI (abs_wf hz1) (mul_wf hr1 ⟨hdl, hdl⟩), abs_toI hz1, mul_toI hr1 ⟨hdl, hdl⟩,
        hz2, hr2, fget_arrF hl]; rfl
    have hout := out_t (A := toIMat n A) (B := toIRect n m B)
      (R := arrF (n * n) c.R) (Xt := arrF (n * m) c.Xt) (D := arrF m c.D) hi hl
    change fget (linOut (toIMat n A) (toIRect n m B) (arrF (n * n) c.R) (arrF (n * m) c.Xt) (arrF m c.D))
        (3 * (i * (toIRect n m B).cols + l)) < fget (arrF m c.D) l
    rw [hout]
    simp only [toIMat_n, toIRect_cols]
    have heq : (tEnt (zEnt n m (arrF (n * n) c.R) (resArr (toIMat n A) (toIRect n m B) (arrF (n * m) c.Xt)) i l)
          (rho n (cArr (toIMat n A) (arrF (n * n) c.R)) i) (fget (arrF m c.D) l)).hi =
        toF (tEntK (c.Z.getD (i * m + l) zeroK) (c.rho.getD i zeroK) (c.D.getD l 0)).hi := by
      rw [← hte_toI]; rfl
    rw [heq, fget_arrF hl]
    have h1 := lt_toF hte_wf.2 hdl
    rw [htlt i hi l hl] at h1
    exact of_decide_eq_true h1

theorem enclOfK_toI (h : linCheckL n m A B c = true) {i l : ℕ} (hi : i < n) (hl : l < m) :
    WF (enclOfK n m c i l) ∧
      toI (enclOfK n m c i l) =
        enclOf m (linOut (toIMat n A) (toIRect n m B)
          (arrF (n * n) c.R) (arrF (n * m) c.Xt) (arrF m c.D)) i l := by
  simp only [linCheckL, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hA⟩, hB⟩, hR⟩, hXt⟩, hD⟩, hC⟩, hres⟩, hZ⟩, _⟩, _⟩ := h
  have hdl := (wf_of_allFiniteK hD hl).1
  have hxtl := (wf_of_allFiniteK hXt (idx_lt' hi hl)).1
  obtain ⟨hz1, hz2⟩ := z_toI hA hB hR hXt hres hZ hi hl
  have hd := idotK_toI n
    (f := fun j => c.C.getD (i * n + j) zeroK)
    (g := fun _ => dIK (c.D.getD l 0))
    (F := fun j => cget n (cArr (toIMat n A) (arrF (n * n) c.R)) i j)
    (G := fun _ => dI (fget (arrF m c.D) l))
    (fun j hj => c_toI hA hR hC hi hj)
    (fun _ _ => by rw [fget_arrF hl]; exact dIK_toI hdl)
  unfold enclOfK eEntK
  refine ⟨add_wf ⟨hxtl, hxtl⟩ (add_wf hz1 hd.1), ?_⟩
  have hout := out_e (A := toIMat n A) (B := toIRect n m B)
    (R := arrF (n * n) c.R) (Xt := arrF (n * m) c.Xt) (D := arrF m c.D) hi hl
  change toI _ = enclOf (toIRect n m B).cols
    (linOut (toIMat n A) (toIRect n m B) (arrF (n * n) c.R) (arrF (n * m) c.Xt) (arrF m c.D)) i l
  rw [add_toI ⟨hxtl, hxtl⟩ (add_wf hz1 hd.1), add_toI hz1 hd.1, hz2, hd.2, hout]
  unfold eEnt
  simp only [toIMat_n, toIRect_cols]
  rw [fget_arrF (idx_lt' hi hl), fget_arrF hl]; rfl

theorem certWithin_of_solveWithinL {bnds : List Bound}
    (h : solveWithinL n m A B c bnds = true) :
    certWithin (toIMat n A) (toIRect n m B)
      ⟨arrF (n * n) c.R, arrF (n * m) c.Xt, arrF m c.D⟩ bnds = true := by
  simp only [solveWithinL, Bool.and_eq_true] at h
  obtain ⟨hlin, hbnds⟩ := h
  simp only [certWithin, Bool.and_eq_true]
  refine ⟨linCheck_of_linCheckL hlin, ?_⟩
  simp only [boundsOKK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hbnds
  simp only [boundsOK, toIMat_n, toIRect_cols, List.all_eq_true, Bool.and_eq_true]
  intro b hb
  obtain ⟨⟨hi, hl⟩, hlo, hhi⟩ := hbnds b hb
  have he := (enclOfK_toI hlin hi hl).2
  refine ⟨⟨⟨decide_eq_true hi, decide_eq_true hl⟩, ?_⟩, ?_⟩
  · rw [← he]; exact loGe_of_loGeK hlo
  · rw [← he]; exact hiLe_of_hiLeK hhi

/-- **Kernel invertibility**: `linCheckL` implies `det A' ≠ 0` for every `A' ∈ A`. -/
theorem det_ne_zero_of_linCheckL (h : linCheckL n m A B c = true)
    {A' : Matrix (Fin n) (Fin n) ℝ} (hA : (toIMat n A).Mem A')
    {B' : Matrix (Fin n) (Fin m) ℝ} (hB : (toIRect n m B).Mem B') :
    A'.det ≠ 0 :=
  det_ne_zero_of_linCheck (linCheck_of_linCheckL h) hA hB

/-- **Kernel linear solve bounds**: for every `A' ∈ A`, `B' ∈ B`, `A'` is invertible and
    every solution `X` of `A' X = B'` satisfies all bounds in `bnds`. -/
theorem bounds_of_solveWithinL {bnds : List Bound}
    (h : solveWithinL n m A B c bnds = true)
    {A' : Matrix (Fin n) (Fin n) ℝ} (hA : (toIMat n A).Mem A')
    {B' : Matrix (Fin n) (Fin m) ℝ} (hB : (toIRect n m B).Mem B')
    {X : Matrix (Fin n) (Fin m) ℝ} (hX : A' * X = B') :
    A'.det ≠ 0 ∧ ∀ (i : Fin n) (l : Fin m) (lo hi : ℚ),
      ((i : ℕ), (l : ℕ), lo, hi) ∈ bnds → (lo : ℝ) ≤ X i l ∧ X i l ≤ (hi : ℝ) :=
  bounds_of_certWithin (certWithin_of_solveWithinL h) hA hB hX

/-- **Kernel vector solve bounds** (`m = 1`): for every `A' ∈ A`, `b ∈ B`, `A'` is invertible
    and every solution `x` of `A' *ᵥ x = b` satisfies all bounds in `bnds`. -/
theorem vec_bounds_of_solveWithinL {bnds : List Bound}
    (h : solveWithinL n 1 A B c bnds = true)
    {A' : Matrix (Fin n) (Fin n) ℝ} (hA : (toIMat n A).Mem A')
    {b : Fin n → ℝ} (hb : ∀ i : Fin n, b i ∈ (toIRect n 1 B).get i 0)
    {x : Fin n → ℝ} (hx : A' *ᵥ x = b) :
    A'.det ≠ 0 ∧ ∀ (i : Fin n) (lo hi : ℚ),
      ((i : ℕ), 0, lo, hi) ∈ bnds → (lo : ℝ) ≤ x i ∧ x i ≤ (hi : ℝ) := by
  have hB : (toIRect n 1 B).Mem (Matrix.of fun i (_ : Fin 1) => b i) := fun i j => by
    have hj : (j : ℕ) = 0 := by have := j.isLt; simp [toIRect_cols] at this; omega
    show b i ∈ (toIRect n 1 B).get i j
    rw [hj]; exact hb i
  have hX : A' * (Matrix.of fun i (_ : Fin 1) => x i) = Matrix.of fun i (_ : Fin 1) => b i := by
    ext i j
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congr_fun hx i
  obtain ⟨hd, hbd⟩ := bounds_of_solveWithinL h hA hB hX
  exact ⟨hd, fun i lo hi hmem => hbd i ⟨0, by omega⟩ lo hi hmem⟩

/-- **Kernel inverse bounds**: with `B = eyeK n`, `A'` is invertible and every entry of `A'⁻¹`
    satisfies all bounds in `bnds`. -/
theorem inv_bounds_of_solveWithinL {bnds : List Bound}
    (h : solveWithinL n n A (eyeK n) c bnds = true)
    {A' : Matrix (Fin n) (Fin n) ℝ} (hA : (toIMat n A).Mem A') :
    A'.det ≠ 0 ∧ ∀ (i j : Fin n) (lo hi : ℚ),
      ((i : ℕ), (j : ℕ), lo, hi) ∈ bnds → (lo : ℝ) ≤ A'⁻¹ i j ∧ A'⁻¹ i j ≤ (hi : ℝ) := by
  have hB := one_mem_toIRect_eyeK n
  have hlin : linCheckL n n A (eyeK n) c = true := by
    simp only [solveWithinL, Bool.and_eq_true] at h; exact h.1
  have hdet : A'.det ≠ 0 := det_ne_zero_of_linCheckL hlin hA hB
  have hinv : A' * A'⁻¹ = 1 := Matrix.mul_nonsing_inv A' (isUnit_iff_ne_zero.2 hdet)
  exact bounds_of_solveWithinL h hA hB hinv

end Solve

/-! ### 2. Kernel determinant soundness -/

section Det
variable {n : ℕ} {A : Array KI} {c : DetCertK}

private theorem xlIK_toI (hXL : allFiniteK c.XL (n * n) = true)
    {i k : ℕ} (hi : i < n) (hk : k ≤ i) :
    WF (xlIK n c.XL i k) ∧ toI (xlIK n c.XL i k) = xlI n (arrF (n * n) c.XL) i k := by
  unfold xlIK xlI
  split
  · exact ⟨wf_one, toI_one'⟩
  · have hlt := (wf_of_allFiniteK hXL (idx_lt hi (by omega : k < n))).1
    refine ⟨⟨hlt, hlt⟩, ?_⟩
    rw [fget_arrF (idx_lt hi (by omega : k < n))]; rfl

private theorem t1_toI (hA : wfA A = true)
    (hsw : c.sw.all (fun p => decide (p.1 < n) && decide (p.2 < n)) = true)
    (hXL : allFiniteK c.XL (n * n) = true)
    (hT1 : t1OK n A (permArr n c.sw) c.XL c.T1 = true)
    {i j : ℕ} (hi : i < n) (hj : j < n) :
    WF (c.T1.getD (i * n + j) zeroK) ∧
      toI (c.T1.getD (i * n + j) zeroK) =
        (t1Arr (toIMat n A) (permArr n c.sw) (arrF (n * n) c.XL)).getD (i * n + j) Mat.zeroI := by
  simp only [t1OK, List.all_eq_true, List.mem_range, beq_iff_eq] at hT1
  rw [hT1 i hi j hj]
  have ht1 := t1Arr_getD (A := toIMat n A) (p := permArr n c.sw) (XL := arrF (n * n) c.XL) hi hj
  simp only [toIMat_n] at ht1
  rw [ht1]
  have hsw' : SwOK n c.sw := by
    intro p hp
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hsw
    exact hsw p hp
  exact idotK_toI (i + 1)
    (fun k hk => xlIK_toI hXL hi (by omega))
    (fun k hk => by
      have hp : (permArr n c.sw).getD k 0 < n := by
        rw [permArr_getD (by omega : k < n)]
        exact permIdx_lt hsw' (by omega)
      exact ⟨aget_wf hA _ j, (toIMat_get hp hj).symm⟩)

private theorem detRhoEntK_toI (hA : wfA A = true)
    (hsw : c.sw.all (fun p => decide (p.1 < n) && decide (p.2 < n)) = true)
    (hXL : allFiniteK c.XL (n * n) = true) (hXU : allFiniteK c.XU (n * n) = true)
    (hT1 : t1OK n A (permArr n c.sw) c.XL c.T1 = true)
    {i : ℕ} (hi : i < n) :
    WF (detRhoEntK n c.XU c.T1 i) ∧
      toI (detRhoEntK n c.XU c.T1 i) =
        isum (fun j => Interval64.abs
          (dcEnt n (arrF (n * n) c.XU)
            (t1Arr (toIMat n A) (permArr n c.sw) (arrF (n * n) c.XL)) i j)) n := by
  refine isumK_toI n fun j hj => ?_
  have ht2 := idotK_toI (n - i)
    (f := fun t => ptK (c.XU.getD (i * n + (i + t)) 0))
    (g := fun t => c.T1.getD ((i + t) * n + j) zeroK)
    (F := fun t => point (fget (arrF (n * n) c.XU) (i * n + (i + t))))
    (G := fun t => (t1Arr (toIMat n A) (permArr n c.sw) (arrF (n * n) c.XL)).getD ((i + t) * n + j) Mat.zeroI)
    (fun t ht => by
      have hlt := (wf_of_allFiniteK hXU (idx_lt hi (by omega : i + t < n))).1
      refine ⟨⟨hlt, hlt⟩, ?_⟩
      rw [fget_arrF (idx_lt hi (by omega : i + t < n))]; rfl)
    (fun t ht => t1_toI hA hsw hXL hT1 (by omega) hj)
  have hdc : WF (dcEntK n c.XU c.T1 i j) ∧
      toI (dcEntK n c.XU c.T1 i j) =
        dcEnt n (arrF (n * n) c.XU) (t1Arr (toIMat n A) (permArr n c.sw) (arrF (n * n) c.XL)) i j := by
    unfold dcEntK dcEnt t2EntK t2Ent
    split
    · exact ⟨sub_wf wf_one ht2.1, by rw [sub_toI wf_one ht2.1, toI_one', ht2.2]⟩
    · exact ⟨sub_wf wf_zeroK ht2.1, by rw [sub_toI wf_zeroK ht2.1, toI_zeroK', ht2.2]⟩
  exact ⟨abs_wf hdc.1, by rw [abs_toI hdc.1, hdc.2]⟩

theorem detCheck_of_detCheckL (h : detCheckL n A c = true) :
    detCheck (toIMat n A) ⟨c.sw, arrF (n * n) c.XL, arrF (n * n) c.XU, toF c.a⟩ = true := by
  simp only [detCheckL, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hA, hsw⟩, hXL⟩, hXU⟩, halt⟩, hanan⟩, hainf⟩, ha1⟩, hT1, hrho⟩ := h
  simp only [detCheck, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨hsw, allFinite_arrF hXL⟩, allFinite_arrF hXU⟩,
    (isNaN_toF halt).trans hanan⟩, by rw [isInf_toF halt, hanan, hainf]; rfl⟩, ?_⟩, ?_⟩
  · have h1 := lt_toF halt oneBits_lt
    rw [ha1, toF_one] at h1
    exact of_decide_eq_true h1
  · simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hrho ⊢
    intro i hi
    rw [detRho_eq (A := toIMat n A) hi]
    simp only [toIMat_n]
    obtain ⟨hr1, hr2⟩ := detRhoEntK_toI hA hsw hXL hXU hT1 hi
    have heq : (isum (fun j => Interval64.abs (dcEnt n (arrF (n * n) c.XU)
        (t1Arr (toIMat n A) (permArr n c.sw) (arrF (n * n) c.XL)) i j)) n).hi =
        toF (detRhoEntK n c.XU c.T1 i).hi := by
      rw [← hr2]; rfl
    rw [heq]
    have h1 := le_toF hr1.2 halt
    rw [hrho i hi] at h1
    exact of_decide_eq_true h1

theorem detEnclK_toI (h : detCheckL n A c = true) :
    toI (detEnclK n c) =
      detEncl (toIMat n A) ⟨c.sw, arrF (n * n) c.XL, arrF (n * n) c.XU, toF c.a⟩ := by
  simp only [detCheckL, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hXU⟩, halt⟩, _⟩, _⟩, _⟩, _, _⟩ := h
  have hpt : WF (ptK c.a) := ⟨halt, halt⟩
  have hsub := sub_toI wf_one hpt
  have hsub_wf := sub_wf wf_one hpt
  have hadd := add_toI wf_one hpt
  have hadd_wf := add_wf wf_one hpt
  have hp1 := ipow_toI hsub_wf n
  have hp2 := ipow_toI hadd_wf n
  have hd := iprodK_toI n
    (f := fun i => ptK (c.XU.getD (i * n + i) 0))
    (F := fun i => point (fget (arrF (n * n) c.XU) (i * n + i)))
    (fun i hi => by
      have hlt := (wf_of_allFiniteK hXU (idx_lt hi hi)).1
      refine ⟨⟨hlt, hlt⟩, ?_⟩
      rw [fget_arrF (idx_lt hi hi)]; rfl)
  have hbox_wf : WF ⟨(KI.ipow (KI.sub KI.one (ptK c.a)) n).lo,
      (KI.ipow (KI.add KI.one (ptK c.a)) n).hi⟩ := ⟨hp1.2.1, hp2.2.2⟩
  have hbox_toI : toI ⟨(KI.ipow (KI.sub KI.one (ptK c.a)) n).lo,
      (KI.ipow (KI.add KI.one (ptK c.a)) n).hi⟩ =
      ⟨(ipow (point 1 - point (toF c.a)) n).lo,
        (ipow (point 1 + point (toF c.a)) n).hi⟩ := by
    have hlo : toF (KI.ipow (KI.sub KI.one (ptK c.a)) n).lo =
        (ipow (point 1 - point (toF c.a)) n).lo := by
      have := congrArg Interval64.lo hp1.1
      rw [hsub, toI_one'] at this; exact this
    have hhi : toF (KI.ipow (KI.add KI.one (ptK c.a)) n).hi =
        (ipow (point 1 + point (toF c.a)) n).hi := by
      have := congrArg Interval64.hi hp2.1
      rw [hadd, toI_one'] at this; exact this
    show (⟨toF _, toF _⟩ : Interval64) = _
    rw [hlo, hhi]
  unfold detEnclK detEncl
  have hdiv_wf := div_wf hbox_wf hd.1
  have hdiv := div_toI hbox_wf hd.1
  rw [hbox_toI, hd.2] at hdiv
  split
  · exact hdiv
  · rw [neg_toI hdiv_wf, hdiv]; rfl

/-- **Kernel determinant enclosure**: `det A' ∈ toI (detEnclK n c)` for every `A' ∈ A`. -/
theorem det_mem_of_detCheckL (h : detCheckL n A c = true)
    {A' : Matrix (Fin n) (Fin n) ℝ} (hA : (toIMat n A).Mem A') :
    A'.det ∈ toI (detEnclK n c) := by
  rw [detEnclK_toI h]
  exact det_mem_of_detCheck (detCheck_of_detCheckL h) hA

/-- **Kernel determinant bounds**: `lo ≤ det A' ≤ hi` for every `A' ∈ A`. -/
theorem det_bounds_of_detWithinL {lo hi : ℚ} (h : detWithinL n A c lo hi = true)
    {A' : Matrix (Fin n) (Fin n) ℝ} (hA : (toIMat n A).Mem A') :
    (lo : ℝ) ≤ A'.det ∧ A'.det ≤ (hi : ℝ) := by
  simp only [detWithinL, Bool.and_eq_true] at h
  obtain ⟨hc, hlo, hhi⟩ := h
  have hm := det_mem_of_detCheckL hc hA
  exact ⟨ge_of_mem_loGe hm (loGe_of_loGeK hlo), le_of_mem_hiLe hm (hiLe_of_hiLeK hhi)⟩

end Det

/-! ### 3. Kernel symmetric eigenvalue soundness -/

section Eig
variable {n : ℕ} {A : Array KI} {c : EigCertK}

/-- The `EigCert` decoded from `c : EigCertK`. -/
noncomputable def toEigCert (n : ℕ) (c : EigCertK) : EigCert :=
  ⟨arrF (n * n) c.X, arrF (n * n) c.lin.R, arrF (n * n) c.lin.Xt, arrF n c.lin.D⟩

private theorem toIMat_XMat (hXM : xMatOK n c.X c.XMat = true) :
    toIMat n c.XMat = IMat.ofFloats n (arrF (n * n) c.X) := by
  simp only [xMatOK, List.all_eq_true, List.mem_range, beq_iff_eq] at hXM
  unfold toIMat IMat.ofFloats IMat.ofFn arrF
  have hlo : Interval64.FloatArray.ofFn (n * n)
      (fun k => toFl (aget n c.XMat (k / n) (k % n)).lo) =
      Interval64.FloatArray.ofFn (n * n) (fun k => toF (c.X.getD k 0)) :=
    floatArray_ofFn_congr fun k hk => by
      have hm : (k / n) * n + k % n = k := Nat.div_add_mod' k n
      unfold aget
      rw [hm, hXM k hk]; rfl
  have hhi : Interval64.FloatArray.ofFn (n * n)
      (fun k => toFl (aget n c.XMat (k / n) (k % n)).hi) =
      Interval64.FloatArray.ofFn (n * n) (fun k => toF (c.X.getD k 0)) :=
    floatArray_ofFn_congr fun k hk => by
      have hm : (k / n) * n + k % n = k := Nat.div_add_mod' k n
      unfold aget
      rw [hm, hXM k hk]; rfl
  exact congrArg₂ (IMat.mk n) hlo hhi

private theorem axEntK_toI (hA : wfA A = true) (hX : allFiniteK c.X (n * n) = true)
    {i l : ℕ} (hi : i < n) (hl : l < n) :
    WF (axEntK n A c.X i l) ∧
      toI (axEntK n A c.X i l) = axEnt (toIMat n A) (arrF (n * n) c.X) i l :=
  idotK_toI n
    (fun k hk => ⟨aget_wf hA i k, (toIMat_get hi hk).symm⟩)
    (fun k hk => by
      have hlt := (wf_of_allFiniteK hX (idx_lt hk hl)).1
      refine ⟨⟨hlt, hlt⟩, ?_⟩
      show toI (ptK (c.X.getD (k * n + l) 0)) = point (fget (arrF (n * n) c.X) (k * n + l))
      rw [fget_arrF (idx_lt hk hl)]; rfl)

private theorem toIRect_AX (hA : wfA A = true) (hX : allFiniteK c.X (n * n) = true)
    (hAX : axOK n A c.X c.AX = true) :
    toIRect n n c.AX = mulXP (toIMat n A) (arrF (n * n) c.X) := by
  simp only [axOK, List.all_eq_true, List.mem_range, beq_iff_eq] at hAX
  unfold toIRect IRect.ofFn mulXP
  have hlo : Interval64.FloatArray.ofFn (n * n)
      (fun k => toFl (rget n c.AX (k / n) (k % n)).lo) =
      Interval64.FloatArray.ofFn (n * n)
        (fun k => fget (mulXPOut (toIMat n A) (arrF (n * n) c.X)) (2 * k)) :=
    floatArray_ofFn_congr fun k hk => by
      have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · simp at hk
        · exact hpos
      have hi : k / n < n := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hl : k % n < n := Nat.mod_lt k hn
      have hm : (k / n) * n + k % n = k := Nat.div_add_mod' k n
      have hmul := fget_mulXPSpec_lo (A := toIMat n A) (X := arrF (n * n) c.X) hi hl
      simp only [toIMat_n] at hmul
      rw [hm] at hmul
      unfold mulXPOut
      rw [hmul]
      unfold rget
      rw [hAX (k / n) hi (k % n) hl]
      exact congrArg Interval64.lo (axEntK_toI hA hX hi hl).2
  have hhi : Interval64.FloatArray.ofFn (n * n)
      (fun k => toFl (rget n c.AX (k / n) (k % n)).hi) =
      Interval64.FloatArray.ofFn (n * n)
        (fun k => fget (mulXPOut (toIMat n A) (arrF (n * n) c.X)) (2 * k + 1)) :=
    floatArray_ofFn_congr fun k hk => by
      have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · simp at hk
        · exact hpos
      have hi : k / n < n := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hl : k % n < n := Nat.mod_lt k hn
      have hm : (k / n) * n + k % n = k := Nat.div_add_mod' k n
      have hmul := fget_mulXPSpec_hi (A := toIMat n A) (X := arrF (n * n) c.X) hi hl
      simp only [toIMat_n] at hmul
      rw [hm] at hmul
      unfold mulXPOut
      rw [hmul]
      unfold rget
      rw [hAX (k / n) hi (k % n) hl]
      exact congrArg Interval64.hi (axEntK_toI hA hX hi hl).2
  exact congrArg₂ (IRect.mk n n) hlo hhi

private theorem eigC_toI (hA : wfA A = true) (hX : allFiniteK c.X (n * n) = true)
    (hXM : xMatOK n c.X c.XMat = true) (hAX : axOK n A c.X c.AX = true)
    (hlin : linCheckL n n c.XMat c.AX c.lin = true) (hC : eigCOK n c.lin c.C = true)
    {i l : ℕ} (hi : i < n) (hl : l < n) :
    WF (c.C.getD (i * n + l) zeroK) ∧
      toI (c.C.getD (i * n + l) zeroK) =
        (eigC (toIMat n A) (toEigCert n c)).getD (i * n + l) Mat.zeroI := by
  simp only [eigCOK, List.all_eq_true, List.mem_range, beq_iff_eq] at hC
  rw [hC i hi l hl]
  have hec := eigC_get (A := toIMat n A) (c := toEigCert n c) hi hl
  simp only [toIMat_n] at hec
  rw [hec]
  obtain ⟨hw, he⟩ := enclOfK_toI hlin hi hl
  rw [toIMat_XMat hXM, toIRect_AX hA hX hAX] at he
  exact ⟨hw, he⟩

private theorem gRadIK_toI (hA : wfA A = true) (hX : allFiniteK c.X (n * n) = true)
    (hXM : xMatOK n c.X c.XMat = true) (hAX : axOK n A c.X c.AX = true)
    (hlin : linCheckL n n c.XMat c.AX c.lin = true) (hC : eigCOK n c.lin c.C = true)
    {i : ℕ} (hi : i < n) :
    WF (gRadIK n c.C i) ∧
      toI (gRadIK n c.C i) = gRadI n (eigC (toIMat n A) (toEigCert n c)) i :=
  isumSkipK_toI n fun j hj => by
    obtain ⟨hw, he⟩ := eigC_toI hA hX hXM hAX hlin hC hi hj
    exact ⟨abs_wf hw, by rw [abs_toI hw, he]⟩

private theorem gEnclK_toI_aux (hA : wfA A = true) (hX : allFiniteK c.X (n * n) = true)
    (hXM : xMatOK n c.X c.XMat = true) (hAX : axOK n A c.X c.AX = true)
    (hlin : linCheckL n n c.XMat c.AX c.lin = true) (hC : eigCOK n c.lin c.C = true)
    {i : ℕ} (hi : i < n) :
    WF (gEnclK n c.C i) ∧
      toI (gEnclK n c.C i) = gEncl n (eigC (toIMat n A) (toEigCert n c)) i := by
  obtain ⟨hcw, hce⟩ := eigC_toI hA hX hXM hAX hlin hC hi hi
  obtain ⟨hrw, hre⟩ := gRadIK_toI hA hX hXM hAX hlin hC hi
  obtain ⟨hdw, hde⟩ := dIK_toI hrw.2
  unfold gEnclK gEncl
  refine ⟨add_wf hcw hdw, ?_⟩
  rw [add_toI hcw hdw, hce, hde]
  have hhi : toF (gRadIK n c.C i).hi = (gRadI n (eigC (toIMat n A) (toEigCert n c)) i).hi :=
    congrArg Interval64.hi hre
  rw [hhi]

theorem eigCheck_of_eigCheckL (h : eigCheckL n A c = true) :
    eigCheck (toIMat n A) (toEigCert n c) = true := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [eigCheck, toIMat, IMat.ofFn]
  have h0 : (n == 0) = false := Bool.eq_false_iff.2 fun hb => hn.ne' (beq_iff_eq.1 hb)
  simp only [eigCheckL, h0, Bool.false_or, Bool.and_eq_true] at h
  obtain ⟨hA, ⟨⟨⟨⟨⟨hX, hXM⟩, hAX⟩, hlin⟩, hC⟩, hg⟩⟩ := h
  simp only [eigCheck, toIMat_n, toEigCert, Bool.or_eq_true, Bool.and_eq_true]
  right
  refine ⟨⟨allFinite_arrF hX, ?_⟩, ?_⟩
  · have hl := linCheck_of_linCheckL hlin
    rwa [toIMat_XMat hXM, toIRect_AX hA hX hAX] at hl
  · simp only [gFiniteK, List.all_eq_true, List.mem_range, Bool.and_eq_true,
      Bool.not_eq_true'] at hg
    simp only [gFinite, List.all_eq_true, List.mem_range, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq]
    intro i hi
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hg i hi
    obtain ⟨hgw, hge⟩ := gEnclK_toI_aux hA hX hXM hAX hlin hC hi
    obtain ⟨hrw, hre⟩ := gRadIK_toI hA hX hXM hAX hlin hC hi
    have hlo : (gEncl n (eigC (toIMat n A) (toEigCert n c)) i).lo = toF (gEnclK n c.C i).lo :=
      (congrArg Interval64.lo hge).symm
    have hhi : (gEncl n (eigC (toIMat n A) (toEigCert n c)) i).hi = toF (gEnclK n c.C i).hi :=
      (congrArg Interval64.hi hge).symm
    have hrhi : (gRadI n (eigC (toIMat n A) (toEigCert n c)) i).hi = toF (gRadIK n c.C i).hi :=
      (congrArg Interval64.hi hre).symm
    have hrle : (0 : Float) ≤ toF (gRadIK n c.C i).hi := by
      rw [← toF_zero]
      have hle := le_toF zero_lt hrw.2
      rw [h7] at hle
      exact of_decide_eq_true hle
    change ((((((gEncl n (eigC (toIMat n A) (toEigCert n c)) i).lo.isNaN = false ∧
      (gEncl n (eigC (toIMat n A) (toEigCert n c)) i).lo.isInf = false) ∧
      (gEncl n (eigC (toIMat n A) (toEigCert n c)) i).hi.isNaN = false) ∧
      (gEncl n (eigC (toIMat n A) (toEigCert n c)) i).hi.isInf = false) ∧
      (gRadI n (eigC (toIMat n A) (toEigCert n c)) i).hi.isNaN = false) ∧
      (gRadI n (eigC (toIMat n A) (toEigCert n c)) i).hi.isInf = false) ∧
      0 ≤ (gRadI n (eigC (toIMat n A) (toEigCert n c)) i).hi
    refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [hlo, isNaN_toF hgw.1]; exact h1
    · rw [hlo, isInf_toF hgw.1]; unfold gEnclK; rw [h1, h2]; rfl
    · rw [hhi, isNaN_toF hgw.2]; exact h3
    · rw [hhi, isInf_toF hgw.2]; unfold gEnclK; rw [h3, h4]; rfl
    · rw [hrhi, isNaN_toF hrw.2]; exact h5
    · rw [hrhi, isInf_toF hrw.2, h5, h6]; rfl
    · rw [hrhi]; exact hrle

theorem gEnclK_toI (h : eigCheckL n A c = true) {i : ℕ} (hi : i < n) :
    WF (gEnclK n c.C i) ∧
      toI (gEnclK n c.C i) = (eigEncl (toIMat n A) (toEigCert n c)).getD i Mat.zeroI := by
  have hn : 0 < n := by omega
  have h0 : (n == 0) = false := Bool.eq_false_iff.2 fun hb => hn.ne' (beq_iff_eq.1 hb)
  simp only [eigCheckL, h0, Bool.false_or, Bool.and_eq_true] at h
  obtain ⟨hA, ⟨⟨⟨⟨⟨hX, hXM⟩, hAX⟩, hlin⟩, hC⟩, _⟩⟩ := h
  rw [eigEncl_get (A := toIMat n A) hi]
  exact gEnclK_toI_aux hA hX hXM hAX hlin hC hi

/-- **Kernel eigenvalue enclosure**: every eigenvalue `μ` of `A' ∈ A` lies in some
    Gershgorin interval `toI (gEnclK n c.C i)`. -/
theorem ev_mem_of_eigCheckL (h : eigCheckL n A c = true)
    {A' : Matrix (Fin n) (Fin n) ℝ} (hA : (toIMat n A).Mem A')
    {μ : ℝ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' A') μ) :
    ∃ i : Fin n, μ ∈ toI (gEnclK n c.C i) := by
  obtain ⟨i, hi⟩ := eigCheck_sound (eigCheck_of_eigCheckL h) hA hμ
  exact ⟨i, by rw [(gEnclK_toI h i.isLt).2]; exact hi⟩

/-- **Kernel `λ_min ≥ s`**: every eigenvalue `μ` of `A' ∈ A` satisfies `s ≤ μ`. -/
theorem lamMin_ge_of_lamMinGeL {s : ℚ} (h : lamMinGeL n A c s = true)
    {A' : Matrix (Fin n) (Fin n) ℝ} (hA : (toIMat n A).Mem A')
    {μ : ℝ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' A') μ) : (s : ℝ) ≤ μ := by
  simp only [lamMinGeL, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨hc, hb⟩ := h
  obtain ⟨i, hi⟩ := ev_mem_of_eigCheckL hc hA hμ
  exact ge_of_mem_loGe hi (loGe_of_loGeK (hb i i.isLt))

/-- **Kernel `λ_max ≤ s`**: every eigenvalue `μ` of `A' ∈ A` satisfies `μ ≤ s`. -/
theorem lamMax_le_of_lamMaxLeL {s : ℚ} (h : lamMaxLeL n A c s = true)
    {A' : Matrix (Fin n) (Fin n) ℝ} (hA : (toIMat n A).Mem A')
    {μ : ℝ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' A') μ) : μ ≤ (s : ℝ) := by
  simp only [lamMaxLeL, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨hc, hb⟩ := h
  obtain ⟨i, hi⟩ := ev_mem_of_eigCheckL hc hA hμ
  exact le_of_mem_hiLe hi (hiLe_of_hiLeK (hb i i.isLt))

/-- **Kernel positive definiteness via eigenvalues**: every real symmetric `A' ∈ A` is
    positive definite. -/
theorem posDef_of_eigIsPDL (h : eigIsPDL n A c = true)
    {A' : Matrix (Fin n) (Fin n) ℝ} (hsym : A'ᵀ = A') (hA : (toIMat n A).Mem A') : A'.PosDef := by
  simp only [eigIsPDL, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨hc, hp⟩ := h
  refine (isHermitian_of_symm hsym).posDef_iff_eigenvalues_pos.2 fun i => ?_
  obtain ⟨j, hj⟩ := ev_mem_of_eigCheckL hc hA (hasEigenvalue_eigenvalues (isHermitian_of_symm hsym) i)
  have hgw := (gEnclK_toI hc j.isLt).1
  have hlo : (0 : Float) < (toI (gEnclK n c.C j)).lo := by
    show (0 : Float) < toF (gEnclK n c.C j).lo
    rw [← toF_zero]
    have hlt := lt_toF zero_lt hgw.1
    rw [hp j j.isLt] at hlt
    exact of_decide_eq_true hlt
  exact pos_of_mem_lo hj hlo

/-- **Kernel eigenvalue bounds**: if `bnds` covers every index `i : Fin n`, then every
    eigenvalue `μ` of `A' ∈ A` lies in `[lo, hi]` for some `(i, lo, hi) ∈ bnds`. -/
theorem ev_bounds_of_eigWithinL {bnds : List EigBound} (h : eigWithinL n A c bnds = true)
    {A' : Matrix (Fin n) (Fin n) ℝ} (hA : (toIMat n A).Mem A')
    {μ : ℝ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' A') μ)
    (hcov : ∀ i : Fin n, ∃ lo hi : ℚ, ((i : ℕ), lo, hi) ∈ bnds) :
    ∃ b ∈ bnds, (b.2.1 : ℝ) ≤ μ ∧ μ ≤ (b.2.2 : ℝ) := by
  simp only [eigWithinL, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hc, hb⟩ := h
  obtain ⟨i, hi⟩ := ev_mem_of_eigCheckL hc hA hμ
  obtain ⟨lo, hiq, hmem⟩ := hcov i
  obtain ⟨_, hlo, hhi⟩ := hb ((i : ℕ), lo, hiq) hmem
  exact ⟨((i : ℕ), lo, hiq), hmem,
    ge_of_mem_loGe hi (loGe_of_loGeK hlo), le_of_mem_hiLe hi (hiLe_of_hiLeK hhi)⟩

/-- Requested rational bounds hold for any eigenvalue landing in Gershgorin interval `i`. -/
theorem bounds_of_eigWithinL {bnds : List EigBound} (h : eigWithinL n A c bnds = true)
    {μ : ℝ} {i : ℕ} {lo hi : ℚ} (hb : (i, lo, hi) ∈ bnds)
    (hmem : μ ∈ toI (gEnclK n c.C i)) :
    (lo : ℝ) ≤ μ ∧ μ ≤ (hi : ℝ) := by
  simp only [eigWithinL, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨_, hlo, hhi⟩ := h.2 (i, lo, hi) hb
  exact ⟨ge_of_mem_loGe hmem (loGe_of_loGeK hlo), le_of_mem_hiLe hmem (hiLe_of_hiLeK hhi)⟩

end Eig

end RealFP.KLin
