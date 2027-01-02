/-
Copyright (c) 2027 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Fast scaled-integer (`II`) verified time-evolution checker for the 1D viscous Burgers
infinite Fourier-sine system on [0, 2π]:
  u_t + u u_x = ν u_xx,   u(x, t) = ∑_{k ≥ 1} a_k(t) sin(k x).

Uses `KI.exp` once at startup to certify the `N` Duhamel factors `(E_k, P1_k, P2_k)`
into scaled integers `II` at scale `S` (e.g. `10^12`), then runs the entire 2nd-order
Duhamel + Zgliczyński tail-isolation trajectory in GMP integer arithmetic inside
`decide +kernel` (~500× faster than `KI`, using only the standard three axioms).

Main theorem: `RealFP.burgersInt_sound`, stated for the **full infinite Fourier system**.
-/
import RealFPMathlib.PDE.Burgers
import RealFPMathlib.PDE.IntInterval

open Interval64 Interval64.Spec Interval64.KF
open Set BigOperators

noncomputable section

namespace RealFP.PDE

/-- Precomputed scaled-integer constants for modes `1 .. N` at scale `S`. -/
structure BurgersIntPrecomp where
  E : List II
  P1 : List II
  P2 : List II
  Etube : List II
  P1tube : List II
  lamI : List II        -- ν * k² for k = 1 .. N
  halfI : List II       -- k / 2 for k = 1 .. N
  quarterI : List II    -- k / 4 for k = 1 .. N
  invPow : List II      -- 1 / (N + 1 + r)^s for r = 0 .. N
  tailRad2 : List II    -- C² / ((N + 1 + k)^s * (s - 1) * N^(s - 1)) for k = 1 .. N
  tailL1 : II           -- C / ((s - 1) * N^(s - 1))
  powHalf : List II     -- (Nhalf + r)^s for r = 0 .. N - Nhalf
  wLowFac : List II     -- ((N + 1) / (N + 1 - (1 + r)))^s for r = 0 .. Nhalf - 2
  invTwo : II           -- 1 / 2
  invN1 : II            -- 1 / (N + 1)
  twoPowS : II          -- 2^s
  nuC : II              -- ν * C
  CI : II               -- C
  deriving DecidableEq

/-- Build `BurgersIntPrecomp` and check that the `KI` Duhamel factors embed into `II`. -/
def mkBurgersIntPrecomp (S : ℕ) (ν h C : ℚ) (N s : ℕ) : Option BurgersIntPrecomp :=
  let ks := (List.range N).map (· + 1)
  let Nhalf := (N + 2) / 2
  let dc := mkDuhamelCoeffs (KI.ofRat ν) (KI.ofRat h) N
  let E := dc.E.map (kiToII S)
  let P1 := dc.P1.map (kiToII S)
  let P2 := dc.P2.map (kiToII S)
  let okE := (List.range N).all fun r => kiSubsetII S (getM dc.E (1 + r)) (getMI E (1 + r))
  let okP1 := (List.range N).all fun r => kiSubsetII S (getM dc.P1 (1 + r)) (getMI P1 (1 + r))
  let okP2 := (List.range N).all fun r => kiSubsetII S (getM dc.P2 (1 + r)) (getMI P2 (1 + r))
  if !okE || !okP1 || !okP2 then none
  else
    let Etube := E.map fun e => iiHull e (iiOne S)
    let P1tube := P1.map fun p => iiHull iiZero p
    let lamI := ks.map fun (k : ℕ) => iiOfRat S (ν * ((k * k : ℕ) : ℚ))
    let halfI := ks.map fun (k : ℕ) => iiOfRat S (((k : ℕ) : ℚ) / 2)
    let quarterI := ks.map fun (k : ℕ) => iiOfRat S (((k : ℕ) : ℚ) / 4)
    let invPow := (List.range (N + 1)).map fun r =>
      iiOfRat S (1 / (((N + 1 + r : ℕ) : ℚ) ^ s))
    let denomTailQ : ℚ := ((s - 1 : ℕ) : ℚ) * ((N : ℚ) ^ (s - 1))
    let tailL1 := iiOfRat S (C / denomTailQ)
    let tailRad2 := ks.map fun (k : ℕ) =>
      iiOfRat S ((C * C) / ((((N + 1 + k : ℕ) : ℚ) ^ s) * denomTailQ))
    let powHalf := (List.range (N + 1 - Nhalf)).map fun r =>
      iiOfRat S (((Nhalf + r : ℕ) : ℚ) ^ s)
    let wLowFac := (List.range (Nhalf - 1)).map fun r =>
      iiOfRat S ((((N + 1 : ℕ) : ℚ) / ((N + 1 - (1 + r) : ℕ) : ℚ)) ^ s)
    let invTwo := iiOfRat S (1 / 2)
    let invN1 := iiOfRat S (1 / ((N + 1 : ℕ) : ℚ))
    let twoPowS := iiOfRat S (((2 ^ s : ℕ) : ℚ))
    let nuC := iiOfRat S (ν * C)
    let CI := iiOfRat S C
    some { E, P1, P2, Etube, P1tube, lamI, halfI, quarterI, invPow, tailRad2, tailL1,
           powHalf, wLowFac, invTwo, invN1, twoPowS, nuC, CI }

def BurgersIntPrecompValid (S : ℕ) (ν h C : ℝ) (N s : ℕ) (P : BurgersIntPrecomp) : Prop :=
  let Nhalf := (N + 2) / 2
  (∀ k ∈ Finset.Icc 1 N,
    let lam := ν * (k : ℝ) ^ 2
    MemI S (Real.exp (-lam * h)) (getMI P.E k) ∧
    MemI S ((1 - Real.exp (-lam * h)) / lam) (getMI P.P1 k) ∧
    MemI S ((lam * h - 1 + Real.exp (-lam * h)) / lam ^ 2) (getMI P.P2 k) ∧
    (∀ σ ∈ Icc 0 h, MemI S (Real.exp (-lam * σ)) (getMI P.Etube k)) ∧
    (∀ σ ∈ Icc 0 h, MemI S ((1 - Real.exp (-lam * σ)) / lam) (getMI P.P1tube k))) ∧
  (∀ k ∈ Finset.Icc 1 N, MemI S (ν * (k : ℝ) ^ 2) (getMI P.lamI k)) ∧
  (∀ k ∈ Finset.Icc 1 N, MemI S ((k : ℝ) / 2) (getMI P.halfI k)) ∧
  (∀ k ∈ Finset.Icc 1 N, MemI S ((k : ℝ) / 4) (getMI P.quarterI k)) ∧
  (∀ r < N + 1, MemI S ((1 : ℝ) / ((N + 1 + r : ℕ) : ℝ) ^ s) (P.invPow.getD r iiZero)) ∧
  (∀ k ∈ Finset.Icc 1 N,
    MemI S ((C * C) / (((N + 1 + k : ℕ) : ℝ) ^ s * (((s - 1 : ℕ) : ℝ) * (N : ℝ) ^ (s - 1))))
      (getMI P.tailRad2 k)) ∧
  MemI S (C / (((s - 1 : ℕ) : ℝ) * (N : ℝ) ^ (s - 1))) P.tailL1 ∧
  (∀ r < N + 1 - Nhalf, MemI S (((Nhalf + r : ℕ) : ℝ) ^ s) (P.powHalf.getD r iiZero)) ∧
  (∀ r < Nhalf - 1,
    MemI S ((((N + 1 : ℕ) : ℝ) / ((N + 1 - (1 + r) : ℕ) : ℝ)) ^ s) (P.wLowFac.getD r iiZero)) ∧
  MemI S ((1 : ℝ) / 2) P.invTwo ∧
  MemI S ((1 : ℝ) / ((N + 1 : ℕ) : ℝ)) P.invN1 ∧
  MemI S ((2 ^ s : ℕ) : ℝ) P.twoPowS ∧
  MemI S (ν * C) P.nuC ∧
  MemI S C P.CI

private theorem getMI_map_range (N : ℕ) (f : ℕ → II) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    getMI (((List.range N).map (· + 1)).map f) k = f k := by
  unfold getMI
  have hlt : k - 1 < N := by omega
  simp [List.getD_eq_getElem?_getD, hlt, Nat.sub_add_cancel hk1]

theorem mkBurgersIntPrecomp_valid {S N s : ℕ} {ν h C : ℚ} {P : BurgersIntPrecomp}
    (hS : 0 < S) (hνq : 0 < ν) (hhq : 0 < h) (_hN : 1 ≤ N) (_hs : 2 ≤ s)
    (hmk : mkBurgersIntPrecomp S ν h C N s = some P) :
    BurgersIntPrecompValid S (ν : ℝ) (h : ℝ) (C : ℝ) N s P := by
  unfold mkBurgersIntPrecomp at hmk
  dsimp only at hmk
  split_ifs at hmk with hok
  injection hmk with hP
  subst hP
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hok
  have hokE : ((List.range N).all fun r => kiSubsetII S (getM (mkDuhamelCoeffs (KI.ofRat ν) (KI.ofRat h) N).E (1 + r))
      (getMI ((mkDuhamelCoeffs (KI.ofRat ν) (KI.ofRat h) N).E.map (kiToII S)) (1 + r))) = true :=
    Bool.eq_true_of_not_eq_false hok.1.1
  have hokP1 : ((List.range N).all fun r => kiSubsetII S (getM (mkDuhamelCoeffs (KI.ofRat ν) (KI.ofRat h) N).P1 (1 + r))
      (getMI ((mkDuhamelCoeffs (KI.ofRat ν) (KI.ofRat h) N).P1.map (kiToII S)) (1 + r))) = true :=
    Bool.eq_true_of_not_eq_false hok.1.2
  have hokP2 : ((List.range N).all fun r => kiSubsetII S (getM (mkDuhamelCoeffs (KI.ofRat ν) (KI.ofRat h) N).P2 (1 + r))
      (getMI ((mkDuhamelCoeffs (KI.ofRat ν) (KI.ofRat h) N).P2.map (kiToII S)) (1 + r))) = true :=
    Bool.eq_true_of_not_eq_false hok.2
  have hν : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast hνq
  have hh : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hhq
  have hdc := mkDuhamelCoeffs_valid (N := N) hν hh (memK_ofRat ν) (memK_ofRat h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    have hk' := Finset.mem_Icc.1 hk
    have hlt : k - 1 < N := by omega
    have h1k : 1 + (k - 1) = k := by omega
    have hE_sub := List.all_eq_true.1 hokE (k - 1) (by rw [List.mem_range]; omega)
    have hP1_sub := List.all_eq_true.1 hokP1 (k - 1) (by rw [List.mem_range]; omega)
    have hP2_sub := List.all_eq_true.1 hokP2 (k - 1) (by rw [List.mem_range]; omega)
    rw [h1k] at hE_sub hP1_sub hP2_sub
    have hEm := kiSubsetII_sound hS hE_sub (hdc k hk).1
    have hP1m := kiSubsetII_sound hS hP1_sub (hdc k hk).2.1
    have hP2m := kiSubsetII_sound hS hP2_sub (hdc k hk).2.2.1
    set lam : ℝ := (ν : ℝ) * (k : ℝ) ^ 2
    have hlam_pos : 0 < lam := by
      have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      positivity
    have hEt_eq : getMI (((mkDuhamelCoeffs (KI.ofRat ν) (KI.ofRat h) N).E.map (kiToII S)).map (fun e => iiHull e (iiOne S))) k =
        iiHull (getMI ((mkDuhamelCoeffs (KI.ofRat ν) (KI.ofRat h) N).E.map (kiToII S)) k) (iiOne S) := by
      unfold getMI mkDuhamelCoeffs; simp [List.getD_eq_getElem?_getD, hlt]
    have hP1t_eq : getMI (((mkDuhamelCoeffs (KI.ofRat ν) (KI.ofRat h) N).P1.map (kiToII S)).map (fun p => iiHull iiZero p)) k =
        iiHull iiZero (getMI ((mkDuhamelCoeffs (KI.ofRat ν) (KI.ofRat h) N).P1.map (kiToII S)) k) := by
      unfold getMI mkDuhamelCoeffs; simp [List.getD_eq_getElem?_getD, hlt]
    refine ⟨hEm, hP1m, hP2m, fun σ hσ => ?_, fun σ hσ => ?_⟩
    · rw [hEt_eq]
      have hlo : Real.exp (-lam * (h : ℝ)) ≤ Real.exp (-lam * σ) := Real.exp_le_exp.2 (by nlinarith [hσ.2])
      have hhi : Real.exp (-lam * σ) ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by nlinarith [hσ.1])
      exact memI_of_between (memI_hull_left hEm) (memI_hull_right (memI_one hS)) hlo hhi
    · rw [hP1t_eq]
      have hlo : (0 : ℝ) ≤ (1 - Real.exp (-lam * σ)) / lam := by
        apply div_nonneg _ hlam_pos.le
        have : Real.exp (-lam * σ) ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by nlinarith [hσ.1])
        linarith
      have hhi : (1 - Real.exp (-lam * σ)) / lam ≤ (1 - Real.exp (-lam * (h : ℝ))) / lam := by
        apply div_le_div_of_nonneg_right _ hlam_pos.le
        have : Real.exp (-lam * (h : ℝ)) ≤ Real.exp (-lam * σ) := Real.exp_le_exp.2 (by nlinarith [hσ.2])
        linarith
      exact memI_of_between (memI_hull_left memI_zero) (memI_hull_right hP1m) hlo hhi
  · intro k hk; have hk' := Finset.mem_Icc.1 hk
    rw [getMI_map_range N _ hk'.1 hk'.2]
    have hq : (((ν * ((k * k : ℕ) : ℚ) : ℚ) : ℝ)) = (ν : ℝ) * (k : ℝ) ^ 2 := by push_cast; ring
    rw [← hq]; exact memI_ofRat hS _
  · intro k hk; have hk' := Finset.mem_Icc.1 hk
    rw [getMI_map_range N _ hk'.1 hk'.2]
    simpa using memI_ofRat hS (((k : ℕ) : ℚ) / 2)
  · intro k hk; have hk' := Finset.mem_Icc.1 hk
    rw [getMI_map_range N _ hk'.1 hk'.2]
    simpa using memI_ofRat hS (((k : ℕ) : ℚ) / 4)
  · intro r hr
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr, Option.map_some, Option.getD_some]
    simpa using memI_ofRat hS (1 / (((N + 1 + r : ℕ) : ℚ) ^ s))
  · intro k hk; have hk' := Finset.mem_Icc.1 hk
    rw [getMI_map_range N _ hk'.1 hk'.2]
    have hq : (((C * C) / ((((N + 1 + k : ℕ) : ℚ) ^ s) * (((s - 1 : ℕ) : ℚ) * ((N : ℚ) ^ (s - 1)))) : ℚ) : ℝ) =
        ((C : ℝ) * (C : ℝ)) / (((N + 1 + k : ℕ) : ℝ) ^ s * (((s - 1 : ℕ) : ℝ) * (N : ℝ) ^ (s - 1))) := by
      push_cast; rfl
    rw [← hq]; exact memI_ofRat hS _
  · have hq : ((C / (((s - 1 : ℕ) : ℚ) * ((N : ℚ) ^ (s - 1))) : ℚ) : ℝ) =
        (C : ℝ) / (((s - 1 : ℕ) : ℝ) * (N : ℝ) ^ (s - 1)) := by push_cast; rfl
    rw [← hq]; exact memI_ofRat hS _
  · intro r hr
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr, Option.map_some, Option.getD_some]
    simpa using memI_ofRat hS (((((N + 2) / 2 + r : ℕ) : ℚ)) ^ s)
  · intro r hr
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr, Option.map_some, Option.getD_some]
    simpa using memI_ofRat hS ((((N + 1 : ℕ) : ℚ) / ((N + 1 - (1 + r) : ℕ) : ℚ)) ^ s)
  · simpa using memI_ofRat hS (1 / 2)
  · simpa using memI_ofRat hS (1 / ((N + 1 : ℕ) : ℚ))
  · simpa using memI_ofRat hS (((2 ^ s : ℕ) : ℚ))
  · simpa using memI_ofRat hS (ν * C)
  · exact memI_ofRat hS C

/-! ### Executable scaled-integer Burgers checker -/

def burgersFinNI (S : ℕ) (P : BurgersIntPrecomp) (N : ℕ) (X : List II) (k : ℕ) : II :=
  let s1 := sumI ((List.range (N - k)).map fun r =>
    iiMul S (getMI X (1 + r)) (getMI X (1 + r + k)))
  let s2 := sumI ((List.range (k - 1)).map fun r =>
    iiMul S (getMI X (1 + r)) (getMI X (k - (1 + r))))
  iiSub (iiMul S (getMI P.halfI k) s1) (iiMul S (getMI P.quarterI k) s2)

def burgersFinNDerivI (S : ℕ) (P : BurgersIntPrecomp) (N : ℕ) (B dB : List II) (k : ℕ) : II :=
  let s1 := sumI ((List.range (N - k)).map fun r =>
    iiAdd (iiMul S (getMI dB (1 + r)) (getMI B (1 + r + k)))
          (iiMul S (getMI B (1 + r)) (getMI dB (1 + r + k))))
  let s2 := sumI ((List.range (k - 1)).map fun r =>
    iiMul S (getMI dB (1 + r)) (getMI B (k - (1 + r))))
  iiMul S (getMI P.halfI k) (iiSub s1 s2)

def burgersTailRadI (S : ℕ) (P : BurgersIntPrecomp) (N : ℕ) (B : List II) (k : ℕ) : II :=
  let s1 := sumI ((List.range k).map fun r =>
    let j := N - k + 1 + r
    iiMul S (iiAbs (getMI B j)) (P.invPow.getD r iiZero))
  iiMul S (getMI P.halfI k) (iiAdd (iiMul S P.CI s1) (getMI P.tailRad2 k))

def burgersTailIsoCheckI (S : ℕ) (P : BurgersIntPrecomp) (N : ℕ) (B : List II) : Bool :=
  let Nhalf := (N + 2) / 2
  let L1 := iiAdd (sumI ((List.range N).map fun r => iiAbs (getMI B (1 + r)))) P.tailL1
  let L1_tail := iiAdd (sumI ((List.range (N + 1 - Nhalf)).map fun r =>
    iiAbs (getMI B (Nhalf + r)))) P.tailL1
  let D_half := maxListI P.CI ((List.range (N + 1 - Nhalf)).map fun r =>
    iiMul S (P.powHalf.getD r iiZero) (iiAbs (getMI B (Nhalf + r))))
  let W_low := sumI ((List.range (Nhalf - 1)).map fun r =>
    iiMul S (iiAbs (getMI B (1 + r))) (P.wLowFac.getD r iiZero))
  let t1 := iiMul S P.invTwo (iiMul S P.CI L1)
  let t2 := iiMul S P.invTwo (iiMul S D_half (iiAdd W_low (iiMul S P.twoPowS L1_tail)))
  let lhs := iiMul S P.invN1 (iiAdd t1 t2)
  ltI lhs P.nuC

@[inline] def allInI (N : ℕ) (T B : List II) : Bool :=
  (List.range N).all fun r => inI (getMI T (1 + r)) (getMI B (1 + r))

@[inline] def expandI (S : ℕ) (X : II) : II :=
  let w := X.hi - X.lo
  let pad : Int := max (S / 1000000) 1
  let d := w / 4 + pad
  ⟨X.lo - d, X.hi + d⟩

def burgersVerifyStepI (S : ℕ) (P : BurgersIntPrecomp) (N : ℕ)
    (X B : List II) : Option (List II) :=
  let ks := (List.range N).map (· + 1)
  let R := ks.map fun k => iiSym (burgersTailRadI S P N B k)
  let G := ks.map fun k => iiAdd (burgersFinNI S P N B k) (getMI R k)
  let Tbox := ks.map fun k =>
    let xk := getMI X k
    iiHull xk (iiAdd (iiMul S (getMI P.Etube k) xk) (iiMul S (getMI P.P1tube k) (getMI G k)))
  if !allInI N X B || !allInI N Tbox B then none
  else if !burgersTailIsoCheckI S P N B then none
  else
    let G0 := ks.map fun k => burgersFinNI S P N X k
    let dB := ks.map fun k =>
      iiAdd (iiNeg (iiMul S (getMI P.lamI k) (getMI B k))) (getMI G k)
    let DG := ks.map fun k => burgersFinNDerivI S P N B dB k
    let Xnext := ks.map fun k =>
      iiAdd (iiAdd (iiMul S (getMI P.E k) (getMI X k))
                   (iiMul S (getMI P.P1 k) (iiAdd (getMI G0 k) (getMI R k))))
            (iiMul S (getMI P.P2 k) (getMI DG k))
    some Xnext

def burgersFindTubeI (S : ℕ) (P : BurgersIntPrecomp) (N : ℕ) (X : List II) : List II :=
  let ks := (List.range N).map (· + 1)
  let B0 := ks.map fun k =>
    let xk := getMI X k
    let g0 := iiAdd (burgersFinNI S P N X k) (iiSym (burgersTailRadI S P N X k))
    let tk := iiHull xk (iiAdd (iiMul S (getMI P.Etube k) xk) (iiMul S (getMI P.P1tube k) g0))
    expandI S tk
  let rec loop (fuel : ℕ) (B : List II) : List II :=
    match fuel with
    | 0 => B
    | fuel' + 1 =>
      let Tbox := ks.map fun k =>
        let xk := getMI X k
        let gk := iiAdd (burgersFinNI S P N B k) (iiSym (burgersTailRadI S P N B k))
        iiHull xk (iiAdd (iiMul S (getMI P.Etube k) xk) (iiMul S (getMI P.P1tube k) gk))
      if allInI N X B && allInI N Tbox B then B
      else loop fuel' (Tbox.map (expandI S))
  loop 8 B0

def burgersRunLoopI (S : ℕ) (P : BurgersIntPrecomp) (N : ℕ) : ℕ → List II → Option (List II)
  | 0, X => some X
  | n + 1, X =>
    let B := burgersFindTubeI S P N X
    match burgersVerifyStepI S P N X B with
    | none => none
    | some X' => burgersRunLoopI S P N n X'

/-- Top-level scaled-integer Burgers checker (fast inside `decide +kernel`). -/
def burgersIntCheck (ν h : ℚ) (N s : ℕ) (C : ℚ) (nSteps scale : ℕ)
    (X0 Y : List (ℚ × ℚ)) : Bool :=
  if !(0 < ν) || !(0 < h) || !(1 ≤ N) || !(2 ≤ s) || !(0 < C) || !(0 < scale) then false
  else
    match mkBurgersIntPrecomp scale ν h C N s with
    | none => false
    | some P =>
      let Xinit := X0.map fun p => iiOfRatInterval scale p.1 p.2
      match burgersRunLoopI scale P N nSteps Xinit with
      | none => false
      | some Xend =>
        (List.range N).all fun r =>
          let p := Y.getD r (0, 0)
          leI (iiOfRat scale p.1) (getMI Xend (1 + r)) &&
          leI (getMI Xend (1 + r)) (iiOfRat scale p.2)

/-! ### Soundness of the scaled-integer Burgers checker -/

theorem memI_burgersFinNI {S N s k : ℕ} {ν h C : ℝ} {P : BurgersIntPrecomp} {a : ℕ → ℝ} {X : List II}
    (hS : 0 < S) (hP : BurgersIntPrecompValid S ν h C N s P)
    (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hX : ∀ j ∈ Finset.Icc 1 N, MemI S (a j) (getMI X j)) :
    MemI S (burgersFinN N a k) (burgersFinNI S P N X k) := by
  unfold burgersFinN burgersFinNI
  have hkI : k ∈ Finset.Icc 1 N := Finset.mem_Icc.2 ⟨hk1, hkN⟩
  have hs1 : MemI S (∑ j ∈ Finset.Icc 1 (N - k), a j * a (j + k))
      (sumI ((List.range (N - k)).map fun r => iiMul S (getMI X (1 + r)) (getMI X (1 + r + k)))) := by
    rw [sum_Icc_eq_list_sum, show N - k + 1 - 1 = N - k by omega]
    exact memI_sumI (List.range (N - k)) (fun r => a (1 + r) * a (1 + r + k))
      (fun r => iiMul S (getMI X (1 + r)) (getMI X (1 + r + k))) fun r hr => by
        rw [List.mem_range] at hr
        exact memI_mul hS (hX (1 + r) (by simp only [Finset.mem_Icc]; omega))
          (hX (1 + r + k) (by simp only [Finset.mem_Icc]; omega))
  have hs2 : MemI S (∑ j ∈ Finset.Icc 1 (k - 1), a j * a (k - j))
      (sumI ((List.range (k - 1)).map fun r => iiMul S (getMI X (1 + r)) (getMI X (k - (1 + r))))) := by
    rw [sum_Icc_eq_list_sum, show k - 1 + 1 - 1 = k - 1 by omega]
    exact memI_sumI (List.range (k - 1)) (fun r => a (1 + r) * a (k - (1 + r)))
      (fun r => iiMul S (getMI X (1 + r)) (getMI X (k - (1 + r)))) fun r hr => by
        rw [List.mem_range] at hr
        exact memI_mul hS (hX (1 + r) (by simp only [Finset.mem_Icc]; omega))
          (hX (k - (1 + r)) (by simp only [Finset.mem_Icc]; omega))
  exact memI_sub (memI_mul hS (hP.2.2.1 k hkI) hs1) (memI_mul hS (hP.2.2.2.1 k hkI) hs2)

theorem memI_burgersFinNDerivI {S N s k : ℕ} {ν h C : ℝ} {P : BurgersIntPrecomp}
    {a da : ℕ → ℝ} {B dB : List II}
    (hS : 0 < S) (hP : BurgersIntPrecompValid S ν h C N s P)
    (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hB : ∀ j ∈ Finset.Icc 1 N, MemI S (a j) (getMI B j))
    (hdB : ∀ j ∈ Finset.Icc 1 N, MemI S (da j) (getMI dB j)) :
    MemI S (burgersFinNDeriv N a da k) (burgersFinNDerivI S P N B dB k) := by
  have hsym : ∑ j ∈ Finset.Icc 1 (k - 1), (da j * a (k - j) + a j * da (k - j)) =
      2 * ∑ j ∈ Finset.Icc 1 (k - 1), da j * a (k - j) := by
    rw [Finset.sum_add_distrib, two_mul]; congr 1
    refine Finset.sum_nbij (fun j => k - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro j1 hj1 j2 hj2 heq; simp only [Finset.mem_coe, Finset.mem_Icc] at hj1 hj2; dsimp only at heq; omega
    · intro m hm; simp only [Finset.mem_coe, Finset.mem_Icc] at hm
      exact ⟨k - m, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp only; omega⟩
    · intro j hj; simp only [Finset.mem_Icc] at hj
      rw [Nat.sub_sub_self (by omega : j ≤ k), mul_comm]
  have heq : burgersFinNDeriv N a da k =
      ((k : ℝ) / 2) *
        ((∑ j ∈ Finset.Icc 1 (N - k), (da j * a (j + k) + a j * da (j + k))) -
         (∑ j ∈ Finset.Icc 1 (k - 1), da j * a (k - j))) := by
    unfold burgersFinNDeriv; rw [hsym]; ring
  rw [heq]; unfold burgersFinNDerivI
  have hkI : k ∈ Finset.Icc 1 N := Finset.mem_Icc.2 ⟨hk1, hkN⟩
  have hs1 : MemI S (∑ j ∈ Finset.Icc 1 (N - k), (da j * a (j + k) + a j * da (j + k)))
      (sumI ((List.range (N - k)).map fun r =>
        iiAdd (iiMul S (getMI dB (1 + r)) (getMI B (1 + r + k)))
              (iiMul S (getMI B (1 + r)) (getMI dB (1 + r + k))))) := by
    rw [sum_Icc_eq_list_sum, show N - k + 1 - 1 = N - k by omega]
    exact memI_sumI (List.range (N - k))
      (fun r => da (1 + r) * a (1 + r + k) + a (1 + r) * da (1 + r + k))
      (fun r => iiAdd (iiMul S (getMI dB (1 + r)) (getMI B (1 + r + k)))
                      (iiMul S (getMI B (1 + r)) (getMI dB (1 + r + k)))) fun r hr => by
        rw [List.mem_range] at hr
        exact memI_add
          (memI_mul hS (hdB (1 + r) (by simp only [Finset.mem_Icc]; omega))
                       (hB (1 + r + k) (by simp only [Finset.mem_Icc]; omega)))
          (memI_mul hS (hB (1 + r) (by simp only [Finset.mem_Icc]; omega))
                       (hdB (1 + r + k) (by simp only [Finset.mem_Icc]; omega)))
  have hs2 : MemI S (∑ j ∈ Finset.Icc 1 (k - 1), da j * a (k - j))
      (sumI ((List.range (k - 1)).map fun r => iiMul S (getMI dB (1 + r)) (getMI B (k - (1 + r))))) := by
    rw [sum_Icc_eq_list_sum, show k - 1 + 1 - 1 = k - 1 by omega]
    exact memI_sumI (List.range (k - 1))
      (fun r => da (1 + r) * a (k - (1 + r)))
      (fun r => iiMul S (getMI dB (1 + r)) (getMI B (k - (1 + r)))) fun r hr => by
        rw [List.mem_range] at hr
        exact memI_mul hS (hdB (1 + r) (by simp only [Finset.mem_Icc]; omega))
          (hB (k - (1 + r)) (by simp only [Finset.mem_Icc]; omega))
  exact memI_mul hS (hP.2.2.1 k hkI) (memI_sub hs1 hs2)

theorem memI_burgersTailRI {S N s k : ℕ} {ν h C : ℝ} {P : BurgersIntPrecomp}
    {a : ℕ → ℝ} {B : List II}
    (hS : 0 < S) (hP : BurgersIntPrecompValid S ν h C N s P)
    (hN : 1 ≤ N) (hs : 2 ≤ s) (hk1 : 1 ≤ k) (hkN : k ≤ N) (hC : 0 < C)
    (hB : ∀ j ∈ Finset.Icc 1 N, MemI S (a j) (getMI B j))
    (htail : ∀ j, N < j → |a j| ≤ C / (j : ℝ) ^ s) :
    MemI S (burgersTailR N a k) (iiSym (burgersTailRadI S P N B k)) := by
  have hts := tsum_tail_inv_pow hN hs
  set g : ℕ → ℝ := fun j => if N - k + 1 ≤ j then a j * a (j + k) else 0
  set u1 : ℕ → ℝ := fun j => if j ∈ Finset.Icc (N - k + 1) N then |a j| * C / ((j + k : ℕ) : ℝ) ^ s else 0
  set u2 : ℕ → ℝ := fun j => if N + 1 ≤ j then (C * C / ((N + 1 + k : ℕ) : ℝ) ^ s) * (1 / (j : ℝ) ^ s) else 0
  have hu1_sum : Summable u1 :=
    summable_of_ne_finset_zero (s := Finset.Icc (N - k + 1) N) fun j hj => by
      simp only [u1, ite_eq_right_iff]; intro h; exact absurd h hj
  have hu2_eq : u2 = fun j => (C * C / ((N + 1 + k : ℕ) : ℝ) ^ s) *
      (if N + 1 ≤ j then (1 : ℝ) / (j : ℝ) ^ s else 0) := funext fun j => by
    simp only [u2]; split_ifs <;> ring
  have hu2_sum : Summable u2 := by rw [hu2_eq]; exact hts.1.mul_left _
  have hdom : ∀ j, ‖g j‖ ≤ u1 j + u2 j := fun j => by
    simp only [g, u1, u2, Real.norm_eq_abs]
    by_cases h1 : N - k + 1 ≤ j
    · simp only [h1, ↓reduceIte, abs_mul]
      by_cases h2 : j ≤ N
      · have hmem : j ∈ Finset.Icc (N - k + 1) N := Finset.mem_Icc.2 ⟨h1, h2⟩
        have hnot : ¬(N + 1 ≤ j) := by omega
        simp only [hmem, hnot, ↓reduceIte, add_zero]
        have hbound := htail (j + k) (by omega)
        calc |a j| * |a (j + k)| ≤ |a j| * (C / ((j + k : ℕ) : ℝ) ^ s) := by gcongr
          _ = |a j| * C / ((j + k : ℕ) : ℝ) ^ s := by ring
      · have hnot : j ∉ Finset.Icc (N - k + 1) N := by simp only [Finset.mem_Icc]; omega
        have hN1 : N + 1 ≤ j := by omega
        simp only [hnot, hN1, ↓reduceIte, zero_add]
        have hj_tail := htail j (by omega)
        have hjk_tail := htail (j + k) (by omega)
        have hjk_le : C / ((j + k : ℕ) : ℝ) ^ s ≤ C / ((N + 1 + k : ℕ) : ℝ) ^ s := by gcongr
        calc |a j| * |a (j + k)|
            ≤ (C / (j : ℝ) ^ s) * (C / ((j + k : ℕ) : ℝ) ^ s) :=
              mul_le_mul hj_tail hjk_tail (abs_nonneg _) (by positivity)
          _ ≤ (C / (j : ℝ) ^ s) * (C / ((N + 1 + k : ℕ) : ℝ) ^ s) := by gcongr
          _ = (C * C / ((N + 1 + k : ℕ) : ℝ) ^ s) * (1 / (j : ℝ) ^ s) := by ring
    · simp only [h1, ↓reduceIte, abs_zero]; split_ifs <;> positivity
  have hg_sum : Summable (fun j => ‖g j‖) :=
    Summable.of_nonneg_of_le (fun j => norm_nonneg _) hdom (hu1_sum.add hu2_sum)
  have habs_tsum : |∑' j, g j| ≤ (∑' j, u1 j) + ∑' j, u2 j := by
    calc |∑' j, g j| = ‖∑' j, g j‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' j, ‖g j‖ := norm_tsum_le_tsum_norm hg_sum
      _ ≤ ∑' j, (u1 j + u2 j) := hg_sum.tsum_le_tsum hdom (hu1_sum.add hu2_sum)
      _ = (∑' j, u1 j) + ∑' j, u2 j := hu1_sum.tsum_add hu2_sum
  have hu1_val : ∑' j, u1 j = C * ∑ j ∈ Finset.Icc (N - k + 1) N, |a j| * (1 / ((j + k : ℕ) : ℝ) ^ s) := by
    rw [tsum_eq_sum (s := Finset.Icc (N - k + 1) N) fun j hj => by
      simp only [u1, ite_eq_right_iff]; intro h; exact absurd h hj, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j hj; simp only [u1, hj, ↓reduceIte]; ring
  have hu2_val : ∑' j, u2 j ≤ (C * C) / (((N + 1 + k : ℕ) : ℝ) ^ s * (((s - 1 : ℕ) : ℝ) * (N : ℝ) ^ (s - 1))) := by
    rw [hu2_eq, tsum_mul_left]
    calc (C * C / ((N + 1 + k : ℕ) : ℝ) ^ s) * (∑' j, if N + 1 ≤ j then (1 : ℝ) / (j : ℝ) ^ s else 0)
        ≤ (C * C / ((N + 1 + k : ℕ) : ℝ) ^ s) * (1 / (((s - 1 : ℕ) : ℝ) * (N : ℝ) ^ (s - 1))) := by gcongr; exact hts.2
      _ = (C * C) / (((N + 1 + k : ℕ) : ℝ) ^ s * (((s - 1 : ℕ) : ℝ) * (N : ℝ) ^ (s - 1))) := by ring
  set radR := ((k : ℝ) / 2) *
    (C * (∑ j ∈ Finset.Icc (N - k + 1) N, |a j| * (1 / ((j + k : ℕ) : ℝ) ^ s)) +
     (C * C) / (((N + 1 + k : ℕ) : ℝ) ^ s * (((s - 1 : ℕ) : ℝ) * (N : ℝ) ^ (s - 1))))
  have hrad_le : |burgersTailR N a k| ≤ radR := by
    unfold burgersTailR
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) / 2)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hrad_mem : MemI S radR (burgersTailRadI S P N B k) := by
    unfold radR burgersTailRadI
    have hkI : k ∈ Finset.Icc 1 N := Finset.mem_Icc.2 ⟨hk1, hkN⟩
    have hs1_mem : MemI S (∑ j ∈ Finset.Icc (N - k + 1) N, |a j| * (1 / ((j + k : ℕ) : ℝ) ^ s))
        (sumI ((List.range k).map fun r => iiMul S (iiAbs (getMI B (N - k + 1 + r))) (P.invPow.getD r iiZero))) := by
      rw [sum_Icc_eq_list_sum, show N + 1 - (N - k + 1) = k by omega]
      exact memI_sumI (List.range k)
        (fun r => |a (N - k + 1 + r)| * (1 / ((N - k + 1 + r + k : ℕ) : ℝ) ^ s))
        (fun r => iiMul S (iiAbs (getMI B (N - k + 1 + r))) (P.invPow.getD r iiZero))
        fun r hr => by
          rw [List.mem_range] at hr
          rw [show N - k + 1 + r + k = N + 1 + r by omega]
          exact memI_mul hS (memI_abs hS (hB (N - k + 1 + r) (by simp only [Finset.mem_Icc]; omega)))
            (hP.2.2.2.2.1 r (by omega))
    exact memI_mul hS (hP.2.2.1 k hkI) (memI_add (memI_mul hS hP.2.2.2.2.2.2.2.2.2.2.2.2.2 hs1_mem) (hP.2.2.2.2.2.1 k hkI))
  exact memI_sym hrad_mem hrad_le

theorem burgersTailIsoCheckI_sound {S N s : ℕ} {ν h C : ℝ} {P : BurgersIntPrecomp}
    {a : ℕ → ℝ} {B : List II}
    (hS : 0 < S) (hP : BurgersIntPrecompValid S ν h C N s P)
    (hN : 1 ≤ N) (hs : 2 ≤ s) (hC : 0 < C)
    (hB : ∀ j ∈ Finset.Icc 1 N, MemI S (a j) (getMI B j))
    (htail : ∀ j, N < j → |a j| ≤ C / (j : ℝ) ^ s)
    (hcheck : burgersTailIsoCheckI S P N B = true) :
    ∀ k, N < k → (k : ℝ) ^ (s - 2) * |burgersNonlin a k| < ν * C := by
  set Nhalf := (N + 2) / 2
  set tailL1R : ℝ := C / (((s - 1 : ℕ) : ℝ) * (N : ℝ) ^ (s - 1))
  set L1R : ℝ := (∑ j ∈ Finset.Icc 1 N, |a j|) + tailL1R
  set L1_tailR : ℝ := (∑ j ∈ Finset.Icc Nhalf N, |a j|) + tailL1R
  set W_lowR : ℝ := ∑ j ∈ Finset.Icc 1 (Nhalf - 1),
    |a j| * (((N + 1 : ℕ) : ℝ) / ((N + 1 - j : ℕ) : ℝ)) ^ s
  have hD_ex := memI_maxListI (List.range (N + 1 - Nhalf))
    (fun r => ((Nhalf + r : ℕ) : ℝ) ^ s * |a (Nhalf + r)|)
    (fun r => iiMul S (P.powHalf.getD r iiZero) (iiAbs (getMI B (Nhalf + r))))
    C P.CI hP.2.2.2.2.2.2.2.2.2.2.2.2.2 fun r hr => by
      rw [List.mem_range] at hr
      exact memI_mul hS (hP.2.2.2.2.2.2.2.1 r hr)
        (memI_abs hS (hB (Nhalf + r) (by simp only [Finset.mem_Icc]; omega)))
  obtain ⟨D_halfR, hD_mem, hC_le_D, hD_ge⟩ := hD_ex
  have hD_bound : ∀ m, Nhalf ≤ m → |a m| ≤ D_halfR / (m : ℝ) ^ s := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) ^ s := by
      have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      positivity
    by_cases hmN : m ≤ N
    · have h1 := hD_ge (m - Nhalf) (by rw [List.mem_range]; omega)
      rw [show Nhalf + (m - Nhalf) = m by omega] at h1
      rw [le_div_iff₀ hm_pos, mul_comm]; exact h1
    · calc |a m| ≤ C / (m : ℝ) ^ s := htail m (by omega)
        _ ≤ D_halfR / (m : ℝ) ^ s := by gcongr
  set lhsR : ℝ := (1 / ((N + 1 : ℕ) : ℝ)) *
    ((1 / 2) * (C * L1R) + (1 / 2) * (D_halfR * (W_lowR + ((2 ^ s : ℕ) : ℝ) * L1_tailR)))
  have hL1_mem : MemI S L1R (iiAdd (sumI ((List.range N).map fun r => iiAbs (getMI B (1 + r)))) P.tailL1) := by
    apply memI_add _ hP.2.2.2.2.2.2.1
    rw [sum_Icc_eq_list_sum, show N + 1 - 1 = N by omega]
    exact memI_sumI (List.range N) (fun r => |a (1 + r)|) (fun r => iiAbs (getMI B (1 + r))) fun r hr => by
      rw [List.mem_range] at hr; exact memI_abs hS (hB (1 + r) (by simp only [Finset.mem_Icc]; omega))
  have hL1_tail_mem : MemI S L1_tailR
      (iiAdd (sumI ((List.range (N + 1 - Nhalf)).map fun r => iiAbs (getMI B (Nhalf + r)))) P.tailL1) := by
    apply memI_add _ hP.2.2.2.2.2.2.1
    rw [sum_Icc_eq_list_sum]
    exact memI_sumI (List.range (N + 1 - Nhalf)) (fun r => |a (Nhalf + r)|)
      (fun r => iiAbs (getMI B (Nhalf + r))) fun r hr => by
        rw [List.mem_range] at hr; exact memI_abs hS (hB (Nhalf + r) (by simp only [Finset.mem_Icc]; omega))
  have hW_low_mem : MemI S W_lowR
      (sumI ((List.range (Nhalf - 1)).map fun r => iiMul S (iiAbs (getMI B (1 + r))) (P.wLowFac.getD r iiZero))) := by
    unfold W_lowR
    rw [sum_Icc_eq_list_sum, show Nhalf - 1 + 1 - 1 = Nhalf - 1 by omega]
    exact memI_sumI (List.range (Nhalf - 1))
      (fun r => |a (1 + r)| * (((N + 1 : ℕ) : ℝ) / ((N + 1 - (1 + r) : ℕ) : ℝ)) ^ s)
      (fun r => iiMul S (iiAbs (getMI B (1 + r))) (P.wLowFac.getD r iiZero)) fun r hr => by
        rw [List.mem_range] at hr
        exact memI_mul hS (memI_abs hS (hB (1 + r) (by simp only [Finset.mem_Icc]; omega)))
          (hP.2.2.2.2.2.2.2.2.1 r hr)
  have hlhs_lt : lhsR < ν * C := by
    unfold burgersTailIsoCheckI at hcheck
    have hlhs_mem : MemI S lhsR
        (iiMul S P.invN1 (iiAdd
          (iiMul S P.invTwo (iiMul S P.CI (iiAdd (sumI ((List.range N).map fun r => iiAbs (getMI B (1 + r)))) P.tailL1)))
          (iiMul S P.invTwo (iiMul S (maxListI P.CI ((List.range (N + 1 - Nhalf)).map fun r =>
              iiMul S (P.powHalf.getD r iiZero) (iiAbs (getMI B (Nhalf + r)))))
            (iiAdd (sumI ((List.range (Nhalf - 1)).map fun r => iiMul S (iiAbs (getMI B (1 + r))) (P.wLowFac.getD r iiZero)))
              (iiMul S P.twoPowS (iiAdd (sumI ((List.range (N + 1 - Nhalf)).map fun r => iiAbs (getMI B (Nhalf + r)))) P.tailL1))))))) :=
      memI_mul hS hP.2.2.2.2.2.2.2.2.2.2.1 (memI_add
        (memI_mul hS hP.2.2.2.2.2.2.2.2.2.1 (memI_mul hS hP.2.2.2.2.2.2.2.2.2.2.2.2.2 hL1_mem))
        (memI_mul hS hP.2.2.2.2.2.2.2.2.2.1 (memI_mul hS hD_mem
          (memI_add hW_low_mem (memI_mul hS hP.2.2.2.2.2.2.2.2.2.2.2.1 hL1_tail_mem)))))
    exact ltI_sound hS hcheck hlhs_mem hP.2.2.2.2.2.2.2.2.2.2.2.2.1
  -- Same real-analytic bound as burgersTailIsoCheck_sound
  intro k hkN
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hN1_le_k : ((N + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : N + 1 ≤ k)
  have hts := tsum_tail_inv_pow hN hs
  -- Bound ∑'_{j ≥ 1} |a j| ≤ L1R
  have hL1 : Summable (fun j : ℕ => if 1 ≤ j then |a j| else 0) ∧
      (∑' j : ℕ, if 1 ≤ j then |a j| else 0) ≤ L1R := by
    set f1 : ℕ → ℝ := fun j => if j ∈ Finset.Icc 1 N then |a j| else 0
    set f2 : ℕ → ℝ := fun j => if N + 1 ≤ j then |a j| else 0
    set g2 : ℕ → ℝ := fun j => C * (if N + 1 ≤ j then (1 : ℝ) / (j : ℝ) ^ s else 0)
    have hf1_sum : Summable f1 := summable_of_ne_finset_zero (s := Finset.Icc 1 N) fun j hj => by
      simp only [f1, ite_eq_right_iff]; intro h; exact absurd h hj
    have hg2_sum : Summable g2 := hts.1.mul_left C
    have hf2_le : ∀ j, f2 j ≤ g2 j := fun j => by
      simp only [f2, g2]; by_cases h : N + 1 ≤ j
      · simp only [h, ↓reduceIte]; have := htail j (by omega)
        linarith [show C * (1 / (j : ℝ) ^ s) = C / (j : ℝ) ^ s by ring]
      · simp only [h, ↓reduceIte, mul_zero, le_refl]
    have hf2_sum : Summable f2 := Summable.of_nonneg_of_le (fun j => by simp only [f2]; split_ifs <;> positivity) hf2_le hg2_sum
    have hpt : (fun j : ℕ => if 1 ≤ j then |a j| else 0) = fun j => f1 j + f2 j := funext fun j => by
      simp only [f1, f2, Finset.mem_Icc]
      by_cases h1 : 1 ≤ j
      · by_cases h2 : j ≤ N
        · have h3 : ¬(N + 1 ≤ j) := by omega
          simp [h1, h2, h3]
        · have h3 : N + 1 ≤ j := by omega
          simp [h1, h2, h3]
      · have h3 : ¬(N + 1 ≤ j) := by omega
        simp [h1, h3]
    rw [hpt]; refine ⟨hf1_sum.add hf2_sum, ?_⟩; rw [hf1_sum.tsum_add hf2_sum]
    have h1 : ∑' j, f1 j = ∑ j ∈ Finset.Icc 1 N, |a j| := by
      rw [tsum_eq_sum (s := Finset.Icc 1 N) fun j hj => by simp only [f1, ite_eq_right_iff]; intro h; exact absurd h hj]
      apply Finset.sum_congr rfl; intro j hj; simp only [f1, hj, ↓reduceIte]
    have h2 : ∑' j, f2 j ≤ tailL1R := by
      calc ∑' j, f2 j ≤ ∑' j, g2 j := hf2_sum.tsum_le_tsum hf2_le hg2_sum
        _ = C * ∑' j, (if N + 1 ≤ j then (1 : ℝ) / (j : ℝ) ^ s else 0) := tsum_mul_left
        _ ≤ C * (1 / (((s - 1 : ℕ) : ℝ) * (N : ℝ) ^ (s - 1))) := by gcongr; exact hts.2
        _ = tailL1R := by unfold tailL1R; ring
    unfold L1R; linarith
  have hterm1 : ((k : ℝ) / 2) * |∑' j : ℕ, if 1 ≤ j then a j * a (j + k) else 0| ≤
      (C * L1R) / (2 * (k : ℝ) ^ (s - 1)) := by
    set g : ℕ → ℝ := fun j => if 1 ≤ j then a j * a (j + k) else 0
    set u : ℕ → ℝ := fun j => (C / (k : ℝ) ^ s) * (if 1 ≤ j then |a j| else 0)
    have hdom : ∀ j, ‖g j‖ ≤ u j := fun j => by
      simp only [g, u, Real.norm_eq_abs]
      by_cases h1 : 1 ≤ j
      · simp only [h1, ↓reduceIte, abs_mul]
        have h1' := htail (j + k) (by omega)
        have h2' : C / ((j + k : ℕ) : ℝ) ^ s ≤ C / (k : ℝ) ^ s := by gcongr; exact_mod_cast (by omega : k ≤ j + k)
        calc |a j| * |a (j + k)| ≤ |a j| * (C / (k : ℝ) ^ s) := by gcongr; exact le_trans h1' h2'
          _ = (C / (k : ℝ) ^ s) * |a j| := mul_comm _ _
      · simp only [h1, ↓reduceIte, abs_zero, mul_zero, le_refl]
    have hu_sum : Summable u := hL1.1.mul_left (C / (k : ℝ) ^ s)
    have hg_sum : Summable (fun j => ‖g j‖) := Summable.of_nonneg_of_le (fun j => norm_nonneg _) hdom hu_sum
    have habs : |∑' j, g j| ≤ (C / (k : ℝ) ^ s) * L1R := by
      calc |∑' j, g j| = ‖∑' j, g j‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∑' j, ‖g j‖ := norm_tsum_le_tsum_norm hg_sum
        _ ≤ ∑' j, u j := hg_sum.tsum_le_tsum hdom hu_sum
        _ = (C / (k : ℝ) ^ s) * ∑' j, (if 1 ≤ j then |a j| else 0) := tsum_mul_left
        _ ≤ (C / (k : ℝ) ^ s) * L1R := by gcongr; exact hL1.2
    have hpow : (k : ℝ) ^ s = (k : ℝ) * (k : ℝ) ^ (s - 1) := by
      conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
    calc ((k : ℝ) / 2) * |∑' j, g j| ≤ ((k : ℝ) / 2) * ((C / (k : ℝ) ^ s) * L1R) := by gcongr
      _ = (C * L1R) / (2 * (k : ℝ) ^ (s - 1)) := by rw [hpow]; field_simp
  have hterm2 : ((k : ℝ) / 4) * |∑ j ∈ Finset.Icc 1 (k - 1), a j * a (k - j)| ≤
      (D_halfR * (W_lowR + ((2 ^ s : ℕ) : ℝ) * L1_tailR)) / (2 * (k : ℝ) ^ (s - 1)) := by
    have htri : |∑ j ∈ Finset.Icc 1 (k - 1), a j * a (k - j)| ≤ ∑ j ∈ Finset.Icc 1 (k - 1), |a j| * |a (k - j)| := by
      calc |∑ j ∈ Finset.Icc 1 (k - 1), a j * a (k - j)|
          ≤ ∑ j ∈ Finset.Icc 1 (k - 1), |a j * a (k - j)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.Icc 1 (k - 1), |a j| * |a (k - j)| := by apply Finset.sum_congr rfl; intro j _; exact abs_mul _ _
    have hsplit : Finset.Icc 1 (k - 1) = Finset.Icc 1 (k / 2) ∪ Finset.Icc (k / 2 + 1) (k - 1) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (k / 2)) (Finset.Icc (k / 2 + 1) (k - 1)) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2; simp only [Finset.mem_Icc] at hj1 hj2; omega
    have hsym : ∑ j ∈ Finset.Icc (k / 2 + 1) (k - 1), |a j| * |a (k - j)| ≤
        ∑ j ∈ Finset.Icc 1 (k / 2), |a j| * |a (k - j)| := by
      have hreidx : ∑ j ∈ Finset.Icc (k / 2 + 1) (k - 1), |a j| * |a (k - j)| =
          ∑ m ∈ (Finset.Icc (k / 2 + 1) (k - 1)).image (fun j => k - j), |a m| * |a (k - m)| := by
        rw [Finset.sum_image]
        · apply Finset.sum_congr rfl; intro j hj; simp only [Finset.mem_Icc] at hj
          rw [Nat.sub_sub_self (by omega : j ≤ k), mul_comm]
        · intro j1 hj1 j2 hj2 heq; simp only [Finset.mem_coe, Finset.mem_Icc] at hj1 hj2; dsimp only at heq; omega
      rw [hreidx]; apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro m hm; rcases Finset.mem_image.1 hm with ⟨j, hj, rfl⟩; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro m _ _; positivity
    have hhalf_sum : ∑ j ∈ Finset.Icc 1 (k - 1), |a j| * |a (k - j)| ≤ 2 * ∑ j ∈ Finset.Icc 1 (k / 2), |a j| * |a (k - j)| := by
      rw [hsplit, Finset.sum_union hdisj]; linarith
    have hsplit2 : Finset.Icc 1 (k / 2) ⊆ Finset.Icc 1 (Nhalf - 1) ∪ Finset.Icc Nhalf (k / 2) := by
      intro j hj; simp only [Finset.mem_Icc, Finset.mem_union] at hj ⊢; omega
    have hsub2 : ∑ j ∈ Finset.Icc 1 (k / 2), |a j| * |a (k - j)| ≤
        (∑ j ∈ Finset.Icc 1 (Nhalf - 1), |a j| * |a (k - j)|) + (∑ j ∈ Finset.Icc Nhalf (k / 2), |a j| * |a (k - j)|) := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => |a j| * |a (k - j)|) hsplit2 (fun j _ _ => by positivity)
      have hdisj2 : Disjoint (Finset.Icc 1 (Nhalf - 1)) (Finset.Icc Nhalf (k / 2)) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2; simp only [Finset.mem_Icc] at hj1 hj2; omega
      rw [Finset.sum_union hdisj2] at h1; exact h1
    have hD_nonneg : 0 ≤ D_halfR := le_trans hC.le hC_le_D
    have hpartA : ∑ j ∈ Finset.Icc 1 (Nhalf - 1), |a j| * |a (k - j)| ≤ (D_halfR / (k : ℝ) ^ s) * W_lowR := by
      rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro j hj; simp only [Finset.mem_Icc] at hj
      have hkj_pos : (0 : ℝ) < ((k - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - j)
      have hN1j_pos : (0 : ℝ) < ((N + 1 - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + 1 - j)
      have hrat : (k : ℝ) / ((k - j : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) / ((N + 1 - j : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hkj_pos hN1j_pos, Nat.cast_sub (by omega : j ≤ k), Nat.cast_sub (by omega : j ≤ N + 1)]
        have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; nlinarith
      have hpow_le : (1 : ℝ) / ((k - j : ℕ) : ℝ) ^ s ≤ (((N + 1 : ℕ) : ℝ) / ((N + 1 - j : ℕ) : ℝ)) ^ s / (k : ℝ) ^ s := by
        rw [le_div_iff₀ (pow_pos hk_pos s), div_mul_eq_mul_div, one_mul, ← div_pow]
        exact pow_le_pow_left₀ (by positivity) hrat s
      have hakj := hD_bound (k - j) (by omega)
      calc |a j| * |a (k - j)| ≤ |a j| * (D_halfR / ((k - j : ℕ) : ℝ) ^ s) := by gcongr
        _ = |a j| * D_halfR * (1 / ((k - j : ℕ) : ℝ) ^ s) := by ring
        _ ≤ |a j| * D_halfR * ((((N + 1 : ℕ) : ℝ) / ((N + 1 - j : ℕ) : ℝ)) ^ s / (k : ℝ) ^ s) := by gcongr
        _ = (D_halfR / (k : ℝ) ^ s) * (|a j| * (((N + 1 : ℕ) : ℝ) / ((N + 1 - j : ℕ) : ℝ)) ^ s) := by ring
    have hpartB : ∑ j ∈ Finset.Icc Nhalf (k / 2), |a j| * |a (k - j)| ≤
        (D_halfR / (k : ℝ) ^ s) * (((2 ^ s : ℕ) : ℝ) * L1_tailR) := by
      have hstep1 : ∑ j ∈ Finset.Icc Nhalf (k / 2), |a j| * |a (k - j)| ≤
          ((D_halfR * ((2 ^ s : ℕ) : ℝ)) / (k : ℝ) ^ s) * ∑ j ∈ Finset.Icc Nhalf (k / 2), |a j| := by
        rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro j hj; simp only [Finset.mem_Icc] at hj
        have hkj_pos : (0 : ℝ) < ((k - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - j)
        have h2kj : (k : ℝ) ≤ 2 * ((k - j : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ 2 * (k - j))
        have hpow2 : (k : ℝ) ^ s ≤ ((2 ^ s : ℕ) : ℝ) * ((k - j : ℕ) : ℝ) ^ s := by
          calc (k : ℝ) ^ s ≤ (2 * ((k - j : ℕ) : ℝ)) ^ s := pow_le_pow_left₀ hk_pos.le h2kj s
            _ = (2 : ℝ) ^ s * ((k - j : ℕ) : ℝ) ^ s := mul_pow _ _ _
            _ = ((2 ^ s : ℕ) : ℝ) * ((k - j : ℕ) : ℝ) ^ s := by push_cast; rfl
        have hinv : 1 / ((k - j : ℕ) : ℝ) ^ s ≤ ((2 ^ s : ℕ) : ℝ) / (k : ℝ) ^ s := by
          rw [div_le_div_iff₀ (pow_pos hkj_pos s) (pow_pos hk_pos s), one_mul]; linarith
        have hakj := hD_bound (k - j) (by omega)
        calc |a j| * |a (k - j)| ≤ |a j| * (D_halfR / ((k - j : ℕ) : ℝ) ^ s) := by gcongr
          _ = |a j| * D_halfR * (1 / ((k - j : ℕ) : ℝ) ^ s) := by ring
          _ ≤ |a j| * D_halfR * (((2 ^ s : ℕ) : ℝ) / (k : ℝ) ^ s) := by gcongr
          _ = ((D_halfR * ((2 ^ s : ℕ) : ℝ)) / (k : ℝ) ^ s) * |a j| := by ring
      have htail_sum_le : ∑ j ∈ Finset.Icc Nhalf (k / 2), |a j| ≤ L1_tailR := by
        have hsub3 : Finset.Icc Nhalf (k / 2) ⊆ Finset.Icc Nhalf N ∪ Finset.Icc (N + 1) (k / 2) := by
          intro j hj; simp only [Finset.mem_Icc, Finset.mem_union] at hj ⊢; omega
        have hdisj3 : Disjoint (Finset.Icc Nhalf N) (Finset.Icc (N + 1) (k / 2)) := by
          rw [Finset.disjoint_left]; intro j hj1 hj2; simp only [Finset.mem_Icc] at hj1 hj2; omega
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => |a j|) hsub3 (fun j _ _ => abs_nonneg _)
        rw [Finset.sum_union hdisj3] at h1
        have h2 : ∑ j ∈ Finset.Icc (N + 1) (k / 2), |a j| ≤ tailL1R := by
          have h3 : ∑ j ∈ Finset.Icc (N + 1) (k / 2), |a j| ≤
              ∑ j ∈ Finset.Icc (N + 1) (k / 2), C * (if N + 1 ≤ j then (1 : ℝ) / (j : ℝ) ^ s else 0) := by
            apply Finset.sum_le_sum; intro j hj; simp only [Finset.mem_Icc] at hj
            simp only [hj.1, ↓reduceIte]; have := htail j (by omega)
            linarith [show C * (1 / (j : ℝ) ^ s) = C / (j : ℝ) ^ s by ring]
          have h4 : ∑ j ∈ Finset.Icc (N + 1) (k / 2), C * (if N + 1 ≤ j then (1 : ℝ) / (j : ℝ) ^ s else 0) ≤
              C * ∑' j, (if N + 1 ≤ j then (1 : ℝ) / (j : ℝ) ^ s else 0) := by
            rw [← Finset.mul_sum]; gcongr
            exact hts.1.sum_le_tsum (Finset.Icc (N + 1) (k / 2)) (fun j _ => by split_ifs <;> positivity)
          have h5 : C * ∑' j, (if N + 1 ≤ j then (1 : ℝ) / (j : ℝ) ^ s else 0) ≤ tailL1R := by
            calc C * ∑' j, (if N + 1 ≤ j then (1 : ℝ) / (j : ℝ) ^ s else 0)
                ≤ C * (1 / (((s - 1 : ℕ) : ℝ) * (N : ℝ) ^ (s - 1))) := by gcongr; exact hts.2
              _ = tailL1R := by unfold tailL1R; ring
          linarith
        unfold L1_tailR; linarith
      calc ∑ j ∈ Finset.Icc Nhalf (k / 2), |a j| * |a (k - j)|
          ≤ ((D_halfR * ((2 ^ s : ℕ) : ℝ)) / (k : ℝ) ^ s) * ∑ j ∈ Finset.Icc Nhalf (k / 2), |a j| := hstep1
        _ ≤ ((D_halfR * ((2 ^ s : ℕ) : ℝ)) / (k : ℝ) ^ s) * L1_tailR := by gcongr
        _ = (D_halfR / (k : ℝ) ^ s) * (((2 ^ s : ℕ) : ℝ) * L1_tailR) := by ring
    have hpow : (k : ℝ) ^ s = (k : ℝ) * (k : ℝ) ^ (s - 1) := by
      conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
    calc ((k : ℝ) / 4) * |∑ j ∈ Finset.Icc 1 (k - 1), a j * a (k - j)|
        ≤ ((k : ℝ) / 4) * (2 * ((D_halfR / (k : ℝ) ^ s) * W_lowR +
            (D_halfR / (k : ℝ) ^ s) * (((2 ^ s : ℕ) : ℝ) * L1_tailR))) := by gcongr; linarith
      _ = (D_halfR * (W_lowR + ((2 ^ s : ℕ) : ℝ) * L1_tailR)) / (2 * (k : ℝ) ^ (s - 1)) := by
          rw [hpow]; field_simp; ring
  have hnonlin_abs : |burgersNonlin a k| ≤
      ((k : ℝ) / 2) * |∑' j : ℕ, if 1 ≤ j then a j * a (j + k) else 0| +
      ((k : ℝ) / 4) * |∑ j ∈ Finset.Icc 1 (k - 1), a j * a (k - j)| := by
    unfold burgersNonlin
    calc |((k : ℝ) / 2) * (∑' j : ℕ, if 1 ≤ j then a j * a (j + k) else 0) -
          ((k : ℝ) / 4) * ∑ j ∈ Finset.Icc 1 (k - 1), a j * a (k - j)|
        ≤ |((k : ℝ) / 2) * (∑' j : ℕ, if 1 ≤ j then a j * a (j + k) else 0)| +
          |((k : ℝ) / 4) * ∑ j ∈ Finset.Icc 1 (k - 1), a j * a (k - j)| := abs_sub _ _
      _ = ((k : ℝ) / 2) * |∑' j : ℕ, if 1 ≤ j then a j * a (j + k) else 0| +
          ((k : ℝ) / 4) * |∑ j ∈ Finset.Icc 1 (k - 1), a j * a (k - j)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) / 2),
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) / 4)]
  have hpow_s1 : (k : ℝ) ^ (s - 1) = (k : ℝ) * (k : ℝ) ^ (s - 2) := by
    conv_lhs => rw [show s - 1 = (s - 2) + 1 by omega, pow_succ']
  have hnum_nonneg : 0 ≤ C * L1R / 2 + D_halfR * (W_lowR + ((2 ^ s : ℕ) : ℝ) * L1_tailR) / 2 := by
    have hD_nonneg : 0 ≤ D_halfR := le_trans hC.le hC_le_D
    have hL1_nn : 0 ≤ L1R := by unfold L1R tailL1R; exact add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
    have hL1t_nn : 0 ≤ L1_tailR := by unfold L1_tailR tailL1R; exact add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
    have hW_nn : 0 ≤ W_lowR := Finset.sum_nonneg fun _ _ => by positivity
    positivity
  have hle_lhs : (k : ℝ) ^ (s - 2) * |burgersNonlin a k| ≤ lhsR := by
    calc (k : ℝ) ^ (s - 2) * |burgersNonlin a k|
        ≤ (k : ℝ) ^ (s - 2) * ((C * L1R) / (2 * (k : ℝ) ^ (s - 1)) +
            (D_halfR * (W_lowR + ((2 ^ s : ℕ) : ℝ) * L1_tailR)) / (2 * (k : ℝ) ^ (s - 1))) := by gcongr; linarith
      _ = (C * L1R / 2 + D_halfR * (W_lowR + ((2 ^ s : ℕ) : ℝ) * L1_tailR) / 2) / (k : ℝ) := by
          rw [hpow_s1]; field_simp
      _ ≤ (C * L1R / 2 + D_halfR * (W_lowR + ((2 ^ s : ℕ) : ℝ) * L1_tailR) / 2) / ((N + 1 : ℕ) : ℝ) := by gcongr
      _ = lhsR := by unfold lhsR; ring
  exact lt_of_le_of_lt hle_lhs hlhs_lt

private theorem tailRegular_zero_pad' {s : ℕ} {a : ℝ → ℕ → ℝ} {t0 t1 : ℝ}
    (hreg : TailRegular (fun k : ℕ => ((max k 1 : ℕ) : ℝ) ^ s) a t0 t1) :
    TailRegular (fun k : ℕ => ((max k 1 : ℕ) : ℝ) ^ s)
      (fun t k => if 1 ≤ k then a t k else 0) t0 t1 := by
  constructor
  · intro t ht ε hε
    apply (hreg.decay t ht ε hε).subset
    intro k hk; simp only [Set.mem_ofPred_eq] at hk ⊢
    by_cases h1 : 1 ≤ k
    · simpa [h1] using hk
    · simp only [h1, ↓reduceIte, abs_zero, mul_zero] at hk; linarith
  · intro t ht ε hε
    obtain ⟨δ, hδ, hcont⟩ := hreg.unif_cont t ht ε hε
    refine ⟨δ, hδ, fun t' ht' hdist k => ?_⟩
    by_cases h1 : 1 ≤ k
    · simpa [h1] using hcont t' ht' hdist k
    · simp only [h1, ↓reduceIte, sub_self, abs_zero, mul_zero]; exact hε

set_option maxHeartbeats 400000 in
theorem burgersVerifyStepI_sound {S N s : ℕ} {ν h C t0 : ℝ} {P : BurgersIntPrecomp}
    {X B Xnext : List II} {a : ℝ → ℕ → ℝ}
    (hS : 0 < S) (hν : 0 < ν) (hh : 0 < h) (hN : 1 ≤ N) (hs : 2 ≤ s) (hC : 0 < C)
    (hP : BurgersIntPrecompValid S ν h C N s P)
    (hsol : IsBurgersSol ν a t0 (t0 + h))
    (hreg : TailRegular (fun k : ℕ => ((max k 1 : ℕ) : ℝ) ^ s) a t0 (t0 + h))
    (hX : ∀ k ∈ Finset.Icc 1 N, MemI S (a t0 k) (getMI X k))
    (htail0 : ∀ k, N < k → (k : ℝ) ^ s * |a t0 k| < C)
    (hstep : burgersVerifyStepI S P N X B = some Xnext) :
    (∀ k ∈ Finset.Icc 1 N, MemI S (a (t0 + h) k) (getMI Xnext k)) ∧
    (∀ k, N < k → (k : ℝ) ^ s * |a (t0 + h) k| < C) := by
  unfold burgersVerifyStepI at hstep
  dsimp only at hstep
  set ks := (List.range N).map (· + 1)
  set R := ks.map fun k => iiSym (burgersTailRadI S P N B k)
  set G := ks.map fun k => iiAdd (burgersFinNI S P N B k) (getMI R k)
  set Tbox := ks.map fun k =>
    let xk := getMI X k
    iiHull xk (iiAdd (iiMul S (getMI P.Etube k) xk) (iiMul S (getMI P.P1tube k) (getMI G k)))
  split_ifs at hstep with h1 h2
  · injection hstep with hXnext
    have hallInX : allInI N X B = true := by simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at h1; exact Bool.eq_true_of_not_eq_false h1.1
    have hallIn : allInI N Tbox B = true := by simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at h1; exact Bool.eq_true_of_not_eq_false h1.2
    have hiso : burgersTailIsoCheckI S P N B = true := by simpa using h2
    have hinI_k : ∀ k ∈ Finset.Icc 1 N, inI (getMI Tbox k) (getMI B k) = true := fun k hk => by
      simp only [Finset.mem_Icc] at hk
      have h := List.all_eq_true.1 hallIn (k - 1) (by rw [List.mem_range]; omega)
      rwa [show 1 + (k - 1) = k by omega] at h
    have hR_k : ∀ k ∈ Finset.Icc 1 N, getMI R k = iiSym (burgersTailRadI S P N B k) := fun k hk => by
      simp only [Finset.mem_Icc] at hk; exact getMI_map_range N _ hk.1 hk.2
    have hG_k : ∀ k ∈ Finset.Icc 1 N, getMI G k = iiAdd (burgersFinNI S P N B k) (getMI R k) := fun k hk => by
      simp only [Finset.mem_Icc] at hk; exact getMI_map_range N _ hk.1 hk.2
    have hTbox_k : ∀ k ∈ Finset.Icc 1 N,
        getMI Tbox k = iiHull (getMI X k)
          (iiAdd (iiMul S (getMI P.Etube k) (getMI X k)) (iiMul S (getMI P.P1tube k) (getMI G k))) := fun k hk => by
      simp only [Finset.mem_Icc] at hk; exact getMI_map_range N _ hk.1 hk.2
    set w : ℕ → ℝ := fun k => ((max k 1 : ℕ) : ℝ) ^ s
    set x : ℝ → ℕ → ℝ := fun t k => if 1 ≤ k then a t k else 0
    have hw_pos : ∀ k : ℕ, 0 < w k := fun k => by
      have : (0 : ℝ) < ((max k 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < max k 1)
      positivity
    have hT_int_B : ∀ k ∈ Finset.Icc 1 N, ∀ y : ℝ, MemI S y (getMI Tbox k) → IntI S (getMI B k) y := fun k hk y hy =>
      (inI_sound hS (hinI_k k hk)).1 y hy
    have hcont_k : ∀ k ≥ 1, ContinuousOn (fun t => a t k) (Icc t0 (t0 + h)) := fun k hk1 =>
      fun t ht => (hsol.deriv t ht k hk1).continuousAt.continuousWithinAt
    have hclosed_step : ∀ σ ∈ Ioc t0 (t0 + h),
        (∀ t ∈ Ico t0 σ, (∀ k ∈ Finset.Icc 1 N, IntI S (getMI B k) (x t k)) ∧
          (∀ k ∉ Finset.Icc 1 N, w k * |x t k| < C)) →
        ∀ t ∈ Icc t0 σ, (∀ k ∈ Finset.Icc 1 N, MemI S (a t k) (getMI B k)) ∧
          (∀ k, N < k → |a t k| ≤ C / (k : ℝ) ^ s) := by
      intro σ hσ hprev t ht
      constructor
      · intro k hk; simp only [Finset.mem_Icc] at hk
        rcases eq_or_lt_of_le ht.2 with ht_eq | ht_lt
        · subst ht_eq
          have hne : (nhdsWithin t (Ico t0 t)).NeBot :=
            mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ico hσ.1.ne]; exact ⟨hσ.1.le, le_rfl⟩)
          have hlim : Filter.Tendsto (fun u => a u k) (nhdsWithin t (Ico t0 t)) (nhds (a t k)) :=
            (hsol.deriv t ⟨hσ.1.le, hσ.2⟩ k hk.1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          have hev : ∀ᶠ u in nhdsWithin t (Ico t0 t),
              a u k ∈ Icc (((getMI B k).lo : ℝ) / (S : ℝ)) (((getMI B k).hi : ℝ) / (S : ℝ)) := by
            filter_upwards [self_mem_nhdsWithin] with u hu
            have h1 := (hprev u hu).1 k (Finset.mem_Icc.2 hk); simp only [x, hk.1, ↓reduceIte] at h1
            exact ⟨h1.1.le, h1.2.le⟩
          exact isClosed_Icc.mem_of_tendsto hlim hev
        · have h1 := (hprev t ⟨ht.1, ht_lt⟩).1 k (Finset.mem_Icc.2 hk); simp only [x, hk.1, ↓reduceIte] at h1
          exact ⟨h1.1.le, h1.2.le⟩
      · intro k hkN
        have hk1 : 1 ≤ k := by omega
        have hk_not : k ∉ Finset.Icc 1 N := by simp only [Finset.mem_Icc]; omega
        have hk_pos : (0 : ℝ) < (k : ℝ) ^ s := by
          have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          positivity
        have hw_eq : w k = (k : ℝ) ^ s := by simp [w, hk1]
        rw [le_div_iff₀ hk_pos, mul_comm]
        rcases eq_or_lt_of_le ht.2 with ht_eq | ht_lt
        · subst ht_eq
          have hne : (nhdsWithin t (Ico t0 t)).NeBot :=
            mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ico hσ.1.ne]; exact ⟨hσ.1.le, le_rfl⟩)
          have hlim : Filter.Tendsto (fun u => (k : ℝ) ^ s * |a u k|)
              (nhdsWithin t (Ico t0 t)) (nhds ((k : ℝ) ^ s * |a t k|)) :=
            ((hsol.deriv t ⟨hσ.1.le, hσ.2⟩ k hk1).continuousAt.abs.const_mul ((k : ℝ) ^ s)).tendsto.mono_left nhdsWithin_le_nhds
          have hev : ∀ᶠ u in nhdsWithin t (Ico t0 t), (k : ℝ) ^ s * |a u k| ≤ C := by
            filter_upwards [self_mem_nhdsWithin] with u hu
            have h1 := (hprev u hu).2 k hk_not; simp only [x, hk1, ↓reduceIte, hw_eq] at h1; exact h1.le
          exact le_of_tendsto hlim hev
        · have h1 := (hprev t ⟨ht.1, ht_lt⟩).2 k hk_not; simp only [x, hk1, ↓reduceIte, hw_eq] at h1; exact h1.le
    have htube : ∀ t ∈ Icc t0 (t0 + h),
        (∀ k ∈ Finset.Icc 1 N, IntI S (getMI B k) (x t k)) ∧
        (∀ k ∉ Finset.Icc 1 N, w k * |x t k| < C) := by
      refine first_exit_infinite_II (S_fin := Finset.Icc 1 N) (scale := S) (w := w) (C := C)
        (a := t0) (b := t0 + h) (B := fun k => getMI B k) (x := x)
        hC hw_pos (tailRegular_zero_pad' hreg) ?_ ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk
        have : (fun t => x t k) = (fun t => a t k) := funext fun t => by simp [x, hk.1]
        rw [this]; exact hcont_k k hk.1
      · intro k hk; have hk' := Finset.mem_Icc.1 hk; simp only [x, hk'.1, ↓reduceIte]
        have h := List.all_eq_true.1 hallInX (k - 1) (by rw [List.mem_range]; omega)
        rw [show 1 + (k - 1) = k by omega] at h
        exact (inI_sound hS h).1 (a t0 k) (hX k hk)
      · intro k hk
        by_cases hk1 : 1 ≤ k
        · have hkN : N < k := by simp only [Finset.mem_Icc] at hk; omega
          simp only [x, hk1, ↓reduceIte, w, Nat.max_eq_left hk1]; exact htail0 k hkN
        · simp only [x, hk1, ↓reduceIte, abs_zero, mul_zero]; exact hC
      · intro σ hσ hprev k hk; have hk' := Finset.mem_Icc.1 hk; simp only [x, hk'.1, ↓reduceIte]
        have hcl := hclosed_step σ hσ hprev
        have hlam_pos : 0 < ν * (k : ℝ) ^ 2 := by
          have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          positivity
        have hderiv : ∀ t ∈ Icc t0 σ,
            HasDerivAt (fun u => a u k) (-(ν * (k : ℝ) ^ 2) * a t k + burgersNonlin (a t) k) t := fun t ht => by
          have hd := hsol.deriv t ⟨ht.1, le_trans ht.2 hσ.2⟩ k hk'.1; unfold burgersRHS at hd; convert hd using 1; ring
        have hg_mem : ∀ t ∈ Icc t0 σ, MemI S (burgersNonlin (a t) k) (getMI G k) := fun t ht => by
          have hcl_t := hcl t ht
          rw [burgersNonlin_eq_fin_add_tail hk'.1 hk'.2 (hsol.summable t ⟨ht.1, le_trans ht.2 hσ.2⟩ k hk'.1),
              hG_k k hk, hR_k k hk]
          exact memI_add (memI_burgersFinNI hS hP hk'.1 hk'.2 hcl_t.1)
            (memI_burgersTailRI hS hP hN hs hk'.1 hk'.2 hC hcl_t.1 hcl_t.2)
        have hσ_sub : σ - t0 ∈ Icc 0 h := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
        have hdt := duhamel_tube_memI hS hlam_pos hσ.1.le hderiv (hX k hk) hg_mem
          ((hP.1 k hk).2.2.2.1 (σ - t0) hσ_sub) ((hP.1 k hk).2.2.2.2 (σ - t0) hσ_sub) σ ⟨hσ.1.le, le_rfl⟩
        rw [← hTbox_k k hk] at hdt; exact hT_int_B k hk (a σ k) hdt
      · intro σ hσ hprev k hk heq
        by_cases hk1 : 1 ≤ k
        · have hkN : N < k := by simp only [Finset.mem_Icc] at hk; omega
          have hw_eq : w k = (k : ℝ) ^ s := by simp [w, hk1]
          simp only [x, hk1, ↓reduceIte, hw_eq] at heq
          have hcl := hclosed_step σ hσ hprev σ ⟨hσ.1.le, le_rfl⟩
          have hiso_k := burgersTailIsoCheckI_sound hS hP hN hs hC hcl.1 hcl.2 hiso k hkN
          have hd := hsol.deriv σ ⟨hσ.1.le, hσ.2⟩ k hk1
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          have hks_pos : (0 : ℝ) < (k : ℝ) ^ s := pow_pos hk_pos s
          have habs_eq : |a σ k| = C / (k : ℝ) ^ s := by rw [eq_div_iff hks_pos.ne', mul_comm]; exact heq
          have hpow2 : (k : ℝ) ^ s = (k : ℝ) ^ 2 * (k : ℝ) ^ (s - 2) := by
            rw [← pow_add, show 2 + (s - 2) = s by omega]
          rcases abs_cases (a σ k) with ⟨hpos, _⟩ | ⟨hneg, _⟩
          · have ha_eq : a σ k = C / (k : ℝ) ^ s := by linarith
            have hlt : ∀ t ∈ Ico t0 σ, a t k < a σ k := fun t ht => by
              have h1 := (hprev t ht).2 k hk; simp only [x, hk1, ↓reduceIte, hw_eq] at h1
              have h2 : |a t k| < C / (k : ℝ) ^ s := by rw [lt_div_iff₀ hks_pos, mul_comm]; exact h1
              linarith [le_abs_self (a t k)]
            have hd_nn := deriv_nonneg_of_lt_left hσ.1 hd hlt; unfold burgersRHS at hd_nn; rw [ha_eq] at hd_nn
            have hmul : ν * C ≤ (k : ℝ) ^ (s - 2) * burgersNonlin (a σ) k := by
              have h1 : ν * (k : ℝ) ^ 2 * (C / (k : ℝ) ^ s) ≤ burgersNonlin (a σ) k := by linarith
              have h2 : (k : ℝ) ^ (s - 2) * (ν * (k : ℝ) ^ 2 * (C / (k : ℝ) ^ s)) = ν * C := by rw [hpow2]; field_simp
              calc ν * C = (k : ℝ) ^ (s - 2) * (ν * (k : ℝ) ^ 2 * (C / (k : ℝ) ^ s)) := h2.symm
                _ ≤ (k : ℝ) ^ (s - 2) * burgersNonlin (a σ) k := by gcongr
            have h3 : (k : ℝ) ^ (s - 2) * burgersNonlin (a σ) k ≤ (k : ℝ) ^ (s - 2) * |burgersNonlin (a σ) k| := by
              gcongr; exact le_abs_self _
            linarith
          · have ha_eq : a σ k = -(C / (k : ℝ) ^ s) := by linarith
            have hgt : ∀ t ∈ Ico t0 σ, a σ k < a t k := fun t ht => by
              have h1 := (hprev t ht).2 k hk; simp only [x, hk1, ↓reduceIte, hw_eq] at h1
              have h2 : |a t k| < C / (k : ℝ) ^ s := by rw [lt_div_iff₀ hks_pos, mul_comm]; exact h1
              linarith [neg_abs_le (a t k)]
            have hd_np := deriv_nonpos_of_gt_left hσ.1 hd hgt; unfold burgersRHS at hd_np; rw [ha_eq] at hd_np
            have hmul : ν * C ≤ (k : ℝ) ^ (s - 2) * (-burgersNonlin (a σ) k) := by
              have h1 : ν * (k : ℝ) ^ 2 * (C / (k : ℝ) ^ s) ≤ -burgersNonlin (a σ) k := by linarith
              have h2 : (k : ℝ) ^ (s - 2) * (ν * (k : ℝ) ^ 2 * (C / (k : ℝ) ^ s)) = ν * C := by rw [hpow2]; field_simp
              calc ν * C = (k : ℝ) ^ (s - 2) * (ν * (k : ℝ) ^ 2 * (C / (k : ℝ) ^ s)) := h2.symm
                _ ≤ (k : ℝ) ^ (s - 2) * (-burgersNonlin (a σ) k) := by gcongr
            have h3 : (k : ℝ) ^ (s - 2) * (-burgersNonlin (a σ) k) ≤ (k : ℝ) ^ (s - 2) * |burgersNonlin (a σ) k| := by
              gcongr; exact neg_le_abs _
            linarith
        · simp only [x, hk1, ↓reduceIte, abs_zero, mul_zero] at heq; linarith
    constructor
    · intro k hk; have hk' := Finset.mem_Icc.1 hk
      have htube_all : ∀ t ∈ Icc t0 (t0 + h),
          (∀ j ∈ Finset.Icc 1 N, MemI S (a t j) (getMI B j)) ∧
          (∀ j, N < j → |a t j| ≤ C / (j : ℝ) ^ s) := fun t ht =>
        ⟨fun j hj => by
            have hj' := Finset.mem_Icc.1 hj; have h1 := (htube t ht).1 j hj
            simp only [x, hj'.1, ↓reduceIte] at h1; exact ⟨h1.1.le, h1.2.le⟩,
         fun j hjN => by
            have hj1 : 1 ≤ j := by omega
            have h1 := (htube t ht).2 j (by simp only [Finset.mem_Icc]; omega)
            simp only [x, hj1, ↓reduceIte, w, Nat.max_eq_left hj1] at h1
            have hjs : (0 : ℝ) < (j : ℝ) ^ s := by
              have : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
              positivity
            rw [le_div_iff₀ hjs, mul_comm]; exact h1.le⟩
      have hlam_pos : 0 < ν * (k : ℝ) ^ 2 := by
        have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        positivity
      have hderiv_k : ∀ t ∈ Icc t0 (t0 + h),
          HasDerivAt (fun u => a u k)
            (-(ν * (k : ℝ) ^ 2) * a t k + (burgersFinN N (a t) k + burgersTailR N (a t) k)) t := fun t ht => by
        have hd := hsol.deriv t ht k hk'.1; unfold burgersRHS at hd
        rw [burgersNonlin_eq_fin_add_tail hk'.1 hk'.2 (hsol.summable t ht k hk'.1)] at hd
        convert hd using 1; ring
      have hg0_deriv : ∀ t ∈ Icc t0 (t0 + h),
          HasDerivAt (fun u => burgersFinN N (a u) k)
            (burgersFinNDeriv N (a t) (fun j => burgersRHS ν (a t) j) k) t := fun t ht =>
        hasDerivAt_burgersFinN (da := fun u j => burgersRHS ν (a u) j)
          (fun j hj => hsol.deriv t ht j (Finset.mem_Icc.1 hj).1) hk'.2
      have hG0_k : MemI S (burgersFinN N (a t0) k) (burgersFinNI S P N X k) :=
        memI_burgersFinNI hS hP hk'.1 hk'.2 hX
      have hR_t : ∀ t ∈ Icc t0 (t0 + h), MemI S (burgersTailR N (a t) k) (getMI R k) := fun t ht => by
        rw [hR_k k hk]; exact memI_burgersTailRI hS hP hN hs hk'.1 hk'.2 hC (htube_all t ht).1 (htube_all t ht).2
      set dB := ks.map fun j => iiAdd (iiNeg (iiMul S (getMI P.lamI j) (getMI B j))) (getMI G j)
      have hdB_t : ∀ t ∈ Icc t0 (t0 + h), ∀ j ∈ Finset.Icc 1 N,
          MemI S (burgersRHS ν (a t) j) (getMI dB j) := fun t ht j hj => by
        have hj' := Finset.mem_Icc.1 hj
        have hdB_eq : getMI dB j = iiAdd (iiNeg (iiMul S (getMI P.lamI j) (getMI B j))) (getMI G j) :=
          getMI_map_range N _ hj'.1 hj'.2
        rw [hdB_eq]; unfold burgersRHS
        have hlin : MemI S (-ν * (j : ℝ) ^ 2 * a t j) (iiNeg (iiMul S (getMI P.lamI j) (getMI B j))) := by
          rw [show -ν * (j : ℝ) ^ 2 * a t j = -(ν * (j : ℝ) ^ 2 * a t j) by ring]
          exact memI_neg (memI_mul hS (hP.2.1 j hj) ((htube_all t ht).1 j hj))
        have hnonlin : MemI S (burgersNonlin (a t) j) (getMI G j) := by
          rw [burgersNonlin_eq_fin_add_tail hj'.1 hj'.2 (hsol.summable t ht j hj'.1), hG_k j hj, hR_k j hj]
          exact memI_add (memI_burgersFinNI hS hP hj'.1 hj'.2 (htube_all t ht).1)
            (memI_burgersTailRI hS hP hN hs hj'.1 hj'.2 hC (htube_all t ht).1 (htube_all t ht).2)
        exact memI_add hlin hnonlin
      have hDG_t : ∀ t ∈ Icc t0 (t0 + h),
          MemI S (burgersFinNDeriv N (a t) (fun j => burgersRHS ν (a t) j) k)
            (burgersFinNDerivI S P N B dB k) := fun t ht =>
        memI_burgersFinNDerivI hS hP hk'.1 hk'.2 (htube_all t ht).1 (hdB_t t ht)
      have hE_eq : t0 + h - t0 = h := by ring
      have hord2 := duhamel_order2_memI hS hlam_pos (by linarith : t0 ≤ t0 + h) hderiv_k hg0_deriv
        (hX k hk) hG0_k hR_t hDG_t
        (by rw [hE_eq]; exact (hP.1 k hk).1)
        (by rw [hE_eq]; exact (hP.1 k hk).2.1)
        (by rw [hE_eq]; exact (hP.1 k hk).2.2.1)
      have hXnext_k : getMI Xnext k =
          iiAdd (iiAdd (iiMul S (getMI P.E k) (getMI X k))
                       (iiMul S (getMI P.P1 k) (iiAdd (burgersFinNI S P N X k) (getMI R k))))
                (iiMul S (getMI P.P2 k) (burgersFinNDerivI S P N B dB k)) := by
        rw [← hXnext]
        rw [getMI_map_range N _ hk'.1 hk'.2]
        have h2 : getMI (ks.map fun m => burgersFinNI S P N X m) k = burgersFinNI S P N X k :=
          getMI_map_range N (fun m => burgersFinNI S P N X m) hk'.1 hk'.2
        have h3 : getMI (ks.map fun m => burgersFinNDerivI S P N B dB m) k = burgersFinNDerivI S P N B dB k :=
          getMI_map_range N (fun m => burgersFinNDerivI S P N B dB m) hk'.1 hk'.2
        rw [h2, h3]
      rw [hXnext_k]; exact hord2
    · intro k hkN; have hk1 : 1 ≤ k := by omega
      have h1 := (htube (t0 + h) ⟨by linarith, le_rfl⟩).2 k (by simp only [Finset.mem_Icc]; omega)
      simpa [x, hk1, w, Nat.max_eq_left hk1] using h1

private theorem isBurgersSol_mono' {ν : ℝ} {a : ℝ → ℕ → ℝ} {t0 t1 s0 s1 : ℝ}
    (hsol : IsBurgersSol ν a t0 t1) (h0 : t0 ≤ s0) (h1 : s1 ≤ t1) :
    IsBurgersSol ν a s0 s1 :=
  ⟨fun t ht => hsol.summable t ⟨le_trans h0 ht.1, le_trans ht.2 h1⟩,
   fun t ht => hsol.deriv t ⟨le_trans h0 ht.1, le_trans ht.2 h1⟩⟩

private theorem tailRegular_mono' {ι : Type*} {w : ι → ℝ} {a : ℝ → ι → ℝ} {t0 t1 s0 s1 : ℝ}
    (hreg : TailRegular w a t0 t1) (h0 : t0 ≤ s0) (h1 : s1 ≤ t1) :
    TailRegular w a s0 s1 :=
  ⟨fun t ht => hreg.decay t ⟨le_trans h0 ht.1, le_trans ht.2 h1⟩,
   fun t ht ε hε => by
     obtain ⟨δ, hδ, hc⟩ := hreg.unif_cont t ⟨le_trans h0 ht.1, le_trans ht.2 h1⟩ ε hε
     exact ⟨δ, hδ, fun t' ht' => hc t' ⟨le_trans h0 ht'.1, le_trans ht'.2 h1⟩⟩⟩

theorem burgersRunLoopI_sound {S N s : ℕ} {ν h C : ℝ} {P : BurgersIntPrecomp} {a : ℝ → ℕ → ℝ}
    (hS : 0 < S) (hν : 0 < ν) (hh : 0 < h) (hN : 1 ≤ N) (hs : 2 ≤ s) (hC : 0 < C)
    (hP : BurgersIntPrecompValid S ν h C N s P) :
    ∀ (nSteps : ℕ) (t0 : ℝ) (X Xend : List II),
      IsBurgersSol ν a t0 (t0 + nSteps * h) →
      TailRegular (fun k : ℕ => ((max k 1 : ℕ) : ℝ) ^ s) a t0 (t0 + nSteps * h) →
      (∀ k ∈ Finset.Icc 1 N, MemI S (a t0 k) (getMI X k)) →
      (∀ k, N < k → (k : ℝ) ^ s * |a t0 k| < C) →
      burgersRunLoopI S P N nSteps X = some Xend →
      (∀ k ∈ Finset.Icc 1 N, MemI S (a (t0 + nSteps * h) k) (getMI Xend k)) ∧
      (∀ k, N < k → (k : ℝ) ^ s * |a (t0 + nSteps * h) k| < C)
  | 0, t0, X, Xend, _, _, hX, htail, hrun => by
      simp only [burgersRunLoopI, Option.some.injEq] at hrun
      subst hrun; exact ⟨by simpa using hX, by simpa using htail⟩
  | n + 1, t0, X, Xend, hsol, hreg, hX, htail, hrun => by
      simp only [burgersRunLoopI] at hrun
      cases hst : burgersVerifyStepI S P N X (burgersFindTubeI S P N X) with
      | none => simp [hst] at hrun
      | some X' =>
        simp only [hst] at hrun
        have ht1 : t0 + h ≤ t0 + ((n + 1 : ℕ) : ℝ) * h := by push_cast; nlinarith
        have hstep := burgersVerifyStepI_sound hS hν hh hN hs hC hP
          (isBurgersSol_mono' hsol le_rfl ht1) (tailRegular_mono' hreg le_rfl ht1)
          hX htail hst
        have hsum_eq : t0 + ((n + 1 : ℕ) : ℝ) * h = (t0 + h) + (n : ℝ) * h := by push_cast; ring
        rw [hsum_eq] at hsol hreg ⊢
        exact burgersRunLoopI_sound hS hν hh hN hs hC hP n (t0 + h) X' Xend
          (isBurgersSol_mono' hsol (by linarith) le_rfl)
          (tailRegular_mono' hreg (by linarith) le_rfl)
          hstep.1 hstep.2 hrun

end RealFP.PDE

namespace RealFP

open RealFP.PDE

/-- **Fast scaled-integer soundness theorem for the 1D viscous Burgers infinite Fourier system.**
Proves the exact same infinite-dimensional conclusion as `burgers_sound`, using the GMP
scaled-integer checker `burgersIntCheck` (~500× faster inside `decide +kernel`). -/
theorem burgersInt_sound {ν h C : ℚ} {N s nSteps scale : ℕ} {X0 Y : List (ℚ × ℚ)}
    {a : ℝ → ℕ → ℝ}
    (hsol : IsBurgersSol (ν : ℝ) a 0 ((nSteps : ℝ) * (h : ℝ)))
    (hreg : TailRegular (fun k : ℕ => ((max k 1 : ℕ) : ℝ) ^ s) a 0 ((nSteps : ℝ) * (h : ℝ)))
    (hinit_fin : ∀ k ∈ Finset.Icc 1 N,
      let p := X0.getD (k - 1) (0, 0)
      (p.1 : ℝ) ≤ a 0 k ∧ a 0 k ≤ (p.2 : ℝ))
    (hinit_tail : ∀ k, N < k → (k : ℝ) ^ s * |a 0 k| < (C : ℝ))
    (hcheck : burgersIntCheck ν h N s C nSteps scale X0 Y = true) :
    (∀ k ∈ Finset.Icc 1 N,
      let p := Y.getD (k - 1) (0, 0)
      (p.1 : ℝ) ≤ a ((nSteps : ℝ) * (h : ℝ)) k ∧ a ((nSteps : ℝ) * (h : ℝ)) k ≤ (p.2 : ℝ)) ∧
    (∀ k, N < k → (k : ℝ) ^ s * |a ((nSteps : ℝ) * (h : ℝ)) k| < (C : ℝ)) := by
  unfold burgersIntCheck at hcheck
  split_ifs at hcheck with hcond
  · simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_or, not_not] at hcond
    obtain ⟨⟨⟨⟨⟨hνq, hhq⟩, hN⟩, hs⟩, hCq⟩, hS⟩ := hcond
    have hν : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast hνq
    have hh : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hhq
    have hC : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hCq
    cases hmk : mkBurgersIntPrecomp scale ν h C N s with
    | none => simp [hmk] at hcheck
    | some P =>
      simp only [hmk] at hcheck
      cases hrun : burgersRunLoopI scale P N nSteps (X0.map fun p => iiOfRatInterval scale p.1 p.2) with
      | none => simp [hrun] at hcheck
      | some Xend =>
        simp only [hrun] at hcheck
        have hXinit : ∀ k ∈ Finset.Icc 1 N,
            MemI scale (a 0 k) (getMI (X0.map fun p => iiOfRatInterval scale p.1 p.2) k) := by
          intro k hk
          have hbounds := hinit_fin k hk
          by_cases hlt : k - 1 < X0.length
          · have hget : getMI (X0.map fun p => iiOfRatInterval scale p.1 p.2) k =
                iiOfRatInterval scale (X0.getD (k - 1) (0, 0)).1 (X0.getD (k - 1) (0, 0)).2 := by
              unfold getMI; simp [List.getD_eq_getElem?_getD, hlt]
            rw [hget]; exact memI_ofRatInterval hS hbounds.1 hbounds.2
          · have hget1 : X0.getD (k - 1) (0, 0) = (0, 0) := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : X0.length ≤ k - 1)]
            have hget2 : getMI (X0.map fun p => iiOfRatInterval scale p.1 p.2) k = iiZero := by
              unfold getMI; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : X0.length ≤ k - 1)]
            rw [hget1] at hbounds; rw [hget2]
            have ha0 : a 0 k = 0 := by norm_num at hbounds; linarith
            rw [ha0]; exact memI_zero
        have hP := mkBurgersIntPrecomp_valid hS hνq hhq hN hs hmk
        have hsol' : IsBurgersSol (ν : ℝ) a 0 (0 + (nSteps : ℝ) * (h : ℝ)) := by simpa using hsol
        have hreg' : TailRegular (fun k : ℕ => ((max k 1 : ℕ) : ℝ) ^ s) a 0 (0 + (nSteps : ℝ) * (h : ℝ)) := by
          simpa using hreg
        have hres := burgersRunLoopI_sound hS hν hh hN hs hC hP nSteps 0 _ Xend hsol' hreg' hXinit hinit_tail hrun
        simp only [zero_add] at hres
        refine ⟨fun k hk => ?_, hres.2⟩
        have hk' := Finset.mem_Icc.1 hk
        have hsub := List.all_eq_true.1 hcheck (k - 1) (by rw [List.mem_range]; omega)
        rw [show 1 + (k - 1) = k by omega] at hsub
        simp only [Bool.and_eq_true] at hsub
        exact ⟨leI_sound hS hsub.1 (memI_ofRat hS _) (hres.1 k hk),
               leI_sound hS hsub.2 (hres.1 k hk) (memI_ofRat hS _)⟩

end RealFP


namespace RealFP.PDE

/-- Check that every mode `1 .. N` of `A` is a subset of the corresponding mode of `B`. -/
@[inline] def allSubsetI (N : ℕ) (A B : List II) : Bool :=
  (List.range N).all fun r => subsetI (getMI A (1 + r)) (getMI B (1 + r))

/-- Verify a precomputed step certificate `[(B_0, X_1), (B_1, X_2), ...]` with zero thunk chaining:
each step checks `burgersVerifyStepI` on the literal box `X` and tube `B`, verifies `Xnext ⊆ X'`,
and advances to the literal `X'`. -/
def burgersCertLoop (S : ℕ) (P : BurgersIntPrecomp) (N : ℕ) :
    List II → List (List II × List II) → Option (List II)
  | X, [] => some X
  | X, (B, X') :: rest =>
    match burgersVerifyStepI S P N X B with
    | none => none
    | some Xnext =>
      if allSubsetI N Xnext X' then burgersCertLoop S P N X' rest else none

/-- Certificate-driven scaled-integer Burgers checker for `decide +kernel`.
Verifies `P` once via `mkBurgersIntPrecomp` and checks each literal step box independently. -/
def burgersCertCheck (ν h : ℚ) (N s : ℕ) (C : ℚ) (scale : ℕ)
    (X0 Y : List (ℚ × ℚ)) (cert : BurgersIntPrecomp × List (List II × List II)) : Bool :=
  if !(0 < ν) || !(0 < h) || !(1 ≤ N) || !(2 ≤ s) || !(0 < C) || !(0 < scale) then false
  else
    let P := cert.1
    if !(mkBurgersIntPrecomp scale ν h C N s == some P) then false
    else
      let Xinit := X0.map fun p => iiOfRatInterval scale p.1 p.2
      match burgersCertLoop scale P N Xinit cert.2 with
      | none => false
      | some Xend =>
        (List.range N).all fun r =>
          let xk := getMI Xend (1 + r)
          let yk := Y.getD r (0, 0)
          leI (iiOfRat scale yk.1) xk && leI xk (iiOfRat scale yk.2)

/-- Untrusted certificate generator: runs `mkBurgersIntPrecomp` and `burgersFindTubeI` /
`burgersVerifyStepI` to build `(P, steps)` for `burgersCertCheck`. -/
def burgersCertSearch (ν h : ℚ) (N s : ℕ) (C : ℚ) (nSteps scale : ℕ)
    (X0 : List (ℚ × ℚ)) : BurgersIntPrecomp × List (List II × List II) :=
  let emptyP : BurgersIntPrecomp :=
    { E := [], P1 := [], P2 := [], Etube := [], P1tube := [],
      lamI := [], halfI := [], quarterI := [], invPow := [], tailRad2 := [],
      tailL1 := iiZero, powHalf := [], wLowFac := [],
      invTwo := iiZero, invN1 := iiZero, twoPowS := iiZero, nuC := iiZero, CI := iiZero }
  match mkBurgersIntPrecomp scale ν h C N s with
  | none => (emptyP, [])
  | some P =>
    let Xinit := X0.map fun p => iiOfRatInterval scale p.1 p.2
    let rec go : ℕ → List II → List (List II × List II)
      | 0, _ => []
      | n + 1, X =>
        let B := burgersFindTubeI scale P N X
        match burgersVerifyStepI scale P N X B with
        | none => []
        | some X' => (B, X') :: go n X'
    (P, go nSteps Xinit)

theorem burgersCertLoop_sound {S N s : ℕ} {ν h C : ℝ} {P : BurgersIntPrecomp} {a : ℝ → ℕ → ℝ}
    (hS : 0 < S) (hν : 0 < ν) (hh : 0 < h) (hN : 1 ≤ N) (hs : 2 ≤ s) (hC : 0 < C)
    (hP : BurgersIntPrecompValid S ν h C N s P) :
    ∀ (steps : List (List II × List II)) (t0 : ℝ) (X Xend : List II),
      IsBurgersSol ν a t0 (t0 + (steps.length : ℝ) * h) →
      TailRegular (fun k : ℕ => ((max k 1 : ℕ) : ℝ) ^ s) a t0 (t0 + (steps.length : ℝ) * h) →
      (∀ k ∈ Finset.Icc 1 N, MemI S (a t0 k) (getMI X k)) →
      (∀ k, N < k → (k : ℝ) ^ s * |a t0 k| < C) →
      burgersCertLoop S P N X steps = some Xend →
      (∀ k ∈ Finset.Icc 1 N, MemI S (a (t0 + (steps.length : ℝ) * h) k) (getMI Xend k)) ∧
      (∀ k, N < k → (k : ℝ) ^ s * |a (t0 + (steps.length : ℝ) * h) k| < C)
  | [], t0, X, Xend, _, _, hX, htail, hrun => by
      simp only [burgersCertLoop, Option.some.injEq] at hrun
      subst hrun; exact ⟨by simpa using hX, by simpa using htail⟩
  | (B, X') :: rest, t0, X, Xend, hsol, hreg, hX, htail, hrun => by
      simp only [burgersCertLoop] at hrun
      cases hst : burgersVerifyStepI S P N X B with
      | none => simp [hst] at hrun
      | some Xnext =>
        simp only [hst] at hrun
        split_ifs at hrun with hsub
        have hlen : (((B, X') :: rest).length : ℝ) = (rest.length : ℝ) + 1 := by simp
        have ht1 : t0 + h ≤ t0 + (((B, X') :: rest).length : ℝ) * h := by rw [hlen]; nlinarith
        have hstep := burgersVerifyStepI_sound hS hν hh hN hs hC hP
          (isBurgersSol_mono' hsol le_rfl ht1) (tailRegular_mono' hreg le_rfl ht1)
          hX htail hst
        have hX' : ∀ k ∈ Finset.Icc 1 N, MemI S (a (t0 + h) k) (getMI X' k) := by
          intro k hk
          have hk' := Finset.mem_Icc.1 hk
          have hs_k := List.all_eq_true.1 hsub (k - 1) (by rw [List.mem_range]; omega)
          rw [show 1 + (k - 1) = k by omega] at hs_k
          exact subsetI_sound hS hs_k (hstep.1 k hk)
        have hsum_eq : t0 + (((B, X') :: rest).length : ℝ) * h = (t0 + h) + (rest.length : ℝ) * h := by
          rw [hlen]; ring
        rw [hsum_eq] at hsol hreg ⊢
        exact burgersCertLoop_sound hS hν hh hN hs hC hP rest (t0 + h) X' Xend
          (isBurgersSol_mono' hsol (by linarith) le_rfl)
          (tailRegular_mono' hreg (by linarith) le_rfl)
          hX' hstep.2 hrun

end RealFP.PDE

namespace RealFP

open RealFP.PDE

/-- **Certificate-driven fast soundness theorem for the 1D viscous Burgers infinite Fourier system.**
Proves the exact same full infinite-dimensional conclusion as `burgers_sound` and `burgersInt_sound`,
checking a precomputed step certificate `cert` with zero thunk chaining inside `decide +kernel`. -/
theorem burgersCert_sound {ν h C : ℚ} {N s scale : ℕ} {X0 Y : List (ℚ × ℚ)}
    {cert : BurgersIntPrecomp × List (List II × List II)}
    {a : ℝ → ℕ → ℝ}
    (hsol : IsBurgersSol (ν : ℝ) a 0 ((cert.2.length : ℝ) * (h : ℝ)))
    (hreg : TailRegular (fun k : ℕ => ((max k 1 : ℕ) : ℝ) ^ s) a 0 ((cert.2.length : ℝ) * (h : ℝ)))
    (hinit_fin : ∀ k ∈ Finset.Icc 1 N,
      let p := X0.getD (k - 1) (0, 0)
      (p.1 : ℝ) ≤ a 0 k ∧ a 0 k ≤ (p.2 : ℝ))
    (hinit_tail : ∀ k, N < k → (k : ℝ) ^ s * |a 0 k| < (C : ℝ))
    (hcheck : burgersCertCheck ν h N s C scale X0 Y cert = true) :
    (∀ k ∈ Finset.Icc 1 N,
      let p := Y.getD (k - 1) (0, 0)
      (p.1 : ℝ) ≤ a ((cert.2.length : ℝ) * (h : ℝ)) k ∧ a ((cert.2.length : ℝ) * (h : ℝ)) k ≤ (p.2 : ℝ)) ∧
    (∀ k, N < k → (k : ℝ) ^ s * |a ((cert.2.length : ℝ) * (h : ℝ)) k| < (C : ℝ)) := by
  unfold burgersCertCheck at hcheck
  dsimp only at hcheck
  split_ifs at hcheck with hcond hmk_ne
  have hcond' : 0 < ν ∧ 0 < h ∧ 1 ≤ N ∧ 2 ≤ s ∧ 0 < C ∧ 0 < scale := by
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_or, not_not] at hcond
    exact ⟨hcond.1.1.1.1.1, hcond.1.1.1.1.2, hcond.1.1.1.2, hcond.1.1.2, hcond.1.2, hcond.2⟩
  obtain ⟨hνq, hhq, hN, hs, hCq, hS⟩ := hcond'
  have hmk : mkBurgersIntPrecomp scale ν h C N s = some cert.1 := by
    have h1 : (mkBurgersIntPrecomp scale ν h C N s == some cert.1) = true := by
      simpa using hmk_ne
    exact eq_of_beq h1
  have hν : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast hνq
  have hh : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hhq
  have hC : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hCq
  cases hrun : burgersCertLoop scale cert.1 N (X0.map fun p => iiOfRatInterval scale p.1 p.2) cert.2 with
  | none => simp [hrun] at hcheck
  | some Xend =>
    simp only [hrun] at hcheck
    have hXinit : ∀ k ∈ Finset.Icc 1 N,
        MemI scale (a 0 k) (getMI (X0.map fun p => iiOfRatInterval scale p.1 p.2) k) := by
      intro k hk
      have hbounds := hinit_fin k hk
      by_cases hlt : k - 1 < X0.length
      · have hget : getMI (X0.map fun p => iiOfRatInterval scale p.1 p.2) k =
            iiOfRatInterval scale (X0.getD (k - 1) (0, 0)).1 (X0.getD (k - 1) (0, 0)).2 := by
          unfold getMI; simp [List.getD_eq_getElem?_getD, hlt]
        rw [hget]; exact memI_ofRatInterval hS hbounds.1 hbounds.2
      · have hget1 : X0.getD (k - 1) (0, 0) = (0, 0) := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : X0.length ≤ k - 1)]
        have hget2 : getMI (X0.map fun p => iiOfRatInterval scale p.1 p.2) k = iiZero := by
          unfold getMI; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : X0.length ≤ k - 1)]
        rw [hget1] at hbounds; rw [hget2]
        have ha0 : a 0 k = 0 := by norm_num at hbounds; linarith
        rw [ha0]; exact memI_zero
    have hP := mkBurgersIntPrecomp_valid hS hνq hhq hN hs hmk
    have hsol' : IsBurgersSol (ν : ℝ) a 0 (0 + (cert.2.length : ℝ) * (h : ℝ)) := by simpa using hsol
    have hreg' : TailRegular (fun k : ℕ => ((max k 1 : ℕ) : ℝ) ^ s) a 0 (0 + (cert.2.length : ℝ) * (h : ℝ)) := by
      simpa using hreg
    have hres := burgersCertLoop_sound hS hν hh hN hs hC hP cert.2 0 _ Xend hsol' hreg' hXinit hinit_tail hrun
    simp only [zero_add] at hres
    refine ⟨fun k hk => ?_, hres.2⟩
    have hk' := Finset.mem_Icc.1 hk
    have hsub := List.all_eq_true.1 hcheck (k - 1) (by rw [List.mem_range]; omega)
    rw [show 1 + (k - 1) = k by omega] at hsub
    simp only [Bool.and_eq_true] at hsub
    exact ⟨leI_sound hS hsub.1 (memI_ofRat hS _) (hres.1 k hk),
           leI_sound hS hsub.2 (hres.1 k hk) (memI_ofRat hS _)⟩

end RealFP
