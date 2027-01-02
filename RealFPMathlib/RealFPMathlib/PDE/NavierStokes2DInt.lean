/-
Copyright (c) 2027 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Fast scaled-integer (`II`) verified time-evolution checker for the full infinite-dimensional
2D Navier-Stokes vorticity system on T² = [0, 2π]² in the odd-odd sine-sine subspace:
  ω_t + (u · ∇)ω = ν Δω,   -Δψ = ω,   u = (ψ_y, -ψ_x),
  ω(x, y, t) = ∑_{m,n ≥ 1} w_{m,n}(t) sin(m x) sin(n y).

Uses `KI.exp` once at startup to certify the M² Duhamel factors (E_{m,n}, P1_{m,n}, P2_{m,n})
into scaled integers `II`, then runs the entire 2nd-order Duhamel + Zgliczyński tail-isolation
trajectory in GMP integer arithmetic.

Main theorems: `RealFP.ns2dInt_sound` and `RealFP.ns2dCert_sound` for the **full infinite**
2D Fourier vorticity system, proved with only the three standard Lean axioms.
-/
import RealFPMathlib.PDE.NavierStokes2D

open Interval64 Interval64.Spec Interval64.KF
open Set BigOperators

noncomputable section

namespace RealFP.PDE

/-- Exact integer scaling of a scaled-integer interval `c * X`. -/
@[inline] def iiScaleInt (c : Int) (x : II) : II :=
  if 0 ≤ c then ⟨c * x.lo, c * x.hi⟩ else ⟨c * x.hi, c * x.lo⟩

lemma memI_scaleInt {S : ℕ} {c : Int} {x : ℝ} {X : II} (hx : MemI S x X) :
    MemI S ((c : ℝ) * x) (iiScaleInt c X) := by
  unfold iiScaleInt MemI at *
  split_ifs with hc
  · have hcr : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    simp only [Int.cast_mul, mul_div_assoc]
    exact ⟨mul_le_mul_of_nonneg_left hx.1 hcr, mul_le_mul_of_nonneg_left hx.2 hcr⟩
  · have hcr : (c : ℝ) ≤ 0 := by exact_mod_cast (by omega : c ≤ 0)
    simp only [Int.cast_mul, mul_div_assoc]
    exact ⟨mul_le_mul_of_nonpos_left hx.2 hcr, mul_le_mul_of_nonpos_left hx.1 hcr⟩

/-- Flat 0-based index for mode `(m, n) ∈ {1..M}²`. -/
@[inline] def nsIdx (M m n : ℕ) : ℕ := (m - 1) * M + (n - 1)

theorem nsIdx_lt {M m n : ℕ} (hm1 : 1 ≤ m) (hmM : m ≤ M) (hn1 : 1 ≤ n) (hnM : n ≤ M) :
    nsIdx M m n < M * M := by
  unfold nsIdx
  calc (m - 1) * M + (n - 1) < (m - 1) * M + M := by omega
    _ = m * M := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hm1]
    _ ≤ M * M := Nat.mul_le_mul_right M hmM

/-- Lookup mode `(m, n)` in a flat list of `M * M` intervals. -/
@[inline] def getNS (M : ℕ) (L : List II) (m n : ℕ) : II :=
  L.getD (nsIdx M m n) iiZero

/-- Odd-odd extension lookup on `[-M, M]²`. -/
@[inline] def getNSTilde (M : ℕ) (X : List II) (p1 p2 : ℤ) : II :=
  if p1 == 0 || p2 == 0 then iiZero
  else
    let v := getNS M X p1.natAbs p2.natAbs
    if (decide (0 < p1)) == (decide (0 < p2)) then v else iiNeg v

lemma memI_getNSTilde {S M : ℕ} {w : ℕ × ℕ → ℝ} {X : List II}
    (hX : ∀ k ∈ nsFinModes M, MemI S (w k) (getNS M X k.1 k.2))
    {p : ℤ × ℤ} (hp : infNormZ p ≤ M) :
    MemI S (oddExt w p) (getNSTilde M X p.1 p.2) := by
  unfold getNSTilde
  by_cases hz : p.1 = 0 ∨ p.2 = 0
  · have hcond : (p.1 == 0 || p.2 == 0) = true := by rcases hz with h | h <;> simp [h]
    simp only [hcond, ↓reduceIte]
    rcases hz with h | h <;> simp [oddExt, sgnZ, h, memI_zero]
  · have hcond : (p.1 == 0 || p.2 == 0) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; tauto
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    have hmem : (p.1.natAbs, p.2.natAbs) ∈ nsFinModes M := by
      simp only [nsFinModes, Finset.mem_product, Finset.mem_Icc]
      unfold infNormZ at hp; omega
    have hv := hX (p.1.natAbs, p.2.natAbs) hmem
    unfold oddExt sgnZ
    have hp1 : p.1 ≠ 0 := by tauto
    have hp2 : p.2 ≠ 0 := by tauto
    rcases lt_or_gt_of_ne hp1 with h1 | h1 <;> rcases lt_or_gt_of_ne hp2 with h2 | h2
    · have h1' : ¬(0 < p.1) := by omega
      have h2' : ¬(0 < p.2) := by omega
      simp [h1, h2, h1', h2', hv]
    · have h1' : ¬(0 < p.1) := by omega
      have h2' : ¬(p.2 < 0) := by omega
      simpa [h1, h2, h1', h2'] using memI_neg hv
    · have h1' : ¬(p.1 < 0) := by omega
      have h2' : ¬(0 < p.2) := by omega
      simpa [h1, h2, h1', h2'] using memI_neg hv
    · have h1' : ¬(p.1 < 0) := by omega
      have h2' : ¬(p.2 < 0) := by omega
      simp [h1, h2, h1', h2', hv]

/-- Flat list of all `M * M` mode pairs `(m, n) ∈ {1..M}²`. -/
def nsModesList (M : ℕ) : List (ℕ × ℕ) :=
  (List.range M).flatMap fun im => (List.range M).map fun in_ => (im + 1, in_ + 1)

/-- Signed nonzero integers `-M .. -1, 1 .. M`. -/
def nsSignedNZ (M : ℕ) : List ℤ :=
  ((List.range M).map fun r => -((r + 1 : ℕ) : ℤ)) ++
  ((List.range M).map fun r => ((r + 1 : ℕ) : ℤ))

/-- Helper: 1-mode Duhamel factors `(E, P1, P2)` in `KI` for eigenvalue `lamK = ν * (m² + n²)`. -/
def mkDuhamel1 (lamK hK : KI) : KI × KI × KI :=
  let lh := KI.mul lamK hK
  let e := KI.exp (KI.neg lh)
  let p1 := KI.div (KI.sub KI.one e) lamK
  let p2 := KI.div (KI.add (KI.sub lh KI.one) e) (KI.mul lamK lamK)
  (e, p1, p2)

lemma mkDuhamel1_valid {lam h : ℝ} {lamK hK : KI}
    (hlam : 0 < lam) (hlamK : MemK lam lamK) (hhK : MemK h hK) :
    let d := mkDuhamel1 lamK hK
    MemK (Real.exp (-lam * h)) d.1 ∧
    MemK ((1 - Real.exp (-lam * h)) / lam) d.2.1 ∧
    MemK ((lam * h - 1 + Real.exp (-lam * h)) / lam ^ 2) d.2.2 := by
  dsimp only [mkDuhamel1]
  have hlh : MemK (lam * h) (KI.mul lamK hK) := memK_mul hlamK hhK
  have he : MemK (Real.exp (-lam * h)) (KI.exp (KI.neg (KI.mul lamK hK))) := by
    have : -lam * h = -(lam * h) := by ring
    rw [this]; exact memK_exp (memK_neg hlh)
  have hp1 : MemK ((1 - Real.exp (-lam * h)) / lam) (KI.div (KI.sub KI.one (KI.exp (KI.neg (KI.mul lamK hK)))) lamK) :=
    memK_div (memK_sub memK_one he) hlamK hlam.ne'
  have hp2 : MemK ((lam * h - 1 + Real.exp (-lam * h)) / lam ^ 2)
      (KI.div (KI.add (KI.sub (KI.mul lamK hK) KI.one) (KI.exp (KI.neg (KI.mul lamK hK)))) (KI.mul lamK lamK)) := by
    have hsq : lam ^ 2 = lam * lam := sq lam
    rw [hsq]
    exact memK_div (memK_add (memK_sub hlh memK_one) he) (memK_mul hlamK hlamK) (mul_ne_zero hlam.ne' hlam.ne')
  exact ⟨he, hp1, hp2⟩

/-- Precomputed scaled-integer constants for 2D Navier-Stokes vorticity on `{1..M}²`. -/
structure NS2DPrecomp where
  E : List II
  P1 : List II
  P2 : List II
  Etube : List II
  P1tube : List II
  lamI : List II          -- ν * (m² + n²)
  invFourSq : List II     -- 1 / (4 * (m² + n²))
  invInf : List II        -- 1 / max(m, n)
  powInf : List II        -- (max(m, n))^s
  l1DivL2 : List II       -- (m + n) / (m² + n²)
  wLowFac : List II       -- ((m + n)/(m² + n²)) * ((M + 1)/(M + 1 - max(m, n)))^s if max < Mhalf else 0
  tailRadFac : List II    -- ((m + n) / 4) * (C / (M + 1)^s)
  tailL1 : II             -- 8 * C / ((s - 2) * M^(s - 2))
  invM1 : II              -- 1 / (M + 1)
  invM1Sq : II            -- 1 / (M + 1)^2
  twoDivM1 : II           -- 2 / (M + 1)
  twoPowS : II            -- 2^s
  invFour : II            -- 1 / 4
  fourI : II              -- 4
  nuC : II                -- ν * C
  CI : II                 -- C
  deriving DecidableEq

/-- Build `NS2DPrecomp` and check that the `KI` Duhamel factors embed into `II`. -/
def mkNS2DPrecomp (S : ℕ) (ν h C : ℚ) (M s : ℕ) : Option NS2DPrecomp :=
  let modes := nsModesList M
  let Mhalf := (M + 2) / 2
  let hK := KI.ofRat h
  let dcs := modes.map fun k =>
    let lamK := KI.ofRat (ν * ((k.1 * k.1 + k.2 * k.2 : ℕ) : ℚ))
    mkDuhamel1 lamK hK
  let EK := dcs.map fun d => d.1
  let P1K := dcs.map fun d => d.2.1
  let P2K := dcs.map fun d => d.2.2
  let E := EK.map (kiToII S)
  let P1 := P1K.map (kiToII S)
  let P2 := P2K.map (kiToII S)
  let okE := (List.range (M * M)).all fun r => kiSubsetII S (EK.getD r (KI.ofRat 0)) (E.getD r iiZero)
  let okP1 := (List.range (M * M)).all fun r => kiSubsetII S (P1K.getD r (KI.ofRat 0)) (P1.getD r iiZero)
  let okP2 := (List.range (M * M)).all fun r => kiSubsetII S (P2K.getD r (KI.ofRat 0)) (P2.getD r iiZero)
  if !okE || !okP1 || !okP2 then none
  else
    let Etube := E.map fun e => iiHull e (iiOne S)
    let P1tube := P1.map fun p => iiHull iiZero p
    let lamI := modes.map fun k => iiOfRat S (ν * ((k.1 * k.1 + k.2 * k.2 : ℕ) : ℚ))
    let invFourSq := modes.map fun k => iiOfRat S (1 / ((4 * (k.1 * k.1 + k.2 * k.2) : ℕ) : ℚ))
    let invInf := modes.map fun k => iiOfRat S (1 / ((max k.1 k.2 : ℕ) : ℚ))
    let powInf := modes.map fun k => iiOfRat S (((max k.1 k.2 : ℕ) : ℚ) ^ s)
    let l1DivL2 := modes.map fun k => iiOfRat S (((k.1 + k.2 : ℕ) : ℚ) / ((k.1 * k.1 + k.2 * k.2 : ℕ) : ℚ))
    let wLowFac := modes.map fun k =>
      if max k.1 k.2 < Mhalf then
        iiOfRat S ((((k.1 + k.2 : ℕ) : ℚ) / ((k.1 * k.1 + k.2 * k.2 : ℕ) : ℚ)) *
          ((((M + 1 : ℕ) : ℚ) / ((M + 1 - max k.1 k.2 : ℕ) : ℚ)) ^ s))
      else iiZero
    let tailRadFac := modes.map fun k =>
      iiOfRat S ((((k.1 + k.2 : ℕ) : ℚ) / 4) * (C / (((M + 1 : ℕ) : ℚ) ^ s)))
    let tailL1 := iiOfRat S ((8 * C) / (((s - 2 : ℕ) : ℚ) * ((M : ℚ) ^ (s - 2))))
    let invM1 := iiOfRat S (1 / ((M + 1 : ℕ) : ℚ))
    let invM1Sq := iiOfRat S (1 / (((M + 1 : ℕ) : ℚ) ^ 2))
    let twoDivM1 := iiOfRat S (2 / ((M + 1 : ℕ) : ℚ))
    let twoPowS := iiOfRat S (((2 ^ s : ℕ) : ℚ))
    let invFour := iiOfRat S (1 / 4)
    let fourI := iiOfRat S 4
    let nuC := iiOfRat S (ν * C)
    let CI := iiOfRat S C
    some { E, P1, P2, Etube, P1tube, lamI, invFourSq, invInf, powInf, l1DivL2, wLowFac,
           tailRadFac, tailL1, invM1, invM1Sq, twoDivM1, twoPowS, invFour, fourI, nuC, CI }

/-- Helper lemma: `(nsModesList M).getD (nsIdx M m n) (0, 0) = (m, n)` for `1 ≤ m, n ≤ M`. -/
lemma getD_nsModesList {M m n : ℕ} (hm1 : 1 ≤ m) (hmM : m ≤ M) (hn1 : 1 ≤ n) (hnM : n ≤ M) :
    (nsModesList M).getD (nsIdx M m n) (0, 0) = (m, n) := by
  have hlen_inner : ∀ im : ℕ, ((List.range M).map fun in_ => (im + 1, in_ + 1)).length = M := by
    intro _; simp
  have hidx_lt : nsIdx M m n < (nsModesList M).length := by
    unfold nsModesList
    rw [List.length_flatMap, List.map_congr_left (fun im _ => hlen_inner im)]
    simp only [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
    exact nsIdx_lt hm1 hmM hn1 hnM
  rw [List.getD_eq_getElem _ _ hidx_lt]
  have hflat : ∀ (k : ℕ) (f : ℕ → List (ℕ × ℕ)) (L : ℕ)
      (hflen : ∀ i < k, (f i).length = L) (a b : ℕ) (ha : a < k) (hb : b < L),
        ((List.range k).flatMap f)[a * L + b]'(by
          rw [List.length_flatMap]
          have hsum : ((List.range k).map fun i => (f i).length).sum = k * L := by
            have : (List.range k).map (fun i => (f i).length) = List.replicate k L := by
              apply List.ext_getElem (by simp)
              intro i hi1 _; simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
              exact hflen i (by simpa using hi1)
            rw [this, List.sum_replicate, smul_eq_mul]
          rw [hsum]
          calc a * L + b < a * L + L := by omega
            _ = (a + 1) * L := by rw [Nat.succ_mul]
            _ ≤ k * L := Nat.mul_le_mul_right L ha) = (f a)[b]'(by rw [hflen a ha]; exact hb) := by
    intro k
    induction k with
    | zero => intro _ _ _ _ _ ha; omega
    | succ k ih =>
      intro f L hlen a b ha hb
      simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hleft_len : ((List.range k).flatMap f).length = k * L := by
        rw [List.length_flatMap]
        have : (List.range k).map (fun i => (f i).length) = List.replicate k L := by
          apply List.ext_getElem (by simp)
          intro i hi1 _; simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
          exact hlen i (by simp at hi1; omega)
        rw [this, List.sum_replicate, smul_eq_mul]
      by_cases hlt : a < k
      · have hpos : a * L + b < ((List.range k).flatMap f).length := by rw [hleft_len]; nlinarith
        rw [List.getElem_append_left hpos]
        exact ih f L (fun i hi => hlen i (by omega)) a b hlt hb
      · have ha_eq : a = k := by omega
        subst ha_eq
        have hge : ((List.range a).flatMap f).length ≤ a * L + b := by rw [hleft_len]; omega
        rw [List.getElem_append_right hge]
        simp [hleft_len]
  have hres := hflat M (fun im => (List.range M).map fun in_ => (im + 1, in_ + 1)) M
    (fun _ _ => by simp) (m - 1) (n - 1) (by omega) (by omega)
  simpa [nsModesList, nsIdx, Nat.sub_add_cancel hm1, Nat.sub_add_cancel hn1] using hres

lemma length_nsModesList (M : ℕ) : (nsModesList M).length = M * M := by
  unfold nsModesList
  rw [List.length_flatMap]
  have : (List.range M).map (fun im => ((List.range M).map fun in_ => (im + 1, in_ + 1)).length) =
      List.replicate M M := by
    apply List.ext_getElem (by simp)
    intro i _ _; simp
  rw [this, List.sum_replicate, smul_eq_mul]

lemma getNS_map_modes (M : ℕ) (f : ℕ × ℕ → II) {m n : ℕ}
    (hm1 : 1 ≤ m) (hmM : m ≤ M) (hn1 : 1 ≤ n) (hnM : n ≤ M) :
    getNS M ((nsModesList M).map f) m n = f (m, n) := by
  unfold getNS
  have hlt : nsIdx M m n < (nsModesList M).length := by
    rw [length_nsModesList]; exact nsIdx_lt hm1 hmM hn1 hnM
  rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map]
  have h1 := getD_nsModesList hm1 hmM hn1 hnM
  rw [List.getD_eq_getElem _ _ hlt] at h1
  rw [h1]

/-- Validity predicate for `NS2DPrecomp`. -/
def NS2DPrecompValid (S : ℕ) (ν h C : ℝ) (M s : ℕ) (P : NS2DPrecomp) : Prop :=
  let Mhalf := (M + 2) / 2
  (∀ k ∈ nsFinModes M,
    let lam := ν * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)
    MemI S (Real.exp (-lam * h)) (getNS M P.E k.1 k.2) ∧
    MemI S ((1 - Real.exp (-lam * h)) / lam) (getNS M P.P1 k.1 k.2) ∧
    MemI S ((lam * h - 1 + Real.exp (-lam * h)) / lam ^ 2) (getNS M P.P2 k.1 k.2) ∧
    (∀ σ ∈ Icc 0 h, MemI S (Real.exp (-lam * σ)) (getNS M P.Etube k.1 k.2)) ∧
    (∀ σ ∈ Icc 0 h, MemI S ((1 - Real.exp (-lam * σ)) / lam) (getNS M P.P1tube k.1 k.2))) ∧
  (∀ k ∈ nsFinModes M, MemI S (ν * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)) (getNS M P.lamI k.1 k.2)) ∧
  (∀ k ∈ nsFinModes M, MemI S ((1 : ℝ) / ((4 * (k.1 * k.1 + k.2 * k.2) : ℕ) : ℝ)) (getNS M P.invFourSq k.1 k.2)) ∧
  (∀ k ∈ nsFinModes M, MemI S ((1 : ℝ) / (infNormN k : ℝ)) (getNS M P.invInf k.1 k.2)) ∧
  (∀ k ∈ nsFinModes M, MemI S ((infNormN k : ℝ) ^ s) (getNS M P.powInf k.1 k.2)) ∧
  (∀ k ∈ nsFinModes M, MemI S (((k.1 + k.2 : ℕ) : ℝ) / ((k.1 ^ 2 + k.2 ^ 2 : ℕ) : ℝ)) (getNS M P.l1DivL2 k.1 k.2)) ∧
  (∀ k ∈ nsFinModes M,
    MemI S (if infNormN k < Mhalf then
      (((k.1 + k.2 : ℕ) : ℝ) / ((k.1 ^ 2 + k.2 ^ 2 : ℕ) : ℝ)) *
        ((((M + 1 : ℕ) : ℝ) / ((M + 1 - infNormN k : ℕ) : ℝ)) ^ s)
      else 0) (getNS M P.wLowFac k.1 k.2)) ∧
  (∀ k ∈ nsFinModes M,
    MemI S ((((k.1 + k.2 : ℕ) : ℝ) / 4) * (C / ((M + 1 : ℕ) : ℝ) ^ s)) (getNS M P.tailRadFac k.1 k.2)) ∧
  MemI S (8 * C / (((s - 2 : ℕ) : ℝ) * (M : ℝ) ^ (s - 2))) P.tailL1 ∧
  MemI S ((1 : ℝ) / ((M + 1 : ℕ) : ℝ)) P.invM1 ∧
  MemI S ((1 : ℝ) / (((M + 1 : ℕ) : ℝ) ^ 2)) P.invM1Sq ∧
  MemI S ((2 : ℝ) / ((M + 1 : ℕ) : ℝ)) P.twoDivM1 ∧
  MemI S ((2 ^ s : ℕ) : ℝ) P.twoPowS ∧
  MemI S ((1 : ℝ) / 4) P.invFour ∧
  MemI S 4 P.fourI ∧
  MemI S (ν * C) P.nuC ∧
  MemI S C P.CI

set_option maxHeartbeats 400000 in
theorem mkNS2DPrecomp_valid {S M s : ℕ} {ν h C : ℚ} {P : NS2DPrecomp}
    (hS : 0 < S) (hνq : 0 < ν) (hhq : 0 < h) (_hM : 1 ≤ M) (_hs : 3 ≤ s)
    (hmk : mkNS2DPrecomp S ν h C M s = some P) :
    NS2DPrecompValid S (ν : ℝ) (h : ℝ) (C : ℝ) M s P := by
  unfold mkNS2DPrecomp at hmk
  set modes := nsModesList M
  set Mhalf := (M + 2) / 2
  set dcs := modes.map fun k => mkDuhamel1 (KI.ofRat (ν * ((k.1 * k.1 + k.2 * k.2 : ℕ) : ℚ))) (KI.ofRat h)
  set EK := dcs.map fun d => d.1
  set P1K := dcs.map fun d => d.2.1
  set P2K := dcs.map fun d => d.2.2
  set E := EK.map (kiToII S)
  set P1 := P1K.map (kiToII S)
  set P2 := P2K.map (kiToII S)
  dsimp only at hmk
  split_ifs at hmk with hok
  injection hmk with hP
  subst hP
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hok
  have hokE := Bool.eq_true_of_not_eq_false hok.1.1
  have hokP1 := Bool.eq_true_of_not_eq_false hok.1.2
  have hokP2 := Bool.eq_true_of_not_eq_false hok.2
  have hν : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast hνq
  have hh : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hhq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    simp only [nsFinModes, Finset.mem_product, Finset.mem_Icc] at hk
    obtain ⟨⟨hm1, hmM⟩, ⟨hn1, hnM⟩⟩ := hk
    have hidx : nsIdx M k.1 k.2 < M * M := nsIdx_lt hm1 hmM hn1 hnM
    have hlen := length_nsModesList M
    have hget := getD_nsModesList hm1 hmM hn1 hnM
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hidx)] at hget
    set lam : ℝ := (ν : ℝ) * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)
    have hlam_pos : 0 < lam := by
      have : (0 : ℝ) < (k.1 : ℝ) := by exact_mod_cast (by omega : 0 < k.1)
      positivity
    have hlam_q : ((ν * ((k.1 * k.1 + k.2 * k.2 : ℕ) : ℚ) : ℚ) : ℝ) = lam := by push_cast; ring
    have hd := mkDuhamel1_valid hlam_pos (hlam_q ▸ memK_ofRat _) (memK_ofRat h)
    have hE_sub := List.all_eq_true.1 hokE (nsIdx M k.1 k.2) (by rw [List.mem_range]; exact hidx)
    have hP1_sub := List.all_eq_true.1 hokP1 (nsIdx M k.1 k.2) (by rw [List.mem_range]; exact hidx)
    have hP2_sub := List.all_eq_true.1 hokP2 (nsIdx M k.1 k.2) (by rw [List.mem_range]; exact hidx)
    have hE_eq : EK.getD (nsIdx M k.1 k.2) (KI.ofRat 0) =
        (mkDuhamel1 (KI.ofRat (ν * ↑(k.1 * k.1 + k.2 * k.2))) (KI.ofRat h)).1 := by
      rw [List.getD_eq_getElem _ _ (by simp [EK, dcs, modes, hlen, hidx])]
      simp [EK, dcs, modes, hget]
    have hP1_eq : P1K.getD (nsIdx M k.1 k.2) (KI.ofRat 0) =
        (mkDuhamel1 (KI.ofRat (ν * ↑(k.1 * k.1 + k.2 * k.2))) (KI.ofRat h)).2.1 := by
      rw [List.getD_eq_getElem _ _ (by simp [P1K, dcs, modes, hlen, hidx])]
      simp [P1K, dcs, modes, hget]
    have hP2_eq : P2K.getD (nsIdx M k.1 k.2) (KI.ofRat 0) =
        (mkDuhamel1 (KI.ofRat (ν * ↑(k.1 * k.1 + k.2 * k.2))) (KI.ofRat h)).2.2 := by
      rw [List.getD_eq_getElem _ _ (by simp [P2K, dcs, modes, hlen, hidx])]
      simp [P2K, dcs, modes, hget]
    rw [hE_eq] at hE_sub; rw [hP1_eq] at hP1_sub; rw [hP2_eq] at hP2_sub
    have hEm : MemI S (Real.exp (-lam * (h : ℝ))) (getNS M E k.1 k.2) := kiSubsetII_sound hS hE_sub hd.1
    have hP1m : MemI S ((1 - Real.exp (-lam * (h : ℝ))) / lam) (getNS M P1 k.1 k.2) := kiSubsetII_sound hS hP1_sub hd.2.1
    have hP2m : MemI S ((lam * (h : ℝ) - 1 + Real.exp (-lam * (h : ℝ))) / lam ^ 2) (getNS M P2 k.1 k.2) :=
      kiSubsetII_sound hS hP2_sub hd.2.2
    have hEt_eq : getNS M (E.map fun e => iiHull e (iiOne S)) k.1 k.2 =
        iiHull (getNS M E k.1 k.2) (iiOne S) := by
      unfold getNS
      rw [List.getD_eq_getElem _ _ (by simp [E, EK, dcs, modes, hlen, hidx]),
          List.getD_eq_getElem _ _ (by simp [E, EK, dcs, modes, hlen, hidx]), List.getElem_map]
    have hP1t_eq : getNS M (P1.map fun p => iiHull iiZero p) k.1 k.2 =
        iiHull iiZero (getNS M P1 k.1 k.2) := by
      unfold getNS
      rw [List.getD_eq_getElem _ _ (by simp [P1, P1K, dcs, modes, hlen, hidx]),
          List.getD_eq_getElem _ _ (by simp [P1, P1K, dcs, modes, hlen, hidx]), List.getElem_map]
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
  · intro k hk; simp only [nsFinModes, Finset.mem_product, Finset.mem_Icc] at hk
    rw [getNS_map_modes M _ hk.1.1 hk.1.2 hk.2.1 hk.2.2]
    have hq : ((ν * ((k.1 * k.1 + k.2 * k.2 : ℕ) : ℚ) : ℚ) : ℝ) = (ν : ℝ) * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := by
      push_cast; ring
    rw [← hq]; exact memI_ofRat hS _
  · intro k hk; simp only [nsFinModes, Finset.mem_product, Finset.mem_Icc] at hk
    rw [getNS_map_modes M _ hk.1.1 hk.1.2 hk.2.1 hk.2.2]
    simpa using memI_ofRat hS (1 / ((4 * (k.1 * k.1 + k.2 * k.2) : ℕ) : ℚ))
  · intro k hk; simp only [nsFinModes, Finset.mem_product, Finset.mem_Icc] at hk
    rw [getNS_map_modes M _ hk.1.1 hk.1.2 hk.2.1 hk.2.2]
    simpa [infNormN] using memI_ofRat hS (1 / ((max k.1 k.2 : ℕ) : ℚ))
  · intro k hk; simp only [nsFinModes, Finset.mem_product, Finset.mem_Icc] at hk
    rw [getNS_map_modes M _ hk.1.1 hk.1.2 hk.2.1 hk.2.2]
    simpa [infNormN] using memI_ofRat hS (((max k.1 k.2 : ℕ) : ℚ) ^ s)
  · intro k hk; simp only [nsFinModes, Finset.mem_product, Finset.mem_Icc] at hk
    rw [getNS_map_modes M _ hk.1.1 hk.1.2 hk.2.1 hk.2.2]
    have hq : ((((k.1 + k.2 : ℕ) : ℚ) / ((k.1 * k.1 + k.2 * k.2 : ℕ) : ℚ) : ℚ) : ℝ) =
        ((k.1 + k.2 : ℕ) : ℝ) / ((k.1 ^ 2 + k.2 ^ 2 : ℕ) : ℝ) := by push_cast; ring
    rw [← hq]; exact memI_ofRat hS _
  · intro k hk; simp only [nsFinModes, Finset.mem_product, Finset.mem_Icc] at hk
    rw [getNS_map_modes M _ hk.1.1 hk.1.2 hk.2.1 hk.2.2]
    unfold infNormN
    by_cases hlt : max k.1 k.2 < (M + 2) / 2
    · rw [if_pos hlt, if_pos hlt]
      have hq : ((((((k.1 + k.2 : ℕ) : ℚ) / ((k.1 * k.1 + k.2 * k.2 : ℕ) : ℚ)) *
          ((((M + 1 : ℕ) : ℚ) / ((M + 1 - max k.1 k.2 : ℕ) : ℚ)) ^ s)) : ℚ) : ℝ) =
          (((k.1 + k.2 : ℕ) : ℝ) / ((k.1 ^ 2 + k.2 ^ 2 : ℕ) : ℝ)) *
            ((((M + 1 : ℕ) : ℝ) / ((M + 1 - max k.1 k.2 : ℕ) : ℝ)) ^ s) := by push_cast; ring
      rw [← hq]; exact memI_ofRat hS _
    · rw [if_neg hlt, if_neg hlt]; exact memI_zero
  · intro k hk; simp only [nsFinModes, Finset.mem_product, Finset.mem_Icc] at hk
    rw [getNS_map_modes M _ hk.1.1 hk.1.2 hk.2.1 hk.2.2]
    have hq : ((((((k.1 + k.2 : ℕ) : ℚ) / 4) * (C / (((M + 1 : ℕ) : ℚ) ^ s))) : ℚ) : ℝ) =
        (((k.1 + k.2 : ℕ) : ℝ) / 4) * ((C : ℝ) / ((M + 1 : ℕ) : ℝ) ^ s) := by push_cast; ring
    rw [← hq]; exact memI_ofRat hS _
  · have hq : (((8 * C) / (((s - 2 : ℕ) : ℚ) * ((M : ℚ) ^ (s - 2))) : ℚ) : ℝ) =
        8 * (C : ℝ) / (((s - 2 : ℕ) : ℝ) * (M : ℝ) ^ (s - 2)) := by push_cast; ring
    rw [← hq]; exact memI_ofRat hS _
  · have hq : ((1 / ((M + 1 : ℕ) : ℚ) : ℚ) : ℝ) = (1 : ℝ) / ((M + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [← hq]; exact memI_ofRat hS _
  · have hq : ((1 / (((M + 1 : ℕ) : ℚ) ^ 2) : ℚ) : ℝ) = (1 : ℝ) / (((M + 1 : ℕ) : ℝ) ^ 2) := by push_cast; ring
    rw [← hq]; exact memI_ofRat hS _
  · have hq : ((2 / ((M + 1 : ℕ) : ℚ) : ℚ) : ℝ) = (2 : ℝ) / ((M + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [← hq]; exact memI_ofRat hS _
  · have hq : ((((2 ^ s : ℕ) : ℚ) : ℚ) : ℝ) = ((2 ^ s : ℕ) : ℝ) := by push_cast; ring
    rw [← hq]; exact memI_ofRat hS _
  · have hq : ((1 / 4 : ℚ) : ℝ) = (1 : ℝ) / 4 := by push_cast; ring
    rw [← hq]; exact memI_ofRat hS _
  · have hq : ((4 : ℚ) : ℝ) = (4 : ℝ) := by push_cast; ring
    rw [← hq]; exact memI_ofRat hS _
  · have hq : ((ν * C : ℚ) : ℝ) = (ν : ℝ) * (C : ℝ) := by push_cast; ring
    rw [← hq]; exact memI_ofRat hS _
  · exact memI_ofRat hS C

/-! ### Executable scaled-integer 2D Navier-Stokes checker -/

/-- Finite-block 2D vorticity nonlinearity in `II`. -/
def ns2dFinNI (S : ℕ) (P : NS2DPrecomp) (M : ℕ) (X : List II) (m n : ℕ) : II :=
  let nz := nsSignedNZ M
  sumI (nz.map fun p1 =>
    let q1 : ℤ := (m : ℤ) - p1
    if q1 == 0 || M < q1.natAbs then iiZero
    else
      sumI (nz.map fun p2 =>
        let q2 : ℤ := (n : ℤ) - p2
        if q2 == 0 || M < q2.natAbs then iiZero
        else
          let num : ℤ := p1 * (n : ℤ) - p2 * (m : ℤ)
          if num == 0 then iiZero
          else
            let c := iiScaleInt num (getNS M P.invFourSq p1.natAbs p2.natAbs)
            iiMul S c (iiMul S (getNSTilde M X p1 p2) (getNSTilde M X q1 q2))))

/-- Time derivative of finite-block 2D vorticity nonlinearity in `II`. -/
def ns2dFinNDerivI (S : ℕ) (P : NS2DPrecomp) (M : ℕ) (B dB : List II) (m n : ℕ) : II :=
  let nz := nsSignedNZ M
  sumI (nz.map fun p1 =>
    let q1 : ℤ := (m : ℤ) - p1
    if q1 == 0 || M < q1.natAbs then iiZero
    else
      sumI (nz.map fun p2 =>
        let q2 : ℤ := (n : ℤ) - p2
        if q2 == 0 || M < q2.natAbs then iiZero
        else
          let num : ℤ := p1 * (n : ℤ) - p2 * (m : ℤ)
          if num == 0 then iiZero
          else
            let c := iiScaleInt num (getNS M P.invFourSq p1.natAbs p2.natAbs)
            let t1 := iiMul S (getNSTilde M dB p1 p2) (getNSTilde M B q1 q2)
            let t2 := iiMul S (getNSTilde M B p1 p2) (getNSTilde M dB q1 q2)
            iiMul S c (iiAdd t1 t2)))

/-- Low-mode tail radius in `II`. -/
def ns2dTailRadI (S : ℕ) (P : NS2DPrecomp) (M : ℕ) (B : List II) (m n : ℕ) : II :=
  let modes := nsModesList M
  let L1_low := iiMul S P.fourI (sumI (modes.map fun k => iiAbs (getNS M B k.1 k.2)))
  let L1 := iiAdd L1_low P.tailL1
  let L1_low_m1 := iiMul S P.fourI (sumI (modes.map fun k =>
    iiMul S (iiAbs (getNS M B k.1 k.2)) (getNS M P.invInf k.1 k.2)))
  iiMul S (getNS M P.tailRadFac m n) (iiAdd (iiMul S L1 P.invM1) L1_low_m1)

/-- High-mode sharp 3-part Zgliczyński tail-isolation check in `II`. -/
def ns2dTailIsoCheckI (S : ℕ) (P : NS2DPrecomp) (M : ℕ) (B : List II) : Bool :=
  let modes := nsModesList M
  let Mhalf := (M + 2) / 2
  let L1_low := iiMul S P.fourI (sumI (modes.map fun k => iiAbs (getNS M B k.1 k.2)))
  let L1 := iiAdd L1_low P.tailL1
  let D_half := maxListI P.CI (modes.map fun k =>
    if Mhalf ≤ max k.1 k.2 then iiMul S (getNS M P.powInf k.1 k.2) (iiAbs (getNS M B k.1 k.2))
    else iiZero)
  let W_low := iiMul S P.fourI (sumI (modes.map fun k =>
    if max k.1 k.2 < Mhalf then iiMul S (getNS M P.wLowFac k.1 k.2) (iiAbs (getNS M B k.1 k.2))
    else iiZero))
  let L1_m1_hi := iiAdd
    (iiMul S P.fourI (sumI (modes.map fun k =>
      if Mhalf ≤ max k.1 k.2 then iiMul S (getNS M P.l1DivL2 k.1 k.2) (iiAbs (getNS M B k.1 k.2))
      else iiZero)))
    (iiMul S P.twoDivM1 P.tailL1)
  let term1 := iiMul S P.invFour (iiMul S D_half (iiMul S (iiAdd W_low (iiMul S P.twoPowS L1_m1_hi)) P.invM1))
  let term2 := iiMul S P.twoPowS (iiMul S D_half (iiMul S L1 P.invM1Sq))
  ltI (iiAdd term1 term2) P.nuC

@[inline] def allInNS (M : ℕ) (T B : List II) : Bool :=
  (List.range (M * M)).all fun r => inI (T.getD r iiZero) (B.getD r iiZero)

@[inline] def allSubsetNS (M : ℕ) (A B : List II) : Bool :=
  (List.range (M * M)).all fun r => subsetI (A.getD r iiZero) (B.getD r iiZero)

@[inline] def expandNS (S : ℕ) (X : II) : II :=
  let w := X.hi - X.lo
  let pad : Int := max (S / 1000000) 1
  let d := w / 4 + pad
  ⟨X.lo - d, X.hi + d⟩

def ns2dVerifyStepI (S : ℕ) (P : NS2DPrecomp) (M : ℕ) (X B : List II) : Option (List II) :=
  let modes := nsModesList M
  let R := modes.map fun k => iiSym (ns2dTailRadI S P M B k.1 k.2)
  let G := modes.map fun k => iiAdd (ns2dFinNI S P M B k.1 k.2) (getNS M R k.1 k.2)
  let Tbox := modes.map fun k =>
    let xk := getNS M X k.1 k.2
    iiHull xk (iiAdd (iiMul S (getNS M P.Etube k.1 k.2) xk) (iiMul S (getNS M P.P1tube k.1 k.2) (getNS M G k.1 k.2)))
  if !allInNS M X B || !allInNS M Tbox B then none
  else if !ns2dTailIsoCheckI S P M B then none
  else
    let G0 := modes.map fun k => ns2dFinNI S P M X k.1 k.2
    let dB := modes.map fun k =>
      iiAdd (iiNeg (iiMul S (getNS M P.lamI k.1 k.2) (getNS M B k.1 k.2))) (getNS M G k.1 k.2)
    let DG := modes.map fun k => ns2dFinNDerivI S P M B dB k.1 k.2
    let Xnext := modes.map fun k =>
      iiAdd (iiAdd (iiMul S (getNS M P.E k.1 k.2) (getNS M X k.1 k.2))
                   (iiMul S (getNS M P.P1 k.1 k.2) (iiAdd (getNS M G0 k.1 k.2) (getNS M R k.1 k.2))))
            (iiMul S (getNS M P.P2 k.1 k.2) (getNS M DG k.1 k.2))
    some Xnext

def ns2dFindTubeI (S : ℕ) (P : NS2DPrecomp) (M : ℕ) (X : List II) : List II :=
  let modes := nsModesList M
  let B0 := modes.map fun k =>
    let xk := getNS M X k.1 k.2
    let g0 := iiAdd (ns2dFinNI S P M X k.1 k.2) (iiSym (ns2dTailRadI S P M X k.1 k.2))
    let tk := iiHull xk (iiAdd (iiMul S (getNS M P.Etube k.1 k.2) xk) (iiMul S (getNS M P.P1tube k.1 k.2) g0))
    expandNS S tk
  let rec loop (fuel : ℕ) (B : List II) : List II :=
    match fuel with
    | 0 => B
    | fuel' + 1 =>
      let Tbox := modes.map fun k =>
        let xk := getNS M X k.1 k.2
        let gk := iiAdd (ns2dFinNI S P M B k.1 k.2) (iiSym (ns2dTailRadI S P M B k.1 k.2))
        iiHull xk (iiAdd (iiMul S (getNS M P.Etube k.1 k.2) xk) (iiMul S (getNS M P.P1tube k.1 k.2) gk))
      if allInNS M X B && allInNS M Tbox B then B
      else loop fuel' (Tbox.map (expandNS S))
  loop 10 B0

def ns2dRunLoopI (S : ℕ) (P : NS2DPrecomp) (M : ℕ) : ℕ → List II → Option (List II)
  | 0, X => some X
  | n + 1, X =>
    let B := ns2dFindTubeI S P M X
    match ns2dVerifyStepI S P M X B with
    | none => none
    | some X' => ns2dRunLoopI S P M n X'

def ns2dIntCheck (ν h : ℚ) (M s : ℕ) (C : ℚ) (nSteps scale : ℕ)
    (X0 Y : List (ℚ × ℚ)) : Bool :=
  if !(0 < ν) || !(0 < h) || !(1 ≤ M) || !(3 ≤ s) || !(0 < C) || !(0 < scale) then false
  else
    match mkNS2DPrecomp scale ν h C M s with
    | none => false
    | some P =>
      let Xinit := X0.map fun p => iiOfRatInterval scale p.1 p.2
      match ns2dRunLoopI scale P M nSteps Xinit with
      | none => false
      | some Xend =>
        (List.range (M * M)).all fun r =>
          let xk := Xend.getD r iiZero
          let yk := Y.getD r (0, 0)
          leI (iiOfRat scale yk.1) xk && leI xk (iiOfRat scale yk.2)

def ns2dCertLoop (S : ℕ) (P : NS2DPrecomp) (M : ℕ) :
    List II → List (List II × List II) → Option (List II)
  | X, [] => some X
  | X, (B, X') :: rest =>
    match ns2dVerifyStepI S P M X B with
    | none => none
    | some Xnext =>
      if allSubsetNS M Xnext X' then ns2dCertLoop S P M X' rest else none

def ns2dCertCheck (ν h : ℚ) (M s : ℕ) (C : ℚ) (scale : ℕ)
    (X0 Y : List (ℚ × ℚ)) (cert : NS2DPrecomp × List (List II × List II)) : Bool :=
  if !(0 < ν) || !(0 < h) || !(1 ≤ M) || !(3 ≤ s) || !(0 < C) || !(0 < scale) then false
  else
    let P := cert.1
    if !(mkNS2DPrecomp scale ν h C M s == some P) then false
    else
      let Xinit := X0.map fun p => iiOfRatInterval scale p.1 p.2
      match ns2dCertLoop scale P M Xinit cert.2 with
      | none => false
      | some Xend =>
        (List.range (M * M)).all fun r =>
          let xk := Xend.getD r iiZero
          let yk := Y.getD r (0, 0)
          leI (iiOfRat scale yk.1) xk && leI xk (iiOfRat scale yk.2)

def ns2dCertSearch (ν h : ℚ) (M s : ℕ) (C : ℚ) (nSteps scale : ℕ)
    (X0 : List (ℚ × ℚ)) : NS2DPrecomp × List (List II × List II) :=
  let emptyP : NS2DPrecomp :=
    { E := [], P1 := [], P2 := [], Etube := [], P1tube := [],
      lamI := [], invFourSq := [], invInf := [], powInf := [], l1DivL2 := [],
      wLowFac := [], tailRadFac := [], tailL1 := iiZero, invM1 := iiZero,
      invM1Sq := iiZero, twoDivM1 := iiZero, twoPowS := iiZero, invFour := iiZero,
      fourI := iiZero, nuC := iiZero, CI := iiZero }
  match mkNS2DPrecomp scale ν h C M s with
  | none => (emptyP, [])
  | some P =>
    let rec go (rem : ℕ) (X : List II) (acc : List (List II × List II)) : List (List II × List II) :=
      match rem with
      | 0 => acc.reverse
      | rem' + 1 =>
        let B := ns2dFindTubeI scale P M X
        match ns2dVerifyStepI scale P M X B with
        | none => []
        | some Xnext => go rem' Xnext ((B, Xnext) :: acc)
    (P, go nSteps (X0.map fun p => iiOfRatInterval scale p.1 p.2) [])


/-! ### Soundness of the scaled-integer 2D Navier-Stokes checker -/

/-- The list `nsModesList M` has no duplicates and its elements are exactly `nsFinModes M`. -/
lemma mem_nsModesList_iff {M : ℕ} {k : ℕ × ℕ} :
    k ∈ nsModesList M ↔ k ∈ nsFinModes M := by
  simp only [nsModesList, nsFinModes, List.mem_flatMap, List.mem_map, List.mem_range,
    Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨im, him, in_, hin, rfl⟩; omega
  · rintro ⟨⟨hm1, hmM⟩, ⟨hn1, hnM⟩⟩
    exact ⟨k.1 - 1, by omega, k.2 - 1, by omega, by ext <;> dsimp <;> omega⟩

lemma nodup_nsModesList (M : ℕ) : (nsModesList M).Nodup := by
  unfold nsModesList
  rw [List.nodup_flatMap]
  refine ⟨fun im _ => (List.nodup_range).map (fun _ _ h => by simpa using h), ?_⟩
  refine (List.nodup_range).pairwise_of_forall_ne fun i _ j _ hij => ?_
  intro k hk1 hk2
  simp only [List.mem_map, List.mem_range] at hk1 hk2
  obtain ⟨_, _, rfl⟩ := hk1; obtain ⟨_, _, heq⟩ := hk2
  exact hij (by injection heq; omega)

lemma sum_nsModesList_eq (M : ℕ) (f : ℕ × ℕ → ℝ) :
    ((nsModesList M).map f).sum = ∑ k ∈ nsFinModes M, f k := by
  have h1 : (nsModesList M).toFinset = nsFinModes M := by
    ext k; simp [mem_nsModesList_iff]
  rw [← h1, List.sum_toFinset _ (nodup_nsModesList M)]

/-- `nsSignedNZ M` has no duplicates and its elements are `[-M, M] \ {0}`. -/
lemma mem_nsSignedNZ_iff {M : ℕ} {p : ℤ} :
    p ∈ nsSignedNZ M ↔ p ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (· ≠ 0) := by
  simp only [nsSignedNZ, List.mem_append, List.mem_map, List.mem_range,
    Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) <;> omega
  · rintro ⟨⟨hlo, hhi⟩, hne⟩
    by_cases hpos : 0 < p
    · right; exact ⟨p.natAbs - 1, by omega, by omega⟩
    · left; exact ⟨p.natAbs - 1, by omega, by omega⟩

lemma nodup_nsSignedNZ (M : ℕ) : (nsSignedNZ M).Nodup := by
  unfold nsSignedNZ
  rw [List.nodup_append]
  refine ⟨(List.nodup_range).map (fun _ _ h => by omega),
    (List.nodup_range).map (fun _ _ h => by omega), ?_⟩
  intro x hx y hy
  simp only [List.mem_map, List.mem_range] at hx hy
  obtain ⟨_, _, rfl⟩ := hx; obtain ⟨_, _, rfl⟩ := hy; omega

lemma sum_nsSignedNZ_eq (M : ℕ) (f : ℤ → ℝ) :
    ((nsSignedNZ M).map f).sum = ∑ p ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (· ≠ 0), f p := by
  have h1 : (nsSignedNZ M).toFinset = (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (· ≠ 0) := by
    ext p; simp [mem_nsSignedNZ_iff]
  rw [← h1, List.sum_toFinset _ (nodup_nsSignedNZ M)]

/-- Zero-padding `w` outside `1 ≤ k.1 ∧ 1 ≤ k.2` leaves `oddExt`, `nsTerm`, `nsNonlin`,
and `nsFinNonlin` unchanged. -/
private def nsZeroPad (w : ℕ × ℕ → ℝ) (k : ℕ × ℕ) : ℝ :=
  if 1 ≤ k.1 ∧ 1 ≤ k.2 then w k else 0

private lemma oddExt_nsZeroPad (w : ℕ × ℕ → ℝ) (p : ℤ × ℤ) :
    oddExt (nsZeroPad w) p = oddExt w p := by
  unfold oddExt nsZeroPad
  by_cases h1 : p.1 = 0
  · simp [h1, sgnZ]
  · by_cases h2 : p.2 = 0
    · simp [h2, sgnZ]
    · have ha : 1 ≤ p.1.natAbs := Int.natAbs_pos.2 h1
      have hb : 1 ≤ p.2.natAbs := Int.natAbs_pos.2 h2
      simp [ha, hb]

private lemma nsTerm_nsZeroPad (w : ℕ × ℕ → ℝ) (k : ℕ × ℕ) (p : ℤ × ℤ) :
    nsTerm (nsZeroPad w) k p = nsTerm w k p := by
  simp only [nsTerm, oddExt_nsZeroPad]

private lemma nsNonlin_nsZeroPad (w : ℕ × ℕ → ℝ) (k : ℕ × ℕ) :
    nsNonlin (nsZeroPad w) k = nsNonlin w k := by
  simp only [nsNonlin, nsTerm_nsZeroPad]

private lemma nsFinNonlin_nsZeroPad (M : ℕ) (w : ℕ × ℕ → ℝ) (k : ℕ × ℕ) :
    nsFinNonlin M (nsZeroPad w) k = nsFinNonlin M w k := by
  simp only [nsFinNonlin, nsTerm_nsZeroPad]

/-- Rewrite `nsFinNonlin M w k` as the exact nested double sum over `nsSignedNZ M`. -/
lemma nsFinNonlin_eq_double_sum (M : ℕ) (w : ℕ × ℕ → ℝ) (k : ℕ × ℕ) :
    nsFinNonlin M w k =
      ((nsSignedNZ M).map fun p1 =>
        let q1 : ℤ := (k.1 : ℤ) - p1
        if q1 == 0 || M < q1.natAbs then (0 : ℝ)
        else
          ((nsSignedNZ M).map fun p2 =>
            let q2 : ℤ := (k.2 : ℤ) - p2
            if q2 == 0 || M < q2.natAbs then (0 : ℝ)
            else
              let num : ℤ := p1 * (k.2 : ℤ) - p2 * (k.1 : ℤ)
              if num == 0 then (0 : ℝ)
              else
                ((num : ℝ) * ((1 : ℝ) / ((4 * (p1.natAbs * p1.natAbs + p2.natAbs * p2.natAbs) : ℕ) : ℝ))) *
                  (oddExt w (p1, p2) * oddExt w (q1, q2))).sum).sum := by
  unfold nsFinNonlin
  rw [Finset.mul_sum, nsFinBox, Finset.sum_product]
  rw [sum_nsSignedNZ_eq]
  -- Drop p1 = 0 from the outer sum
  rw [← Finset.sum_filter_of_ne (p := (· ≠ 0))]
  · apply Finset.sum_congr rfl; intro p1 hp1
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp1
    by_cases hq1 : (k.1 : ℤ) - p1 = 0 ∨ M < ((k.1 : ℤ) - p1).natAbs
    · have hb : ((k.1 : ℤ) - p1 == 0 || M < ((k.1 : ℤ) - p1).natAbs) = true := by
        rcases hq1 with h | h <;> simp [h]
      simp only [hb, ↓reduceIte]
      apply Finset.sum_eq_zero; intro p2 _
      rcases hq1 with h | h
      · split_ifs
        · simp [nsTerm, oddExt, sgnZ, h]
        · ring
      · have hnot : ¬(infNormZ ((k.1 : ℤ) - p1, (k.2 : ℤ) - p2) ≤ M) := by unfold infNormZ; omega
        simp [hnot]
    · push_neg at hq1
      have hb : ((k.1 : ℤ) - p1 == 0 || M < ((k.1 : ℤ) - p1).natAbs) = false := by
        simp [hq1.1, not_lt.2 hq1.2]
      simp only [hb, ↓reduceIte]
      rw [sum_nsSignedNZ_eq]
      rw [← Finset.sum_filter_of_ne (p := (· ≠ 0))]
      · apply Finset.sum_congr rfl; intro p2 hp2
        simp only [Finset.mem_filter, Finset.mem_Icc] at hp2
        by_cases hq2 : (k.2 : ℤ) - p2 = 0 ∨ M < ((k.2 : ℤ) - p2).natAbs
        · have hb2 : ((k.2 : ℤ) - p2 == 0 || M < ((k.2 : ℤ) - p2).natAbs) = true := by
            rcases hq2 with h | h <;> simp [h]
          simp only [hb2, ↓reduceIte]
          rcases hq2 with h | h
          · split_ifs
            · simp [nsTerm, oddExt, sgnZ, h]
            · ring
          · have hnot : ¬(infNormZ ((k.1 : ℤ) - p1, (k.2 : ℤ) - p2) ≤ M) := by unfold infNormZ; omega
            simp [hnot]
        · push_neg at hq2
          have hb2 : ((k.2 : ℤ) - p2 == 0 || M < ((k.2 : ℤ) - p2).natAbs) = false := by
            simp [hq2.1, not_lt.2 hq2.2]
          have hinf : infNormZ ((k.1 : ℤ) - p1, (k.2 : ℤ) - p2) ≤ M := by unfold infNormZ; omega
          simp only [hb2, hinf, ↓reduceIte]
          by_cases hnum : p1 * (k.2 : ℤ) - p2 * (k.1 : ℤ) = 0
          · simp only [hnum, beq_self_eq_true, ↓reduceIte, nsTerm, nsCoeff, Int.cast_zero, zero_div,
              zero_mul, mul_zero, ite_self]
          · have hbn : (p1 * (k.2 : ℤ) - p2 * (k.1 : ℤ) == 0) = false := by simp [hnum]
            have hnz : ¬(p1 = 0 ∧ p2 = 0) := by intro h; exact hp1.2 h.1
            simp only [hbn, ↓reduceIte, nsTerm, nsCoeff, hnz]
            have hsq : ((p1 ^ 2 + p2 ^ 2 : ℤ) : ℝ) = ((p1.natAbs * p1.natAbs + p2.natAbs * p2.natAbs : ℕ) : ℝ) := by
              have h1 : (p1 ^ 2 + p2 ^ 2 : ℤ) = ((p1.natAbs * p1.natAbs + p2.natAbs * p2.natAbs : ℕ) : ℤ) := by
                push_cast; simp [← sq, sq_abs]
              rw [h1]; norm_cast
            rw [hsq]
            have hDpos : (0 : ℝ) < ((p1.natAbs * p1.natAbs + p2.natAbs * p2.natAbs : ℕ) : ℝ) := by
              have : 0 < p1.natAbs * p1.natAbs + p2.natAbs * p2.natAbs := by
                have := Int.natAbs_pos.2 hp1.2; positivity
              exact_mod_cast this
            rw [Nat.cast_mul, Nat.cast_ofNat]
            simp only [Bool.false_eq_true, ↓reduceIte]
            field_simp
      · intro p2 _ hne; by_contra h0; simp [h0, nsTerm, oddExt, sgnZ] at hne
  · intro p1 _ hne; by_contra h0; simp [h0, nsTerm, oddExt, sgnZ] at hne

/-- Soundness of `ns2dFinNI`. -/
theorem memI_ns2dFinNI {S M s : ℕ} {ν h C : ℝ} {P : NS2DPrecomp} {X : List II}
    {w : ℕ × ℕ → ℝ} {k : ℕ × ℕ}
    (hS : 0 < S) (hP : NS2DPrecompValid S ν h C M s P)
    (hX : ∀ j ∈ nsFinModes M, MemI S (w j) (getNS M X j.1 j.2)) :
    MemI S (nsFinNonlin M w k) (ns2dFinNI S P M X k.1 k.2) := by
  rw [nsFinNonlin_eq_double_sum]
  unfold ns2dFinNI
  apply memI_sumI; intro p1 hp1
  rw [mem_nsSignedNZ_iff, Finset.mem_filter, Finset.mem_Icc] at hp1
  dsimp only
  split_ifs with hq1
  · exact memI_zero
  · apply memI_sumI; intro p2 hp2
    rw [mem_nsSignedNZ_iff, Finset.mem_filter, Finset.mem_Icc] at hp2
    split_ifs with hq2 hnum
    · exact memI_zero
    · exact memI_zero
    · have hp_mem : (p1.natAbs, p2.natAbs) ∈ nsFinModes M := by
        simp only [nsFinModes, Finset.mem_product, Finset.mem_Icc]; omega
      have hq1_le : ((k.1 : ℤ) - p1).natAbs ≤ M := by
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hq1; omega
      have hq2_le : ((k.2 : ℤ) - p2).natAbs ≤ M := by
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hq2; omega
      have hc := memI_scaleInt (c := p1 * (k.2 : ℤ) - p2 * (k.1 : ℤ)) (hP.2.2.1 _ hp_mem)
      have hp_tilde := memI_getNSTilde (p := (p1, p2)) hX (by unfold infNormZ; omega)
      have hq_tilde := memI_getNSTilde (p := ((k.1 : ℤ) - p1, (k.2 : ℤ) - p2)) hX (by unfold infNormZ; omega)
      exact memI_mul hS hc (memI_mul hS hp_tilde hq_tilde)

/-- Derivative of `oddExt (w ·) p` at `t`. -/
private lemma hasDerivAt_oddExt {w : ℝ → ℕ × ℕ → ℝ} {dw : ℕ × ℕ → ℝ} {t : ℝ} {p : ℤ × ℤ} {M : ℕ}
    (hp1 : p.1.natAbs ≤ M) (hp2 : p.2.natAbs ≤ M)
    (hd : ∀ j ∈ nsFinModes M, HasDerivAt (fun τ => w τ j) (dw j) t) :
    HasDerivAt (fun τ => oddExt (w τ) p) (oddExt dw p) t := by
  unfold oddExt
  by_cases h1 : p.1 = 0
  · simp [h1, sgnZ]; exact hasDerivAt_const t (0 : ℝ)
  · by_cases h2 : p.2 = 0
    · simp [h2, sgnZ]; exact hasDerivAt_const t (0 : ℝ)
    · have hm : (p.1.natAbs, p.2.natAbs) ∈ nsFinModes M := by
        simp only [nsFinModes, Finset.mem_product, Finset.mem_Icc]; omega
      simpa [mul_assoc] using (hd _ hm).const_mul ((sgnZ p.1 : ℝ) * (sgnZ p.2 : ℝ))

/-- Soundness of `ns2dFinNDerivI`: encloses the time derivative of `nsFinNonlin M (w ·) k`. -/
theorem memI_ns2dFinNDerivI {S M s : ℕ} {ν h C t : ℝ} {P : NS2DPrecomp} {B DB : List II}
    {w : ℝ → ℕ × ℕ → ℝ} {dw : ℕ × ℕ → ℝ} {k : ℕ × ℕ}
    (hS : 0 < S) (hP : NS2DPrecompValid S ν h C M s P)
    (hB : ∀ j ∈ nsFinModes M, MemI S (w t j) (getNS M B j.1 j.2))
    (hDB : ∀ j ∈ nsFinModes M, MemI S (dw j) (getNS M DB j.1 j.2))
    (hd : ∀ j ∈ nsFinModes M, HasDerivAt (fun τ => w τ j) (dw j) t) :
    ∃ d : ℝ, HasDerivAt (fun τ => nsFinNonlin M (w τ) k) d t ∧
      MemI S d (ns2dFinNDerivI S P M B DB k.1 k.2) := by
  let f1 : ℤ → ℝ → ℝ := fun p1 τ =>
    let q1 : ℤ := (k.1 : ℤ) - p1
    if q1 == 0 || M < q1.natAbs then (0 : ℝ)
    else
      ((nsSignedNZ M).map fun p2 =>
        let q2 : ℤ := (k.2 : ℤ) - p2
        if q2 == 0 || M < q2.natAbs then (0 : ℝ)
        else
          let num : ℤ := p1 * (k.2 : ℤ) - p2 * (k.1 : ℤ)
          if num == 0 then (0 : ℝ)
          else
            ((num : ℝ) * ((1 : ℝ) / ((4 * (p1.natAbs * p1.natAbs + p2.natAbs * p2.natAbs) : ℕ) : ℝ))) *
              (oddExt (w τ) (p1, p2) * oddExt (w τ) (q1, q2))).sum
  let df1 : ℤ → ℝ := fun p1 =>
    let q1 : ℤ := (k.1 : ℤ) - p1
    if q1 == 0 || M < q1.natAbs then (0 : ℝ)
    else
      ((nsSignedNZ M).map fun p2 =>
        let q2 : ℤ := (k.2 : ℤ) - p2
        if q2 == 0 || M < q2.natAbs then (0 : ℝ)
        else
          let num : ℤ := p1 * (k.2 : ℤ) - p2 * (k.1 : ℤ)
          if num == 0 then (0 : ℝ)
          else
            ((num : ℝ) * ((1 : ℝ) / ((4 * (p1.natAbs * p1.natAbs + p2.natAbs * p2.natAbs) : ℕ) : ℝ))) *
              (oddExt dw (p1, p2) * oddExt (w t) (q1, q2) + oddExt (w t) (p1, p2) * oddExt dw (q1, q2))).sum
  refine ⟨((nsSignedNZ M).map df1).sum, ?_, ?_⟩
  · have hfun : (fun τ => nsFinNonlin M (w τ) k) = fun τ => ((nsSignedNZ M).map fun p1 => f1 p1 τ).sum := by
      ext τ; exact nsFinNonlin_eq_double_sum M (w τ) k
    rw [hfun]
    have hsum_deriv : ∀ (l : List ℤ) (g : ℤ → ℝ → ℝ) (dg : ℤ → ℝ),
        (∀ x ∈ l, HasDerivAt (g x) (dg x) t) →
        HasDerivAt (fun τ => (l.map fun x => g x τ).sum) (l.map dg).sum t := by
      intro l g dg h
      induction l with
      | nil => simpa using hasDerivAt_const t (0 : ℝ)
      | cons a rest ih =>
        simp only [List.map_cons, List.sum_cons]
        exact (h a (by simp)).add (ih fun x hx => h x (by simp [hx]))
    apply hsum_deriv; intro p1 hp1
    rw [mem_nsSignedNZ_iff, Finset.mem_filter, Finset.mem_Icc] at hp1
    dsimp only [f1, df1]
    split_ifs with hq1
    · exact hasDerivAt_const t 0
    · apply hsum_deriv; intro p2 hp2
      rw [mem_nsSignedNZ_iff, Finset.mem_filter, Finset.mem_Icc] at hp2
      split_ifs with hq2 hnum
      · exact hasDerivAt_const t 0
      · exact hasDerivAt_const t 0
      · have hq1_le : ((k.1 : ℤ) - p1).natAbs ≤ M := by
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hq1; omega
        have hq2_le : ((k.2 : ℤ) - p2).natAbs ≤ M := by
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hq2; omega
        have hdp := hasDerivAt_oddExt (p := (p1, p2)) (by omega) (by omega) hd
        have hdq := hasDerivAt_oddExt (p := ((k.1 : ℤ) - p1, (k.2 : ℤ) - p2)) hq1_le hq2_le hd
        exact (hdp.mul hdq).const_mul _
  · unfold ns2dFinNDerivI
    apply memI_sumI; intro p1 hp1
    rw [mem_nsSignedNZ_iff, Finset.mem_filter, Finset.mem_Icc] at hp1
    dsimp only [df1]
    split_ifs with hq1
    · exact memI_zero
    · apply memI_sumI; intro p2 hp2
      rw [mem_nsSignedNZ_iff, Finset.mem_filter, Finset.mem_Icc] at hp2
      split_ifs with hq2 hnum
      · exact memI_zero
      · exact memI_zero
      · have hp_mem : (p1.natAbs, p2.natAbs) ∈ nsFinModes M := by
          simp only [nsFinModes, Finset.mem_product, Finset.mem_Icc]; omega
        have hq1_le : ((k.1 : ℤ) - p1).natAbs ≤ M := by
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hq1; omega
        have hq2_le : ((k.2 : ℤ) - p2).natAbs ≤ M := by
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hq2; omega
        have hc := memI_scaleInt (c := p1 * (k.2 : ℤ) - p2 * (k.1 : ℤ)) (hP.2.2.1 _ hp_mem)
        have hdp := memI_getNSTilde (p := (p1, p2)) hDB (by unfold infNormZ; omega)
        have hwp := memI_getNSTilde (p := (p1, p2)) hB (by unfold infNormZ; omega)
        have hdq := memI_getNSTilde (p := ((k.1 : ℤ) - p1, (k.2 : ℤ) - p2)) hDB (by unfold infNormZ; omega)
        have hwq := memI_getNSTilde (p := ((k.1 : ℤ) - p1, (k.2 : ℤ) - p2)) hB (by unfold infNormZ; omega)
        exact memI_mul hS hc (memI_add (memI_mul hS hdp hwq) (memI_mul hS hwp hdq))

/-- Soundness of `ns2dTailRadI`: encloses an upper bound on `|nsNonlin w k - nsFinNonlin M w k|`. -/
theorem memI_ns2dTailRadI {S M s : ℕ} {ν h C : ℝ} {P : NS2DPrecomp} {B : List II}
    {w : ℕ × ℕ → ℝ} {k : ℕ × ℕ}
    (hS : 0 < S) (hM : 1 ≤ M) (hs : 3 ≤ s) (hC : 0 ≤ C)
    (hP : NS2DPrecompValid S ν h C M s P)
    (hk : k ∈ nsFinModes M)
    (hB : ∀ j ∈ nsFinModes M, MemI S (w j) (getNS M B j.1 j.2))
    (htail : ∀ j : ℕ × ℕ, 1 ≤ j.1 → 1 ≤ j.2 → M < infNormN j → |w j| ≤ C / (infNormN j : ℝ) ^ s)
    (hsum : Summable (nsTerm w k)) :
    ∃ r : ℝ, |nsNonlin w k - nsFinNonlin M w k| ≤ r ∧ MemI S r (ns2dTailRadI S P M B k.1 k.2) := by
  have htail_pad : ∀ j : ℕ × ℕ, M < infNormN j → |nsZeroPad w j| ≤ C / (infNormN j : ℝ) ^ s := by
    intro j hj; unfold nsZeroPad; split_ifs with h12
    · exact htail j h12.1 h12.2 hj
    · rw [abs_zero]; positivity
  have hsum_pad : Summable (nsTerm (nsZeroPad w) k) :=
    hsum.congr fun p => (nsTerm_nsZeroPad w k p).symm
  have htb := nsNonlin_tail_bound hM hs hC htail_pad hsum_pad
  rw [nsNonlin_nsZeroPad, nsFinNonlin_nsZeroPad] at htb
  have hsum_eq1 : ∑ j ∈ nsFinModes M, |nsZeroPad w j| = ∑ j ∈ nsFinModes M, |w j| := by
    apply Finset.sum_congr rfl; intro j hj
    simp only [nsFinModes, Finset.mem_product, Finset.mem_Icc] at hj
    simp [nsZeroPad, hj.1.1, hj.2.1]
  have hsum_eq2 : ∑ j ∈ nsFinModes M, |nsZeroPad w j| / (infNormN j : ℝ) =
      ∑ j ∈ nsFinModes M, |w j| / (infNormN j : ℝ) := by
    apply Finset.sum_congr rfl; intro j hj
    simp only [nsFinModes, Finset.mem_product, Finset.mem_Icc] at hj
    simp [nsZeroPad, hj.1.1, hj.2.1]
  rw [hsum_eq1, hsum_eq2] at htb
  refine ⟨_, htb, ?_⟩
  unfold ns2dTailRadI
  have hS1 : MemI S (∑ j ∈ nsFinModes M, |w j|)
      (sumI ((nsModesList M).map fun j => iiAbs (getNS M B j.1 j.2))) := by
    rw [← sum_nsModesList_eq]
    exact memI_sumI _ _ _ fun j hj => memI_abs hS (hB j (mem_nsModesList_iff.1 hj))
  have hS2 : MemI S (∑ j ∈ nsFinModes M, |w j| * ((1 : ℝ) / (infNormN j : ℝ)))
      (sumI ((nsModesList M).map fun j => iiMul S (iiAbs (getNS M B j.1 j.2)) (getNS M P.invInf j.1 j.2))) := by
    rw [← sum_nsModesList_eq]
    exact memI_sumI _ _ _ fun j hj =>
      memI_mul hS (memI_abs hS (hB j (mem_nsModesList_iff.1 hj))) (hP.2.2.2.1 j (mem_nsModesList_iff.1 hj))
  have hS2' : (∑ j ∈ nsFinModes M, |w j| / (infNormN j : ℝ)) =
      ∑ j ∈ nsFinModes M, |w j| * ((1 : ℝ) / (infNormN j : ℝ)) := by
    apply Finset.sum_congr rfl; intro j _; ring
  rw [hS2']
  have hL1 := memI_add (memI_mul hS hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hS1) hP.2.2.2.2.2.2.2.2.1
  have hL1_div : MemI S ((4 * ∑ j ∈ nsFinModes M, |w j| + 8 * C / (((s - 2 : ℕ) : ℝ) * (M : ℝ) ^ (s - 2))) /
      ((M + 1 : ℕ) : ℝ))
      (iiMul S (iiAdd (iiMul S P.fourI (sumI ((nsModesList M).map fun j => iiAbs (getNS M B j.1 j.2)))) P.tailL1) P.invM1) := by
    simpa [div_eq_mul_inv, one_div] using memI_mul hS hL1 hP.2.2.2.2.2.2.2.2.2.1
  have hL1m1 := memI_mul hS hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hS2
  exact memI_mul hS (hP.2.2.2.2.2.2.2.1 k hk) (memI_add hL1_div hL1m1)

/-- Soundness of `ns2dTailIsoCheckI`: if it returns `true`, then for every high mode `k`
with `1 ≤ k.1`, `1 ≤ k.2`, `M < infNormN k`, we have
`(infNormN k)^(s - 2) * |nsNonlin w k| < ν * C`. -/
theorem ns2dTailIsoCheckI_sound {S M s : ℕ} {ν h C : ℝ} {P : NS2DPrecomp} {B : List II}
    {w : ℕ × ℕ → ℝ}
    (hS : 0 < S) (hM : 1 ≤ M) (hs : 3 ≤ s) (hC : 0 ≤ C)
    (hP : NS2DPrecompValid S ν h C M s P)
    (hB : ∀ j ∈ nsFinModes M, MemI S (w j) (getNS M B j.1 j.2))
    (htail : ∀ j : ℕ × ℕ, 1 ≤ j.1 → 1 ≤ j.2 → M < infNormN j → |w j| ≤ C / (infNormN j : ℝ) ^ s)
    (hcheck : ns2dTailIsoCheckI S P M B = true) :
    ∀ k : ℕ × ℕ, M < infNormN k → Summable (nsTerm w k) →
      (infNormN k : ℝ) ^ (s - 2) * |nsNonlin w k| < ν * C := by
  set Mhalf := (M + 2) / 2
  -- Extract D_half via memI_maxListI
  have hD_ex := memI_maxListI (nsModesList M)
    (fun j => if Mhalf ≤ infNormN j then (infNormN j : ℝ) ^ s * |w j| else 0)
    (fun j => if Mhalf ≤ infNormN j then iiMul S (getNS M P.powInf j.1 j.2) (iiAbs (getNS M B j.1 j.2)) else iiZero)
    C P.CI hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 fun j hj => by
      by_cases hge : Mhalf ≤ infNormN j
      · simp only [hge, ↓reduceIte]
        exact memI_mul hS (hP.2.2.2.2.1 j (mem_nsModesList_iff.1 hj))
          (memI_abs hS (hB j (mem_nsModesList_iff.1 hj)))
      · simp only [hge, ↓reduceIte]; exact memI_zero
  obtain ⟨D_half, hD_mem, hC_le_D, hD_all⟩ := hD_ex
  have hD_half : ∀ j ∈ nsFinModes M, Mhalf ≤ infNormN j → (infNormN j : ℝ) ^ s * |nsZeroPad w j| ≤ D_half := by
    intro j hj hge
    have h1 := hD_all j (mem_nsModesList_iff.2 hj)
    simp only [hge, ↓reduceIte] at h1
    simp only [nsFinModes, Finset.mem_product, Finset.mem_Icc] at hj
    simpa [nsZeroPad, hj.1.1, hj.2.1] using h1
  -- Build MemI for L1, W_low, L1_m1_hi, and lhs
  set L1_tailR := 8 * C / (((s - 2 : ℕ) : ℝ) * (M : ℝ) ^ (s - 2))
  set L1R := 4 * (∑ j ∈ nsFinModes M, |w j|) + L1_tailR
  set W_lowR := 4 * ∑ j ∈ (nsFinModes M).filter (fun j => infNormN j < Mhalf),
    (((j.1 + j.2 : ℕ) : ℝ) / ((j.1 ^ 2 + j.2 ^ 2 : ℕ) : ℝ)) *
      ((((M + 1 : ℕ) : ℝ) / ((M + 1 - infNormN j : ℕ) : ℝ)) ^ s) * |w j|
  set L1_m1_hiR := 4 * ∑ j ∈ (nsFinModes M).filter (fun j => Mhalf ≤ infNormN j),
    (((j.1 + j.2 : ℕ) : ℝ) / ((j.1 ^ 2 + j.2 ^ 2 : ℕ) : ℝ)) * |w j| +
    2 * L1_tailR / ((M + 1 : ℕ) : ℝ)
  have hL1_mem : MemI S L1R
      (iiAdd (iiMul S P.fourI (sumI ((nsModesList M).map fun j => iiAbs (getNS M B j.1 j.2)))) P.tailL1) := by
    refine memI_add (memI_mul hS hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_) hP.2.2.2.2.2.2.2.2.1
    rw [← sum_nsModesList_eq]
    exact memI_sumI _ _ _ fun j hj => memI_abs hS (hB j (mem_nsModesList_iff.1 hj))
  have hW_low_mem : MemI S W_lowR
      (iiMul S P.fourI (sumI ((nsModesList M).map fun j =>
        if max j.1 j.2 < Mhalf then iiMul S (getNS M P.wLowFac j.1 j.2) (iiAbs (getNS M B j.1 j.2)) else iiZero))) := by
    refine memI_mul hS hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_
    rw [Finset.sum_filter, ← sum_nsModesList_eq]
    exact memI_sumI _ _ _ fun j hj => by
      by_cases hlt : max j.1 j.2 < Mhalf
      · have hlt' : infNormN j < Mhalf := hlt
        simp only [hlt, hlt', ↓reduceIte]
        have hw := hP.2.2.2.2.2.2.1 j (mem_nsModesList_iff.1 hj)
        have hlt'' : infNormN j < (M + 2) / 2 := hlt'
        simp only [hlt'', ↓reduceIte] at hw
        exact memI_mul hS hw (memI_abs hS (hB j (mem_nsModesList_iff.1 hj)))
      · have hlt' : ¬(infNormN j < Mhalf) := hlt
        simp only [hlt, hlt', ↓reduceIte]; exact memI_zero
  have hL1_m1_hi_mem : MemI S L1_m1_hiR
      (iiAdd (iiMul S P.fourI (sumI ((nsModesList M).map fun j =>
          if Mhalf ≤ infNormN j then iiMul S (getNS M P.l1DivL2 j.1 j.2) (iiAbs (getNS M B j.1 j.2)) else iiZero)))
        (iiMul S P.twoDivM1 P.tailL1)) := by
    refine memI_add (memI_mul hS hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_) ?_
    · rw [Finset.sum_filter, ← sum_nsModesList_eq]
      exact memI_sumI _ _ _ fun j hj => by
        by_cases hge : Mhalf ≤ infNormN j
        · simp only [hge, ↓reduceIte]
          exact memI_mul hS (hP.2.2.2.2.2.1 j (mem_nsModesList_iff.1 hj))
            (memI_abs hS (hB j (mem_nsModesList_iff.1 hj)))
        · simp only [hge, ↓reduceIte]; exact memI_zero
    · have heq : 2 * L1_tailR / ((M + 1 : ℕ) : ℝ) = ((2 : ℝ) / ((M + 1 : ℕ) : ℝ)) * L1_tailR := by ring
      rw [heq]
      exact memI_mul hS hP.2.2.2.2.2.2.2.2.2.2.2.1 hP.2.2.2.2.2.2.2.2.1
  set lhsR := (1 / 4 : ℝ) * D_half * (W_lowR + ((2 ^ s : ℕ) : ℝ) * L1_m1_hiR) / ((M + 1 : ℕ) : ℝ) +
    ((2 ^ s : ℕ) : ℝ) * D_half * L1R / (((M + 1 : ℕ) : ℝ) ^ 2)
  have hlhs_lt : lhsR < ν * C := by
    unfold ns2dTailIsoCheckI at hcheck
    dsimp only at hcheck
    have hlhs_eq : lhsR =
        (1 / 4 : ℝ) * (D_half * ((W_lowR + ((2 ^ s : ℕ) : ℝ) * L1_m1_hiR) * ((1 : ℝ) / ((M + 1 : ℕ) : ℝ)))) +
        ((2 ^ s : ℕ) : ℝ) * (D_half * (L1R * ((1 : ℝ) / (((M + 1 : ℕ) : ℝ) ^ 2)))) := by
      unfold lhsR; ring
    have hlhs_mem : MemI S lhsR
        (iiAdd
          (iiMul S P.invFour (iiMul S
              (maxListI P.CI ((nsModesList M).map fun j =>
                if Mhalf ≤ max j.1 j.2 then iiMul S (getNS M P.powInf j.1 j.2) (iiAbs (getNS M B j.1 j.2)) else iiZero))
              (iiMul S
                (iiAdd
                  (iiMul S P.fourI (sumI ((nsModesList M).map fun j =>
                    if max j.1 j.2 < Mhalf then iiMul S (getNS M P.wLowFac j.1 j.2) (iiAbs (getNS M B j.1 j.2)) else iiZero)))
                  (iiMul S P.twoPowS
                    (iiAdd (iiMul S P.fourI (sumI ((nsModesList M).map fun j =>
                      if Mhalf ≤ max j.1 j.2 then iiMul S (getNS M P.l1DivL2 j.1 j.2) (iiAbs (getNS M B j.1 j.2)) else iiZero)))
                    (iiMul S P.twoDivM1 P.tailL1))))
                P.invM1)))
          (iiMul S P.twoPowS (iiMul S
              (maxListI P.CI ((nsModesList M).map fun j =>
                if Mhalf ≤ max j.1 j.2 then iiMul S (getNS M P.powInf j.1 j.2) (iiAbs (getNS M B j.1 j.2)) else iiZero))
              (iiMul S (iiAdd (iiMul S P.fourI (sumI ((nsModesList M).map fun j => iiAbs (getNS M B j.1 j.2)))) P.tailL1)
                P.invM1Sq)))) := by
      rw [hlhs_eq]
      exact memI_add
        (memI_mul hS hP.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          (memI_mul hS hD_mem (memI_mul hS
            (memI_add hW_low_mem (memI_mul hS hP.2.2.2.2.2.2.2.2.2.2.2.2.1 hL1_m1_hi_mem))
            hP.2.2.2.2.2.2.2.2.2.1)))
        (memI_mul hS hP.2.2.2.2.2.2.2.2.2.2.2.2.1
          (memI_mul hS hD_mem (memI_mul hS hL1_mem hP.2.2.2.2.2.2.2.2.2.2.1)))
    exact ltI_sound hS hcheck hlhs_mem hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  intro k hk_hi hsum_k
  have htail_pad : ∀ j : ℕ × ℕ, M < infNormN j → |nsZeroPad w j| ≤ C / (infNormN j : ℝ) ^ s := by
    intro j hj; unfold nsZeroPad; split_ifs with h12
    · exact htail j h12.1 h12.2 hj
    · rw [abs_zero]; positivity
  have hsum_pad : Summable (nsTerm (nsZeroPad w) k) :=
    hsum_k.congr fun p => (nsTerm_nsZeroPad w k p).symm
  have hhm := nsNonlin_high_mode_bound hM hs hC hC_le_D hD_half htail_pad hk_hi hsum_pad
  dsimp only at hhm
  rw [nsNonlin_nsZeroPad] at hhm
  have h1 : ∑ j ∈ nsFinModes M, |nsZeroPad w j| = ∑ j ∈ nsFinModes M, |w j| := by
    apply Finset.sum_congr rfl; intro j hj
    simp only [nsFinModes, Finset.mem_product, Finset.mem_Icc] at hj; simp [nsZeroPad, hj.1.1, hj.2.1]
  have h2 : ∑ j ∈ (nsFinModes M).filter (fun j => infNormN j < Mhalf),
      (((j.1 + j.2 : ℕ) : ℝ) / ((j.1 ^ 2 + j.2 ^ 2 : ℕ) : ℝ)) *
        ((((M + 1 : ℕ) : ℝ) / ((M + 1 - infNormN j : ℕ) : ℝ)) ^ s) * |nsZeroPad w j| =
      ∑ j ∈ (nsFinModes M).filter (fun j => infNormN j < Mhalf),
      (((j.1 + j.2 : ℕ) : ℝ) / ((j.1 ^ 2 + j.2 ^ 2 : ℕ) : ℝ)) *
        ((((M + 1 : ℕ) : ℝ) / ((M + 1 - infNormN j : ℕ) : ℝ)) ^ s) * |w j| := by
    apply Finset.sum_congr rfl; intro j hj
    have hj' := (Finset.mem_filter.1 hj).1
    simp only [nsFinModes, Finset.mem_product, Finset.mem_Icc] at hj'; simp [nsZeroPad, hj'.1.1, hj'.2.1]
  have h3 : ∑ j ∈ (nsFinModes M).filter (fun j => Mhalf ≤ infNormN j),
      (((j.1 + j.2 : ℕ) : ℝ) / ((j.1 ^ 2 + j.2 ^ 2 : ℕ) : ℝ)) * |nsZeroPad w j| =
      ∑ j ∈ (nsFinModes M).filter (fun j => Mhalf ≤ infNormN j),
      (((j.1 + j.2 : ℕ) : ℝ) / ((j.1 ^ 2 + j.2 ^ 2 : ℕ) : ℝ)) * |w j| := by
    apply Finset.sum_congr rfl; intro j hj
    have hj' := (Finset.mem_filter.1 hj).1
    simp only [nsFinModes, Finset.mem_product, Finset.mem_Icc] at hj'; simp [nsZeroPad, hj'.1.1, hj'.2.1]
  rw [h1, h2, h3] at hhm
  exact lt_of_le_of_lt hhm hlhs_lt

private theorem tailRegular_nsZeroPad {s : ℕ} {w : ℝ → ℕ × ℕ → ℝ} {t0 t1 : ℝ}
    (hreg : TailRegular (fun k : ℕ × ℕ => ((max (infNormN k) 1 : ℕ) : ℝ) ^ s) w t0 t1) :
    TailRegular (fun k : ℕ × ℕ => ((max (infNormN k) 1 : ℕ) : ℝ) ^ s)
      (fun t k => nsZeroPad (w t) k) t0 t1 := by
  constructor
  · intro t ht ε hε
    apply (hreg.decay t ht ε hε).subset
    intro k hk; simp only [Set.mem_ofPred_eq] at hk ⊢
    unfold nsZeroPad at hk
    by_cases h12 : 1 ≤ k.1 ∧ 1 ≤ k.2
    · simpa [h12] using hk
    · simp only [h12, ↓reduceIte, abs_zero, mul_zero] at hk; linarith
  · intro t ht ε hε
    obtain ⟨δ, hδ, hcont⟩ := hreg.unif_cont t ht ε hε
    refine ⟨δ, hδ, fun t' ht' hdist k => ?_⟩
    unfold nsZeroPad
    by_cases h12 : 1 ≤ k.1 ∧ 1 ≤ k.2
    · simpa [h12] using hcont t' ht' hdist k
    · simp only [h12, ↓reduceIte, sub_self, abs_zero, mul_zero]; exact hε

set_option maxHeartbeats 400000 in
/-- One-step soundness of `ns2dVerifyStepI`, reusing `first_exit_infinite_II`,
`duhamel_tube_memI`, and `duhamel_order2_memI`. -/
theorem ns2dVerifyStepI_sound {S M s : ℕ} {ν h C t0 : ℝ} {P : NS2DPrecomp}
    {X B Xnext : List II} {w : ℝ → ℕ × ℕ → ℝ}
    (hS : 0 < S) (hν : 0 < ν) (hh : 0 < h) (hM : 1 ≤ M) (hs : 3 ≤ s) (hC : 0 < C)
    (hP : NS2DPrecompValid S ν h C M s P)
    (hsol : IsNS2DVortSol ν w t0 (t0 + h))
    (hreg : TailRegular (fun k : ℕ × ℕ => ((max (infNormN k) 1 : ℕ) : ℝ) ^ s) w t0 (t0 + h))
    (hX : ∀ k ∈ nsFinModes M, MemI S (w t0 k) (getNS M X k.1 k.2))
    (htail0 : ∀ k : ℕ × ℕ, 1 ≤ k.1 → 1 ≤ k.2 → M < infNormN k → (infNormN k : ℝ) ^ s * |w t0 k| < C)
    (hstep : ns2dVerifyStepI S P M X B = some Xnext) :
    (∀ k ∈ nsFinModes M, MemI S (w (t0 + h) k) (getNS M Xnext k.1 k.2)) ∧
    (∀ k : ℕ × ℕ, 1 ≤ k.1 → 1 ≤ k.2 → M < infNormN k → (infNormN k : ℝ) ^ s * |w (t0 + h) k| < C) := by
  unfold ns2dVerifyStepI at hstep
  set modes := nsModesList M
  set R := modes.map fun k => iiSym (ns2dTailRadI S P M B k.1 k.2)
  set G := modes.map fun k => iiAdd (ns2dFinNI S P M B k.1 k.2) (getNS M R k.1 k.2)
  set Tbox := modes.map fun k =>
    let xk := getNS M X k.1 k.2
    iiHull xk (iiAdd (iiMul S (getNS M P.Etube k.1 k.2) xk) (iiMul S (getNS M P.P1tube k.1 k.2) (getNS M G k.1 k.2)))
  set G0 := modes.map fun j => ns2dFinNI S P M X j.1 j.2
  set DB := modes.map fun j => iiAdd (iiNeg (iiMul S (getNS M P.lamI j.1 j.2) (getNS M B j.1 j.2))) (getNS M G j.1 j.2)
  set DG := modes.map fun j => ns2dFinNDerivI S P M B DB j.1 j.2
  dsimp only at hstep
  split_ifs at hstep with h1 h2
  · injection hstep with hXnext
    have hallInX : allInNS M X B = true := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at h1; exact Bool.eq_true_of_not_eq_false h1.1
    have hallIn : allInNS M Tbox B = true := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at h1; exact Bool.eq_true_of_not_eq_false h1.2
    have hiso : ns2dTailIsoCheckI S P M B = true := by simpa using h2
    have hinI_k : ∀ k ∈ nsFinModes M, inI (getNS M Tbox k.1 k.2) (getNS M B k.1 k.2) = true := fun k hk => by
      simp only [nsFinModes, Finset.mem_product, Finset.mem_Icc] at hk
      have hidx := nsIdx_lt hk.1.1 hk.1.2 hk.2.1 hk.2.2
      exact List.all_eq_true.1 hallIn (nsIdx M k.1 k.2) (by rw [List.mem_range]; exact hidx)
    have hR_k : ∀ k ∈ nsFinModes M, getNS M R k.1 k.2 = iiSym (ns2dTailRadI S P M B k.1 k.2) := fun k hk => by
      simp only [nsFinModes, Finset.mem_product, Finset.mem_Icc] at hk
      exact getNS_map_modes M _ hk.1.1 hk.1.2 hk.2.1 hk.2.2
    have hG_k : ∀ k ∈ nsFinModes M, getNS M G k.1 k.2 = iiAdd (ns2dFinNI S P M B k.1 k.2) (getNS M R k.1 k.2) := fun k hk => by
      simp only [nsFinModes, Finset.mem_product, Finset.mem_Icc] at hk
      exact getNS_map_modes M _ hk.1.1 hk.1.2 hk.2.1 hk.2.2
    have hTbox_k : ∀ k ∈ nsFinModes M,
        getNS M Tbox k.1 k.2 = iiHull (getNS M X k.1 k.2)
          (iiAdd (iiMul S (getNS M P.Etube k.1 k.2) (getNS M X k.1 k.2))
                 (iiMul S (getNS M P.P1tube k.1 k.2) (getNS M G k.1 k.2))) := fun k hk => by
      simp only [nsFinModes, Finset.mem_product, Finset.mem_Icc] at hk
      exact getNS_map_modes M _ hk.1.1 hk.1.2 hk.2.1 hk.2.2
    set wt : ℕ × ℕ → ℝ := fun k => ((max (infNormN k) 1 : ℕ) : ℝ) ^ s
    set x : ℝ → ℕ × ℕ → ℝ := fun t k => nsZeroPad (w t) k
    have hwt_pos : ∀ k : ℕ × ℕ, 0 < wt k := fun k => by
      have : (0 : ℝ) < ((max (infNormN k) 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < max (infNormN k) 1)
      positivity
    have hT_int_B : ∀ k ∈ nsFinModes M, ∀ y : ℝ, MemI S y (getNS M Tbox k.1 k.2) → IntI S (getNS M B k.1 k.2) y :=
      fun k hk y hy => (inI_sound hS (hinI_k k hk)).1 y hy
    have hcont_k : ∀ k : ℕ × ℕ, 1 ≤ k.1 → 1 ≤ k.2 → ContinuousOn (fun t => w t k) (Icc t0 (t0 + h)) :=
      fun k hk1 hk2 t ht => (hsol.deriv t ht k hk1 hk2).continuousAt.continuousWithinAt
    have hclosed_step : ∀ σ ∈ Ioc t0 (t0 + h),
        (∀ t ∈ Ico t0 σ, (∀ k ∈ nsFinModes M, IntI S (getNS M B k.1 k.2) (x t k)) ∧
          (∀ k ∉ nsFinModes M, wt k * |x t k| < C)) →
        ∀ t ∈ Icc t0 σ, (∀ k ∈ nsFinModes M, MemI S (w t k) (getNS M B k.1 k.2)) ∧
          (∀ k : ℕ × ℕ, 1 ≤ k.1 → 1 ≤ k.2 → M < infNormN k → |w t k| ≤ C / (infNormN k : ℝ) ^ s) := by
      intro σ hσ hprev t ht
      constructor
      · intro k hk; simp only [nsFinModes, Finset.mem_product, Finset.mem_Icc] at hk
        rcases eq_or_lt_of_le ht.2 with ht_eq | ht_lt
        · subst ht_eq
          have hne : (nhdsWithin t (Ico t0 t)).NeBot :=
            mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ico hσ.1.ne]; exact ⟨hσ.1.le, le_rfl⟩)
          have hlim : Filter.Tendsto (fun u => w u k) (nhdsWithin t (Ico t0 t)) (nhds (w t k)) :=
            (hsol.deriv t ⟨hσ.1.le, hσ.2⟩ k hk.1.1 hk.2.1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          have hev : ∀ᶠ u in nhdsWithin t (Ico t0 t),
              w u k ∈ Icc (((getNS M B k.1 k.2).lo : ℝ) / (S : ℝ)) (((getNS M B k.1 k.2).hi : ℝ) / (S : ℝ)) := by
            filter_upwards [self_mem_nhdsWithin] with u hu
            have h1 := (hprev u hu).1 k (by simp [nsFinModes, hk])
            simp only [x, nsZeroPad, hk.1.1, hk.2.1, and_self, ↓reduceIte] at h1
            exact ⟨h1.1.le, h1.2.le⟩
          exact isClosed_Icc.mem_of_tendsto hlim hev
        · have h1 := (hprev t ⟨ht.1, ht_lt⟩).1 k (by simp [nsFinModes, hk])
          simp only [x, nsZeroPad, hk.1.1, hk.2.1, and_self, ↓reduceIte] at h1
          exact ⟨h1.1.le, h1.2.le⟩
      · intro k hk1 hk2 hkM
        have hk_not : k ∉ nsFinModes M := by
          simp only [nsFinModes, Finset.mem_product, Finset.mem_Icc]
          unfold infNormN at hkM; omega
        have hk_pos : (0 : ℝ) < (infNormN k : ℝ) ^ s := by
          have : (0 : ℝ) < (infNormN k : ℝ) := by exact_mod_cast (by omega : 0 < infNormN k)
          positivity
        rw [le_div_iff₀ hk_pos, mul_comm]
        have hwt_eq : wt k = (infNormN k : ℝ) ^ s := by
          have hmax : max (infNormN k) 1 = infNormN k := max_eq_left (le_trans hM (le_of_lt hkM))
          dsimp only [wt]; rw [hmax]
        rcases eq_or_lt_of_le ht.2 with ht_eq | ht_lt
        · subst ht_eq
          have hne : (nhdsWithin t (Ico t0 t)).NeBot :=
            mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ico hσ.1.ne]; exact ⟨hσ.1.le, le_rfl⟩)
          have hlim : Filter.Tendsto (fun u => (infNormN k : ℝ) ^ s * |w u k|) (nhdsWithin t (Ico t0 t))
              (nhds ((infNormN k : ℝ) ^ s * |w t k|)) :=
            ((hsol.deriv t ⟨hσ.1.le, hσ.2⟩ k hk1 hk2).continuousAt.abs.const_mul _).tendsto.mono_left nhdsWithin_le_nhds
          have hev : ∀ᶠ u in nhdsWithin t (Ico t0 t), (infNormN k : ℝ) ^ s * |w u k| ∈ Iic C := by
            filter_upwards [self_mem_nhdsWithin] with u hu
            have h1 := (hprev u hu).2 k hk_not
            simp only [x, nsZeroPad, hk1, hk2, and_self, ↓reduceIte, hwt_eq] at h1
            exact h1.le
          exact isClosed_Iic.mem_of_tendsto hlim hev
        · have h1 := (hprev t ⟨ht.1, ht_lt⟩).2 k hk_not
          simp only [x, nsZeroPad, hk1, hk2, and_self, ↓reduceIte, hwt_eq] at h1
          exact h1.le
    -- Apply first_exit_infinite_II on [t0, t0 + h]
    have hexit := first_exit_infinite_II (ι := ℕ × ℕ) (S_fin := nsFinModes M) (scale := S)
      (w := wt) (C := C) (a := t0) (b := t0 + h) (B := fun k => getNS M B k.1 k.2) (x := x)
      hC hwt_pos (tailRegular_nsZeroPad hreg)
      (fun k hk => by
        simp only [nsFinModes, Finset.mem_product, Finset.mem_Icc] at hk
        simpa [x, nsZeroPad, hk.1.1, hk.2.1] using hcont_k k hk.1.1 hk.2.1)
      (fun k hk => by
        have hk' := hk; simp only [nsFinModes, Finset.mem_product, Finset.mem_Icc] at hk'
        simp only [x, nsZeroPad, hk'.1.1, hk'.2.1, and_self, ↓reduceIte]
        have hmemT : MemI S (w t0 k) (getNS M Tbox k.1 k.2) := by
          rw [hTbox_k k hk]; exact memI_hull_left (hX k hk)
        exact hT_int_B k hk _ hmemT)
      (fun k hk => by
        by_cases h12 : 1 ≤ k.1 ∧ 1 ≤ k.2
        · have hkM : M < infNormN k := by
            simp only [nsFinModes, Finset.mem_product, Finset.mem_Icc, not_and_or, not_le] at hk
            unfold infNormN; rcases hk with (h | h) | (h | h) <;> omega
          have hwt_eq : wt k = (infNormN k : ℝ) ^ s := by
            have hmax : max (infNormN k) 1 = infNormN k := max_eq_left (le_trans hM (le_of_lt hkM))
            dsimp only [wt]; rw [hmax]
          simpa [x, nsZeroPad, h12.1, h12.2, hwt_eq] using htail0 k h12.1 h12.2 hkM
        · simpa [x, nsZeroPad, h12] using hC)
      -- Picard interior condition
      (fun σ hσ hprev k hk => by
        have hk' := hk; simp only [nsFinModes, Finset.mem_product, Finset.mem_Icc] at hk'
        simp only [x, nsZeroPad, hk'.1.1, hk'.2.1, and_self, ↓reduceIte]
        have hcl := hclosed_step σ hσ hprev
        have hlam_pos : 0 < ν * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := by
          have : (0 : ℝ) < (k.1 : ℝ) := by exact_mod_cast (by omega : 0 < k.1)
          positivity
        have hG_mem : ∀ t ∈ Icc t0 σ, MemI S (nsNonlin (w t) k) (getNS M G k.1 k.2) := fun t ht => by
          rw [hG_k k hk, hR_k k hk]
          have hfin := memI_ns2dFinNI hS hP (hcl t ht).1 (k := k)
          obtain ⟨r, hr_le, hr_mem⟩ := memI_ns2dTailRadI hS hM hs hC.le hP hk (hcl t ht).1 (hcl t ht).2
            (hsol.summable t ⟨ht.1, le_trans ht.2 hσ.2⟩ k hk'.1.1 hk'.2.1)
          have hrem : MemI S (nsNonlin (w t) k - nsFinNonlin M (w t) k) (iiSym (ns2dTailRadI S P M B k.1 k.2)) :=
            memI_sym hr_mem hr_le
          simpa using memI_add hfin hrem
        have hd_mem := duhamel_tube_memI hS hlam_pos hσ.1.le
          (fun t ht => by
            have hd := hsol.deriv t ⟨ht.1, le_trans ht.2 hσ.2⟩ k hk'.1.1 hk'.2.1
            simpa [nsRHS] using hd)
          (hX k hk) hG_mem
          ((hP.1 k hk).2.2.2.1 (σ - t0) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩)
          ((hP.1 k hk).2.2.2.2 (σ - t0) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩)
        have hmemT : MemI S (w σ k) (getNS M Tbox k.1 k.2) := by
          rw [hTbox_k k hk]; exact hd_mem σ ⟨hσ.1.le, le_rfl⟩
        exact hT_int_B k hk _ hmemT)
      -- Tail isolation condition
      (fun σ hσ hprev k hk heq => by
        by_cases h12 : 1 ≤ k.1 ∧ 1 ≤ k.2
        · have hkM : M < infNormN k := by
            simp only [nsFinModes, Finset.mem_product, Finset.mem_Icc, not_and_or, not_le] at hk
            unfold infNormN; rcases hk with (h | h) | (h | h) <;> omega
          have hcl := hclosed_step σ hσ hprev σ ⟨hσ.1.le, le_rfl⟩
          have hiso_k := ns2dTailIsoCheckI_sound hS hM hs hC.le hP hcl.1 hcl.2 hiso k hkM
            (hsol.summable σ ⟨hσ.1.le, hσ.2⟩ k h12.1 h12.2)
          have hr_pos : (0 : ℝ) < (infNormN k : ℝ) := by exact_mod_cast (by omega : 0 < infNormN k)
          have hwt_eq : wt k = (infNormN k : ℝ) ^ s := by
            have hmax : max (infNormN k) 1 = infNormN k := max_eq_left (le_trans hM (le_of_lt hkM))
            dsimp only [wt]; rw [hmax]
          simp only [x, nsZeroPad, h12.1, h12.2, and_self, ↓reduceIte, hwt_eq] at heq
          have hsq_ge : (infNormN k : ℝ) ^ 2 ≤ (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by
            unfold infNormN
            rcases le_total k.1 k.2 with hle | hle
            · rw [max_eq_right hle]; nlinarith
            · rw [max_eq_left hle]; nlinarith
          have hpow_s : (infNormN k : ℝ) ^ s = (infNormN k : ℝ) ^ 2 * (infNormN k : ℝ) ^ (s - 2) := by
            rw [← pow_add, show 2 + (s - 2) = s by omega]
          have hnonlin_lt : |nsNonlin (w σ) k| < ν * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) * |w σ k| := by
            have h1 : (infNormN k : ℝ) ^ (s - 2) * |nsNonlin (w σ) k| <
                ν * ((infNormN k : ℝ) ^ s * |w σ k|) := by
              rw [heq]; exact hiso_k
            have h2 : ν * ((infNormN k : ℝ) ^ s * |w σ k|) ≤
                ν * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) * (infNormN k : ℝ) ^ (s - 2) * |w σ k| := by
              rw [hpow_s]
              have hfac : 0 ≤ ν * (infNormN k : ℝ) ^ (s - 2) * |w σ k| := by positivity
              calc ν * ((infNormN k : ℝ) ^ 2 * (infNormN k : ℝ) ^ (s - 2) * |w σ k|)
                  = (infNormN k : ℝ) ^ 2 * (ν * (infNormN k : ℝ) ^ (s - 2) * |w σ k|) := by ring
                _ ≤ ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) * (ν * (infNormN k : ℝ) ^ (s - 2) * |w σ k|) := by gcongr
                _ = ν * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) * (infNormN k : ℝ) ^ (s - 2) * |w σ k| := by ring
            have h3 : (infNormN k : ℝ) ^ (s - 2) * |nsNonlin (w σ) k| <
                (infNormN k : ℝ) ^ (s - 2) * (ν * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) * |w σ k|) := by
              calc (infNormN k : ℝ) ^ (s - 2) * |nsNonlin (w σ) k|
                  < ν * ((infNormN k : ℝ) ^ s * |w σ k|) := h1
                _ ≤ ν * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) * (infNormN k : ℝ) ^ (s - 2) * |w σ k| := h2
                _ = (infNormN k : ℝ) ^ (s - 2) * (ν * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) * |w σ k|) := by ring
            exact lt_of_mul_lt_mul_left h3 (pow_nonneg hr_pos.le (s - 2))
          have hd := hsol.deriv σ ⟨hσ.1.le, hσ.2⟩ k h12.1 h12.2
          have hprev_lt : ∀ t ∈ Ico t0 σ, |w t k| < |w σ k| := fun t ht => by
            have h1 := (hprev t ht).2 k hk
            simp only [x, nsZeroPad, h12.1, h12.2, and_self, ↓reduceIte, hwt_eq] at h1
            rw [← heq] at h1
            exact lt_of_mul_lt_mul_left h1 (pow_nonneg hr_pos.le s)
          have hne0 : w σ k ≠ 0 := by
            intro h0; rw [h0, abs_zero, mul_zero] at heq; linarith
          rcases lt_or_gt_of_ne hne0 with hneg | hpos
          · -- w σ k < 0: derivative is strictly positive, contradicting w t k > w σ k for t < σ
            have hd_pos : 0 < nsRHS ν (w σ) k := by
              unfold nsRHS
              have habs : |w σ k| = -w σ k := abs_of_neg hneg
              rw [habs] at hnonlin_lt
              linarith [(abs_le.1 hnonlin_lt.le).1, neg_abs_le (nsNonlin (w σ) k),
                lt_of_abs_lt hnonlin_lt]
            have hlt_ev : ∀ᶠ t in nhdsWithin σ (Iio σ), w t k < w σ k := by
              have hslope := hd.tendsto_slope_zero_left
              have hpos_ev : ∀ᶠ d in nhdsWithin (0 : ℝ) (Iio 0), (0 : ℝ) < d⁻¹ * (w (σ + d) k - w σ k) :=
                hslope.eventually (lt_mem_nhds hd_pos)
              have hmap : Filter.Tendsto (fun t => t - σ) (nhdsWithin σ (Iio σ)) (nhdsWithin (0 : ℝ) (Iio 0)) := by
                refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
                · have hsub : Filter.Tendsto (fun t => t - σ) (nhdsWithin σ (Iio σ)) (nhds (σ - σ)) :=
                    ((continuous_id.sub continuous_const).tendsto σ).mono_left nhdsWithin_le_nhds
                  simpa using hsub
                · filter_upwards [self_mem_nhdsWithin] with t ht; exact sub_neg.2 (Set.mem_Iio.1 ht)
              filter_upwards [hmap.eventually hpos_ev, self_mem_nhdsWithin] with t ht_slope ht_lt
              have hsub_neg : t - σ < 0 := sub_neg.2 ht_lt
              have hinv_neg : (t - σ)⁻¹ < 0 := inv_lt_zero.2 hsub_neg
              have hadd : σ + (t - σ) = t := by ring
              rw [hadd] at ht_slope
              nlinarith
            have hne : (nhdsWithin σ (Ioo t0 σ)).NeBot :=
              mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo hσ.1.ne]; exact ⟨hσ.1.le, le_rfl⟩)
            have hIoo_sub : nhdsWithin σ (Ioo t0 σ) ≤ nhdsWithin σ (Iio σ) :=
              nhdsWithin_mono σ fun t ht => ht.2
            have hev2 : ∀ᶠ t in nhdsWithin σ (Ioo t0 σ), w t k < w σ k ∧ t ∈ Ico t0 σ := by
              filter_upwards [hIoo_sub hlt_ev, self_mem_nhdsWithin] with t h1 h2
              exact ⟨h1, h2.1.le, h2.2⟩
            obtain ⟨t, ht1, ht2⟩ := hev2.exists
            have habs_lt := hprev_lt t ht2
            rw [abs_of_neg hneg] at habs_lt
            linarith [neg_le_abs (w t k)]
          · -- w σ k > 0: derivative is strictly negative, contradicting w t k < w σ k for t < σ
            have hd_neg : nsRHS ν (w σ) k < 0 := by
              unfold nsRHS
              have habs : |w σ k| = w σ k := abs_of_pos hpos
              rw [habs] at hnonlin_lt
              linarith [(abs_lt.1 hnonlin_lt).2]
            have hgt_ev : ∀ᶠ t in nhdsWithin σ (Iio σ), w σ k < w t k := by
              have hslope := hd.tendsto_slope_zero_left
              have hneg_ev : ∀ᶠ d in nhdsWithin (0 : ℝ) (Iio 0), d⁻¹ * (w (σ + d) k - w σ k) < (0 : ℝ) :=
                hslope.eventually (gt_mem_nhds hd_neg)
              have hmap : Filter.Tendsto (fun t => t - σ) (nhdsWithin σ (Iio σ)) (nhdsWithin (0 : ℝ) (Iio 0)) := by
                refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
                · have hsub : Filter.Tendsto (fun t => t - σ) (nhdsWithin σ (Iio σ)) (nhds (σ - σ)) :=
                    ((continuous_id.sub continuous_const).tendsto σ).mono_left nhdsWithin_le_nhds
                  simpa using hsub
                · filter_upwards [self_mem_nhdsWithin] with t ht; exact sub_neg.2 (Set.mem_Iio.1 ht)
              filter_upwards [hmap.eventually hneg_ev, self_mem_nhdsWithin] with t ht_slope ht_lt
              have hsub_neg : t - σ < 0 := sub_neg.2 ht_lt
              have hinv_neg : (t - σ)⁻¹ < 0 := inv_lt_zero.2 hsub_neg
              have hadd : σ + (t - σ) = t := by ring
              rw [hadd] at ht_slope
              nlinarith
            have hne : (nhdsWithin σ (Ioo t0 σ)).NeBot :=
              mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo hσ.1.ne]; exact ⟨hσ.1.le, le_rfl⟩)
            have hIoo_sub : nhdsWithin σ (Ioo t0 σ) ≤ nhdsWithin σ (Iio σ) :=
              nhdsWithin_mono σ fun t ht => ht.2
            have hev2 : ∀ᶠ t in nhdsWithin σ (Ioo t0 σ), w σ k < w t k ∧ t ∈ Ico t0 σ := by
              filter_upwards [hIoo_sub hgt_ev, self_mem_nhdsWithin] with t h1 h2
              exact ⟨h1, h2.1.le, h2.2⟩
            obtain ⟨t, ht1, ht2⟩ := hev2.exists
            have habs_lt := hprev_lt t ht2
            rw [abs_of_pos hpos] at habs_lt
            linarith [le_abs_self (w t k)]
        · simp only [x, nsZeroPad, h12, ↓reduceIte, abs_zero, mul_zero] at heq; linarith)
    -- Now we have tube containment on all of [t0, t0 + h]; refine at t0 + h via duhamel_order2_memI
    have hB_all : ∀ t ∈ Icc t0 (t0 + h), ∀ k ∈ nsFinModes M, MemI S (w t k) (getNS M B k.1 k.2) := by
      intro t ht k hk
      have hk' := hk; simp only [nsFinModes, Finset.mem_product, Finset.mem_Icc] at hk'
      have h1 := (hexit t ht).1 k hk
      simp only [x, nsZeroPad, hk'.1.1, hk'.2.1, and_self, ↓reduceIte] at h1
      exact ⟨h1.1.le, h1.2.le⟩
    have htail_all : ∀ t ∈ Icc t0 (t0 + h), ∀ k : ℕ × ℕ, 1 ≤ k.1 → 1 ≤ k.2 → M < infNormN k →
        |w t k| ≤ C / (infNormN k : ℝ) ^ s := by
      intro t ht k hk1 hk2 hkM
      have hk_not : k ∉ nsFinModes M := by
        simp only [nsFinModes, Finset.mem_product, Finset.mem_Icc]
        unfold infNormN at hkM; omega
      have h1 := (hexit t ht).2 k hk_not
      have hwt_eq : wt k = (infNormN k : ℝ) ^ s := by
        have hmax : max (infNormN k) 1 = infNormN k := max_eq_left (le_trans hM (le_of_lt hkM))
        dsimp only [wt]; rw [hmax]
      simp only [x, nsZeroPad, hk1, hk2, and_self, ↓reduceIte, hwt_eq] at h1
      have hk_pos : (0 : ℝ) < (infNormN k : ℝ) ^ s := by
        have : (0 : ℝ) < (infNormN k : ℝ) := by exact_mod_cast (by omega : 0 < infNormN k)
        positivity
      rw [le_div_iff₀ hk_pos, mul_comm]; exact h1.le
    constructor
    · intro k hk
      have hk' := hk; simp only [nsFinModes, Finset.mem_product, Finset.mem_Icc] at hk'
      rw [← hXnext, getNS_map_modes M _ hk'.1.1 hk'.1.2 hk'.2.1 hk'.2.2]
      have hlam_pos : 0 < ν * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := by
        have : (0 : ℝ) < (k.1 : ℝ) := by exact_mod_cast (by omega : 0 < k.1)
        positivity
      have hG0_k : MemI S (nsFinNonlin M (w t0) k) (getNS M G0 k.1 k.2) := by
        rw [getNS_map_modes M _ hk'.1.1 hk'.1.2 hk'.2.1 hk'.2.2]
        exact memI_ns2dFinNI hS hP hX
      have hR_mem : ∀ t ∈ Icc t0 (t0 + h), MemI S (nsNonlin (w t) k - nsFinNonlin M (w t) k) (getNS M R k.1 k.2) := by
        intro t ht; rw [hR_k k hk]
        obtain ⟨r, hr_le, hr_mem⟩ := memI_ns2dTailRadI hS hM hs hC.le hP hk (hB_all t ht) (htail_all t ht)
          (hsol.summable t ht k hk'.1.1 hk'.2.1)
        exact memI_sym hr_mem hr_le
      have hDB_mem : ∀ t ∈ Icc t0 (t0 + h), ∀ j ∈ nsFinModes M, MemI S (nsRHS ν (w t) j) (getNS M DB j.1 j.2) := by
        intro t ht j hj
        have hj' := hj; simp only [nsFinModes, Finset.mem_product, Finset.mem_Icc] at hj'
        rw [getNS_map_modes M _ hj'.1.1 hj'.1.2 hj'.2.1 hj'.2.2]
        have hGj : MemI S (nsNonlin (w t) j) (getNS M G j.1 j.2) := by
          rw [hG_k j hj, hR_k j hj]
          have hfin := memI_ns2dFinNI hS hP (hB_all t ht) (k := j)
          obtain ⟨r, hr_le, hr_mem⟩ := memI_ns2dTailRadI hS hM hs hC.le hP hj (hB_all t ht) (htail_all t ht)
            (hsol.summable t ht j hj'.1.1 hj'.2.1)
          simpa using memI_add hfin (memI_sym hr_mem hr_le)
        have hlin := memI_mul hS (hP.2.1 j hj) (hB_all t ht j hj)
        have heq : nsRHS ν (w t) j = -(ν * ((j.1 : ℝ) ^ 2 + (j.2 : ℝ) ^ 2) * w t j) + nsNonlin (w t) j := by
          unfold nsRHS; ring
        rw [heq]; exact memI_add (memI_neg hlin) hGj
      have hDG_ex : ∀ t ∈ Icc t0 (t0 + h),
          ∃ d : ℝ, HasDerivAt (fun τ => nsFinNonlin M (w τ) k) d t ∧ MemI S d (getNS M DG k.1 k.2) := by
        intro t ht
        rw [getNS_map_modes M _ hk'.1.1 hk'.1.2 hk'.2.1 hk'.2.2]
        exact memI_ns2dFinNDerivI hS hP (hB_all t ht) (hDB_mem t ht)
          (fun j hj => by
            simp only [nsFinModes, Finset.mem_product, Finset.mem_Icc] at hj
            exact hsol.deriv t ht j hj.1.1 hj.2.1)
      choose dg hdg_deriv hdg_mem using hDG_ex
      exact duhamel_order2_memI (a := t0) (b := t0 + h) (g0 := fun t => nsFinNonlin M (w t) k)
        (r := fun t => nsNonlin (w t) k - nsFinNonlin M (w t) k)
        (dg := fun t => if ht : t ∈ Icc t0 (t0 + h) then dg t ht else 0)
        hS hlam_pos (by linarith)
        (fun t ht => by
          have hd := hsol.deriv t ht k hk'.1.1 hk'.2.1
          unfold nsRHS at hd
          convert hd using 1; ring)
        (fun t ht => by simpa [ht] using hdg_deriv t ht)
        (hX k hk) hG0_k hR_mem
        (fun t ht => by simpa [ht] using hdg_mem t ht)
        (by rw [add_sub_cancel_left]; exact (hP.1 k hk).1)
        (by rw [add_sub_cancel_left]; exact (hP.1 k hk).2.1)
        (by rw [add_sub_cancel_left]; exact (hP.1 k hk).2.2.1)
    · intro k hk1 hk2 hkM
      have hk_not : k ∉ nsFinModes M := by
        simp only [nsFinModes, Finset.mem_product, Finset.mem_Icc]
        unfold infNormN at hkM; omega
      have hwt_eq : wt k = (infNormN k : ℝ) ^ s := by
        have hmax : max (infNormN k) 1 = infNormN k := max_eq_left (le_trans hM (le_of_lt hkM))
        dsimp only [wt]; rw [hmax]
      have h1 := (hexit (t0 + h) ⟨by linarith, le_rfl⟩).2 k hk_not
      simpa [x, nsZeroPad, hk1, hk2, hwt_eq] using h1

private lemma tailRegular_mono' {ι : Type*} {wt : ι → ℝ} {w : ℝ → ι → ℝ} {a b c d : ℝ}
    (h : TailRegular wt w a b) (hac : a ≤ c) (hdb : d ≤ b) : TailRegular wt w c d :=
  ⟨fun t ht => h.decay t ⟨le_trans hac ht.1, le_trans ht.2 hdb⟩,
   fun t ht ε hε => by
     obtain ⟨δ, hδ, hc⟩ := h.unif_cont t ⟨le_trans hac ht.1, le_trans ht.2 hdb⟩ ε hε
     exact ⟨δ, hδ, fun t' ht' => hc t' ⟨le_trans hac ht'.1, le_trans ht'.2 hdb⟩⟩⟩

/-- Multi-step soundness of `ns2dRunLoopI`. -/
theorem ns2dRunLoopI_sound {S M s : ℕ} {ν h C : ℝ} {P : NS2DPrecomp} {w : ℝ → ℕ × ℕ → ℝ}
    (hS : 0 < S) (hν : 0 < ν) (hh : 0 < h) (hM : 1 ≤ M) (hs : 3 ≤ s) (hC : 0 < C)
    (hP : NS2DPrecompValid S ν h C M s P) :
    ∀ (n : ℕ) (t0 : ℝ) (X Xend : List II),
      IsNS2DVortSol ν w t0 (t0 + (n : ℝ) * h) →
      TailRegular (fun k : ℕ × ℕ => ((max (infNormN k) 1 : ℕ) : ℝ) ^ s) w t0 (t0 + (n : ℝ) * h) →
      (∀ k ∈ nsFinModes M, MemI S (w t0 k) (getNS M X k.1 k.2)) →
      (∀ k : ℕ × ℕ, 1 ≤ k.1 → 1 ≤ k.2 → M < infNormN k → (infNormN k : ℝ) ^ s * |w t0 k| < C) →
      ns2dRunLoopI S P M n X = some Xend →
      (∀ k ∈ nsFinModes M, MemI S (w (t0 + (n : ℝ) * h) k) (getNS M Xend k.1 k.2)) ∧
      (∀ k : ℕ × ℕ, 1 ≤ k.1 → 1 ≤ k.2 → M < infNormN k →
        (infNormN k : ℝ) ^ s * |w (t0 + (n : ℝ) * h) k| < C)
  | 0, t0, X, Xend, _, _, hX, htail, hloop => by
    simp only [ns2dRunLoopI, Option.some.injEq] at hloop
    subst hloop; rw [Nat.cast_zero, zero_mul, add_zero]; exact ⟨hX, htail⟩
  | n + 1, t0, X, Xend, hsol, hreg, hX, htail, hloop => by
    simp only [ns2dRunLoopI] at hloop
    cases hstep : ns2dVerifyStepI S P M X (ns2dFindTubeI S P M X) with
    | none => simp [hstep] at hloop
    | some X' =>
      simp only [hstep] at hloop
      have ht_le : t0 + h ≤ t0 + ((n + 1 : ℕ) : ℝ) * h := by push_cast; nlinarith
      have h1 := ns2dVerifyStepI_sound hS hν hh hM hs hC hP
        (isNS2DVortSol_mono hsol le_rfl ht_le)
        (tailRegular_mono' hreg le_rfl ht_le)
        hX htail hstep
      have heq : (t0 + h) + (n : ℝ) * h = t0 + ((n + 1 : ℕ) : ℝ) * h := by push_cast; ring
      have h2 := ns2dRunLoopI_sound hS hν hh hM hs hC hP n (t0 + h) X' Xend
        (isNS2DVortSol_mono hsol (by linarith) (by linarith))
        (tailRegular_mono' hreg (by linarith) (by linarith))
        h1.1 h1.2 hloop
      simpa [heq] using h2

/-- Multi-step soundness of `ns2dCertLoop`. -/
theorem ns2dCertLoop_sound {S M s : ℕ} {ν h C : ℝ} {P : NS2DPrecomp} {w : ℝ → ℕ × ℕ → ℝ}
    (hS : 0 < S) (hν : 0 < ν) (hh : 0 < h) (hM : 1 ≤ M) (hs : 3 ≤ s) (hC : 0 < C)
    (hP : NS2DPrecompValid S ν h C M s P) :
    ∀ (steps : List (List II × List II)) (t0 : ℝ) (X Xend : List II),
      IsNS2DVortSol ν w t0 (t0 + (steps.length : ℝ) * h) →
      TailRegular (fun k : ℕ × ℕ => ((max (infNormN k) 1 : ℕ) : ℝ) ^ s) w t0 (t0 + (steps.length : ℝ) * h) →
      (∀ k ∈ nsFinModes M, MemI S (w t0 k) (getNS M X k.1 k.2)) →
      (∀ k : ℕ × ℕ, 1 ≤ k.1 → 1 ≤ k.2 → M < infNormN k → (infNormN k : ℝ) ^ s * |w t0 k| < C) →
      ns2dCertLoop S P M X steps = some Xend →
      (∀ k ∈ nsFinModes M, MemI S (w (t0 + (steps.length : ℝ) * h) k) (getNS M Xend k.1 k.2)) ∧
      (∀ k : ℕ × ℕ, 1 ≤ k.1 → 1 ≤ k.2 → M < infNormN k →
        (infNormN k : ℝ) ^ s * |w (t0 + (steps.length : ℝ) * h) k| < C)
  | [], t0, X, Xend, _, _, hX, htail, hloop => by
    simp only [ns2dCertLoop, Option.some.injEq] at hloop
    subst hloop; simp only [List.length_nil, Nat.cast_zero, zero_mul, add_zero]; exact ⟨hX, htail⟩
  | (B, X') :: rest, t0, X, Xend, hsol, hreg, hX, htail, hloop => by
    simp only [ns2dCertLoop] at hloop
    cases hstep : ns2dVerifyStepI S P M X B with
    | none => simp [hstep] at hloop
    | some Xnext =>
      simp only [hstep] at hloop
      split_ifs at hloop with hsub
      have ht_le : t0 + h ≤ t0 + (((B, X') :: rest).length : ℝ) * h := by
        simp only [List.length_cons]; push_cast; nlinarith
      have h1 := ns2dVerifyStepI_sound hS hν hh hM hs hC hP
        (isNS2DVortSol_mono hsol le_rfl ht_le)
        (tailRegular_mono' hreg le_rfl ht_le)
        hX htail hstep
      have hX' : ∀ k ∈ nsFinModes M, MemI S (w (t0 + h) k) (getNS M X' k.1 k.2) := fun k hk => by
        have hk' := hk; simp only [nsFinModes, Finset.mem_product, Finset.mem_Icc] at hk'
        have hidx := nsIdx_lt hk'.1.1 hk'.1.2 hk'.2.1 hk'.2.2
        have hs_k := List.all_eq_true.1 hsub (nsIdx M k.1 k.2) (by rw [List.mem_range]; exact hidx)
        exact subsetI_sound hS hs_k (h1.1 k hk)
      have heq : (t0 + h) + (rest.length : ℝ) * h = t0 + (((B, X') :: rest).length : ℝ) * h := by
        simp only [List.length_cons]; push_cast; ring
      have h2 := ns2dCertLoop_sound hS hν hh hM hs hC hP rest (t0 + h) X' Xend
        (isNS2DVortSol_mono hsol (by linarith) (by linarith))
        (tailRegular_mono' hreg (by linarith) (by linarith))
        hX' h1.2 hloop
      simpa [heq] using h2

end RealFP.PDE

namespace RealFP

open RealFP.PDE Set

/-- **Soundness of the scaled-integer 2D Navier-Stokes vorticity PDE verifier.**

If `ns2dIntCheck ν h M s C nSteps scale X0 Y = true`, then ANY solution `w` of the full
infinite-dimensional 2D Navier-Stokes vorticity system on `[0, nSteps * h]` (in the odd-odd
sine-sine invariant subspace on `T²`) that satisfies `TailRegular` with weight `max(|k|_∞, 1)^s`,
starts in `X0` on modes `{1..M} × {1..M}`, and satisfies `|k|_∞^s |w(0, k)| < C` on all
high modes `|k|_∞ > M` stays within the target bounds `Y` on `{1..M} × {1..M}` and preserves
`|k|_∞^s |w(T, k)| < C` on all high modes at `T = nSteps * h`. -/
theorem ns2dInt_sound (ν h : ℚ) (M s : ℕ) (C : ℚ) (nSteps scale : ℕ)
    (X0 Y : List (ℚ × ℚ))
    (hcheck : ns2dIntCheck ν h M s C nSteps scale X0 Y = true)
    (w : ℝ → ℕ × ℕ → ℝ)
    (hsol : IsNS2DVortSol (ν : ℝ) w 0 ((nSteps : ℝ) * (h : ℝ)))
    (hreg : TailRegular (fun k : ℕ × ℕ => ((max (infNormN k) 1 : ℕ) : ℝ) ^ s) w 0 ((nSteps : ℝ) * (h : ℝ)))
    (hX0 : ∀ k ∈ nsFinModes M,
      let p := X0.getD (nsIdx M k.1 k.2) (0, 0)
      (p.1 : ℝ) ≤ w 0 k ∧ w 0 k ≤ (p.2 : ℝ))
    (htail0 : ∀ k : ℕ × ℕ, 1 ≤ k.1 → 1 ≤ k.2 → M < infNormN k → (infNormN k : ℝ) ^ s * |w 0 k| < (C : ℝ)) :
    (∀ k ∈ nsFinModes M,
      let q := Y.getD (nsIdx M k.1 k.2) (0, 0)
      (q.1 : ℝ) ≤ w ((nSteps : ℝ) * (h : ℝ)) k ∧ w ((nSteps : ℝ) * (h : ℝ)) k ≤ (q.2 : ℝ)) ∧
    (∀ k : ℕ × ℕ, 1 ≤ k.1 → 1 ≤ k.2 → M < infNormN k →
      (infNormN k : ℝ) ^ s * |w ((nSteps : ℝ) * (h : ℝ)) k| < (C : ℝ)) := by
  unfold ns2dIntCheck at hcheck
  split_ifs at hcheck with hparams
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, decide_eq_false_iff_not, not_not] at hparams
  obtain ⟨⟨⟨⟨⟨hνq, hhq⟩, hM⟩, hs⟩, hCq⟩, hS⟩ := hparams
  cases hmk : mkNS2DPrecomp scale ν h C M s with
  | none => simp [hmk] at hcheck
  | some P =>
    simp only [hmk] at hcheck
    set Xinit := X0.map fun p => iiOfRatInterval scale p.1 p.2
    cases hloop : ns2dRunLoopI scale P M nSteps Xinit with
    | none => simp [hloop] at hcheck
    | some Xend =>
      simp only [hloop] at hcheck
      have hP := mkNS2DPrecomp_valid hS hνq hhq hM hs hmk
      have hν : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast hνq
      have hh : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hhq
      have hC : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hCq
      have hXinit : ∀ k ∈ nsFinModes M, MemI scale (w 0 k) (getNS M Xinit k.1 k.2) := by
        intro k hk
        have h := hX0 k hk
        unfold getNS
        by_cases hlt : nsIdx M k.1 k.2 < X0.length
        · dsimp only [Xinit]; rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map]
          rw [List.getD_eq_getElem _ _ hlt] at h
          exact memI_ofRatInterval hS h.1 h.2
        · dsimp only [Xinit]; rw [List.getD_eq_default _ _ (by simp; omega)]
          rw [List.getD_eq_default _ _ (by omega)] at h
          dsimp only at h
          have hw0 : w 0 k = 0 := by norm_num at h; linarith
          rw [hw0]; exact memI_zero
      have hsol' : IsNS2DVortSol (ν : ℝ) w 0 (0 + (nSteps : ℝ) * (h : ℝ)) := by rwa [zero_add]
      have hreg' : TailRegular (fun k : ℕ × ℕ => ((max (infNormN k) 1 : ℕ) : ℝ) ^ s) w 0 (0 + (nSteps : ℝ) * (h : ℝ)) := by
        rwa [zero_add]
      have hrun := ns2dRunLoopI_sound (w := w) hS hν hh hM hs hC hP nSteps 0 Xinit Xend hsol' hreg' hXinit htail0 hloop
      refine ⟨fun k hk => ?_, by simpa only [zero_add] using hrun.2⟩
      have hk' := hk; simp only [nsFinModes, Finset.mem_product, Finset.mem_Icc] at hk'
      have hidx := nsIdx_lt hk'.1.1 hk'.1.2 hk'.2.1 hk'.2.2
      have hok := List.all_eq_true.1 hcheck (nsIdx M k.1 k.2) (by rw [List.mem_range]; exact hidx)
      simp only [Bool.and_eq_true] at hok
      have hmem : MemI scale (w ((nSteps : ℝ) * (h : ℝ)) k) (Xend.getD (nsIdx M k.1 k.2) iiZero) := by
        have h1 := hrun.1 k hk; rw [zero_add] at h1; exact h1
      exact ⟨leI_sound hS hok.1 (memI_ofRat hS (Y.getD (nsIdx M k.1 k.2) (0, 0)).1) hmem,
        leI_sound hS hok.2 hmem (memI_ofRat hS (Y.getD (nsIdx M k.1 k.2) (0, 0)).2)⟩

/-- **Soundness of the certificate-checking 2D Navier-Stokes vorticity PDE verifier.** -/
theorem ns2dCert_sound (ν h : ℚ) (M s : ℕ) (C : ℚ) (scale : ℕ)
    (X0 Y : List (ℚ × ℚ)) (cert : NS2DPrecomp × List (List II × List II))
    (hcheck : ns2dCertCheck ν h M s C scale X0 Y cert = true)
    (w : ℝ → ℕ × ℕ → ℝ)
    (hsol : IsNS2DVortSol (ν : ℝ) w 0 ((cert.2.length : ℝ) * (h : ℝ)))
    (hreg : TailRegular (fun k : ℕ × ℕ => ((max (infNormN k) 1 : ℕ) : ℝ) ^ s) w 0
      ((cert.2.length : ℝ) * (h : ℝ)))
    (hX0 : ∀ k ∈ nsFinModes M,
      let p := X0.getD (nsIdx M k.1 k.2) (0, 0)
      (p.1 : ℝ) ≤ w 0 k ∧ w 0 k ≤ (p.2 : ℝ))
    (htail0 : ∀ k : ℕ × ℕ, 1 ≤ k.1 → 1 ≤ k.2 → M < infNormN k → (infNormN k : ℝ) ^ s * |w 0 k| < (C : ℝ)) :
    (∀ k ∈ nsFinModes M,
      let q := Y.getD (nsIdx M k.1 k.2) (0, 0)
      (q.1 : ℝ) ≤ w ((cert.2.length : ℝ) * (h : ℝ)) k ∧ w ((cert.2.length : ℝ) * (h : ℝ)) k ≤ (q.2 : ℝ)) ∧
    (∀ k : ℕ × ℕ, 1 ≤ k.1 → 1 ≤ k.2 → M < infNormN k →
      (infNormN k : ℝ) ^ s * |w ((cert.2.length : ℝ) * (h : ℝ)) k| < (C : ℝ)) := by
  unfold ns2dCertCheck at hcheck
  split_ifs at hcheck with hparams
  dsimp only at hcheck
  split_ifs at hcheck with hpre
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, decide_eq_false_iff_not, not_not] at hparams
  obtain ⟨⟨⟨⟨⟨hνq, hhq⟩, hM⟩, hs⟩, hCq⟩, hS⟩ := hparams
  have hmk : mkNS2DPrecomp scale ν h C M s = some cert.1 := by
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, not_not] at hpre; exact hpre
  set Xinit := X0.map fun p => iiOfRatInterval scale p.1 p.2
  cases hloop : ns2dCertLoop scale cert.1 M Xinit cert.2 with
  | none => simp [hloop] at hcheck
  | some Xend =>
    simp only [hloop] at hcheck
    have hP := mkNS2DPrecomp_valid hS hνq hhq hM hs hmk
    have hν : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast hνq
    have hh : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hhq
    have hC : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hCq
    have hXinit : ∀ k ∈ nsFinModes M, MemI scale (w 0 k) (getNS M Xinit k.1 k.2) := by
      intro k hk
      have h := hX0 k hk
      unfold getNS
      by_cases hlt : nsIdx M k.1 k.2 < X0.length
      · dsimp only [Xinit]; rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map]
        rw [List.getD_eq_getElem _ _ hlt] at h
        exact memI_ofRatInterval hS h.1 h.2
      · dsimp only [Xinit]; rw [List.getD_eq_default _ _ (by simp; omega)]
        rw [List.getD_eq_default _ _ (by omega)] at h
        dsimp only at h
        have hw0 : w 0 k = 0 := by norm_num at h; linarith
        rw [hw0]; exact memI_zero
    have hsol' : IsNS2DVortSol (ν : ℝ) w 0 (0 + (cert.2.length : ℝ) * (h : ℝ)) := by rwa [zero_add]
    have hreg' : TailRegular (fun k : ℕ × ℕ => ((max (infNormN k) 1 : ℕ) : ℝ) ^ s) w 0 (0 + (cert.2.length : ℝ) * (h : ℝ)) := by
      rwa [zero_add]
    have hrun := ns2dCertLoop_sound (w := w) hS hν hh hM hs hC hP cert.2 0 Xinit Xend hsol' hreg' hXinit htail0 hloop
    refine ⟨fun k hk => ?_, by simpa only [zero_add] using hrun.2⟩
    have hk' := hk; simp only [nsFinModes, Finset.mem_product, Finset.mem_Icc] at hk'
    have hidx := nsIdx_lt hk'.1.1 hk'.1.2 hk'.2.1 hk'.2.2
    have hok := List.all_eq_true.1 hcheck (nsIdx M k.1 k.2) (by rw [List.mem_range]; exact hidx)
    simp only [Bool.and_eq_true] at hok
    have hmem : MemI scale (w ((cert.2.length : ℝ) * (h : ℝ)) k) (Xend.getD (nsIdx M k.1 k.2) iiZero) := by
      have h1 := hrun.1 k hk; rw [zero_add] at h1; exact h1
    exact ⟨leI_sound hS hok.1 (memI_ofRat hS (Y.getD (nsIdx M k.1 k.2) (0, 0)).1) hmem,
        leI_sound hS hok.2 hmem (memI_ofRat hS (Y.getD (nsIdx M k.1 k.2) (0, 0)).2)⟩

end RealFP
