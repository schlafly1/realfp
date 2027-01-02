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

end RealFP.PDE
