/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Multivariate polynomial Taylor models + exact Putinar SOS certificates (`docs/TAYLOR_SOS.md`).

On a box `B = ∏ [lᵢ, uᵢ]` with exact rational midpoints `mᵢ = (lᵢ + uᵢ) / 2` and half-widths
`hᵢ = (uᵢ - lᵢ) / 2 ≥ 0`, an `MTM` `⟨P, R⟩` represents the enclosure
`f(x) − P(x − m) ∈ (toI R).toSet` for all `x ∈ B`, where `P : RealFP.SOS.Poly` is a sparse
rational polynomial in the shifted variables `tᵢ = xᵢ − mᵢ ∈ [−hᵢ, hᵢ]` and `R : KI` is a
kernel binary64 interval remainder.

A `TSOSCert` tree combines fast interval leaves (`MCert`), binary64 midpoint splits, and
Taylor-model + Putinar SOS leaves (`tsos ord prec c cert`). Everything is kernel-checkable
(`decide +kernel`, standard axioms only).
-/
import RealFPMathlib.Touch
import RealFPMathlib.I128TM

open Interval64 Interval64.KF
open RealFP.SOS
open Finset

namespace RealFP.TaylorSOS

/-! ### Computable multivariate Taylor models -/

/-- Multivariate Taylor model on a shifted box `tᵢ = xᵢ − mᵢ ∈ [−hᵢ, hᵢ]`:
exact sparse rational polynomial `P` in `t` plus kernel binary64 interval remainder `R`. -/
structure MTM where
  P : RealFP.SOS.Poly
  R : KI
  deriving Repr, Inhabited

/-- Round a rational to a dyadic rational with denominator `2^prec` (if `prec = 0`, exact).
Soundness does not depend on the rounding accuracy because the exact difference
`q - roundDyadic prec q` is absorbed into the interval remainder `R`. -/
def roundDyadic (prec : Nat) (q : Rat) : Rat :=
  if prec == 0 then q
  else
    let s : Nat := 2 ^ prec
    mkRat ((q.num * (s : Int)) / (q.den : Int)) s

/-- Range enclosure of a monomial `t_k^{e_0} t_{k+1}^{e_1} ⋯` on `|t_j| ≤ hs[j]`. -/
def monRangeFrom (hs : List Rat) : Nat → Mon → KI
  | _, [] => KI.one
  | k, e :: m =>
    let h := hs.getD k 0
    let base :=
      if e == 0 then KI.one
      else if e % 2 == 0 then KI.ofRatInterval 0 (h ^ e)
      else KI.ofRatInterval (-(h ^ e)) (h ^ e)
    KI.mul base (monRangeFrom hs (k + 1) m)

def monRange (hs : List Rat) (m : Mon) : KI := monRangeFrom hs 0 m

/-- Range enclosure of a sparse polynomial on `|t_j| ≤ hs[j]`. -/
def polyRange (hs : List Rat) : SOS.Poly → KI
  | [] => zeroK
  | t :: p => KI.add (KI.mul (KI.ofRat t.2) (monRange hs t.1)) (polyRange hs p)

/-- Total degree of a monomial. -/
def monDeg : Mon → Nat
  | [] => 0
  | e :: m => e + monDeg m

/-- Check whether a monomial is constant (all exponents zero). -/
def monIsConst : Mon → Bool
  | [] => true
  | e :: m => (e == 0) && monIsConst m

/-- Split a sparse polynomial into its constant term `c₀` and zero-constant tail `pTail`. -/
def polySplitConst : SOS.Poly → Rat × SOS.Poly
  | [] => (0, [])
  | t :: p =>
    let (c0, pt) := polySplitConst p
    if monIsConst t.1 then (t.2 + c0, pt) else (c0, t :: pt)

/-- Symmetric interval `[-r, r]` in `KI`. -/
def pmKI (r : Rat) : KI := KI.ofRatInterval (-r) r

/-- Upper bound `max |lo| |hi|` for a finite `KI`. -/
def magKI (X : KI) : Option Rat :=
  if !isNaN X.lo && !isNaN X.hi then
    match Spec.bitsToRat? (UInt64.ofNat X.lo), Spec.bitsToRat? (UInt64.ofNat X.hi) with
    | some lo, some hi => some (Max.max |lo| |hi|)
    | _, _ => none
  else none

/-- Check that a finite `KI` has strictly positive lower bound. -/
def posKI (X : KI) : Bool :=
  if !isNaN X.lo && !isNaN X.hi then
    match Spec.bitsToRat? (UInt64.ofNat X.lo) with
    | some lo => decide (0 < lo)
    | none => false
  else false

def MTM.whole : MTM := ⟨[], KI.whole⟩

def MTM.constQ (q : Rat) : MTM := ⟨Poly.const q, zeroK⟩

def MTM.constKI (prec : Nat) (X : KI) : MTM :=
  if !isNaN X.lo && !isNaN X.hi then
    match Spec.bitsToRat? (UInt64.ofNat X.lo), Spec.bitsToRat? (UInt64.ofNat X.hi) with
    | some lo, some hi =>
      let q := roundDyadic prec ((lo + hi) / 2)
      ⟨Poly.const q, KI.sub X (KI.ofRat q)⟩
    | _, _ => ⟨[], X⟩
  else ⟨[], X⟩

def MTM.var (ms : List Rat) (i : Nat) : MTM :=
  ⟨Poly.add (Poly.const (ms.getD i 0)) [(Mon.var i, 1)], zeroK⟩

def MTM.add (A B : MTM) : MTM := ⟨Poly.add A.P B.P, KI.add A.R B.R⟩

def MTM.scaleQ (q : Rat) (A : MTM) : MTM :=
  ⟨Poly.scale [] q A.P, KI.mul (KI.ofRat q) A.R⟩

def MTM.neg (A : MTM) : MTM := MTM.scaleQ (-1) A

def MTM.sub (A B : MTM) : MTM := ⟨Poly.sub A.P B.P, KI.sub A.R B.R⟩

def MTM.addR (A : MTM) (X : KI) : MTM := ⟨A.P, KI.add A.R X⟩

/-- Truncate terms of total degree `> ord` into `R` and round kept coefficients to `prec` bits. -/
def truncPoly (ord prec : Nat) (hs : List Rat) : SOS.Poly → SOS.Poly × KI
  | [] => ([], zeroK)
  | t :: p =>
    let (p', r') := truncPoly ord prec hs p
    if monDeg t.1 ≤ ord then
      let q := roundDyadic prec t.2
      let err := t.2 - q
      let rErr := if err == 0 then r' else KI.add (KI.mul (KI.ofRat err) (monRange hs t.1)) r'
      (Poly.ins t.1 q p', rErr)
    else
      (p', KI.add (KI.mul (KI.ofRat t.2) (monRange hs t.1)) r')

def MTM.trunc (ord prec : Nat) (hs : List Rat) (A : MTM) : MTM :=
  let (p', r') := truncPoly ord prec hs A.P
  ⟨p', KI.add A.R r'⟩

def MTM.mul (ord prec : Nat) (hs : List Rat) (A B : MTM) : MTM :=
  let rA := polyRange hs A.P
  let rB := polyRange hs B.P
  let rem := KI.add (KI.mul rA B.R) (KI.add (KI.mul rB A.R) (KI.mul A.R B.R))
  MTM.trunc ord prec hs ⟨Poly.mul A.P B.P, rem⟩

def MTM.pow (ord prec : Nat) (hs : List Rat) (A : MTM) : Nat → MTM
  | 0 => MTM.constQ 1
  | n + 1 => MTM.mul ord prec hs (MTM.pow ord prec hs A n) A

/-- Horner evaluation `∑ cₖ Gᵏ`. -/
def MTM.ser (ord prec : Nat) (hs : List Rat) (G : MTM) : List Rat → MTM
  | [] => MTM.constQ 0
  | c :: cs => MTM.add (MTM.constQ c) (MTM.mul ord prec hs G (MTM.ser ord prec hs G cs))

/-- Generalized binomial coefficients `C(1/2, k)` for `√(1 + u)`. -/
def binomHalf : Nat → Rat
  | 0 => 1
  | k + 1 => binomHalf k * ((1 : Rat) / 2 - (k : Rat)) / ((k + 1 : Nat) : Rat)

/-- Alternating series coefficients for `atan u = ∑ (-1)^k u^{2k+1} / (2k+1)`. -/
def atanCoef (k : Nat) : Rat :=
  if k % 2 == 1 then (-1) ^ (k / 2) / (k : Rat) else 0

/-- Remainder bound for `√(1 + u) - ∑_{k=0}^N C(1/2, k) u^k` on `|u| ≤ r < 1`. -/
def sqrtRem (r : Rat) (N : Nat) : Rat :=
  ((N + 1 : Nat) : Rat) * |binomHalf (N + 1)| * r ^ (N + 1) * (1 + r) / ((1 - r) ^ 2)

def MTM.exp (ord prec : Nat) (hs : List Rat) (A : MTM) : MTM :=
  let (c0, pt) := polySplitConst A.P
  let G : MTM := ⟨pt, A.R⟩
  match magKI (KI.add (polyRange hs G.P) G.R) with
  | some r =>
    if r ≤ 1 then
      let E0 := MTM.constKI prec (KI.exp (KI.ofRat c0))
      let cs := Interval128.Dy.coefs Interval128.Dy.expCoef 0 (ord + 1)
      let E := (MTM.ser ord prec hs G cs).addR (pmKI (Interval128.Dy.expRem r (ord + 1)))
      MTM.mul ord prec hs E0 E
    else MTM.whole
  | none => MTM.whole

def MTM.sinCos (cosQ : Bool) (ord prec : Nat) (hs : List Rat) (A : MTM) : MTM :=
  let (c0, pt) := polySplitConst A.P
  let G : MTM := ⟨pt, A.R⟩
  match magKI (KI.add (polyRange hs G.P) G.R) with
  | some r =>
    if r ≤ 1 then
      let S0 := MTM.constKI prec (KI.sin (KI.ofRat c0))
      let C0 := MTM.constKI prec (KI.cos (KI.ofRat c0))
      let b := pmKI (Interval128.Dy.expRem r (ord + 1))
      let cg := (MTM.ser ord prec hs G (Interval128.Dy.coefs Interval128.Dy.cosCoef 0 (ord + 1))).addR b
      let sg := (MTM.ser ord prec hs G (Interval128.Dy.coefs Interval128.Dy.sinCoef 0 (ord + 1))).addR b
      if cosQ then MTM.sub (MTM.mul ord prec hs C0 cg) (MTM.mul ord prec hs S0 sg)
      else MTM.add (MTM.mul ord prec hs S0 cg) (MTM.mul ord prec hs C0 sg)
    else MTM.whole
  | none => MTM.whole

def MTM.sinh (ord prec : Nat) (hs : List Rat) (A : MTM) : MTM :=
  MTM.scaleQ (1 / 2) (MTM.sub (MTM.exp ord prec hs A) (MTM.exp ord prec hs (MTM.neg A)))

def MTM.cosh (ord prec : Nat) (hs : List Rat) (A : MTM) : MTM :=
  MTM.scaleQ (1 / 2) (MTM.add (MTM.exp ord prec hs A) (MTM.exp ord prec hs (MTM.neg A)))

def MTM.inv (ord prec : Nat) (hs : List Rat) (A : MTM) : MTM :=
  let (c0, pt) := polySplitConst A.P
  if c0 == 0 then MTM.whole
  else
    let G : MTM := ⟨pt, A.R⟩
    let U := MTM.scaleQ (1 / c0) G
    match magKI (KI.add (polyRange hs U.P) U.R) with
    | some r =>
      if r < 1 then
        let cs := Interval128.Dy.coefs Interval128.Dy.geoCoef 0 (ord + 1)
        let S := (MTM.ser ord prec hs U cs).addR (pmKI (r ^ (ord + 1) / (1 - r)))
        MTM.scaleQ (1 / c0) S
      else MTM.whole
    | none => MTM.whole

def MTM.log (ord prec : Nat) (hs : List Rat) (A : MTM) : MTM :=
  let (c0, pt) := polySplitConst A.P
  if c0 ≤ 0 then MTM.whole
  else
    let G : MTM := ⟨pt, A.R⟩
    let U := MTM.scaleQ (1 / c0) G
    match magKI (KI.add (polyRange hs U.P) U.R) with
    | some r =>
      if r < 1 then
        let L0 := MTM.constKI prec (KI.log (KI.ofRat c0))
        let cs := Interval128.Dy.coefs Interval128.Dy.lnCoef 0 (ord + 2)
        let S := (MTM.ser ord prec hs U cs).addR (pmKI (r ^ (ord + 2) / (1 - r)))
        MTM.add L0 S
      else MTM.whole
    | none => MTM.whole

def MTM.sqrt (ord prec : Nat) (hs : List Rat) (A : MTM) : MTM :=
  let (c0, pt) := polySplitConst A.P
  if c0 ≤ 0 then MTM.whole
  else
    let G : MTM := ⟨pt, A.R⟩
    let U := MTM.scaleQ (1 / c0) G
    match magKI (KI.add (polyRange hs U.P) U.R) with
    | some r =>
      if r < 1 then
        let S0 := MTM.constKI prec (KI.sqrt (KI.ofRat c0))
        let cs := Interval128.Dy.coefs binomHalf 0 (ord + 1)
        let S := (MTM.ser ord prec hs U cs).addR (pmKI (sqrtRem r ord))
        MTM.mul ord prec hs S0 S
      else MTM.whole
    | none => MTM.whole

def MTM.atan (ord prec : Nat) (hs : List Rat) (A : MTM) : MTM :=
  let (c0, pt) := polySplitConst A.P
  let G : MTM := ⟨pt, A.R⟩
  let dRange := KI.add (polyRange hs G.P) G.R
  let denomRange := KI.add KI.one (KI.mul (KI.ofRat c0) (KI.add (KI.ofRat c0) dRange))
  if !posKI denomRange then MTM.whole
  else
    let denomTM := MTM.add (MTM.constQ (1 + c0 * c0)) (MTM.scaleQ c0 G)
    let U := MTM.mul ord prec hs G (MTM.inv ord prec hs denomTM)
    match magKI (KI.add (polyRange hs U.P) U.R) with
    | some r =>
      let m := ord / 2 + 1
      let A0 := MTM.constKI prec (KI.atan (KI.ofRat c0))
      let cs := Interval128.Dy.coefs atanCoef 0 (2 * m)
      let S := (MTM.ser ord prec hs U cs).addR (pmKI (r ^ (2 * m + 1) / ((2 * m + 1 : Nat) : Rat)))
      MTM.add A0 S
    | none => MTM.whole

/-- Evaluate an `IExpr` to a multivariate Taylor model on the box with midpoints `ms` and
half-widths `hs`. -/
def mtmEval (ord prec : Nat) (ms hs : List Rat) : IExpr → MTM
  | .var i => MTM.var ms i
  | .rat q => MTM.constQ q
  | .pi => MTM.constKI prec KI.pi
  | .add a b => MTM.add (mtmEval ord prec ms hs a) (mtmEval ord prec ms hs b)
  | .sub a b => MTM.sub (mtmEval ord prec ms hs a) (mtmEval ord prec ms hs b)
  | .mul a b => MTM.mul ord prec hs (mtmEval ord prec ms hs a) (mtmEval ord prec ms hs b)
  | .div a b => MTM.mul ord prec hs (mtmEval ord prec ms hs a) (MTM.inv ord prec hs (mtmEval ord prec ms hs b))
  | .neg a => MTM.neg (mtmEval ord prec ms hs a)
  | .inv a => MTM.inv ord prec hs (mtmEval ord prec ms hs a)
  | .pow a n => MTM.pow ord prec hs (mtmEval ord prec ms hs a) n
  | .exp a => MTM.exp ord prec hs (mtmEval ord prec ms hs a)
  | .log a => MTM.log ord prec hs (mtmEval ord prec ms hs a)
  | .sin a => MTM.sinCos false ord prec hs (mtmEval ord prec ms hs a)
  | .cos a => MTM.sinCos true ord prec hs (mtmEval ord prec ms hs a)
  | .sinh a => MTM.sinh ord prec hs (mtmEval ord prec ms hs a)
  | .cosh a => MTM.cosh ord prec hs (mtmEval ord prec ms hs a)
  | .sqrt a => MTM.sqrt ord prec hs (mtmEval ord prec ms hs a)
  | .atan a => MTM.atan ord prec hs (mtmEval ord prec ms hs a)
  | _ => MTM.whole

/-! ### Shifted box extraction and Taylor-SOS certificate tree -/

/-- Exact midpoints `mᵢ = (lᵢ + uᵢ)/2` and half-widths `hᵢ = (uᵢ - lᵢ)/2 ≥ 0` of `env`. -/
def boxMidHalf? : List KI → Option (List Rat × List Rat)
  | [] => some ([], [])
  | X :: rest =>
    if !isNaN X.lo && !isNaN X.hi then
      match Spec.bitsToRat? (UInt64.ofNat X.lo), Spec.bitsToRat? (UInt64.ofNat X.hi),
            boxMidHalf? rest with
      | some l, some u, some (ms, hs) =>
        if l ≤ u then some (((l + u) / 2) :: ms, ((u - l) / 2) :: hs) else none
      | _, _, _ => none
    else none

/-- Shifted box constraints `tᵢ + hᵢ ≥ 0` and `hᵢ - tᵢ ≥ 0`. -/
def shiftedBoxPolysFrom : Nat → List Rat → List SOS.Poly
  | _, [] => []
  | i, h :: rest =>
    let ti : SOS.Poly := [(Mon.var i, 1)]
    Poly.add ti (Poly.const h) :: Poly.sub (Poly.const h) ti :: shiftedBoxPolysFrom (i + 1) rest

def shiftedBoxPolys (hs : List Rat) : List SOS.Poly := shiftedBoxPolysFrom 0 hs

/-- Check a Taylor-model + Putinar SOS leaf on `env`. -/
def tsosOK (e : IExpr) (g : KI → Bool) (upper : Bool) (ord prec : Nat) (c : Rat)
    (cert : RealFP.SOS.Cert) (env : List KI) : Bool :=
  g (KI.ofRat c) &&
  match boxMidHalf? env with
  | some (ms, hs) =>
    let A := mtmEval ord prec ms hs e
    if !isNaN A.R.lo && !isNaN A.R.hi then
      match Spec.bitsToRat? (UInt64.ofNat A.R.lo), Spec.bitsToRat? (UInt64.ofNat A.R.hi) with
      | some rLo, some rHi =>
        let gs := shiftedBoxPolys hs
        let pTarget :=
          if upper then Poly.sub (Poly.const (c - rHi)) A.P
          else Poly.add A.P (Poly.const (rLo - c))
        cert.checkPoly pTarget gs
      | _, _ => false
    else false
  | none => false

/-- Bisection tree with ordinary interval leaves (`m`), midpoint splits (`split`), and
Taylor-model + Putinar SOS leaves (`tsos`). -/
inductive TSOSCert where
  | m (c : MCert)
  | split (i : Nat) (m : Nat) (l r : TSOSCert)
  | tsos (ord prec : Nat) (c : Rat) (cert : RealFP.SOS.Cert)
  deriving Repr, Inhabited

set_option linter.concreteInstances false in
def checkTSOS [ExtTbl] (e : IExpr) (g : KI → Bool) (upper : Bool) : TSOSCert → List KI → Bool
  | .m c, env => checkM e g upper c env
  | .split i m l r, env =>
    !isNaN m && Nat.blt m (2 ^ 64) &&
      checkTSOS e g upper l (env.set i ⟨(env.getD i zeroK).lo, m⟩) &&
      checkTSOS e g upper r (env.set i ⟨m, (env.getD i zeroK).hi⟩)
  | .tsos ord prec c cert, env => tsosOK e g upper ord prec c cert env

/-! ### Kernel soundness proofs -/

noncomputable section

open RealFP RealFP.I128Q Interval64 Interval64.KF RealFP.SOS

/-- Point `xs` lies in the shifted box `|xsᵢ - msᵢ| ≤ hsᵢ`. -/
def InShiftedBox (xs : List ℝ) (ms hs : List ℚ) : Prop :=
  ∀ i : ℕ, |xs.getD i 0 - (ms.getD i 0 : ℝ)| ≤ (hs.getD i 0 : ℝ)

/-- Shifted coordinate environment `tᵢ = xsᵢ - msᵢ`. -/
def shiftEnv (xs : List ℝ) (ms : List ℚ) : ℕ → ℝ :=
  fun i => xs.getD i 0 - (ms.getD i 0 : ℝ)

/-- Soundness invariant for a multivariate Taylor model `A = ⟨P, R⟩` of `f`. -/
def MTMok (ms hs : List ℚ) (f : List ℝ → ℝ) (A : MTM) : Prop :=
  WF A.R ∧
  ∀ xs : List ℝ, InShiftedBox xs ms hs →
    f xs - A.P.eval (shiftEnv xs ms) ∈ (toI A.R).toSet

theorem MTMok.congr {ms hs : List ℚ} {f g : List ℝ → ℝ} {A : MTM}
    (h : MTMok ms hs f A) (heq : ∀ xs, InShiftedBox xs ms hs → f xs = g xs) :
    MTMok ms hs g A :=
  ⟨h.1, fun xs hx => by rw [← heq xs hx]; exact h.2 xs hx⟩

/-! #### Basic helper lemmas on `KI` -/

theorem zero_mem_zeroK : (0 : ℝ) ∈ (toI zeroK).toSet := by
  have h := (ofRat_toI 0).1
  have h0 : KI.ofRat 0 = zeroK := by decide
  rw [h0, toI_zeroK] at h
  rw [toI_zeroK, h]
  simpa using mem_toSet_ofRat (0 : ℚ)

theorem one_mem_oneK : (1 : ℝ) ∈ (toI KI.one).toSet := by
  have h1 : KI.ofRat 1 = KI.one := by decide +kernel
  have h := (ofRat_toI 1).1
  rw [h1] at h
  rw [h]
  simpa using mem_toSet_ofRat (1 : ℚ)

theorem mem_whole (x : ℝ) : x ∈ (toI KI.whole).toSet := by
  rw [toI_whole]
  exact RealFP.mem_toSet_whole x

theorem bitsToRat_bounds {X : KI} {lo hi : ℚ} (hW : WF X)
    (hnl : isNaN X.lo = false) (hnh : isNaN X.hi = false)
    (hlo : Spec.bitsToRat? (UInt64.ofNat X.lo) = some lo)
    (hhi : Spec.bitsToRat? (UInt64.ofNat X.hi) = some hi)
    {x : ℝ} (hx : x ∈ (toI X).toSet) :
    (lo : ℝ) ≤ x ∧ x ≤ (hi : ℝ) := by
  have hl' : Spec.bitsToRat? (toI X).lo.toBits = some lo := by
    show Spec.bitsToRat? (toF X.lo).toBits = some lo
    rw [toBits_toF_of_not_nan hW.1 hnl]; exact hlo
  have hu' : Spec.bitsToRat? (toI X).hi.toBits = some hi := by
    show Spec.bitsToRat? (toF X.hi).toBits = some hi
    rw [toBits_toF_of_not_nan hW.2 hnh]; exact hhi
  exact ⟨mt_le_of_mem_lo hl' hx, mt_ge_of_mem_hi hu' hx⟩

theorem magKI_le {X : KI} {r : ℚ} (hW : WF X) (hm : magKI X = some r)
    {x : ℝ} (hx : x ∈ (toI X).toSet) : |x| ≤ (r : ℝ) := by
  unfold magKI at hm
  split at hm
  · rename_i hnn
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnn
    cases hlo : Spec.bitsToRat? (UInt64.ofNat X.lo) <;>
    cases hhi : Spec.bitsToRat? (UInt64.ofNat X.hi) <;>
    simp only [hlo, hhi, reduceCtorEq, Option.some.injEq] at hm
    rename_i lo hi
    subst hm
    have ⟨hl, hh⟩ := bitsToRat_bounds hW hnn.1 hnn.2 hlo hhi hx
    push_cast
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (lo : ℝ), le_max_left |(lo : ℝ)| |(hi : ℝ)|]
    · linarith [le_abs_self (hi : ℝ), le_max_right |(lo : ℝ)| |(hi : ℝ)|]
  · simp at hm

theorem posKI_pos {X : KI} (hW : WF X) (hp : posKI X = true)
    {x : ℝ} (hx : x ∈ (toI X).toSet) : 0 < x := by
  unfold posKI at hp
  split at hp
  · rename_i hnn
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnn
    cases hlo : Spec.bitsToRat? (UInt64.ofNat X.lo) with
    | none => simp [hlo] at hp
    | some lo =>
      simp only [hlo, decide_eq_true_eq] at hp
      have hl' : Spec.bitsToRat? (toI X).lo.toBits = some lo := by
        show Spec.bitsToRat? (toF X.lo).toBits = some lo
        rw [toBits_toF_of_not_nan hW.1 hnn.1]; exact hlo
      have hl : (lo : ℝ) ≤ x := mt_le_of_mem_lo hl' hx
      have hlo0 : (0 : ℝ) < (lo : ℝ) := by exact_mod_cast hp
      linarith
  · simp at hp

theorem mem_pmKI {r : ℚ} {x : ℝ} (hx : |x| ≤ (r : ℝ)) : x ∈ (toI (pmKI r)).toSet := by
  rw [pmKI, (ofRatInterval_toI (-r) r).1]
  have ⟨h1, h2⟩ := abs_le.1 hx
  exact mem_toSet_ofRatInterval (by push_cast; exact h1) h2

theorem wf_pmKI (r : ℚ) : WF (pmKI r) := (ofRatInterval_toI (-r) r).2

/-! #### Unconditional WF + range soundness -/

theorem monRangeFrom_wf (hs : List ℚ) : ∀ (k : ℕ) (m : Mon), WF (monRangeFrom hs k m)
  | _, [] => wf_one
  | k, e :: m => by
    unfold monRangeFrom
    refine mul_wf ?_ (monRangeFrom_wf hs (k + 1) m)
    split
    · exact wf_one
    · split
      · exact (ofRatInterval_toI _ _).2
      · exact (ofRatInterval_toI _ _).2

theorem polyRange_wf (hs : List ℚ) : ∀ p : SOS.Poly, WF (polyRange hs p)
  | [] => wf_zeroK
  | u :: p => add_wf (mul_wf (ofRat_toI u.2).2 (monRangeFrom_wf hs 0 u.1)) (polyRange_wf hs p)

theorem truncPoly_wf (ord prec : Nat) (hs : List ℚ) :
    ∀ p : SOS.Poly, WF (truncPoly ord prec hs p).2
  | [] => wf_zeroK
  | u :: p => by
    have ih := truncPoly_wf ord prec hs p
    unfold truncPoly; dsimp only
    split
    · split
      · exact ih
      · exact add_wf (mul_wf (ofRat_toI _).2 (monRangeFrom_wf hs 0 u.1)) ih
    · exact add_wf (mul_wf (ofRat_toI _).2 (monRangeFrom_wf hs 0 u.1)) ih

theorem monRangeFrom_mem (hs : List ℚ) (t : ℕ → ℝ) (ht : ∀ i, |t i| ≤ (hs.getD i 0 : ℝ)) :
    ∀ (k : ℕ) (m : Mon), Mon.evalFrom t k m ∈ (toI (monRangeFrom hs k m)).toSet
  | _, [] => one_mem_oneK
  | k, e :: m => by
    have ih := monRangeFrom_mem hs t ht (k + 1) m
    unfold monRangeFrom Mon.evalFrom
    set h := hs.getD k 0
    have htk : |t k| ≤ (h : ℝ) := ht k
    have hbase : WF (if e == 0 then KI.one
        else if e % 2 == 0 then KI.ofRatInterval 0 (h ^ e)
        else KI.ofRatInterval (-(h ^ e)) (h ^ e)) ∧
      t k ^ e ∈ (toI (if e == 0 then KI.one
        else if e % 2 == 0 then KI.ofRatInterval 0 (h ^ e)
        else KI.ofRatInterval (-(h ^ e)) (h ^ e))).toSet := by
      split
      · rename_i he0
        simp only [beq_iff_eq] at he0
        subst he0; simp only [pow_zero]; exact ⟨wf_one, one_mem_oneK⟩
      · split
        · rename_i he2
          simp only [beq_iff_eq] at he2
          have hpow_nn : 0 ≤ t k ^ e := by
            obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero he2
            rw [hq, pow_mul]; positivity
          have hpow_le : t k ^ e ≤ (h : ℝ) ^ e := by
            have := pow_le_pow_left₀ (abs_nonneg _) htk e
            rw [← abs_pow] at this
            exact le_trans (le_abs_self _) this
          refine ⟨(ofRatInterval_toI 0 (h ^ e)).2, ?_⟩
          rw [(ofRatInterval_toI 0 (h ^ e)).1]
          exact mem_toSet_ofRatInterval (by push_cast; exact hpow_nn) (by push_cast; exact hpow_le)
        · have hpow_abs : |t k ^ e| ≤ (h : ℝ) ^ e := by
            rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) htk e
          have ⟨h1, h2⟩ := abs_le.1 hpow_abs
          refine ⟨(ofRatInterval_toI (-(h ^ e)) (h ^ e)).2, ?_⟩
          rw [(ofRatInterval_toI (-(h ^ e)) (h ^ e)).1]
          exact mem_toSet_ofRatInterval (by push_cast; exact h1) (by push_cast; exact h2)
    rw [mul_toI hbase.1 (monRangeFrom_wf hs (k + 1) m)]
    exact mem_toSet_mul hbase.2 ih

theorem polyRange_mem (hs : List ℚ) (t : ℕ → ℝ) (ht : ∀ i, |t i| ≤ (hs.getD i 0 : ℝ)) :
    ∀ p : SOS.Poly, p.eval t ∈ (toI (polyRange hs p)).toSet
  | [] => zero_mem_zeroK
  | u :: p => by
    have ih := polyRange_mem hs t ht p
    have hm := monRangeFrom_mem hs t ht 0 u.1
    have hc := ofRat_toI u.2
    unfold polyRange monRange Poly.eval
    rw [add_toI (mul_wf hc.2 (monRangeFrom_wf hs 0 u.1)) (polyRange_wf hs p),
      mul_toI hc.2 (monRangeFrom_wf hs 0 u.1)]
    exact add_mem_toSet (mem_toSet_mul (hc.1 ▸ mem_toSet_ofRat u.2) hm) ih

theorem monIsConst_evalFrom (env : ℕ → ℝ) :
    ∀ (k : ℕ) (m : Mon), monIsConst m = true → Mon.evalFrom env k m = 1
  | _, [], _ => rfl
  | k, e :: m, h => by
    simp only [monIsConst, Bool.and_eq_true, beq_iff_eq] at h
    simp only [Mon.evalFrom, h.1, pow_zero, one_mul]
    exact monIsConst_evalFrom env (k + 1) m h.2

theorem polySplitConst_eval (env : ℕ → ℝ) :
    ∀ p : SOS.Poly, p.eval env = ((polySplitConst p).1 : ℝ) + (polySplitConst p).2.eval env
  | [] => by simp [polySplitConst, Poly.eval]
  | t :: p => by
    have ih := polySplitConst_eval env p
    unfold polySplitConst; dsimp only
    split
    · rename_i hc
      have hm1 : t.1.eval env = 1 := monIsConst_evalFrom env 0 t.1 hc
      simp only [Poly.eval, hm1, mul_one, Rat.cast_add]; linarith
    · simp only [Poly.eval]; linarith

/-! #### Soundness of MTM algebraic operations -/

theorem ok_whole (ms hs : List ℚ) (f : List ℝ → ℝ) : MTMok ms hs f MTM.whole :=
  ⟨wf_whole, fun _ _ => mem_whole _⟩

theorem ok_constQ (ms hs : List ℚ) (q : ℚ) : MTMok ms hs (fun _ => (q : ℝ)) (MTM.constQ q) :=
  ⟨wf_zeroK, fun _ _ => by simp only [MTM.constQ, Poly.eval_const, sub_self]; exact zero_mem_zeroK⟩

theorem ok_constKI {ms hs : List ℚ} (prec : Nat) {X : KI} {c : ℝ} (hW : WF X)
    (hc : c ∈ (toI X).toSet) : MTMok ms hs (fun _ => c) (MTM.constKI prec X) := by
  unfold MTM.constKI
  split
  · cases hlo : Spec.bitsToRat? (UInt64.ofNat X.lo) <;>
    cases hhi : Spec.bitsToRat? (UInt64.ofNat X.hi) <;>
    simp only
    · exact ⟨hW, fun _ _ => by simp [Poly.eval]; exact hc⟩
    · exact ⟨hW, fun _ _ => by simp [Poly.eval]; exact hc⟩
    · exact ⟨hW, fun _ _ => by simp [Poly.eval]; exact hc⟩
    · rename_i lo hi
      set q := roundDyadic prec ((lo + hi) / 2)
      have hq := ofRat_toI q
      refine ⟨sub_wf hW hq.2, fun _ _ => ?_⟩
      simp only [Poly.eval_const]
      rw [sub_toI hW hq.2]
      exact sub_mem_toSet hc (hq.1 ▸ mem_toSet_ofRat q)
  · exact ⟨hW, fun _ _ => by simp [Poly.eval]; exact hc⟩

theorem ok_var (ms hs : List ℚ) (i : Nat) :
    MTMok ms hs (fun xs => xs.getD i 0) (MTM.var ms i) :=
  ⟨wf_zeroK, fun xs _ => by
    simp only [MTM.var, Poly.eval_add, Poly.eval_const, Poly.eval, Mon.eval_var, Rat.cast_one,
      one_mul, add_zero, shiftEnv]
    have : xs.getD i 0 - ((ms.getD i 0 : ℝ) + (xs.getD i 0 - (ms.getD i 0 : ℝ))) = 0 := by ring
    rw [this]; exact zero_mem_zeroK⟩

theorem ok_add {ms hs : List ℚ} {f g : List ℝ → ℝ} {A B : MTM}
    (hf : MTMok ms hs f A) (hg : MTMok ms hs g B) :
    MTMok ms hs (fun xs => f xs + g xs) (MTM.add A B) :=
  ⟨add_wf hf.1 hg.1, fun xs hx => by
    simp only [MTM.add, Poly.eval_add]
    rw [add_toI hf.1 hg.1,
      show f xs + g xs - (A.P.eval (shiftEnv xs ms) + B.P.eval (shiftEnv xs ms)) =
        (f xs - A.P.eval (shiftEnv xs ms)) + (g xs - B.P.eval (shiftEnv xs ms)) by ring]
    exact add_mem_toSet (hf.2 xs hx) (hg.2 xs hx)⟩

theorem ok_scaleQ {ms hs : List ℚ} (q : ℚ) {f : List ℝ → ℝ} {A : MTM}
    (hf : MTMok ms hs f A) : MTMok ms hs (fun xs => (q : ℝ) * f xs) (MTM.scaleQ q A) := by
  have hq := ofRat_toI q
  refine ⟨mul_wf hq.2 hf.1, fun xs hx => ?_⟩
  simp only [MTM.scaleQ, Poly.eval_scale, Mon.eval, Mon.evalFrom, mul_one]
  rw [mul_toI hq.2 hf.1,
    show (q : ℝ) * f xs - (q : ℝ) * A.P.eval (shiftEnv xs ms) =
      (q : ℝ) * (f xs - A.P.eval (shiftEnv xs ms)) by ring]
  exact mem_toSet_mul (hq.1 ▸ mem_toSet_ofRat q) (hf.2 xs hx)

theorem ok_neg {ms hs : List ℚ} {f : List ℝ → ℝ} {A : MTM} (hf : MTMok ms hs f A) :
    MTMok ms hs (fun xs => -f xs) (MTM.neg A) :=
  (ok_scaleQ (-1) hf).congr fun xs _ => by push_cast; ring

theorem ok_sub {ms hs : List ℚ} {f g : List ℝ → ℝ} {A B : MTM}
    (hf : MTMok ms hs f A) (hg : MTMok ms hs g B) :
    MTMok ms hs (fun xs => f xs - g xs) (MTM.sub A B) :=
  ⟨sub_wf hf.1 hg.1, fun xs hx => by
    simp only [MTM.sub, Poly.eval_sub]
    rw [sub_toI hf.1 hg.1,
      show f xs - g xs - (A.P.eval (shiftEnv xs ms) - B.P.eval (shiftEnv xs ms)) =
        (f xs - A.P.eval (shiftEnv xs ms)) - (g xs - B.P.eval (shiftEnv xs ms)) by ring]
    exact sub_mem_toSet (hf.2 xs hx) (hg.2 xs hx)⟩

theorem ok_addR {ms hs : List ℚ} {f g : List ℝ → ℝ} {A : MTM} {X : KI}
    (hg : MTMok ms hs g A) (hWX : WF X)
    (hdiff : ∀ xs, InShiftedBox xs ms hs → f xs - g xs ∈ (toI X).toSet) :
    MTMok ms hs f (MTM.addR A X) :=
  ⟨add_wf hg.1 hWX, fun xs hx => by
    simp only [MTM.addR]
    rw [add_toI hg.1 hWX,
      show f xs - A.P.eval (shiftEnv xs ms) = (g xs - A.P.eval (shiftEnv xs ms)) + (f xs - g xs) by ring]
    exact add_mem_toSet (hg.2 xs hx) (hdiff xs hx)⟩

theorem truncPoly_mem (ord prec : Nat) (hs : List ℚ) (t : ℕ → ℝ)
    (ht : ∀ i, |t i| ≤ (hs.getD i 0 : ℝ)) :
    ∀ p : SOS.Poly, p.eval t - Poly.eval t (truncPoly ord prec hs p).1 ∈ (toI (truncPoly ord prec hs p).2).toSet
  | [] => by simp [truncPoly, Poly.eval]; exact zero_mem_zeroK
  | u :: p => by
    have ih := truncPoly_mem ord prec hs t ht p
    have ihw := truncPoly_wf ord prec hs p
    unfold truncPoly; dsimp only
    split
    · set q := roundDyadic prec u.2
      set err := u.2 - q
      have hdiff : Poly.eval t (u :: p) - Poly.eval t (Poly.ins u.1 q (truncPoly ord prec hs p).1) =
          (err : ℝ) * u.1.eval t + (Poly.eval t p - Poly.eval t (truncPoly ord prec hs p).1) := by
        simp only [Poly.eval, Poly.eval_ins, err, Rat.cast_sub]; ring
      split
      · rename_i herr0
        simp only [beq_iff_eq] at herr0
        rw [hdiff, herr0, Rat.cast_zero, zero_mul, zero_add]; exact ih
      · have hm := monRangeFrom_mem hs t ht 0 u.1
        have hmwf := monRangeFrom_wf hs 0 u.1
        have he := ofRat_toI err
        dsimp only; unfold monRange; rw [hdiff, add_toI (mul_wf he.2 hmwf) ihw, mul_toI he.2 hmwf]
        exact add_mem_toSet (mem_toSet_mul (he.1 ▸ mem_toSet_ofRat err) hm) ih
    · have hm := monRangeFrom_mem hs t ht 0 u.1
      have hmwf := monRangeFrom_wf hs 0 u.1
      have hc := ofRat_toI u.2
      have hdiff : Poly.eval t (u :: p) - Poly.eval t (truncPoly ord prec hs p).1 =
          (u.2 : ℝ) * u.1.eval t + (Poly.eval t p - Poly.eval t (truncPoly ord prec hs p).1) := by
        simp only [Poly.eval]; ring
      dsimp only; unfold monRange; rw [hdiff, add_toI (mul_wf hc.2 hmwf) ihw, mul_toI hc.2 hmwf]
      exact add_mem_toSet (mem_toSet_mul (hc.1 ▸ mem_toSet_ofRat u.2) hm) ih

theorem ok_trunc (ord prec : Nat) {ms hs : List ℚ} {f : List ℝ → ℝ} {A : MTM}
    (hf : MTMok ms hs f A) : MTMok ms hs f (MTM.trunc ord prec hs A) := by
  have hw := truncPoly_wf ord prec hs A.P
  refine ⟨add_wf hf.1 hw, fun xs hx => ?_⟩
  unfold MTM.trunc; dsimp only
  rw [add_toI hf.1 hw,
    show f xs - (truncPoly ord prec hs A.P).1.eval (shiftEnv xs ms) =
      (f xs - A.P.eval (shiftEnv xs ms)) +
      (A.P.eval (shiftEnv xs ms) - (truncPoly ord prec hs A.P).1.eval (shiftEnv xs ms)) by ring]
  exact add_mem_toSet (hf.2 xs hx) (truncPoly_mem ord prec hs (shiftEnv xs ms) hx A.P)

theorem ok_mul (ord prec : Nat) {ms hs : List ℚ} {f g : List ℝ → ℝ} {A B : MTM}
    (hf : MTMok ms hs f A) (hg : MTMok ms hs g B) :
    MTMok ms hs (fun xs => f xs * g xs) (MTM.mul ord prec hs A B) := by
  apply ok_trunc
  have hrA := polyRange_wf hs A.P
  have hrB := polyRange_wf hs B.P
  have hw1 := mul_wf hrA hg.1
  have hw2 := mul_wf hrB hf.1
  have hw3 := mul_wf hf.1 hg.1
  refine ⟨add_wf hw1 (add_wf hw2 hw3), fun xs hx => ?_⟩
  simp only [Poly.eval_mul]
  rw [add_toI hw1 (add_wf hw2 hw3), add_toI hw2 hw3,
    mul_toI hrA hg.1, mul_toI hrB hf.1, mul_toI hf.1 hg.1]
  have h1 := mem_toSet_mul (polyRange_mem hs (shiftEnv xs ms) hx A.P) (hg.2 xs hx)
  have h2 := mem_toSet_mul (polyRange_mem hs (shiftEnv xs ms) hx B.P) (hf.2 xs hx)
  have h3 := mem_toSet_mul (hf.2 xs hx) (hg.2 xs hx)
  have hid : f xs * g xs - A.P.eval (shiftEnv xs ms) * B.P.eval (shiftEnv xs ms) =
      A.P.eval (shiftEnv xs ms) * (g xs - B.P.eval (shiftEnv xs ms)) +
      (B.P.eval (shiftEnv xs ms) * (f xs - A.P.eval (shiftEnv xs ms)) +
       (f xs - A.P.eval (shiftEnv xs ms)) * (g xs - B.P.eval (shiftEnv xs ms))) := by ring
  rw [hid]
  exact add_mem_toSet h1 (add_mem_toSet h2 h3)

theorem ok_pow (ord prec : Nat) {ms hs : List ℚ} {f : List ℝ → ℝ} {A : MTM}
    (hf : MTMok ms hs f A) : ∀ n : ℕ, MTMok ms hs (fun xs => f xs ^ n) (MTM.pow ord prec hs A n)
  | 0 => (ok_constQ ms hs 1).congr fun _ _ => by simp
  | n + 1 => (ok_mul ord prec (ok_pow ord prec hf n) hf).congr fun _ _ => by rw [pow_succ]

theorem ok_ser (ord prec : Nat) {ms hs : List ℚ} {g : List ℝ → ℝ} {G : MTM}
    (hg : MTMok ms hs g G) :
    ∀ cs : List ℚ, MTMok ms hs (fun xs => polyR cs (g xs)) (MTM.ser ord prec hs G cs)
  | [] => (ok_constQ ms hs 0).congr fun _ _ => by simp [polyR]
  | c :: cs =>
    (ok_add (ok_constQ ms hs c) (ok_mul ord prec hg (ok_ser ord prec hg cs))).congr fun _ _ => rfl

theorem ok_tail {ms hs : List ℚ} {f : List ℝ → ℝ} {A : MTM} (hf : MTMok ms hs f A) :
    MTMok ms hs (fun xs => f xs - ((polySplitConst A.P).1 : ℝ)) ⟨(polySplitConst A.P).2, A.R⟩ :=
  ⟨hf.1, fun xs hx => by
    have hsp := polySplitConst_eval (shiftEnv xs ms) A.P
    have hsub : f xs - ((polySplitConst A.P).1 : ℝ) - (polySplitConst A.P).2.eval (shiftEnv xs ms) =
        f xs - A.P.eval (shiftEnv xs ms) := by linarith
    rw [hsub]; exact hf.2 xs hx⟩

theorem ok_range {ms hs : List ℚ} {g : List ℝ → ℝ} {G : MTM} (hg : MTMok ms hs g G) :
    WF (KI.add (polyRange hs G.P) G.R) ∧
    ∀ xs, InShiftedBox xs ms hs → g xs ∈ (toI (KI.add (polyRange hs G.P) G.R)).toSet := by
  have hwp := polyRange_wf hs G.P
  refine ⟨add_wf hwp hg.1, fun xs hx => ?_⟩
  rw [add_toI hwp hg.1, show g xs = G.P.eval (shiftEnv xs ms) + (g xs - G.P.eval (shiftEnv xs ms)) by ring]
  exact add_mem_toSet (polyRange_mem hs (shiftEnv xs ms) hx G.P) (hg.2 xs hx)

/-! #### Analytic Taylor remainders for `sqrt` and `atan` -/

theorem binomHalf_succ_eq (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * (binomHalf (k + 1) : ℝ) = (1 / 2 - (k : ℝ)) * (binomHalf k : ℝ) := by
  rw [binomHalf]
  push_cast
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp

theorem hasDerivAt_binomSum (N : ℕ) (u : ℝ) :
    HasDerivAt (fun t => ∑ k ∈ range (N + 1), (binomHalf k : ℝ) * t ^ k)
      (∑ k ∈ range N, ((k + 1 : ℕ) : ℝ) * (binomHalf (k + 1) : ℝ) * u ^ k) u := by
  have h := HasDerivAt.fun_sum (u := range (N + 1)) (A := fun k t => (binomHalf k : ℝ) * t ^ k)
    (A' := fun k => (binomHalf k : ℝ) * ((k : ℝ) * u ^ (k - 1))) fun k _ =>
      ((hasDerivAt_pow k u).const_mul (binomHalf k : ℝ))
  refine h.congr_deriv ?_
  rw [sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  refine sum_congr rfl fun k _ => ?_
  rw [Nat.add_sub_cancel]; push_cast; ring

theorem binomSum_ode (N : ℕ) (t : ℝ) :
    (1 + t) * (∑ k ∈ range N, ((k + 1 : ℕ) : ℝ) * (binomHalf (k + 1) : ℝ) * t ^ k) -
      (1 / 2 : ℝ) * (∑ k ∈ range (N + 1), (binomHalf k : ℝ) * t ^ k) =
      -(((N + 1 : ℕ) : ℝ) * (binomHalf (N + 1) : ℝ) * t ^ N) := by
  induction N with
  | zero =>
    simp only [range_zero, sum_empty, mul_zero, zero_sub, zero_add, range_one, sum_singleton,
      pow_zero, mul_one, binomHalf]
    norm_num
  | succ N ih =>
    rw [sum_range_succ (n := N), sum_range_succ (n := N + 1)]
    have hstep := binomHalf_succ_eq (N + 1)
    push_cast at ih hstep ⊢
    rw [pow_succ]
    linear_combination ih + t ^ N * t * hstep

theorem sqrt_taylor_bound {u r : ℝ} (hu : |u| ≤ r) (hr : r < 1) (N : ℕ) :
    |Real.sqrt (1 + u) - ∑ k ∈ range (N + 1), (binomHalf k : ℝ) * u ^ k| ≤
      (((N + 1 : ℕ) : ℝ) * |(binomHalf (N + 1) : ℝ)| * r ^ (N + 1) * (1 + r)) / (1 - r) ^ 2 := by
  have hr0 : 0 ≤ r := le_trans (abs_nonneg _) hu
  have h1mr : 0 < 1 - r := by linarith
  have h1u : 0 < 1 + u := by linarith [(abs_le.1 hu).1]
  let P : ℝ → ℝ := fun t => ∑ k ∈ range (N + 1), (binomHalf k : ℝ) * t ^ k
  let P' : ℝ → ℝ := fun t => ∑ k ∈ range N, ((k + 1 : ℕ) : ℝ) * (binomHalf (k + 1) : ℝ) * t ^ k
  let ψ : ℝ → ℝ := fun t => P t / Real.sqrt (1 + t)
  let ψ' : ℝ → ℝ := fun t => -(((N + 1 : ℕ) : ℝ) * (binomHalf (N + 1) : ℝ) * t ^ N) /
    ((1 + t) * Real.sqrt (1 + t))
  have hψ0 : ψ 0 = 1 := by
    simp [ψ, P, sum_range_succ', binomHalf]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) u, HasDerivAt ψ (ψ' t) t := by
    intro t ht
    have ht_abs : |t| ≤ r := by
      rcases Set.mem_uIcc.1 ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_le]; exact ⟨by linarith, le_trans h2 (le_trans (le_abs_self u) hu)⟩
      · rw [abs_le]; exact ⟨le_trans (by linarith [(abs_le.1 hu).1]) h1, by linarith⟩
    have h1t : 0 < 1 + t := by linarith [(abs_le.1 ht_abs).1]
    have hsq : Real.sqrt (1 + t) ≠ 0 := (Real.sqrt_pos.2 h1t).ne'
    have hsq_d : HasDerivAt (fun x => Real.sqrt (1 + x)) (1 / (2 * Real.sqrt (1 + t))) t := by
      have h1 := ((hasDerivAt_id t).const_add (1 : ℝ)).sqrt h1t.ne'
      simpa using h1
    have hd := (hasDerivAt_binomSum N t).div hsq_d hsq
    refine hd.congr_deriv ?_
    have hsq2 : Real.sqrt (1 + t) ^ 2 = 1 + t := Real.sq_sqrt h1t.le
    have hode := binomSum_ode N t
    dsimp only [ψ', P, P'] at hode ⊢
    field_simp [hsq, h1t.ne']
    rw [hsq2]; linear_combination 2 * (1 + t) * hode
  have hbound : ∀ t ∈ Set.uIcc (0 : ℝ) u,
      |ψ' t| ≤ (((N + 1 : ℕ) : ℝ) * |(binomHalf (N + 1) : ℝ)| * r ^ N) / (1 - r) ^ 2 := by
    intro t ht
    have ht_abs : |t| ≤ r := by
      rcases Set.mem_uIcc.1 ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_le]; exact ⟨by linarith, le_trans h2 (le_trans (le_abs_self u) hu)⟩
      · rw [abs_le]; exact ⟨le_trans (by linarith [(abs_le.1 hu).1]) h1, by linarith⟩
    have h1t : 1 - r ≤ 1 + t := by linarith [(abs_le.1 ht_abs).1]
    have h1t_pos : 0 < 1 + t := by linarith
    have hden_ge : (1 - r) ^ 2 ≤ (1 + t) * Real.sqrt (1 + t) := by
      have hsq_ge : 1 - r ≤ Real.sqrt (1 + t) := by
        rw [Real.le_sqrt h1mr.le h1t_pos.le]
        nlinarith [sq_nonneg (1 - r)]
      nlinarith [Real.sqrt_nonneg (1 + t)]
    have hnum_le : |(-(((N + 1 : ℕ) : ℝ) * (binomHalf (N + 1) : ℝ) * t ^ N))| ≤
        ((N + 1 : ℕ) : ℝ) * |(binomHalf (N + 1) : ℝ)| * r ^ N := by
      rw [abs_neg, abs_mul, abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N + 1 : ℕ))]
      gcongr
    dsimp only [ψ']
    rw [abs_div, abs_of_pos (mul_pos h1t_pos (Real.sqrt_pos.2 h1t_pos))]
    calc |(-(((N + 1 : ℕ) : ℝ) * (binomHalf (N + 1) : ℝ) * t ^ N))| / ((1 + t) * Real.sqrt (1 + t))
        ≤ (((N + 1 : ℕ) : ℝ) * |(binomHalf (N + 1) : ℝ)| * r ^ N) / ((1 + t) * Real.sqrt (1 + t)) :=
          div_le_div_of_nonneg_right hnum_le (mul_pos h1t_pos (Real.sqrt_pos.2 h1t_pos)).le
      _ ≤ (((N + 1 : ℕ) : ℝ) * |(binomHalf (N + 1) : ℝ)| * r ^ N) / (1 - r) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
  have hmvt : |ψ u - ψ 0| ≤
      ((((N + 1 : ℕ) : ℝ) * |(binomHalf (N + 1) : ℝ)| * r ^ N) / (1 - r) ^ 2) * |u| := by
    by_cases hu0 : u = 0
    · subst hu0; simp
    · have hcont : ContinuousOn ψ (Set.uIcc 0 u) :=
        fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
      rcases lt_or_gt_of_ne hu0 with hlt | hgt
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ ψ' hlt
          (Set.uIcc_of_ge hlt.le ▸ hcont)
          (fun t ht => hderiv t (Set.uIcc_of_ge hlt.le ▸ Set.Ioo_subset_Icc_self ht))
        have hc' : c ∈ Set.uIcc 0 u := Set.uIcc_of_ge hlt.le ▸ Set.Ioo_subset_Icc_self hc
        have hsub : ψ u - ψ 0 = ψ' c * u := by
          have : (0 : ℝ) - u ≠ 0 := by linarith
          field_simp [this] at hslope; linarith
        rw [hsub, abs_mul]
        exact mul_le_mul_of_nonneg_right (hbound c hc') (abs_nonneg u)
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ ψ' hgt
          (Set.uIcc_of_le hgt.le ▸ hcont)
          (fun t ht => hderiv t (Set.uIcc_of_le hgt.le ▸ Set.Ioo_subset_Icc_self ht))
        have hc' : c ∈ Set.uIcc 0 u := Set.uIcc_of_le hgt.le ▸ Set.Ioo_subset_Icc_self hc
        have hsub : ψ u - ψ 0 = ψ' c * u := by
          have : u - (0 : ℝ) ≠ 0 := by linarith
          field_simp [this] at hslope; linarith
        rw [hsub, abs_mul]
        exact mul_le_mul_of_nonneg_right (hbound c hc') (abs_nonneg u)
  have hsq_pos : 0 < Real.sqrt (1 + u) := Real.sqrt_pos.2 h1u
  have hsq_le : Real.sqrt (1 + u) ≤ 1 + r := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith [(abs_le.1 hu).2]
  have heq : Real.sqrt (1 + u) - P u = -(ψ u - ψ 0) * Real.sqrt (1 + u) := by
    rw [hψ0]; dsimp only [ψ]; field_simp [hsq_pos.ne']; ring
  rw [heq, abs_mul, abs_neg, abs_of_pos hsq_pos]
  calc |ψ u - ψ 0| * Real.sqrt (1 + u)
      ≤ ((((N + 1 : ℕ) : ℝ) * |(binomHalf (N + 1) : ℝ)| * r ^ N) / (1 - r) ^ 2 * |u|) * (1 + r) :=
        mul_le_mul hmvt hsq_le hsq_pos.le (by positivity)
    _ ≤ ((((N + 1 : ℕ) : ℝ) * |(binomHalf (N + 1) : ℝ)| * r ^ N) / (1 - r) ^ 2 * r) * (1 + r) := by
        gcongr
    _ = (((N + 1 : ℕ) : ℝ) * |(binomHalf (N + 1) : ℝ)| * r ^ (N + 1) * (1 + r)) / (1 - r) ^ 2 := by
        rw [pow_succ]; ring

theorem arctan_add_eq {c δ : ℝ} (hpos : ∀ t ∈ Set.uIcc (0 : ℝ) δ, 0 < 1 + c * (c + t)) :
    Real.arctan (c + δ) = Real.arctan c + Real.arctan (δ / (1 + c * (c + δ))) := by
  let φ : ℝ → ℝ := fun t => Real.arctan (c + t) - Real.arctan (t / (1 + c * (c + t)))
  have hφ0 : φ 0 = Real.arctan c := by simp [φ]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) δ, HasDerivAt φ 0 t := by
    intro t ht
    have hd := hpos t ht
    have h1 : HasDerivAt (fun x => c + x) 1 t := (hasDerivAt_id t).const_add c
    have hA : HasDerivAt (fun x => Real.arctan (c + x)) (1 / (1 + (c + t) ^ 2) * 1) t :=
      (Real.hasDerivAt_arctan (c + t)).comp t h1
    have hden : HasDerivAt (fun x => 1 + c * (c + x)) c t := by
      have := (h1.const_mul c).const_add (1 : ℝ)
      simpa using this
    have hu : HasDerivAt (fun x => x / (1 + c * (c + x)))
        ((1 * (1 + c * (c + t)) - t * c) / (1 + c * (c + t)) ^ 2) t :=
      (hasDerivAt_id t).div hden hd.ne'
    have hB : HasDerivAt (fun x => Real.arctan (x / (1 + c * (c + x))))
        (1 / (1 + (t / (1 + c * (c + t))) ^ 2) *
          ((1 * (1 + c * (c + t)) - t * c) / (1 + c * (c + t)) ^ 2)) t :=
      (Real.hasDerivAt_arctan _).comp t hu
    refine (hA.sub hB).congr_deriv ?_
    have h1ct : 0 < 1 + (c + t) ^ 2 := by positivity
    have h1c2 : 0 < 1 + c ^ 2 := by positivity
    have h1u2 : 1 + (t / (1 + c * (c + t))) ^ 2 =
        (1 + c ^ 2) * (1 + (c + t) ^ 2) / (1 + c * (c + t)) ^ 2 := by
      field_simp [hd.ne']; ring
    rw [h1u2]
    field_simp [hd.ne', h1ct.ne', h1c2.ne']; ring
  have hconst : φ δ = φ 0 := by
    by_cases hδ : δ = 0
    · subst hδ; rfl
    · have hcont : ContinuousOn φ (Set.uIcc 0 δ) :=
        fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
      rcases lt_or_gt_of_ne hδ with hlt | hgt
      · obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun _ => 0) hlt
          (Set.uIcc_of_ge hlt.le ▸ hcont)
          (fun t ht => hderiv t (Set.uIcc_of_ge hlt.le ▸ Set.Ioo_subset_Icc_self ht))
        have : (0 : ℝ) - δ ≠ 0 := by linarith
        field_simp [this] at hslope; linarith
      · obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun _ => 0) hgt
          (Set.uIcc_of_le hgt.le ▸ hcont)
          (fun t ht => hderiv t (Set.uIcc_of_le hgt.le ▸ Set.Ioo_subset_Icc_self ht))
        have : δ - (0 : ℝ) ≠ 0 := by linarith
        field_simp [this] at hslope; linarith
  rw [hφ0] at hconst
  dsimp only [φ] at hconst
  linarith

theorem atanCoef_sum (u : ℝ) (m : ℕ) :
    polyR (Interval128.Dy.coefs atanCoef 0 (2 * m)) u =
      ∑ k ∈ range m, (-1 : ℝ) ^ k * u ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) := by
  rw [polyR_coefs]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, sum_range_succ, sum_range_succ, sum_range_succ, ih]
    have h0 : atanCoef (2 * m) = 0 := by
      unfold atanCoef; simp
    have h1 : (atanCoef (2 * m + 1) : ℝ) = (-1 : ℝ) ^ m / ((2 * m + 1 : ℕ) : ℝ) := by
      unfold atanCoef
      have hmod : (2 * m + 1) % 2 = 1 := by omega
      have hdiv : (2 * m + 1) / 2 = m := by omega
      simp only [hmod, beq_self_eq_true, ↓reduceIte, hdiv]
      push_cast; rfl
    simp only [zero_add, h0, Rat.cast_zero, zero_mul, add_zero, h1]
    ring

theorem atan_taylor_bound {u r : ℝ} (hu : |u| ≤ r) (m : ℕ) :
    |Real.arctan u - ∑ k ∈ range m, (-1 : ℝ) ^ k * u ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)| ≤
      r ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ) := by
  have hr0 : 0 ≤ r := le_trans (abs_nonneg _) hu
  let S : ℝ → ℝ := fun t => ∑ k ∈ range m, (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)
  let φ : ℝ → ℝ := fun t => Real.arctan t - S t
  let g : ℝ → ℝ := fun t => t ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ)
  have hSderiv : ∀ t, HasDerivAt S (∑ k ∈ range m, (-t ^ 2) ^ k) t := by
    intro t
    have h := HasDerivAt.fun_sum (u := range m)
      (A := fun k x => (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ))
      (A' := fun k => (-1 : ℝ) ^ k * (((2 * k + 1 : ℕ) : ℝ) * t ^ (2 * k)) / ((2 * k + 1 : ℕ) : ℝ))
      fun k _ => (((hasDerivAt_pow (2 * k + 1) t).const_mul _).div_const _)
    refine h.congr_deriv ?_
    refine sum_congr rfl fun k _ => ?_
    have hnz : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [show (-t ^ 2 : ℝ) ^ k = (-1 : ℝ) ^ k * t ^ (2 * k) by
      rw [show -t ^ 2 = (-1 : ℝ) * t ^ 2 by ring, mul_pow, ← pow_mul]]
    field_simp [hnz]
  have hφderiv : ∀ t, HasDerivAt φ ((-t ^ 2) ^ m / (1 + t ^ 2)) t := by
    intro t
    refine ((Real.hasDerivAt_arctan t).sub (hSderiv t)).congr_deriv ?_
    have hgeom : (∑ k ∈ range m, (-t ^ 2) ^ k) * (1 + t ^ 2) = 1 - (-t ^ 2) ^ m := by
      have := geom_sum_mul (-t ^ 2) m
      linarith
    have h1t : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp [h1t]; linarith
  have hgderiv : ∀ t, HasDerivAt g (t ^ (2 * m)) t := by
    intro t
    have h := ((hasDerivAt_pow (2 * m + 1) t).div_const ((2 * m + 1 : ℕ) : ℝ))
    refine h.congr_deriv ?_
    have hnz : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel]; field_simp [hnz]
  have habs_le : ∀ t : ℝ, |(-t ^ 2) ^ m / (1 + t ^ 2)| ≤ t ^ (2 * m) := by
    intro t
    have h1t : 1 ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg t]
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 1 + t ^ 2), abs_pow, abs_neg, abs_sq,
      ← pow_mul, mul_comm 2 m]
    have hnn : 0 ≤ t ^ (m * 2) := by rw [mul_comm, pow_mul]; positivity
    calc t ^ (m * 2) / (1 + t ^ 2)
        ≤ t ^ (m * 2) / 1 := div_le_div_of_nonneg_left hnn zero_lt_one h1t
      _ = t ^ (m * 2) := div_one _
  have hmono_hi : ∀ t : ℝ, HasDerivAt (fun x => g x - φ x) (t ^ (2 * m) - (-t ^ 2) ^ m / (1 + t ^ 2)) t :=
    fun t => (hgderiv t).sub (hφderiv t)
  have hmono_lo : ∀ t : ℝ, HasDerivAt (fun x => g x + φ x) (t ^ (2 * m) + (-t ^ 2) ^ m / (1 + t ^ 2)) t :=
    fun t => (hgderiv t).add (hφderiv t)
  have hpos_hi : ∀ t : ℝ, 0 ≤ t ^ (2 * m) - (-t ^ 2) ^ m / (1 + t ^ 2) := fun t => by
    linarith [(abs_le.1 (habs_le t)).2]
  have hpos_lo : ∀ t : ℝ, 0 ≤ t ^ (2 * m) + (-t ^ 2) ^ m / (1 + t ^ 2) := fun t => by
    linarith [(abs_le.1 (habs_le t)).1]
  have hM1 : Monotone (fun x => g x - φ x) :=
    monotone_of_deriv_nonneg (fun t => (hmono_hi t).differentiableAt)
      (fun t => by rw [(hmono_hi t).deriv]; exact hpos_hi t)
  have hM2 : Monotone (fun x => g x + φ x) :=
    monotone_of_deriv_nonneg (fun t => (hmono_lo t).differentiableAt)
      (fun t => by rw [(hmono_lo t).deriv]; exact hpos_lo t)
  have hφ0 : φ 0 = 0 := by simp [φ, S]
  have hg0 : g 0 = 0 := by simp [g]
  have hφ_bound : |φ u| ≤ |g u| := by
    rcases le_total 0 u with hu0 | hu0
    · have h1 := hM1 hu0; have h2 := hM2 hu0
      dsimp only at h1 h2
      simp only [hg0, hφ0, sub_zero, add_zero] at h1 h2
      have hgu : 0 ≤ g u := by dsimp [g]; positivity
      rw [abs_of_nonneg hgu, abs_le]; exact ⟨by linarith, by linarith⟩
    · have h1 := hM1 hu0; have h2 := hM2 hu0
      dsimp only at h1 h2
      simp only [hg0, hφ0, sub_zero, add_zero] at h1 h2
      have hgu : g u ≤ 0 := by
        dsimp [g]
        have : u ^ (2 * m + 1) ≤ 0 := by
          rw [pow_succ, pow_mul]
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hu0
        exact div_nonpos_of_nonpos_of_nonneg this (by positivity)
      rw [abs_of_nonpos hgu, abs_le]; exact ⟨by linarith, by linarith⟩
  refine le_trans hφ_bound ?_
  dsimp [g]
  rw [abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ))]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hu _) (by positivity)

/-! #### Soundness of MTM transcendental operations -/

theorem ok_exp (ord prec : Nat) {ms hs : List ℚ} {f : List ℝ → ℝ} {A : MTM}
    (hf : MTMok ms hs f A) : MTMok ms hs (fun xs => Real.exp (f xs)) (MTM.exp ord prec hs A) := by
  unfold MTM.exp; dsimp only
  set c0 := (polySplitConst A.P).1
  set G : MTM := ⟨(polySplitConst A.P).2, A.R⟩
  have hG : MTMok ms hs (fun xs => f xs - (c0 : ℝ)) G := ok_tail hf
  have hRng := ok_range hG
  split
  · rename_i r hrm
    split
    · rename_i hr1
      have hE0 : MTMok ms hs (fun _ => Real.exp (c0 : ℝ)) (MTM.constKI prec (KI.exp (KI.ofRat c0))) := by
        have hq := ofRat_toI c0
        have he := exp_toI hq.2
        exact ok_constKI prec he.2 (he.1 ▸ Transc.exp_mem_toSet (hq.1 ▸ mem_toSet_ofRat c0))
      have hser := ok_ser ord prec hG (Interval128.Dy.coefs Interval128.Dy.expCoef 0 (ord + 1))
      have hE : MTMok ms hs (fun xs => Real.exp (f xs - (c0 : ℝ))) _ :=
        ok_addR hser (wf_pmKI _) fun xs hx => by
          have hy := magKI_le hRng.1 hrm (hRng.2 xs hx)
          have hy1 : |f xs - (c0 : ℝ)| ≤ 1 := le_trans hy (by exact_mod_cast hr1)
          apply mem_pmKI
          rw [expCoef_sum]
          exact le_trans (Real.exp_bound hy1 (Nat.succ_pos ord)) (RealFP.TMQ.rem_le hy _)
      exact (ok_mul ord prec hE0 hE).congr fun xs _ => by rw [← Real.exp_add]; ring_nf
    · exact ok_whole _ _ _
  · exact ok_whole _ _ _

theorem ok_sinCos (cosQ : Bool) (ord prec : Nat) {ms hs : List ℚ} {f : List ℝ → ℝ} {A : MTM}
    (hf : MTMok ms hs f A) :
    MTMok ms hs (fun xs => RealFP.TMQ.scR cosQ (f xs)) (MTM.sinCos cosQ ord prec hs A) := by
  unfold MTM.sinCos; dsimp only
  set c0 := (polySplitConst A.P).1
  set G : MTM := ⟨(polySplitConst A.P).2, A.R⟩
  have hG : MTMok ms hs (fun xs => f xs - (c0 : ℝ)) G := ok_tail hf
  have hRng := ok_range hG
  split
  · rename_i r hrm
    split
    · rename_i hr1
      have hq := ofRat_toI c0
      have hs0 := sin_toI hq.2
      have hc0 := cos_toI hq.2
      have hS0 : MTMok ms hs (fun _ => Real.sin (c0 : ℝ)) (MTM.constKI prec (KI.sin (KI.ofRat c0))) :=
        ok_constKI prec hs0.2 (hs0.1 ▸ Trig.sin_mem_toSet (hq.1 ▸ mem_toSet_ofRat c0))
      have hC0 : MTMok ms hs (fun _ => Real.cos (c0 : ℝ)) (MTM.constKI prec (KI.cos (KI.ofRat c0))) :=
        ok_constKI prec hc0.2 (hc0.1 ▸ Trig.cos_mem_toSet (hq.1 ▸ mem_toSet_ofRat c0))
      have hC : MTMok ms hs (fun xs => Real.cos (f xs - (c0 : ℝ))) _ :=
        ok_addR (ok_ser ord prec hG (Interval128.Dy.coefs Interval128.Dy.cosCoef 0 (ord + 1)))
          (wf_pmKI _) fun xs hx => by
            have hy := magKI_le hRng.1 hrm (hRng.2 xs hx)
            have hy1 : |f xs - (c0 : ℝ)| ≤ 1 := le_trans hy (by exact_mod_cast hr1)
            exact mem_pmKI (le_trans (cos_taylor_bound hy1 _ (Nat.succ_pos ord))
              (RealFP.TMQ.rem_le hy _))
      have hS : MTMok ms hs (fun xs => Real.sin (f xs - (c0 : ℝ))) _ :=
        ok_addR (ok_ser ord prec hG (Interval128.Dy.coefs Interval128.Dy.sinCoef 0 (ord + 1)))
          (wf_pmKI _) fun xs hx => by
            have hy := magKI_le hRng.1 hrm (hRng.2 xs hx)
            have hy1 : |f xs - (c0 : ℝ)| ≤ 1 := le_trans hy (by exact_mod_cast hr1)
            exact mem_pmKI (le_trans (sin_taylor_bound hy1 _ (Nat.succ_pos ord))
              (RealFP.TMQ.rem_le hy _))
      cases cosQ
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact (ok_add (ok_mul ord prec hS0 hC) (ok_mul ord prec hC0 hS)).congr fun xs _ => by
          simp only [RealFP.TMQ.scR, Bool.false_eq_true, ↓reduceIte]
          rw [show f xs = (c0 : ℝ) + (f xs - (c0 : ℝ)) by ring, Real.sin_add]; ring_nf
      · simp only [↓reduceIte]
        exact (ok_sub (ok_mul ord prec hC0 hC) (ok_mul ord prec hS0 hS)).congr fun xs _ => by
          simp only [RealFP.TMQ.scR, ↓reduceIte]
          rw [show f xs = (c0 : ℝ) + (f xs - (c0 : ℝ)) by ring, Real.cos_add]; ring_nf
    · exact ok_whole _ _ _
  · exact ok_whole _ _ _

theorem ok_sinh (ord prec : Nat) {ms hs : List ℚ} {f : List ℝ → ℝ} {A : MTM}
    (hf : MTMok ms hs f A) : MTMok ms hs (fun xs => Real.sinh (f xs)) (MTM.sinh ord prec hs A) :=
  (ok_scaleQ (1 / 2) (ok_sub (ok_exp ord prec hf) (ok_exp ord prec (ok_neg hf)))).congr fun xs _ => by
    rw [Real.sinh_eq]; push_cast; ring

theorem ok_cosh (ord prec : Nat) {ms hs : List ℚ} {f : List ℝ → ℝ} {A : MTM}
    (hf : MTMok ms hs f A) : MTMok ms hs (fun xs => Real.cosh (f xs)) (MTM.cosh ord prec hs A) :=
  (ok_scaleQ (1 / 2) (ok_add (ok_exp ord prec hf) (ok_exp ord prec (ok_neg hf)))).congr fun xs _ => by
    rw [Real.cosh_eq]; push_cast; ring

theorem ok_inv (ord prec : Nat) {ms hs : List ℚ} {f : List ℝ → ℝ} {A : MTM}
    (hf : MTMok ms hs f A) : MTMok ms hs (fun xs => (f xs)⁻¹) (MTM.inv ord prec hs A) := by
  unfold MTM.inv; dsimp only
  set c0 := (polySplitConst A.P).1
  split
  · exact ok_whole _ _ _
  · rename_i hc0_ne
    have hc0 : (c0 : ℝ) ≠ 0 := by
      simp only [beq_iff_eq] at hc0_ne; exact_mod_cast hc0_ne
    set G : MTM := ⟨(polySplitConst A.P).2, A.R⟩
    have hU : MTMok ms hs (fun xs => (f xs - (c0 : ℝ)) / (c0 : ℝ)) (MTM.scaleQ (1 / c0) G) :=
      (ok_scaleQ (1 / c0) (ok_tail hf)).congr fun xs _ => by push_cast; ring
    have hRng := ok_range hU
    split
    · rename_i r hrm
      split
      · rename_i hr1
        have hS : MTMok ms hs (fun xs => (1 + (f xs - (c0 : ℝ)) / (c0 : ℝ))⁻¹)
            ((MTM.ser ord prec hs (MTM.scaleQ (1 / c0) G) (Interval128.Dy.coefs Interval128.Dy.geoCoef 0 (ord + 1))).addR
              (pmKI (r ^ (ord + 1) / (1 - r)))) :=
          ok_addR (ok_ser ord prec hU (Interval128.Dy.coefs Interval128.Dy.geoCoef 0 (ord + 1)))
            (wf_pmKI _) fun xs hx => by
              have hu := magKI_le hRng.1 hrm (hRng.2 xs hx)
              apply mem_pmKI
              rw [RealFP.TMQ.geoCoef_sum]
              have := RealFP.TMQ.geo_bound hu (by exact_mod_cast hr1) (ord + 1)
              push_cast; exact this
        exact (ok_scaleQ (1 / c0) hS).congr fun xs _ => by
          push_cast; rw [one_div, ← mul_inv]; congr 1; field_simp [hc0]; ring
      · exact ok_whole _ _ _
    · exact ok_whole _ _ _

theorem ok_log (ord prec : Nat) {ms hs : List ℚ} {f : List ℝ → ℝ} {A : MTM}
    (hf : MTMok ms hs f A) : MTMok ms hs (fun xs => Real.log (f xs)) (MTM.log ord prec hs A) := by
  unfold MTM.log; dsimp only
  set c0 := (polySplitConst A.P).1
  split
  · exact ok_whole _ _ _
  · rename_i hc0_le
    have hc0 : (0 : ℝ) < (c0 : ℝ) := by
      have : (0 : ℚ) < c0 := lt_of_not_ge hc0_le
      exact_mod_cast this
    set G : MTM := ⟨(polySplitConst A.P).2, A.R⟩
    have hU : MTMok ms hs (fun xs => (f xs - (c0 : ℝ)) / (c0 : ℝ)) (MTM.scaleQ (1 / c0) G) :=
      (ok_scaleQ (1 / c0) (ok_tail hf)).congr fun xs _ => by push_cast; ring
    have hRng := ok_range hU
    split
    · rename_i r hrm
      split
      · rename_i hr1
        have hq := ofRat_toI c0
        have hl := log_toI hq.2
        have hL0 : MTMok ms hs (fun _ => Real.log (c0 : ℝ)) (MTM.constKI prec (KI.log (KI.ofRat c0))) :=
          ok_constKI prec hl.2 (hl.1 ▸ Transc.log_mem_toSet (hq.1 ▸ mem_toSet_ofRat c0) hc0)
        have hS : MTMok ms hs (fun xs => Real.log (1 + (f xs - (c0 : ℝ)) / (c0 : ℝ)))
            ((MTM.ser ord prec hs (MTM.scaleQ (1 / c0) G) (Interval128.Dy.coefs Interval128.Dy.lnCoef 0 (ord + 2))).addR
              (pmKI (r ^ (ord + 2) / (1 - r)))) :=
          ok_addR (ok_ser ord prec hU (Interval128.Dy.coefs Interval128.Dy.lnCoef 0 (ord + 2)))
            (wf_pmKI _) fun xs hx => by
              have hu := magKI_le hRng.1 hrm (hRng.2 xs hx)
              apply mem_pmKI
              rw [RealFP.TMQ.lnCoef_sum]
              have := RealFP.TMQ.log_bound hu (by exact_mod_cast hr1) (ord + 1)
              push_cast; exact this
        exact (ok_add hL0 hS).congr fun xs hx => by
          have hu := magKI_le hRng.1 hrm (hRng.2 xs hx)
          have hr' : (r : ℝ) < 1 := by exact_mod_cast hr1
          have h1u : 0 < 1 + (f xs - (c0 : ℝ)) / (c0 : ℝ) := by linarith [(abs_le.1 hu).1]
          rw [← Real.log_mul hc0.ne' h1u.ne']
          congr 1; field_simp [hc0.ne']; ring
      · exact ok_whole _ _ _
    · exact ok_whole _ _ _

theorem ok_sqrt (ord prec : Nat) {ms hs : List ℚ} {f : List ℝ → ℝ} {A : MTM}
    (hf : MTMok ms hs f A) : MTMok ms hs (fun xs => Real.sqrt (f xs)) (MTM.sqrt ord prec hs A) := by
  unfold MTM.sqrt; dsimp only
  set c0 := (polySplitConst A.P).1
  split
  · exact ok_whole _ _ _
  · rename_i hc0_le
    have hc0 : (0 : ℝ) < (c0 : ℝ) := by
      have : (0 : ℚ) < c0 := lt_of_not_ge hc0_le
      exact_mod_cast this
    set G : MTM := ⟨(polySplitConst A.P).2, A.R⟩
    have hU : MTMok ms hs (fun xs => (f xs - (c0 : ℝ)) / (c0 : ℝ)) (MTM.scaleQ (1 / c0) G) :=
      (ok_scaleQ (1 / c0) (ok_tail hf)).congr fun xs _ => by push_cast; ring
    have hRng := ok_range hU
    split
    · rename_i r hrm
      split
      · rename_i hr1
        have hq := ofRat_toI c0
        have hsq_wf : WF (KI.sqrt (KI.ofRat c0)) := sqrt_wf hq.2
        have hS0 : MTMok ms hs (fun _ => Real.sqrt (c0 : ℝ)) (MTM.constKI prec (KI.sqrt (KI.ofRat c0))) :=
          ok_constKI prec hsq_wf (sqrt_toI hq.2 ▸ mem_toSet_sqrt (hq.1 ▸ mem_toSet_ofRat c0) hc0.le)
        have hS : MTMok ms hs (fun xs => Real.sqrt (1 + (f xs - (c0 : ℝ)) / (c0 : ℝ)))
            ((MTM.ser ord prec hs (MTM.scaleQ (1 / c0) G) (Interval128.Dy.coefs binomHalf 0 (ord + 1))).addR
              (pmKI (sqrtRem r ord))) :=
          ok_addR (ok_ser ord prec hU (Interval128.Dy.coefs binomHalf 0 (ord + 1)))
            (wf_pmKI _) fun xs hx => by
              have hu := magKI_le hRng.1 hrm (hRng.2 xs hx)
              apply mem_pmKI
              rw [polyR_coefs]
              simp only [zero_add]
              have htb := sqrt_taylor_bound hu (by exact_mod_cast hr1) ord
              have hcast : (sqrtRem r ord : ℝ) =
                  (((ord + 1 : ℕ) : ℝ) * |(binomHalf (ord + 1) : ℝ)| * (r : ℝ) ^ (ord + 1) * (1 + (r : ℝ))) /
                    (1 - (r : ℝ)) ^ 2 := by
                unfold sqrtRem; push_cast; rfl
              rw [hcast]; exact htb
        exact (ok_mul ord prec hS0 hS).congr fun xs hx => by
          have hu := magKI_le hRng.1 hrm (hRng.2 xs hx)
          have hr' : (r : ℝ) < 1 := by exact_mod_cast hr1
          have h1u : 0 ≤ 1 + (f xs - (c0 : ℝ)) / (c0 : ℝ) := by linarith [(abs_le.1 hu).1]
          rw [← Real.sqrt_mul hc0.le]
          congr 1; field_simp [hc0.ne']; ring
      · exact ok_whole _ _ _
    · exact ok_whole _ _ _

private theorem ok_atan_body (ord prec : Nat) {ms hs : List ℚ} {f : List ℝ → ℝ}
    (c0 : ℚ) {G U : MTM} (r : ℚ)
    (hG : MTMok ms hs (fun xs => f xs - (c0 : ℝ)) G)
    (hpos : posKI (KI.add KI.one (KI.mul (KI.ofRat c0) (KI.add (KI.ofRat c0) (KI.add (polyRange hs G.P) G.R)))) = true)
    (hU : MTMok ms hs (fun xs => (f xs - (c0 : ℝ)) / (1 + (c0 : ℝ) * ((c0 : ℝ) + (f xs - (c0 : ℝ))))) U)
    (hrm : magKI (KI.add (polyRange hs U.P) U.R) = some r) :
    MTMok ms hs (fun xs => Real.arctan (f xs))
      (MTM.add (MTM.constKI prec (KI.atan (KI.ofRat c0)))
        ((MTM.ser ord prec hs U (Interval128.Dy.coefs atanCoef 0 (2 * (ord / 2 + 1)))).addR
          (pmKI (r ^ (2 * (ord / 2 + 1) + 1) / ((2 * (ord / 2 + 1) + 1 : Nat) : Rat))))) := by
  have hRng := ok_range hG
  have hURng := ok_range hU
  have hq := ofRat_toI c0
  have hden_wf : WF (KI.add KI.one (KI.mul (KI.ofRat c0) (KI.add (KI.ofRat c0) (KI.add (polyRange hs G.P) G.R)))) :=
    add_wf wf_one (mul_wf hq.2 (add_wf hq.2 hRng.1))
  have hden_pos : ∀ xs, InShiftedBox xs ms hs → ∀ t ∈ Set.uIcc (0 : ℝ) (f xs - (c0 : ℝ)),
      0 < 1 + (c0 : ℝ) * ((c0 : ℝ) + t) := by
    intro xs hx t ht
    have hδ := hRng.2 xs hx
    have h1c2 : 0 < 1 + (c0 : ℝ) * (c0 : ℝ) := by nlinarith [sq_nonneg (c0 : ℝ)]
    have hδ_pos : 0 < 1 + (c0 : ℝ) * ((c0 : ℝ) + (f xs - (c0 : ℝ))) := by
      apply posKI_pos hden_wf hpos
      rw [add_toI wf_one (mul_wf hq.2 (add_wf hq.2 hRng.1)),
        mul_toI hq.2 (add_wf hq.2 hRng.1), add_toI hq.2 hRng.1]
      exact add_mem_toSet one_mem_oneK (mem_toSet_mul (hq.1 ▸ mem_toSet_ofRat c0)
        (add_mem_toSet (hq.1 ▸ mem_toSet_ofRat c0) hδ))
    rcases Set.mem_uIcc.1 ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases le_total 0 (c0 : ℝ) with hc | hc <;> nlinarith
    · rcases le_total 0 (c0 : ℝ) with hc | hc <;> nlinarith
  have hat := atan_toI hq.2
  have hA0 : MTMok ms hs (fun _ => Real.arctan (c0 : ℝ)) (MTM.constKI prec (KI.atan (KI.ofRat c0))) :=
    ok_constKI prec hat.2 (hat.1 ▸ InvTrig.atan_mem_toSet (hq.1 ▸ mem_toSet_ofRat c0))
  have hS := ok_addR (ok_ser ord prec hU (Interval128.Dy.coefs atanCoef 0 (2 * (ord / 2 + 1))))
    (wf_pmKI (r ^ (2 * (ord / 2 + 1) + 1) / ((2 * (ord / 2 + 1) + 1 : Nat) : Rat)))
    (f := fun xs => Real.arctan ((f xs - (c0 : ℝ)) / (1 + (c0 : ℝ) * ((c0 : ℝ) + (f xs - (c0 : ℝ))))))
    fun xs hx => by
      have hu := magKI_le hURng.1 hrm (hURng.2 xs hx)
      apply mem_pmKI
      rw [atanCoef_sum]
      have htb := atan_taylor_bound hu (ord / 2 + 1)
      push_cast at htb ⊢; exact htb
  exact (ok_add hA0 hS).congr fun xs hx => by
    have h := arctan_add_eq (hden_pos xs hx)
    rw [← h]; congr 1; ring

theorem ok_atan (ord prec : Nat) {ms hs : List ℚ} {f : List ℝ → ℝ} {A : MTM}
    (hf : MTMok ms hs f A) : MTMok ms hs (fun xs => Real.arctan (f xs)) (MTM.atan ord prec hs A) := by
  have hG0 := ok_tail hf
  rcases hsp : polySplitConst A.P with ⟨c0, pt⟩
  rw [hsp] at hG0
  dsimp only at hG0
  unfold MTM.atan
  rw [hsp]
  dsimp only
  split
  · exact ok_whole _ _ _
  · rename_i hpos
    have hpos' : posKI (KI.one.add ((KI.ofRat c0).mul ((KI.ofRat c0).add ((polyRange hs pt).add A.R)))) = true := by
      cases hb : posKI (KI.one.add ((KI.ofRat c0).mul ((KI.ofRat c0).add ((polyRange hs pt).add A.R)))) <;> simp_all
    have hdenTM : MTMok ms hs (fun xs => 1 + (c0 : ℝ) * ((c0 : ℝ) + (f xs - (c0 : ℝ))))
        (MTM.add (MTM.constQ (1 + c0 * c0)) (MTM.scaleQ c0 ⟨pt, A.R⟩)) :=
      (ok_add (ok_constQ ms hs (1 + c0 * c0)) (ok_scaleQ c0 hG0)).congr fun xs _ => by push_cast; ring
    have hU : MTMok ms hs (fun xs => (f xs - (c0 : ℝ)) / (1 + (c0 : ℝ) * ((c0 : ℝ) + (f xs - (c0 : ℝ)))))
        (MTM.mul ord prec hs ⟨pt, A.R⟩ (MTM.inv ord prec hs (MTM.add (MTM.constQ (1 + c0 * c0)) (MTM.scaleQ c0 ⟨pt, A.R⟩)))) :=
      (ok_mul ord prec hG0 (ok_inv ord prec hdenTM)).congr fun xs _ => by rw [div_eq_mul_inv]
    split
    · rename_i r hrm
      exact ok_atan_body ord prec c0 r hG0 hpos' hU hrm
    · exact ok_whole _ _ _

/-! #### Soundness of `mtmEval` for `IExpr` -/

set_option linter.concreteInstances false
variable [ExtTbl] [ExtSem]

theorem ok_mtmEval (ord prec : Nat) (ms hs : List ℚ) :
    ∀ e : IExpr, MTMok ms hs (fun xs => e.denote xs) (mtmEval ord prec ms hs e)
  | .var i => ok_var ms hs i
  | .rat q => ok_constQ ms hs q
  | .pi =>
    have hp := pi_toI
    ok_constKI prec hp.2 (hp.1 ▸ InvTrig.pi_mem_toSet)
  | .add a b => ok_add (ok_mtmEval ord prec ms hs a) (ok_mtmEval ord prec ms hs b)
  | .sub a b => ok_sub (ok_mtmEval ord prec ms hs a) (ok_mtmEval ord prec ms hs b)
  | .mul a b => ok_mul ord prec (ok_mtmEval ord prec ms hs a) (ok_mtmEval ord prec ms hs b)
  | .div a b =>
    (ok_mul ord prec (ok_mtmEval ord prec ms hs a)
      (ok_inv ord prec (ok_mtmEval ord prec ms hs b))).congr fun xs _ => by
      simp [IExpr.denote, div_eq_mul_inv]
  | .neg a => ok_neg (ok_mtmEval ord prec ms hs a)
  | .inv a => ok_inv ord prec (ok_mtmEval ord prec ms hs a)
  | .pow a n => ok_pow ord prec (ok_mtmEval ord prec ms hs a) n
  | .exp a => ok_exp ord prec (ok_mtmEval ord prec ms hs a)
  | .log a => ok_log ord prec (ok_mtmEval ord prec ms hs a)
  | .sin a =>
    (ok_sinCos false ord prec (ok_mtmEval ord prec ms hs a)).congr fun _ _ => rfl
  | .cos a =>
    (ok_sinCos true ord prec (ok_mtmEval ord prec ms hs a)).congr fun _ _ => rfl
  | .sinh a => ok_sinh ord prec (ok_mtmEval ord prec ms hs a)
  | .cosh a => ok_cosh ord prec (ok_mtmEval ord prec ms hs a)
  | .sqrt a => ok_sqrt ord prec (ok_mtmEval ord prec ms hs a)
  | .atan a => ok_atan ord prec (ok_mtmEval ord prec ms hs a)
  | .abs _ | .atan2 _ _ | .tanh _ | .log2 _ | .log10 _ | .tan _ | .asin _ | .acos _
  | .matan _ | .ext _ _ _ | .extN _ _ _ => ok_whole ms hs _

/-! #### Soundness of `tsosOK` and `checkTSOS` -/

omit [ExtTbl] [ExtSem] in
theorem boxMidHalf?_sound :
    ∀ (env : List KI) (xs : List ℝ) (ms hs : List ℚ),
      boxMidHalf? env = some (ms, hs) →
      (∀ X ∈ env, WF X) →
      List.Forall₂ (fun x X => x ∈ (toI X).toSet) xs env →
      InShiftedBox xs ms hs
  | [], xs, ms, hs, h, _, hxs => by
    simp only [boxMidHalf?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    cases hxs
    intro i; simp [List.getD]
  | X :: rest, xs, ms, hs, h, hw, hxs => by
    cases hxs with
    | cons hx hrest =>
      rename_i x xs'
      unfold boxMidHalf? at h
      split at h
      · rename_i hnn
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnn
        cases hlo : Spec.bitsToRat? (UInt64.ofNat X.lo) <;>
        cases hhi : Spec.bitsToRat? (UInt64.ofNat X.hi) <;>
        cases hbm : boxMidHalf? rest <;>
        simp only [hlo, hhi, hbm, reduceCtorEq] at h
        rename_i l u p
        rcases p with ⟨ms', hs'⟩
        split at h
        · rename_i hlu
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have ⟨hxl, hxu⟩ := bitsToRat_bounds (hw X List.mem_cons_self) hnn.1 hnn.2 hlo hhi hx
          have ih := boxMidHalf?_sound rest xs' ms' hs' hbm
            (fun Y hY => hw Y (List.mem_cons_of_mem _ hY)) hrest
          intro i
          cases i with
          | zero =>
            simp only [List.getD_cons_zero]
            push_cast
            rw [abs_le]; constructor <;> linarith
          | succ i =>
            simpa only [List.getD_cons_succ] using ih i
        · simp at h
      · simp at h

omit [ExtTbl] [ExtSem] in
theorem shiftedBoxPolysFrom_sound (t : ℕ → ℝ) :
    ∀ (i : ℕ) (hs : List ℚ),
      (∀ k, k < hs.length → |t (i + k)| ≤ (hs.getD k 0 : ℝ)) →
      ∀ q ∈ shiftedBoxPolysFrom i hs, 0 ≤ q.eval t
  | _, [], _, q, hq => by simp [shiftedBoxPolysFrom] at hq
  | i, h :: rest, ht, q, hq => by
    simp only [shiftedBoxPolysFrom, List.mem_cons] at hq
    have hti : |t i| ≤ (h : ℝ) := by simpa using ht 0 (by simp)
    have ⟨h1, h2⟩ := abs_le.1 hti
    rcases hq with rfl | rfl | hq
    · rw [Poly.eval_add, Poly.eval_const]
      simp [Poly.eval, Mon.eval_var]; linarith
    · rw [Poly.eval_sub, Poly.eval_const]
      simp [Poly.eval, Mon.eval_var]; linarith
    · refine shiftedBoxPolysFrom_sound t (i + 1) rest ?_ q hq
      intro k hk
      have := ht (k + 1) (by simpa using Nat.succ_lt_succ hk)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

theorem tsosOK_sound (e : IExpr) (g : KI → Bool) (upper : Bool) (P : ℝ → Prop)
    (hg : ∀ F, WF F → g F = true → ∀ y ∈ (toI F).toSet, P y)
    (hP : ∀ y z, (if upper then z ≤ y else y ≤ z) → P y → P z)
    (ord prec : Nat) (c : ℚ) (cert : RealFP.SOS.Cert) (env : List KI) (xs : List ℝ)
    (hw : ∀ X ∈ env, WF X)
    (hxs : List.Forall₂ (fun x X => x ∈ (toI X).toSet) xs env)
    (h : tsosOK e g upper ord prec c cert env = true) : P (e.denote xs) := by
  simp only [tsosOK, Bool.and_eq_true] at h
  obtain ⟨hgc, hcheck⟩ := h
  cases hbm : boxMidHalf? env with
  | none => simp [hbm] at hcheck
  | some mh =>
    rcases mh with ⟨ms, hs⟩
    simp only [hbm] at hcheck
    have hin : InShiftedBox xs ms hs := boxMidHalf?_sound env xs ms hs hbm hw hxs
    have hmtm := ok_mtmEval ord prec ms hs e
    set A := mtmEval ord prec ms hs e
    split at hcheck
    · rename_i hnn
      simp only [Bool.not_eq_true'] at hnn
      cases hlo : Spec.bitsToRat? (UInt64.ofNat A.R.lo) <;>
      cases hhi : Spec.bitsToRat? (UInt64.ofNat A.R.hi) <;>
      simp only [hlo, hhi, Bool.false_eq_true] at hcheck
      rename_i rLo rHi
      have ⟨hr1, hr2⟩ := bitsToRat_bounds hmtm.1 hnn.1 hnn.2 hlo hhi (hmtm.2 xs hin)
      have hPc : P (c : ℝ) := by
        have hof := ofRat_toI c
        exact hg (KI.ofRat c) hof.2 hgc (c : ℝ) (hof.1 ▸ mem_toSet_ofRat c)
      have hgs_nn : ∀ q ∈ shiftedBoxPolys hs, 0 ≤ q.eval (shiftEnv xs ms) :=
        shiftedBoxPolysFrom_sound (shiftEnv xs ms) 0 hs fun k _ => by
          simpa [shiftEnv] using hin k
      have hnn_sos := RealFP.SOS.Cert.nonneg_poly cert _ _ hcheck (shiftEnv xs ms) hgs_nn
      cases upper
      · simp only [Bool.false_eq_true, ↓reduceIte, Poly.eval_add, Poly.eval_const, Rat.cast_sub] at hnn_sos
        exact hP (c : ℝ) (e.denote xs) (by simp; linarith) hPc
      · simp only [↓reduceIte, Poly.eval_sub, Poly.eval_const, Rat.cast_sub] at hnn_sos
        exact hP (c : ℝ) (e.denote xs) (by simp; linarith) hPc
    · simp at hcheck

theorem checkTSOS_sound : ∀ (c : TSOSCert) (e : IExpr) (g : KI → Bool) (upper : Bool) (P : ℝ → Prop),
    (∀ F, WF F → g F = true → ∀ y ∈ (toI F).toSet, P y) →
    (∀ y z, (if upper then z ≤ y else y ≤ z) → P y → P z) →
    ∀ (env : List KI) (xs : List ℝ), (∀ X ∈ env, WF X) →
      List.Forall₂ (fun x X => x ∈ (toI X).toSet) xs env →
      checkTSOS e g upper c env = true → P (e.denote xs) := by
  intro c
  induction c with
  | m c =>
    intro e g upper P hg hP env xs hw hxs hc
    exact checkM_sound c e g upper P hg hP env xs hw hxs (by simpa [checkTSOS] using hc)
  | tsos ord prec c cert =>
    intro e g upper P hg hP env xs hw hxs hc
    exact tsosOK_sound e g upper P hg hP ord prec c cert env xs hw hxs hc
  | split i m l r ihl ihr =>
    intro e g upper P hg hP env xs hw hxs hc
    simp only [checkTSOS, Bool.and_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨hn, hm⟩, hcl⟩, hcr⟩ := hc
    have hm' : m < 2 ^ 64 := Nat.blt_eq ▸ hm
    have hwi := getD_wf hw i
    have hx := getD_mem_toI hxs i
    generalize env.getD i zeroK = X at hx hwi hcl hcr
    rcases split_mem (lo := X.lo) (hi := X.hi) hm' hn hx with h1 | h1
    · exact ihl e g upper P hg hP (env.set i ⟨X.lo, m⟩) xs
        (set_wf hw i (Y := ⟨X.lo, m⟩) ⟨hwi.1, hm'⟩) (forall2_set hxs i (Y := ⟨X.lo, m⟩) h1) hcl
    · exact ihr e g upper P hg hP (env.set i ⟨m, X.hi⟩) xs
        (set_wf hw i (Y := ⟨m, X.hi⟩) ⟨hm', hwi.2⟩) (forall2_set hxs i (Y := ⟨m, X.hi⟩) h1) hcr

theorem proveTSOS_le (e : IExpr) (bs : List (ℚ × ℚ)) (c : ℚ) (cert : TSOSCert)
    (h : checkTSOS e (gLe (KI.ofRat c).lo) true cert (boxes bs) = true) (xs : List ℝ)
    (hxs : InBoxes xs bs) : e.denote xs ≤ (c : ℝ) :=
  checkTSOS_sound cert e _ true (fun y => y ≤ (c : ℝ)) (gLe_sound c)
    (fun _ _ h hy => by simp only [↓reduceIte] at h; linarith) _ xs (boxes_wf bs) (boxes_mem hxs) h

theorem proveTSOS_ge (e : IExpr) (bs : List (ℚ × ℚ)) (c : ℚ) (cert : TSOSCert)
    (h : checkTSOS e (gGe (KI.ofRat c).hi) false cert (boxes bs) = true) (xs : List ℝ)
    (hxs : InBoxes xs bs) : (c : ℝ) ≤ e.denote xs :=
  checkTSOS_sound cert e _ false (fun y => (c : ℝ) ≤ y) (gGe_sound c)
    (fun _ _ h hy => by simp only [Bool.false_eq_true, ↓reduceIte] at h; linarith) _ xs (boxes_wf bs) (boxes_mem hxs) h

theorem proveTSOS_lt (e : IExpr) (bs : List (ℚ × ℚ)) (c : ℚ) (cert : TSOSCert)
    (h : checkTSOS e (gLt (KI.ofRat c).lo) true cert (boxes bs) = true) (xs : List ℝ)
    (hxs : InBoxes xs bs) : e.denote xs < (c : ℝ) :=
  checkTSOS_sound cert e _ true (fun y => y < (c : ℝ)) (gLt_sound c)
    (fun _ _ h hy => by simp only [↓reduceIte] at h; linarith) _ xs (boxes_wf bs) (boxes_mem hxs) h

theorem proveTSOS_gt (e : IExpr) (bs : List (ℚ × ℚ)) (c : ℚ) (cert : TSOSCert)
    (h : checkTSOS e (gGt (KI.ofRat c).hi) false cert (boxes bs) = true) (xs : List ℝ)
    (hxs : InBoxes xs bs) : (c : ℝ) < e.denote xs :=
  checkTSOS_sound cert e _ false (fun y => (c : ℝ) < y) (gGt_sound c)
    (fun _ _ h hy => by simp only [Bool.false_eq_true, ↓reduceIte] at h; linarith) _ xs (boxes_wf bs) (boxes_mem hxs) h

end

end RealFP.TaylorSOS
