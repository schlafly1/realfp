/-
The polynomial-field Lohner checker (`Interval64.KF.lohCheckP`) with the Taylor map at the
centre evaluated in **Interval128** (double-double endpoints): `lohCheckPD`.

Only the parts where binary64 rounding limits the width are moved to double-double:
`φ(c)` (the Taylor polynomial at the rational centre, a sum of large terms that cancel) and the
two affine combinations `R' ⊇ A'⁻¹(φ(c) + E − c') + (A'⁻¹ J A) R` and `c' + A' R'`. The
remainder `E` and the Jacobian `J` are small or multiply the small `R` and stay in binary64
(their values are embedded exactly). The certificate format (`LStepV`, binary64 boxes) is that of
`lohCheckP`: `R'` (centred at `0`) and `X'` are compared through the outward binary64 hull of the
double-double result. Soundness: `RealFPMathlib/ODEPoly128.lean`.
-/
import Interval64.Kernel.ODEPoly
import Interval128.Reflect

namespace Interval64.KF

open Interval128.Refl (I evalD hull64)

/-- A polynomial expression with its constants as double-double intervals. -/
abbrev CED := IExpr × List Rat × List I

def ced0 : CED := (.rat 0, [], [])

def toCED (P : Poly) : CED := (toEo P.length 0 P, P.map (·.1), P.map fun t => Interval128.ofRat t.1)

/-- Exact embedding of a binary64 interval. -/
def embedK (K : KI) : I := Interval128.ofInterval64 (toIv K)

/-- `X ⊆ K` through the outward binary64 hull of `X`. -/
def subDK (X : I) (K : KI) : Bool :=
  match hull64 X with
  | some K' => subK K' K
  | none => false

def allSubD (Xs : List I) (Ks : List KI) : Bool :=
  Nat.beq Xs.length Ks.length && (List.zipWith subDK Xs Ks).all id

/-- `meet (hull64 X) K`, or `K` if the hull fails. -/
def meetDK (X : I) (K : KI) : KI :=
  match hull64 X with
  | some K' => KI.meet K' K
  | none => K

/-- Step data: the binary64 data of `lohCheckP` plus the Taylor maps with double-double
constants. -/
structure LohDataPD where
  base : LohDataP
  phiD : List CED

def lohDataPDL (n : Nat) (Ls : List (List Poly)) (p : Nat) (h : Rat) : LohDataPD :=
  { base := lohDataPL n Ls p h
    phiD := (List.range n).map fun k => toCED (phiL Ls p h k) }

variable [ExtTbl]

def cevalD (env : List I) (e : CED) : I := evalD (e.2.2 ++ env) e.1

def lohBoxesPD (n : Nat) (D : LohDataPD) (a b : Rat) (X : List KI) (c : List Rat)
    (A : List (List Rat)) (R B R' : List KI) (c' : List Rat) (A' Ai' : List (List Rat)) :
    List I × List KI :=
  let T0 := KI.ofRat a
  let C := c.map KI.ofRat
  let envT := KI.ofRatInterval a b :: B
  let envM := T0 :: hullL X C
  let E := D.base.rem.map (ceval envT)
  let PD := D.phiD.map (cevalD (Interval128.ofRat a :: c.map Interval128.ofRat))
  let envR := PD ++ E.map embedK ++ R.map embedK ++ (D.base.dphi.map (ceval envM)).map embedK
  let Rc := (List.range n).map fun i => evalD envR (rexpE n A Ai' c' i)
  let Xc := (List.range n).map fun i =>
    meetDK (evalD (R'.map embedK) (affE n c' A' i))
      (evalKO [ceval (T0 :: X) (D.base.phi.getD i ce0), E.getD i zeroK] (.add (.var 0) (.var 1)))
  (Rc, Xc)

/-- **Step check**, double-double centre. -/
def lohStepOKPD (fs : List IExpr) (D : LohDataPD) (a b : Rat) (X : List KI) (c : List Rat)
    (A : List (List Rat)) (R : List KI) (s : LStep) : Bool :=
  let n := fs.length
  let (B, X', R', c', A', Ai') := s
  let bx := lohBoxesPD n D a b X c A R B R' c' A' Ai'
  decide (a < b) && Nat.beq c.length n && Nat.beq R.length n &&
    picardOKO fs (KI.ofRatInterval a b) (KI.ofRatInterval 0 (b - a)) X B &&
    allSubD bx.1 R' && allSub bx.2 X' && matIdOK n A' Ai'

def lohDefaultPD : LohDataPD := ⟨lohDefaultP, []⟩

def lohRunPD (fs : List IExpr) (Ds : List LohDataPD) (hs : List Rat) :
    Rat → List KI → List Rat → List (List Rat) → List KI → List LStepV → Option (Rat × List KI)
  | a, X, _, _, _, [] => some (a, X)
  | a, X, c, A, R, (k, s) :: cs =>
    bif Nat.blt k hs.length &&
        lohStepOKPD fs (Ds.getD k lohDefaultPD) a (a + hs.getD k 0) X c A R s then
      lohRunPD fs Ds hs (a + hs.getD k 0) s.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.1 cs
    else none

def lohDatasPD (fs : List IExpr) (p : Nat) (hs : List Rat) : Option (List LohDataPD) :=
  match polyFs fs with
  | none => none
  | some F =>
    let Ls := liePolys F p
    some (hs.map (lohDataPDL fs.length Ls p))

/-- **Checker, polynomial fields, double-double centre.** Same inputs and meaning as
`lohCheckP`. -/
def lohCheckPD (fs : List IExpr) (p : Nat) (t0 : Rat) (hs : List Rat) (bs0 : List (Rat × Rat))
    (cs : List LStepV) (t1 : Rat) (goal tube : List (Rat × Rat)) : Bool :=
  Nat.beq bs0.length fs.length && Nat.beq goal.length fs.length && Nat.blt 0 p &&
  (tube.isEmpty || (Nat.beq tube.length fs.length && allInRat (boxes bs0) tube &&
    cs.all fun s => allInRat s.2.1 tube)) &&
  match lohDatasPD fs p hs with
  | none => false
  | some Ds =>
    match lohRunPD fs Ds hs t0 (boxes bs0) (midQ bs0) (idM fs.length) (lohR0 bs0) cs with
    | none => false
    | some (te, X) => decide (te = t1) && allInRat X goal

/-! ### Search (untrusted) -/

/-- Exact rational value of a finite double-double `h + l` (`0` otherwise). -/
def ddQ (h l : Float) : Rat := fRat h + fRat l

/-- Midpoint of a double-double interval as a rational. -/
def midD (X : I) : Rat := (ddQ X.lh X.ll + ddQ X.uh X.ul) / 2

def lohSearchStepPD (fs : List IExpr) (D : LohDataPD) (mode iters : Nat) (a b : Rat)
    (X : List KI) (c : List Rat) (A : List (List Rat)) (R : List KI) : Option LStep :=
  let n := fs.length
  match findBO fs (KI.ofRatInterval a b) (KI.ofRatInterval 0 (b - a)) X iters (X.map widenK) with
  | none => none
  | some B =>
    let T0 := KI.ofRat a
    let C := c.map KI.ofRat
    let envT := KI.ofRatInterval a b :: B
    let envM := T0 :: hullL X C
    let PD := D.phiD.map (cevalD (Interval128.ofRat a :: c.map Interval128.ofRat))
    let E := D.base.rem.map (ceval envT)
    let J := D.base.dphi.map (ceval envM)
    let c' := (List.range n).map fun k =>
      midD (Interval128.add (PD.getD k (Interval128.ofRat 0)) (embedK (E.getD k zeroK)))
    let Jm : Nat → Nat → Float := fun k j =>
      let K := J.getD (k * n + j) zeroK
      (kf K.lo + kf K.hi) / 2
    let M := mulRound n Jm A
    let A1 := if mode == 1 then qrRound n M fun l =>
      let K := R.getD l zeroK; kf K.hi - kf K.lo + 1e-300 else M
    let (A', Ai') := match invQ n A1 with
      | some Ai => (A1, Ai)
      | none => (idM n, idM n)
    let envR := PD ++ E.map embedK ++ R.map embedK ++ J.map embedK
    let R'o := (List.range n).map fun i => hull64 (evalD envR (rexpE n A Ai' c' i))
    if R'o.any (·.isNone) then none else
    let R' := R'o.map fun o => o.getD zeroK
    let X' := (List.range n).map fun i =>
      meetDK (evalD (R'.map embedK) (affE n c' A' i))
        (evalKO [ceval (T0 :: X) (D.base.phi.getD i ce0), E.getD i zeroK] (.add (.var 0) (.var 1)))
    some (B, X', R', c', A', Ai')

/-- **Adaptive search** for `lohCheckPD` (as `lohSearchP`). -/
def lohSearchPDW (fs : List IExpr) (p mode iters : Nat) (t0 t1 : Rat) (hs : List Rat)
    (tol : Float) (bs0 : List (Rat × Rat)) (maxSteps : Nat)
    (wcap : Float) : List LStepV :=
  match lohDatasPD fs p hs with
  | none => []
  | some Ds =>
  let L := hs.length
  let rec fit (rem : Rat) (j : Nat) (fuel : Nat) : Nat :=
    match fuel with
    | 0 => L
    | f + 1 => if j < L && hs.getD j 0 > rem then fit rem (j + 1) f else j
  let rec tryStep (a : Rat) (X : List KI) (c : List Rat) (A : List (List Rat)) (R : List KI)
      (j : Nat) (fuel : Nat) : Option (Nat × LStep × Bool) :=
    match fuel with
    | 0 => none
    | f + 1 =>
      if j ≥ L then none else
      let h := hs.getD j 0
      let D := Ds.getD j lohDefaultPD
      match lohSearchStepPD fs D mode iters a (a + h) X c A R with
      | none => tryStep a X c A R (j + 1) f
      | some st =>
        let E := D.base.rem.map (ceval (KI.ofRatInterval a (a + h) :: st.1))
        let w := maxWidth E
        let lim := tol * ratF h
        if (w > lim || w.isNaN) && j + 1 < L then tryStep a X c A R (j + 1) f
        else some (j, st, w < lim / 16)
  let rec go : Nat → Rat → List KI → List Rat → List (List Rat) → List KI → Nat → List LStepV
    | 0, _, _, _, _, _, _ => []
    | k + 1, a, X, c, A, R, j =>
      if a ≥ t1 then [] else
      let j0 := fit (t1 - a) j L
      match tryStep a X c A R j0 L with
      | none => []
      | some (j', s, easy) =>
        (j', s) :: if maxWidth s.2.1 > wcap then [] else go k (a + hs.getD j' 0) s.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.1
          (if easy && j' > 0 then j' - 1 else j')
  go maxSteps t0 (boxes bs0) (midQ bs0) (idM fs.length) (lohR0 bs0) 0

/-- `lohSearchPDW` without a width cap (the run stops only at `t1`, after `maxSteps` steps, or when no
step size works). -/
def lohSearchPD (fs : List IExpr) (p mode iters : Nat) (t0 t1 : Rat) (hs : List Rat)
    (tol : Float) (bs0 : List (Rat × Rat)) (maxSteps : Nat) : List LStepV :=
  lohSearchPDW fs p mode iters t0 t1 hs tol bs0 maxSteps 1e300

end Interval64.KF
