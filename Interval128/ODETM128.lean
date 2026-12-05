/-
Double-double (Interval128) versions of the Taylor-model checker and double-double output boxes
for the Lohner checker (`docs/ODE.md`).

* `tmCheckPD` / `tmTreeCheckD` / `tmTreeSplitCheckD` / `tmSplitCheckD`: as `tmCheckP` /
  `tmTreeCheck` / `tmTreeSplitCheck` / `tmSplitCheck`, but the interval-coefficient polynomials of
  the step (`φ(a, T(u)) − T'(u)`, truncated at degree `M`), their range and the remainder update
  `R' ⊇ A'⁻¹(Δ + E) + (A'⁻¹ J A) R` are computed in double-double (`IvPolyD`, `evalD`). The
  certificate format is unchanged (`TStepV`, `TmTree`); the search writes `T'` with double-double
  precision rational coefficients.
* `lohCheckPQ` / `lohSplitCheckPQ`: `lohCheckPD` steps, but the goal is also accepted when the
  double-double affine form `c + A·R` of the final state lies in it.

**Output boxes in double-double.** In both checkers the goal test at the end of a run is
`X ⊆ goal` (the binary64 certificate box, as before) **or** the final state evaluated in
double-double: `range(T) + A·R ⊆ goal` (Taylor models) or `c + A·R ⊆ goal` (Lohner), compared
exactly with the rational goal (`gGe`, `gLe`). The certificate boxes `X'` and `R'` stay binary64:
`X'` only enters the next step through the a priori box and the Jacobian `J` (both multiply the
small `R`, so their binary64 width does not limit the result), and `R'` is centred at `0`, where
binary64 keeps full relative precision. The precise part of the state, `c` (or `T`) and `A`, is
rational. So the width at `t₁` is no longer bounded below by the binary64 rounding of the
coordinates (about `10⁻¹⁵` for Lorenz). Soundness: `RealFPMathlib/ODETM128.lean`.
-/
import Interval64.Kernel.ODETM
import Interval128.ODEPoly
import Interval128.ODETMCut

namespace Interval64.KF

open Interval128.Refl (I evalD hull64)

/-! ### Interval polynomials with double-double coefficients -/

/-- Polynomial in `u` with double-double interval coefficients. -/
abbrev IvPolyD := List (I × Mono)

def dAdd (X Y : I) : I := X + Y
def dMul (X Y : I) : I := X * Y

/-- Range of a monomial on `[-1, 1]ⁿ` (exact binary64 bounds `1` or `[-1, 1]`, embedded). -/
def monoRangeD (m : Mono) : I := Interval128.ofInterval64 (monoRange m)

def ipInsertD (t : I × Mono) : IvPolyD → IvPolyD
  | [] => [t]
  | s :: P => if s.2 == t.2 then (dAdd s.1 t.1, s.2) :: P else s :: ipInsertD t P

def ipAddD (P Q : IvPolyD) : IvPolyD := Q.foldl (fun acc t => ipInsertD t acc) P

/-- `t·Q` added to `acc`, terms above degree `M` bounded into the constant term. -/
def ipMulTermD (M : Nat) (t : I × Mono) (Q acc : IvPolyD) : IvPolyD :=
  Q.foldl (fun acc s =>
    let m := monoAdd t.2 s.2
    let C := dMul t.1 s.1
    if monoDeg m ≤ M then ipInsertD (C, m) acc else ipInsertD (dMul C (monoRangeD m), []) acc) acc

def ipMulD (M : Nat) (P Q : IvPolyD) : IvPolyD := P.foldl (fun acc t => ipMulTermD M t Q acc) []

def ipOneD : IvPolyD := [(Interval128.ofRat 1, [])]

def ipOfPolyD (T : Poly) : IvPolyD := T.map fun t => (Interval128.ofRat t.1, t.2)

def ipScaleD (q : Rat) (P : IvPolyD) : IvPolyD :=
  let c := Interval128.ofRat q
  P.map fun t => (dMul c t.1, t.2)

/-- Range on `[-1, 1]ⁿ`. -/
def ipRangeD (P : IvPolyD) : I :=
  P.foldl (fun acc t => dAdd acc (dMul t.1 (monoRangeD t.2))) (Interval128.ofRat 0)

def ipIterD (M : Nat) (b : IvPolyD) : Nat → IvPolyD → IvPolyD
  | 0, P => P
  | k + 1, P => ipIterD M b k (ipMulD M P b)

def powTabGoD (M : Nat) (b : IvPolyD) : Nat → IvPolyD → List IvPolyD
  | 0, _ => []
  | k + 1, P => P :: powTabGoD M b k (ipMulD M P b)

def powTabD (M N : Nat) (b : IvPolyD) : List IvPolyD := powTabGoD M b N ipOneD

def tabGetD (M : Nat) (b : IvPolyD) (tab : List IvPolyD) (e : Nat) : IvPolyD :=
  match tab[e]? with
  | some P => P
  | none => ipIterD M b e ipOneD

def monoIPD (M : Nat) : List IvPolyD → List (List IvPolyD) → Mono → IvPolyD
  | _, _, [] => ipOneD
  | bs, tabs, 0 :: m => monoIPD M bs.tail tabs.tail m
  | bs, tabs, e :: m =>
    ipMulD M (tabGetD M (bs.headD []) (tabs.headD []) e) (monoIPD M bs.tail tabs.tail m)

def ipEvalPolyD (M : Nat) (bs : List IvPolyD) (tabs : List (List IvPolyD)) (Φ : Poly) : IvPolyD :=
  Φ.foldl (fun acc t => ipAddD acc (ipScaleD t.1 (monoIPD M bs tabs t.2))) []

/-- `φₖ(a, T(u)) − T'ₖ(u)` with double-double coefficients. -/
def tmDeltaD (M N n : Nat) (D : LohDataT) (a : Rat) (T T' : List Poly) : List IvPolyD :=
  let bs := [(Interval128.ofRat a, [])] :: (List.range n).map fun i => ipOfPolyD (T.getD i [])
  let tabs := bs.map (powTabD M (tmTabN N D))
  (List.range n).map fun k =>
    ipAddD (ipEvalPolyD M bs tabs (D.phiP.getD k [])) (ipOfPolyD (pScale (-1) (T'.getD k [])))

variable [ExtTbl]

/-! ### Step check -/

/-- The boxes of a step: `R'` candidate in double-double, `X'` candidate in binary64 (as
`tmBoxes`). -/
def tmBoxesD (M N n : Nat) (D : LohDataT) (a b : Rat) (X : List KI) (T : List Poly)
    (A : List (List Rat)) (R B R' : List KI) (T' : List Poly) (A' Ai' : List (List Rat)) :
    List I × List KI :=
  let T0 := KI.ofRat a
  let TB := (List.range n).map fun i => ipRangeK (ipOfPoly (T.getD i []))
  let envT := KI.ofRatInterval a b :: B
  let envM := T0 :: hullL X TB
  let E := D.base.rem.map (ceval envT)
  let Dl := (tmDeltaD M N n D a T T').map ipRangeD
  let envR := Dl ++ E.map embedK ++ R.map embedK ++ (D.base.dphi.map (ceval envM)).map embedK
  let z := List.replicate n (0 : Rat)
  let Rc := (List.range n).map fun i => evalD envR (rexpE n A Ai' z i)
  let Xc := (List.range n).map fun i =>
    KI.meet (KI.add (ipRangeK (ipOfPoly (T'.getD i []))) (evalKO R' (affE n z A' i)))
      (evalKO [ceval (T0 :: X) (D.base.phi.getD i ce0), E.getD i zeroK] (.add (.var 0) (.var 1)))
  (Rc, Xc)

/-- **Step check** (Taylor models, double-double polynomial arithmetic). -/
def tmStepOKD (fs : List IExpr) (M N : Nat) (D : LohDataT) (a b : Rat) (X : List KI)
    (T : List Poly) (A : List (List Rat)) (R : List KI) (s : TStep) : Bool :=
  let n := fs.length
  let (B, X', R', T', A', Ai') := s
  let bx := tmBoxesD M N n D a b X T A R B R' T' A' Ai'
  decide (a < b) && Nat.beq R.length n &&
    picardOKO fs (KI.ofRatInterval a b) (KI.ofRatInterval 0 (b - a)) X B &&
    allSubD bx.1 R' && allSub bx.2 X' && matIdOK n A' Ai'

/-! ### Double-double goal tests -/

/-- A double-double interval inside `[g.1, g.2]` (exact rational comparison). -/
def inGoalD (g : Rat × Rat) (F : I) : Bool :=
  Interval128.Refl.gGe g.1 F && Interval128.Refl.gLe g.2 F

/-- Coordinate `i` of `T(u) + A·r` over `u ∈ [-1, 1]ⁿ`, `r ∈ R`, in double-double. -/
def tmCoordD (n : Nat) (T : List Poly) (A : List (List Rat)) (R : List KI) (i : Nat) : I :=
  dAdd (ipRangeD (ipOfPolyD (T.getD i [])))
    (evalD (R.map embedK) (affE n (List.replicate n 0) A i))

/-- Coordinatewise: `Xᵢ ⊆ goalᵢ` or the double-double `(T(u) + A·R)ᵢ ⊆ goalᵢ`. -/
def tmGoalD (n : Nat) (X : List KI) (T : List Poly) (A : List (List Rat)) (R : List KI)
    (goal : List (Rat × Rat)) : Bool :=
  Nat.beq R.length n && (List.range n).all fun i =>
    inRat (X.getD i zeroK) (goal.getD i (0, 0)) || inGoalD (goal.getD i (0, 0)) (tmCoordD n T A R i)

/-- Coordinatewise: `Xᵢ ⊆ goalᵢ` or the double-double `(c + A·R)ᵢ ⊆ goalᵢ`. -/
def affGoalD (n : Nat) (X : List KI) (c : List Rat) (A : List (List Rat)) (R : List KI)
    (goal : List (Rat × Rat)) : Bool :=
  Nat.beq R.length n && (List.range n).all fun i =>
    inRat (X.getD i zeroK) (goal.getD i (0, 0)) ||
      inGoalD (goal.getD i (0, 0)) (evalD (R.map embedK) (affE n c A i))

/-! ### Taylor-model trees and runs -/

/-- Check a `TmTree` from the state `(a, X, T, A, R)` with double-double steps; at the end the
goal must contain `X` or the double-double model. -/
def tmTreeGoD (fs : List IExpr) (M N : Nat) (Ds : List LohDataT) (hs : List Rat) (t1 : Rat)
    (goal tube : List (Rat × Rat)) :
    TmTree → Rat → List KI → List Poly → List (List Rat) → List KI → Bool
  | .done, a, X, T, A, R =>
    decide (a = t1) && (allInRat X goal || tmGoalD fs.length X T A R goal)
  | .step (k, s) nx, a, X, T, A, R =>
    Nat.blt k hs.length &&
      tmStepOKD fs M N (Ds.getD k lohDefaultT) a (a + hs.getD k 0) X T A R s &&
      (tube.isEmpty || allInRat s.1 tube) &&
      tmTreeGoD fs M N Ds hs t1 goal tube nx (a + hs.getD k 0) s.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.1
  | .cut d l r, a, X, T, A, R =>
    parAnd (fun _ => tmTreeGoD fs M N Ds hs t1 goal tube l a X (tmCutT d (-1) T) A R)
      (fun _ => tmTreeGoD fs M N Ds hs t1 goal tube r a X (tmCutT d 1 T) A R)

/-- **Checker, Taylor models with domain splits, double-double.** -/
def tmTreeCheckD (fs : List IExpr) (p M : Nat) (t0 : Rat) (hs : List Rat)
    (bs0 : List (Rat × Rat)) (tr : TmTree) (t1 : Rat) (goal tube : List (Rat × Rat)) : Bool :=
  Nat.beq bs0.length fs.length && Nat.beq goal.length fs.length && Nat.blt 0 p &&
  (tube.isEmpty || (Nat.beq tube.length fs.length && allInRat (boxes bs0) tube)) &&
  match lohDatasT fs p hs with
  | none => false
  | some Ds => tmTreeGoD fs M (p + 2) Ds hs t1 goal tube tr t0 (boxes bs0) (tmInit bs0)
      (idM fs.length) (List.replicate fs.length (KI.ofRat 0))

/-- `splitCheck` with `tmTreeCheckD` leaves. -/
def tmTreeSplitCheckD (fs : List IExpr) (p M : Nat) (t0 : Rat) (hs : List Rat)
    (bs0 : List (Rat × Rat)) (cert : SplitCert TmTree) (t1 : Rat) (goal tube : List (Rat × Rat)) :
    Bool :=
  splitCheck (fun a b c g tr => tmTreeCheckD fs p M a hs b tr c g tube) t0 bs0 t1 goal cert

/-- A list of steps as a tree without cuts. -/
def TmTree.ofList : List TStepV → TmTree
  | [] => .done
  | s :: cs => .step s (TmTree.ofList cs)

/-- **Checker, Taylor models, double-double** (a run without cuts): same inputs and certificates
as `tmCheckP`. -/
def tmCheckPD (fs : List IExpr) (p M : Nat) (t0 : Rat) (hs : List Rat) (bs0 : List (Rat × Rat))
    (cs : List TStepV) (t1 : Rat) (goal tube : List (Rat × Rat)) : Bool :=
  tmTreeCheckD fs p M t0 hs bs0 (TmTree.ofList cs) t1 goal tube

/-- `splitCheck` with `tmCheckPD` leaves. -/
def tmSplitCheckD (fs : List IExpr) (p M : Nat) (t0 : Rat) (hs : List Rat) (bs0 : List (Rat × Rat))
    (cert : SplitCert (List TStepV)) (t1 : Rat) (goal tube : List (Rat × Rat)) : Bool :=
  splitCheck (fun a b c g cs => tmCheckPD fs p M a hs b cs c g tube) t0 bs0 t1 goal cert

/-! ### Lohner runs with a double-double goal -/

/-- `lohCheckPD` steps; at the end the goal must contain `X` or the double-double `c + A·R`. -/
def lohGoPQ (fs : List IExpr) (Ds : List LohDataPD) (hs : List Rat) (t1 : Rat)
    (goal tube : List (Rat × Rat)) :
    List LStepV → Rat → List KI → List Rat → List (List Rat) → List KI → Bool
  | [], a, X, c, A, R => decide (a = t1) && (allInRat X goal || affGoalD fs.length X c A R goal)
  | (k, s) :: cs, a, X, c, A, R =>
    Nat.blt k hs.length &&
      lohStepOKPD fs (Ds.getD k lohDefaultPD) a (a + hs.getD k 0) X c A R s &&
      (tube.isEmpty || allInRat s.1 tube) &&
      lohGoPQ fs Ds hs t1 goal tube cs (a + hs.getD k 0) s.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.1

/-- **Checker, polynomial fields, double-double centre and goal.** Same inputs and certificates
as `lohCheckPD` (search `lohSearchPD`). -/
def lohCheckPQ (fs : List IExpr) (p : Nat) (t0 : Rat) (hs : List Rat) (bs0 : List (Rat × Rat))
    (cs : List LStepV) (t1 : Rat) (goal tube : List (Rat × Rat)) : Bool :=
  Nat.beq bs0.length fs.length && Nat.beq goal.length fs.length && Nat.blt 0 p &&
  (tube.isEmpty || (Nat.beq tube.length fs.length && allInRat (boxes bs0) tube)) &&
  match lohDatasPD fs p hs with
  | none => false
  | some Ds => lohGoPQ fs Ds hs t1 goal tube cs t0 (boxes bs0) (midQ bs0) (idM fs.length) (lohR0 bs0)

/-- `splitCheck` with `lohCheckPQ` leaves. -/
def lohSplitCheckPQ (fs : List IExpr) (p : Nat) (t0 : Rat) (hs : List Rat)
    (bs0 : List (Rat × Rat)) (cert : SplitCert (List LStepV)) (t1 : Rat)
    (goal tube : List (Rat × Rat)) : Bool :=
  splitCheck (fun a b c g cs => lohCheckPQ fs p a hs b cs c g tube) t0 bs0 t1 goal cert

/-! ### Search (untrusted) -/

/-- One double-double search step (as `tmSearchStep`; `T'` gets the double-double midpoints of
the coefficients, `R'` the binary64 hull of the double-double remainder). -/
def tmSearchStepD (fs : List IExpr) (M N : Nat) (D : LohDataT) (mode : Nat) (a b : Rat)
    (X : List KI) (T : List Poly) (A : List (List Rat)) (R B : List KI) : Option TStep :=
  let n := fs.length
  let T0 := KI.ofRat a
  let TB := (List.range n).map fun i => ipRangeK (ipOfPoly (T.getD i []))
  let envT := KI.ofRatInterval a b :: B
  let envM := T0 :: hullL X TB
  let E := D.base.rem.map (ceval envT)
  let J := D.base.dphi.map (ceval envM)
  let Psi := tmDeltaD M N n D a T []
  let T' : List Poly := Psi.map fun P => P.map fun t => (midD t.1, t.2)
  let Dl := (List.range n).map fun k =>
    ipRangeD (ipAddD (Psi.getD k []) (ipOfPolyD (pScale (-1) (T'.getD k []))))
  let Jm : Nat → Nat → Float := fun k j =>
    let K := J.getD (k * n + j) zeroK
    (kf K.lo + kf K.hi) / 2
  let Mm := mulRound n Jm A
  let A1 := if mode == 1 then qrRound n Mm fun l =>
    let K := R.getD l zeroK; kf K.hi - kf K.lo + 1e-300 else Mm
  let (A', Ai') := match invQ n A1 with
    | some Ai => (A1, Ai)
    | none => (idM n, idM n)
  let z := List.replicate n (0 : Rat)
  let envR := Dl ++ E.map embedK ++ R.map embedK ++ J.map embedK
  let R'o := (List.range n).map fun i => hull64 (evalD envR (rexpE n A Ai' z i))
  if R'o.any (·.isNone) then none else
  let R' := R'o.map fun o => o.getD zeroK
  let X' := (List.range n).map fun i =>
    KI.meet (KI.add (ipRangeK (ipOfPoly (T'.getD i []))) (evalKO R' (affE n z A' i)))
      (evalKO [ceval (T0 :: X) (D.base.phi.getD i ce0), E.getD i zeroK] (.add (.var 0) (.var 1)))
  some (B, X', R', T', A', Ai')

/-- One search step from a state (as `tmTryStep`). -/
def tmTryStepD (fs : List IExpr) (M N : Nat) (Ds : List LohDataT) (hs : List Rat)
    (mode iters : Nat) (tol : Float) (a : Rat) (X : List KI) (T : List Poly)
    (A : List (List Rat)) (R : List KI) : Nat → Nat → Option (Nat × TStep × Bool)
  | _, 0 => none
  | j, f + 1 =>
    let L := hs.length
    if j ≥ L then none else
    let h := hs.getD j 0
    let D := Ds.getD j lohDefaultT
    match findBO fs (KI.ofRatInterval a (a + h)) (KI.ofRatInterval 0 h) X iters (X.map widenK) with
    | none => tmTryStepD fs M N Ds hs mode iters tol a X T A R (j + 1) f
    | some B =>
      let E := D.base.rem.map (ceval (KI.ofRatInterval a (a + h) :: B))
      let w := maxWidth E
      let lim := tol * ratF h
      if (w > lim || w.isNaN) && j + 1 < L then
        tmTryStepD fs M N Ds hs mode iters tol a X T A R (j + 1) f
      else match tmSearchStepD fs M N D mode a (a + h) X T A R B with
        | some s => some (j, s, w < lim / 16)
        | none => tmTryStepD fs M N Ds hs mode iters tol a X T A R (j + 1) f

/-- Domain-split search with double-double steps (as `tmCutGo`). -/
def tmCutGoD (fs : List IExpr) (M N : Nat) (Ds : List LohDataT) (hs : List Rat) (mode iters : Nat)
    (tol : Float) (t1 : Rat) (grow wcap : Float) :
    Nat → Nat → Rat → List KI → List Poly → List (List Rat) → List KI → Nat → Float → TmTree
  | 0, _, _, _, _, _, _, _, _ => .done
  | f + 1, depth, a, X, T, A, R, j, rlim =>
    if a ≥ t1 then .done else
    let cutHere (w : Float) : TmTree :=
      let d := cutDim fs.length T
      let lim := (if w > rlim then w else rlim) * grow
      .cut d (tmCutGoD fs M N Ds hs mode iters tol t1 grow wcap f (depth - 1) a X (tmCutT d (-1) T) A R j lim)
        (tmCutGoD fs M N Ds hs mode iters tol t1 grow wcap f (depth - 1) a X (tmCutT d 1 T) A R j lim)
    let j0 := fitStep hs (t1 - a) j hs.length
    match tmTryStepD fs M N Ds hs mode iters tol a X T A R j0 hs.length with
    | none => if depth > 0 then cutHere 0 else .done
    | some (j', s, easy) =>
      let w := remWidth s.2.2.2.2.1 s.2.2.1
      if depth > 0 && (w > rlim || w.isNaN) then cutHere w else
      if maxWidth s.2.1 > wcap then .step (j', s) .done else
      .step (j', s) (tmCutGoD fs M N Ds hs mode iters tol t1 grow wcap f depth (a + hs.getD j' 0)
        s.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.1 (if easy && j' > 0 then j' - 1 else j') rlim)

/-- Search for `tmTreeCheckD` (arguments as `tmCutSearch`). -/
def tmCutSearchD (fs : List IExpr) (p M mode iters : Nat) (t0 t1 : Rat) (hs : List Rat)
    (tol : Float) (bs0 : List (Rat × Rat)) (maxSteps depth : Nat) (rlim0 grow wcap : Float) :
    TmTree :=
  match lohDatasT fs p hs with
  | none => .done
  | some Ds => tmCutGoD fs M (p + 2) Ds hs mode iters tol t1 grow wcap maxSteps depth t0 (boxes bs0)
      (tmInit bs0) (idM fs.length) (List.replicate fs.length (KI.ofRat 0)) 0 rlim0

/-- The steps of a tree up to its first `done` or `cut`. -/
def TmTree.toList : TmTree → List TStepV
  | .done => []
  | .step s nx => s :: TmTree.toList nx
  | .cut _ _ _ => []

/-- **Adaptive search** for `tmCheckPD` with a width cap (no cuts). -/
def tmSearchDW (fs : List IExpr) (p M mode iters : Nat) (t0 t1 : Rat) (hs : List Rat)
    (tol : Float) (bs0 : List (Rat × Rat)) (maxSteps : Nat) (wcap : Float) : List TStepV :=
  (tmCutSearchD fs p M mode iters t0 t1 hs tol bs0 maxSteps 0 1e300 1 wcap).toList

/-- **Adaptive search** for `tmCheckPD` (as `tmSearch`). -/
def tmSearchD (fs : List IExpr) (p M mode iters : Nat) (t0 t1 : Rat) (hs : List Rat)
    (tol : Float) (bs0 : List (Rat × Rat)) (maxSteps : Nat) : List TStepV :=
  tmSearchDW fs p M mode iters t0 t1 hs tol bs0 maxSteps 1e300

/-- Split search with `tmSearchDW` leaves (arguments as `tmSplitSearch`). -/
def tmSplitSearchD (fs : List IExpr) (p M mode iters : Nat) (t0 t1 : Rat) (hs : List Rat)
    (tol : Float) (bs0 : List (Rat × Rat)) (maxSteps : Nat) (wmax : Float) (smode depth : Nat)
    (wcap : Float) : SplitCert (List TStepV) :=
  splitSearch (fun a b c w => tmSearchDW fs p M mode iters a c hs tol b maxSteps w) (·.1)
    (·.2.2.1) hs wmax wcap smode t1 depth t0 bs0

/-! ### Double-double output boxes (untrusted; to choose a goal) -/

/-- The exact rational endpoints of a double-double interval (`none` if not finite). -/
def ratOfD (F : I) : Option (Rat × Rat) :=
  match Interval128.ddRat? F.lh F.ll, Interval128.ddRat? F.uh F.ul with
  | some l, some u => some (l, u)
  | _, _ => none

/-- The narrower of the binary64 box `Xᵢ` and the double-double interval `F` (rational
endpoints). -/
def narrowD (K : KI) (F : I) : Rat × Rat :=
  let b := (fRat (kf K.lo), fRat (kf K.hi))
  match ratOfD F with
  | some q => if q.2 - q.1 < b.2 - b.1 then q else b
  | none => b

/-- Final box for `tmGoalD`: coordinatewise the narrower of `X` and the double-double
`T(u) + A·R`. -/
def tmBoxD (n : Nat) (X : List KI) (T : List Poly) (A : List (List Rat)) (R : List KI) :
    List (Rat × Rat) :=
  (List.range n).map fun i => narrowD (X.getD i zeroK) (tmCoordD n T A R i)

/-- Final box for `affGoalD`. -/
def affBoxD (n : Nat) (X : List KI) (c : List Rat) (A : List (List Rat)) (R : List KI) :
    List (Rat × Rat) :=
  (List.range n).map fun i => narrowD (X.getD i zeroK) (evalD (R.map embedK) (affE n c A i))

/-- Hull of the final boxes (`tmBoxD`) of a `TmTree` from `(X, T, A, R)`. -/
def tmTreeHullD (n : Nat) :
    TmTree → List KI → List Poly → List (List Rat) → List KI → List (Rat × Rat)
  | .done, X, T, A, R => tmBoxD n X T A R
  | .step s nx, _, _, _, _ => tmTreeHullD n nx s.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.1
  | .cut d l r, X, T, A, R => ratHull (tmTreeHullD n l X (tmCutT d (-1) T) A R)
      (tmTreeHullD n r X (tmCutT d 1 T) A R)

/-- Final box of a run of `tmTreeCheckD` from `bs0` (a goal it accepts). -/
def tmHullD (bs0 : List (Rat × Rat)) (tr : TmTree) : List (Rat × Rat) :=
  tmTreeHullD bs0.length tr (boxes bs0) (tmInit bs0) (idM bs0.length)
    (List.replicate bs0.length (KI.ofRat 0))

/-- Hull of the final boxes of a split certificate with `tmCheckPD` leaves. -/
def splitHullTD (n : Nat) : SplitCert (List TStepV) → List (Rat × Rat) → List (Rat × Rat)
  | .leaf cs, b => tmTreeHullD n (TmTree.ofList cs) (boxes b) (tmInit b) (idM n)
      (List.replicate n (KI.ofRat 0))
  | .split d m l r, b => ratHull (splitHullTD n l (boxSetHi b d m)) (splitHullTD n r (boxSetLo b d m))
  | .seq _ X _ r, _ => splitHullTD n r X

/-- Double-double final box of a `lohCheckPQ` run from `bs0` (the last step's `c', A', R'`). -/
def lohHullD (bs0 : List (Rat × Rat)) (cs : List LStepV) : List (Rat × Rat) :=
  match cs.getLast? with
  | some (_, s) => affBoxD bs0.length s.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.1
  | none => bs0

end Interval64.KF
