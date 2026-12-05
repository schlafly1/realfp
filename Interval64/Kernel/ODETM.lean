/-
Taylor-model Lohner checker for polynomial fields: `tmCheckP`.

The state is `x = T(u) + A·r` with `u ∈ [-1, 1]ⁿ` (the initial condition, normalised: at the start
`Tᵢ(u) = midᵢ + radᵢ·uᵢ`), `T` a list of rational polynomials in `u` of degree `≤ M`, `A` a
rational matrix and `r ∈ R` (a box). One step to `b = a + h`:

* `x(b) = φ(a, x(a)) + E` (Taylor of order `p`, `E` the remainder over the a priori box `B`, as in
  `lohCheckP`);
* `φ(a, x(a)) = φ(a, T(u)) + J·A·r` (mean value theorem, `J ⊇ ∂φ/∂x` on the hull of `X` and the
  range of `T`);
* `φ(a, T(u))` is computed as a polynomial in `u` with **interval coefficients**, truncated at
  degree `M` (higher terms are bounded on `[-1, 1]ⁿ` and kept in the constant term);
* the certificate gives the new rational polynomials `T'`; the checker bounds
  `Δ = φ(a, T(u)) - T'(u)` on `[-1, 1]ⁿ` and checks
  `R' ⊇ A'⁻¹(Δ + E) + (A'⁻¹ J A) R` and `X' ⊇ (range T' + A' R') ∩ (φ(a, X) + E)`.

The dependence of the state on the initial condition is kept to degree `M`, so a wide initial box
is not wrapped into a box at every step. Soundness: `RealFPMathlib/ODETM.lean`.
-/
import Interval64.Kernel.ODEPoly

namespace Interval64.KF

/-- Polynomial in `u` with interval coefficients (`Interval64`: the C kernels run the products). -/
abbrev IvPoly := List (Interval64 × Mono)

/-- Total degree. -/
def monoDeg (m : Mono) : Nat := m.foldl (· + ·) 0

/-- One step: `(B, X', R', T', A', A'⁻¹)`. -/
abbrev TStep := List KI × List KI × List KI × List Poly × List (List Rat) × List (List Rat)

/-- A step with the index of its step size. -/
abbrev TStepV := Nat × TStep

/-- Step data: the `lohCheckP` data plus the Taylor maps as polynomials. -/
structure LohDataT where
  base : LohDataP
  phiP : List Poly

def lohDataTL (n : Nat) (Ls : List (List Poly)) (p : Nat) (h : Rat) : LohDataT :=
  { base := lohDataPL n Ls p h
    phiP := (List.range n).map (phiL Ls p h) }

def lohDefaultT : LohDataT := ⟨lohDefaultP, []⟩

def lohDatasT (fs : List IExpr) (p : Nat) (hs : List Rat) : Option (List LohDataT) :=
  match polyFs fs with
  | none => none
  | some F =>
    let Ls := liePolys F p
    some (hs.map (lohDataTL fs.length Ls p))

/-- Initial model `Tᵢ(u) = midᵢ + radᵢ·uᵢ`. -/
def tmInit (bs : List (Rat × Rat)) : List Poly :=
  (List.range bs.length).map fun i =>
    let b := bs.getD i (0, 0)
    [((b.1 + b.2) / 2, []), ((b.2 - b.1) / 2, List.replicate i 0 ++ [1])]

def kAdd (X Y : Interval64) : Interval64 := X + Y
def kMul (X Y : Interval64) : Interval64 := X * Y
def kUnit : Interval64 := Interval64.ofRatInterval (-1) 1

/-- `Interval64` → bit patterns (`whole` if an endpoint is NaN). -/
def kOfI (J : Interval64) : KI := bif J.lo.isNaN || J.hi.isNaN then KI.whole else ofI J

/-- Range of a monomial on `[-1, 1]ⁿ`. -/
def monoRange (m : Mono) : Interval64 := if m.all (· == 0) then Interval64.ofRat 1 else kUnit

def ipInsert (t : Interval64 × Mono) : IvPoly → IvPoly
  | [] => [t]
  | s :: P => if s.2 == t.2 then (kAdd s.1 t.1, s.2) :: P else s :: ipInsert t P

def ipAdd (P Q : IvPoly) : IvPoly := Q.foldl (fun acc t => ipInsert t acc) P

/-- `t·Q` added to `acc`, terms above degree `M` bounded into the constant term. -/
def ipMulTerm (M : Nat) (t : Interval64 × Mono) (Q acc : IvPoly) : IvPoly :=
  Q.foldl (fun acc s =>
    let m := monoAdd t.2 s.2
    let C := kMul t.1 s.1
    if monoDeg m ≤ M then ipInsert (C, m) acc else ipInsert (kMul C (monoRange m), []) acc) acc

def ipMul (M : Nat) (P Q : IvPoly) : IvPoly := P.foldl (fun acc t => ipMulTerm M t Q acc) []

def ipOne : IvPoly := [(Interval64.ofRat 1, [])]

def ipOfPoly (T : Poly) : IvPoly := T.map fun t => (Interval64.ofRat t.1, t.2)

def ipScale (q : Rat) (P : IvPoly) : IvPoly :=
  let c := Interval64.ofRat q  -- converted once, not once per term
  P.map fun t => (kMul c t.1, t.2)

/-- Range on `[-1, 1]ⁿ`. -/
def ipRange (P : IvPoly) : Interval64 :=
  P.foldl (fun acc t => kAdd acc (kMul t.1 (monoRange t.2))) (Interval64.ofRat 0)

/-- Range on `[-1, 1]ⁿ` as a kernel interval. -/
def ipRangeK (P : IvPoly) : KI := kOfI (ipRange P)

variable [ExtTbl]

/-- `P·bᵏ` (multiplying `k` times). -/
def ipIter (M : Nat) (b : IvPoly) : Nat → IvPoly → IvPoly
  | 0, P => P
  | k + 1, P => ipIter M b k (ipMul M P b)

def powTabGo (M : Nat) (b : IvPoly) : Nat → IvPoly → List IvPoly
  | 0, _ => []
  | k + 1, P => P :: powTabGo M b k (ipMul M P b)

/-- `[1, b, b², …]` (`N` entries). -/
def powTab (M N : Nat) (b : IvPoly) : List IvPoly := powTabGo M b N ipOne

/-- `bᵉ` from the power table `tab` (computed only when the table is too short: the fallback is
not evaluated when the entry exists, unlike a `getD` default, which the compiler evaluates
eagerly). -/
def tabGet (M : Nat) (b : IvPoly) (tab : List IvPoly) (e : Nat) : IvPoly :=
  match tab[e]? with
  | some P => P
  | none => ipIter M b e ipOne

/-- A monomial in the bases `bs` (powers from `tabs`). -/
def monoIP (M : Nat) : List IvPoly → List (List IvPoly) → Mono → IvPoly
  | _, _, [] => ipOne
  | bs, tabs, 0 :: m => monoIP M bs.tail tabs.tail m
  | bs, tabs, e :: m =>
    ipMul M (tabGet M (bs.headD []) (tabs.headD []) e) (monoIP M bs.tail tabs.tail m)

/-- A rational polynomial evaluated at the interval polynomials `bs`. -/
def ipEvalPoly (M : Nat) (bs : List IvPoly) (tabs : List (List IvPoly)) (Φ : Poly) : IvPoly :=
  Φ.foldl (fun acc t => ipAdd acc (ipScale t.1 (monoIP M bs tabs t.2))) []

/-- Length of the power tables for `D`: at least `N`, and one more than the largest exponent in
the Taylor maps (so that `tabGet` never falls back to repeated multiplication). -/
def tmTabN (N : Nat) (D : LohDataT) : Nat :=
  D.phiP.foldl (fun acc P => P.foldl (fun acc t => t.2.foldl max acc) acc) N + 1

/-- The interval polynomials of the step: `φₖ(a, T(u)) - T'ₖ(u)`. -/
def tmDelta (M N n : Nat) (D : LohDataT) (a : Rat) (T T' : List Poly) : List IvPoly :=
  let bs := [(Interval64.ofRat a, [])] :: (List.range n).map fun i => ipOfPoly (T.getD i [])
  let tabs := bs.map (powTab M (tmTabN N D))
  (List.range n).map fun k =>
    ipAdd (ipEvalPoly M bs tabs (D.phiP.getD k [])) (ipOfPoly (pScale (-1) (T'.getD k [])))

def tmBoxes (M N n : Nat) (D : LohDataT) (a b : Rat) (X : List KI) (T : List Poly)
    (A : List (List Rat)) (R B R' : List KI) (T' : List Poly) (A' Ai' : List (List Rat)) :
    List KI × List KI :=
  let T0 := KI.ofRat a
  let TB := (List.range n).map fun i => ipRangeK (ipOfPoly (T.getD i []))
  let envT := KI.ofRatInterval a b :: B
  let envM := T0 :: hullL X TB
  let E := D.base.rem.map (ceval envT)
  let Dl := (tmDelta M N n D a T T').map ipRangeK
  let envR := Dl ++ E ++ R ++ D.base.dphi.map (ceval envM)
  let z := List.replicate n (0 : Rat)
  let Rc := (List.range n).map fun i => evalKO envR (rexpE n A Ai' z i)
  let Xc := (List.range n).map fun i =>
    KI.meet (KI.add (ipRangeK (ipOfPoly (T'.getD i []))) (evalKO R' (affE n z A' i)))
      (evalKO [ceval (T0 :: X) (D.base.phi.getD i ce0), E.getD i zeroK] (.add (.var 0) (.var 1)))
  (Rc, Xc)

/-- **Step check** (Taylor models). -/
def tmStepOK (fs : List IExpr) (M N : Nat) (D : LohDataT) (a b : Rat) (X : List KI)
    (T : List Poly) (A : List (List Rat)) (R : List KI) (s : TStep) : Bool :=
  let n := fs.length
  let (B, X', R', T', A', Ai') := s
  let bx := tmBoxes M N n D a b X T A R B R' T' A' Ai'
  decide (a < b) && Nat.beq R.length n &&
    picardOKO fs (KI.ofRatInterval a b) (KI.ofRatInterval 0 (b - a)) X B &&
    allSub bx.1 R' && allSub bx.2 X' && matIdOK n A' Ai'

def tmRun (fs : List IExpr) (M N : Nat) (Ds : List LohDataT) (hs : List Rat) :
    Rat → List KI → List Poly → List (List Rat) → List KI → List TStepV → Option (Rat × List KI)
  | a, X, _, _, _, [] => some (a, X)
  | a, X, T, A, R, (k, s) :: cs =>
    bif Nat.blt k hs.length &&
        tmStepOK fs M N (Ds.getD k lohDefaultT) a (a + hs.getD k 0) X T A R s then
      tmRun fs M N Ds hs (a + hs.getD k 0) s.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.1 cs
    else none

/-- **Checker, Taylor models.** Order `p ≥ 1`, model degree `M`, step sizes `hs`, from
`x(t₀) ∈ bs0`: `x(t1) ∈ goal` and (unless `tube = []`) `x(t) ∈ tube` on `[t₀, t1]`. -/
def tmCheckP (fs : List IExpr) (p M : Nat) (t0 : Rat) (hs : List Rat) (bs0 : List (Rat × Rat))
    (cs : List TStepV) (t1 : Rat) (goal tube : List (Rat × Rat)) : Bool :=
  Nat.beq bs0.length fs.length && Nat.beq goal.length fs.length && Nat.blt 0 p &&
  (tube.isEmpty || (Nat.beq tube.length fs.length && allInRat (boxes bs0) tube &&
    cs.all fun s => allInRat s.2.1 tube)) &&
  match lohDatasT fs p hs with
  | none => false
  | some Ds =>
    match tmRun fs M (p + 2) Ds hs t0 (boxes bs0) (tmInit bs0) (idM fs.length)
        (List.replicate fs.length (KI.ofRat 0)) cs with
    | none => false
    | some (te, X) => decide (te = t1) && allInRat X goal

/-! ### Search (untrusted) -/

def tmSearchStep (fs : List IExpr) (M N : Nat) (D : LohDataT) (mode : Nat) (a b : Rat)
    (X : List KI) (T : List Poly) (A : List (List Rat)) (R B : List KI) : TStep :=
  let n := fs.length
  let T0 := KI.ofRat a
  let TB := (List.range n).map fun i => ipRangeK (ipOfPoly (T.getD i []))
  let envT := KI.ofRatInterval a b :: B
  let envM := T0 :: hullL X TB
  let E := D.base.rem.map (ceval envT)
  let J := D.base.dphi.map (ceval envM)
  let Psi := tmDelta M N n D a T []
  let T' : List Poly := Psi.map fun P => P.map fun t => (midK (kOfI t.1), t.2)
  let Dl := (List.range n).map fun k =>
    ipRangeK (ipAdd (Psi.getD k []) (ipOfPoly (pScale (-1) (T'.getD k []))))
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
  let envR := Dl ++ E ++ R ++ J
  let R' := (List.range n).map fun i => evalKO envR (rexpE n A Ai' z i)
  let X' := (List.range n).map fun i =>
    KI.meet (KI.add (ipRangeK (ipOfPoly (T'.getD i []))) (evalKO R' (affE n z A' i)))
      (evalKO [ceval (T0 :: X) (D.base.phi.getD i ce0), E.getD i zeroK] (.add (.var 0) (.var 1)))
  (B, X', R', T', A', Ai')

/-- **Adaptive search** for `tmCheckP` (as `lohSearchP`). -/
def tmSearchW (fs : List IExpr) (p M mode iters : Nat) (t0 t1 : Rat) (hs : List Rat)
    (tol : Float) (bs0 : List (Rat × Rat)) (maxSteps : Nat)
    (wcap : Float) : List TStepV :=
  match lohDatasT fs p hs with
  | none => []
  | some Ds =>
  let L := hs.length
  let N := p + 2
  let rec fit (rem : Rat) (j : Nat) (fuel : Nat) : Nat :=
    match fuel with
    | 0 => L
    | f + 1 => if j < L && hs.getD j 0 > rem then fit rem (j + 1) f else j
  let rec tryStep (a : Rat) (X : List KI) (T : List Poly) (A : List (List Rat)) (R : List KI)
      (j : Nat) (fuel : Nat) : Option (Nat × TStep × Bool) :=
    match fuel with
    | 0 => none
    | f + 1 =>
      if j ≥ L then none else
      let h := hs.getD j 0
      let D := Ds.getD j lohDefaultT
      match findBO fs (KI.ofRatInterval a (a + h)) (KI.ofRatInterval 0 h) X iters
          (X.map widenK) with
      | none => tryStep a X T A R (j + 1) f
      | some B =>
        let E := D.base.rem.map (ceval (KI.ofRatInterval a (a + h) :: B))
        let w := maxWidth E
        let lim := tol * ratF h
        if (w > lim || w.isNaN) && j + 1 < L then tryStep a X T A R (j + 1) f
        else some (j, tmSearchStep fs M N D mode a (a + h) X T A R B, w < lim / 16)
  let rec go : Nat → Rat → List KI → List Poly → List (List Rat) → List KI → Nat → List TStepV
    | 0, _, _, _, _, _, _ => []
    | k + 1, a, X, T, A, R, j =>
      if a ≥ t1 then [] else
      let j0 := fit (t1 - a) j L
      match tryStep a X T A R j0 L with
      | none => []
      | some (j', s, easy) =>
        (j', s) :: if maxWidth s.2.1 > wcap then [] else go k (a + hs.getD j' 0) s.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.1
          (if easy && j' > 0 then j' - 1 else j')
  go maxSteps t0 (boxes bs0) (tmInit bs0) (idM fs.length) (List.replicate fs.length (KI.ofRat 0)) 0

/-- `tmSearchW` without a width cap (the run stops only at `t1`, after `maxSteps` steps, or when no
step size works). -/
def tmSearch (fs : List IExpr) (p M mode iters : Nat) (t0 t1 : Rat) (hs : List Rat)
    (tol : Float) (bs0 : List (Rat × Rat)) (maxSteps : Nat) : List TStepV :=
  tmSearchW fs p M mode iters t0 t1 hs tol bs0 maxSteps 1e300

end Interval64.KF
