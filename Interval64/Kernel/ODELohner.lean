/-
Lohner-style (affine) enclosures for `x' = f(t, x)` with Taylor steps of any order `p ≥ 1`.

The state at time `a` is `x(a) ∈ X` and `x(a) = c + A·r` for some `r ∈ R` (`c` rational, `A` a
rational matrix, `R` a box). One step `[a, a + h]` uses the explicit Taylor map
`φₖ(y) = Σ_{q<p} h^q/q!·(L^q yₖ)(a, y)` (`L` the Lie derivative of the field), so that
`xₖ(b) = φₖ(x(a)) + eₖ` with `eₖ ∈ h^p/p!·(L^p yₖ)([a,b] × B)` (Taylor–Lagrange over the a priori
box `B`), and the mean value theorem on the box `hull(X, c)`:
`φ(x(a)) = φ(c) + J·A·r` with `J` in the interval Jacobian of `φ`. The new state is
`(c', A', R')` with `R' ⊇ A'⁻¹·(φ(c) - c' + e) + (A'⁻¹·J·A)·R`, where `A'⁻¹` is a rational matrix
with `A'·A'⁻¹ = I` exactly (checked). This controls the wrapping effect.

The search (`lohSearch`, untrusted, native) proposes each step's `B, X', R', c', A', A'⁻¹`; the
checker `lohCheck` recomputes everything and checks inclusions (certificate mode, so the same check
runs under `decide +kernel` with `loh_cert%` or under `native_decide`).
-/
import Interval64.Kernel.ODE

namespace Interval64.KF

/-! ### Expression builders -/

/-- `f 0 + … + f (k-1)`. -/
def sumN : Nat → (Nat → IExpr) → IExpr
  | 0, _ => .rat 0
  | k + 1, f => .add (sumN k f) (f k)

def qget (c : List Rat) (i : Nat) : Rat := c.getD i 0
def mget (A : List (List Rat)) (i j : Nat) : Rat := (A.getD i []).getD j 0

/-- Rational sum `f 0 + … + f (k-1)`. -/
def qsum : Nat → (Nat → Rat) → Rat
  | 0, _ => 0
  | k + 1, f => qsum k f + f k

/-- `A·B = I` (exactly, first `n` rows/columns). -/
def matIdOK (n : Nat) (A B : List (List Rat)) : Bool :=
  (List.range n).all fun i => (List.range n).all fun j =>
    decide (qsum n (fun k => mget A i k * mget B k j) = if i = j then 1 else 0)

/-- Identity matrix. -/
def idM (n : Nat) : List (List Rat) :=
  (List.range n).map fun i => (List.range n).map fun j => if i = j then 1 else 0

/-- `k!`. -/
def factN : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * factN k

/-- Iterated Lie derivative. -/
def iterL (fs : List IExpr) : Nat → IExpr → IExpr
  | 0, e => e
  | j + 1, e => lieDeriv fs (iterL fs j e)

/-- Taylor map `φₖ = Σ_{q<p} h^q/q!·L^q(yₖ)` on `[t, y…]`. -/
def phiE (fs : List IExpr) (p : Nat) (h : Rat) (k : Nat) : IExpr :=
  sumN p fun q => .mul (.rat (h ^ q / (factN q : Rat))) (iterL fs q (.var (k + 1)))

/-- Remainder `h^p/p!·L^p(yₖ)`. -/
def remE (fs : List IExpr) (p : Nat) (h : Rat) (k : Nat) : IExpr :=
  .mul (.rat (h ^ p / (factN p : Rat))) (iterL fs p (.var (k + 1)))

/-- Expressions fixed for the whole run (uniform step `h`). -/
structure LohData where
  phi : List IExpr
  rem : List IExpr
  /-- `∂φₖ/∂yⱼ` at index `k·n + j`. -/
  dphi : List IExpr
  /-- `L^q(yₖ)` for `q < p` (their domains are checked on the a priori box). -/
  lies : List IExpr

def lohData (fs : List IExpr) (p : Nat) (h : Rat) : LohData :=
  let n := fs.length
  { phi := (List.range n).map (phiE fs p h)
    rem := (List.range n).map (remE fs p h)
    dphi := (List.range (n * n)).map fun q => (phiE fs p h (q / n)).deriv (q % n + 1)
    lies := (List.range n).flatMap fun k => (List.range p).map fun q => iterL fs q (.var (k + 1)) }

/-- `r'ᵢ` on the environment `P ++ E ++ R ++ J` (`P = φ(c)`, `E` remainders, `J` flattened). -/
def rexpE (n : Nat) (A Ai : List (List Rat)) (c' : List Rat) (i : Nat) : IExpr :=
  .add (sumN n fun k => .mul (.rat (mget Ai i k)) (.add (.sub (.var k) (.rat (qget c' k))) (.var (n + k))))
    (sumN n fun l => .mul (sumN n fun k => sumN n fun j =>
      .mul (.mul (.rat (mget Ai i k)) (.var (3 * n + (k * n + j)))) (.rat (mget A j l)))
      (.var (2 * n + l)))

/-- `cᵢ + Σₗ Aᵢₗ·rₗ` on the environment `r`. -/
def affE (n : Nat) (c : List Rat) (A : List (List Rat)) (i : Nat) : IExpr :=
  .add (.rat (qget c i)) (sumN n fun l => .mul (.rat (mget A i l)) (.var l))

variable [ExtTbl]

/-! ### Fast evaluation (compiled code only)

`evalKO` is `evalK`; compiled code (`native_decide`, the search) runs `evalKFast` instead, which
evaluates with the hardware `Interval64` operations (`evalI`, C kernels) and converts back to bit
patterns, falling back to `evalK` on ill-formed input or a NaN result. `RealFP.evalKFast_eq`
proves `evalKFast = evalK` from `evalK_toI`, so the two agree bit for bit. The kernel
(`decide +kernel`) always uses `evalK`. -/

def evalKFast (env : List KI) (e : IExpr) : KI :=
  bif env.all wfK then
    let R := evalI (env.map toIv) e
    bif R.lo.isNaN || R.hi.isNaN then evalK env e else ofI R
  else evalK env e

@[implemented_by evalKFast]
def evalKO (env : List KI) (e : IExpr) : KI := evalK env e

theorem evalKO_eq : (evalKO : List KI → IExpr → KI) = evalK := rfl

/-- One certificate step: `(B, X', R', c', A', A'⁻¹)`. -/
abbrev LStep := List KI × List KI × List KI × List Rat × List (List Rat) × List (List Rat)

/-- The new boxes `(R'computed, X'computed)` of a step (given the proposed `R'`, `c'`, `A'`, `A'⁻¹`). -/
def lohBoxes (n : Nat) (D : LohData) (a b : Rat) (X : List KI) (c : List Rat)
    (A : List (List Rat)) (R B R' : List KI) (c' : List Rat) (A' Ai' : List (List Rat)) :
    List KI × List KI :=
  let T0 := KI.ofRat a
  let C := c.map KI.ofRat
  let envT := KI.ofRatInterval a b :: B
  let envM := T0 :: hullL X C
  let E := D.rem.map (evalKO envT)
  let envR := D.phi.map (evalKO (T0 :: C)) ++ E ++ R ++ D.dphi.map (evalKO envM)
  let Rc := (List.range n).map fun i => evalKO envR (rexpE n A Ai' c' i)
  let Xc := (List.range n).map fun i =>
    KI.meet (evalKO R' (affE n c' A' i))
      (evalKO [evalKO (T0 :: X) (D.phi.getD i (.rat 0)), E.getD i zeroK] (.add (.var 0) (.var 1)))
  (Rc, Xc)

/-- `picardOK` with the fast evaluation (`picardOKO_eq`: it is `picardOK`). -/
def picardOKO (fs : List IExpr) (T S : KI) (X B : List KI) : Bool :=
  Nat.beq X.length fs.length && Nat.beq B.length fs.length &&
    (List.range fs.length).all fun i =>
      inK (X.getD i zeroK) (B.getD i zeroK) &&
      inK (evalKO [S, X.getD i zeroK, evalKO (T :: B) (fs.getD i (.rat 0))] eulerE) (B.getD i zeroK)

theorem picardOKO_eq (fs : List IExpr) (T S : KI) (X B : List KI) :
    picardOKO fs T S X B = picardOK fs T S X B := rfl

/-- **Step check.** -/
def lohStepOK (fs : List IExpr) (D : LohData) (a b : Rat) (X : List KI) (c : List Rat)
    (A : List (List Rat)) (R : List KI) (s : LStep) : Bool :=
  let n := fs.length
  let (B, X', R', c', A', Ai') := s
  let envT := KI.ofRatInterval a b :: B
  let envM := KI.ofRat a :: hullL X (c.map KI.ofRat)
  let bx := lohBoxes n D a b X c A R B R' c' A' Ai'
  decide (a < b) && Nat.beq c.length n && Nat.beq R.length n &&
    picardOKO fs (KI.ofRatInterval a b) (KI.ofRatInterval 0 (b - a)) X B &&
    D.lies.all (domOK envT) && D.phi.all (domOK envM) &&
    allSub bx.1 R' && allSub bx.2 X' && matIdOK n A' Ai'

/-- Certificate run with uniform step `h`; returns the final time and enclosure. -/
def lohRun (fs : List IExpr) (D : LohData) (h : Rat) :
    Rat → List KI → List Rat → List (List Rat) → List KI → List LStep → Option (Rat × List KI)
  | a, X, _, _, _, [] => some (a, X)
  | a, X, c, A, R, s :: cs =>
    bif lohStepOK fs D a (a + h) X c A R s then
      lohRun fs D h (a + h) s.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.1 cs
    else none

/-- Midpoints of the initial box. -/
def midQ (bs : List (Rat × Rat)) : List Rat := bs.map fun b => (b.1 + b.2) / 2

/-- Initial `R` (the box around the midpoints). -/
def lohR0 (bs : List (Rat × Rat)) : List KI :=
  boxes (bs.map fun b => (b.1 - (b.1 + b.2) / 2, b.2 - (b.1 + b.2) / 2))

/-- **Checker.** Order `p ≥ 1`, uniform step `h`, from `x(t₀) ∈ bs0`: `x(t1) ∈ goal` and (unless
`tube = []`) `x(t) ∈ tube` on `[t₀, t1]`. -/
def lohCheck (fs : List IExpr) (p : Nat) (t0 h : Rat) (bs0 : List (Rat × Rat)) (cs : List LStep)
    (t1 : Rat) (goal tube : List (Rat × Rat)) : Bool :=
  Nat.beq bs0.length fs.length && Nat.beq goal.length fs.length && Nat.blt 0 p &&
  (tube.isEmpty || (Nat.beq tube.length fs.length && allInRat (boxes bs0) tube &&
    cs.all fun s => allInRat s.1 tube)) &&
  match lohRun fs (lohData fs p h) h t0 (boxes bs0) (midQ bs0) (idM fs.length) (lohR0 bs0) cs with
  | none => false
  | some (te, X) => decide (te = t1) && allInRat X goal

/-! ### Untrusted search (native) -/

/-- Float value of a bound (search only). -/
def kf (b : Nat) : Float := Float.ofBits (UInt64.ofNat b)

def ratF (q : Rat) : Float := Float.ofInt q.num / Float.ofNat q.den

/-- Exact rational value of a finite float (`0` otherwise). -/
def fRat (f : Float) : Rat := (Spec.bitsToRat? f.toBits).getD 0

def midK (K : KI) : Rat := fRat ((kf K.lo + kf K.hi) / 2)

/-- Exact inverse by Gauss–Jordan (`none` if singular). -/
def invQ (n : Nat) (A : List (List Rat)) : Option (List (List Rat)) := Id.run do
  let mut M : Array (Array Rat) := (List.range n).toArray.map fun i =>
    ((List.range n).map (mget A i) ++ (List.range n).map fun j => if i = j then 1 else 0).toArray
  for col in [0:n] do
    let mut piv := n
    let mut best : Rat := 0
    for r in [col:n] do
      let v := (M[r]!)[col]!
      let av := if v < 0 then -v else v
      if av > best then piv := r; best := av
    if piv == n then return none
    let tmp := M[col]!
    M := M.set! col M[piv]!
    M := M.set! piv tmp
    let pv := (M[col]!)[col]!
    M := M.set! col ((M[col]!).map (· / pv))
    for r in [0:n] do
      if r != col then
        let fac := (M[r]!)[col]!
        if fac != 0 then
          let rowc := M[col]!
          M := M.set! r ((M[r]!).mapIdx fun j v => v - fac * rowc[j]!)
  return some ((List.range n).map fun i => (List.range n).map fun j => (M[i]!)[n + j]!)

/-- Float matrix product rounded to rationals (search only). -/
def mulRound (n : Nat) (J : Nat → Nat → Float) (A : List (List Rat)) : List (List Rat) :=
  (List.range n).map fun i => (List.range n).map fun l =>
    fRat ((List.range n).foldl (fun s j => s + J i j * ratF (mget A j l)) 0)

/-- Gram–Schmidt orthonormalization of the columns (search only; columns sorted by `w`). -/
def qrRound (n : Nat) (M : List (List Rat)) (w : Nat → Float) : List (List Rat) := Id.run do
  let cols0 : Array (Nat × Array Float) := (List.range n).toArray.map fun l =>
    (l, ((List.range n).map fun i => ratF (mget M i l)).toArray)
  -- longest (weighted) columns first
  let key := fun (p : Nat × Array Float) =>
    (p.2.foldl (fun s v => s + v * v) 0).sqrt * w p.1
  let cols := cols0.qsort fun p q => key p > key q
  let mut Q : Array (Array Float) := #[]
  for (_, v0) in cols do
    let mut v := v0
    for q in Q do
      let d := (List.range n).foldl (fun s i => s + v[i]! * q[i]!) 0
      v := v.mapIdx fun i x => x - d * q[i]!
    let nv := (v.foldl (fun s x => s + x * x) 0).sqrt
    Q := Q.push (if nv > 0 then v.map (· / nv) else v)
  return (List.range n).map fun i => (List.range n).map fun l => fRat ((Q[l]!)[i]!)

/-- `findB` with the fast evaluation (search only). -/
def findBO (fs : List IExpr) (T S : KI) (X : List KI) : Nat → List KI → Option (List KI)
  | 0, _ => none
  | k + 1, B =>
    bif picardOKO fs T S X B then some B
    else findBO fs T S X k ((List.range fs.length).map fun i =>
      widenK (KI.hull (X.getD i zeroK)
        (evalKO [S, X.getD i zeroK, evalKO (T :: B) (fs.getD i (.rat 0))] eulerE)))

/-- One search step (`mode = 0`: `A' = mid(J)·A`; `mode = 1`: QR of it). -/
def lohSearchStep (fs : List IExpr) (D : LohData) (mode iters : Nat) (a b : Rat) (X : List KI)
    (c : List Rat) (A : List (List Rat)) (R : List KI) : Option LStep :=
  let n := fs.length
  match findBO fs (KI.ofRatInterval a b) (KI.ofRatInterval 0 (b - a)) X iters (X.map widenK) with
  | none => none
  | some B =>
    let T0 := KI.ofRat a
    let C := c.map KI.ofRat
    let envT := KI.ofRatInterval a b :: B
    let envM := T0 :: hullL X C
    let P := D.phi.map (evalKO (T0 :: C))
    let E := D.rem.map (evalKO envT)
    let J := D.dphi.map (evalKO envM)
    let c' := (List.range n).map fun k =>
      let s := evalKO [P.getD k zeroK, E.getD k zeroK] (.add (.var 0) (.var 1))
      midK s
    let Jm : Nat → Nat → Float := fun k j =>
      let K := J.getD (k * n + j) zeroK
      (kf K.lo + kf K.hi) / 2
    let M := mulRound n Jm A
    let A1 := if mode == 1 then qrRound n M fun l =>
      let K := R.getD l zeroK; kf K.hi - kf K.lo + 1e-300 else M
    let (A', Ai') := match invQ n A1 with
      | some Ai => (A1, Ai)
      | none => (idM n, idM n)
    -- the same computations as `lohBoxes` (so the checker's inclusions hold exactly)
    let envR := P ++ E ++ R ++ J
    let R' := (List.range n).map fun i => evalKO envR (rexpE n A Ai' c' i)
    let X' := (List.range n).map fun i =>
      KI.meet (evalKO R' (affE n c' A' i))
        (evalKO [evalKO (T0 :: X) (D.phi.getD i (.rat 0)), E.getD i zeroK] (.add (.var 0) (.var 1)))
    some (B, X', R', c', A', Ai')

/-- The search: `N` steps of size `h` from `t0`. -/
def lohSearch (fs : List IExpr) (p mode iters : Nat) (t0 h : Rat) (bs0 : List (Rat × Rat))
    (N : Nat) : List LStep :=
  let D := lohData fs p h
  let rec go : Nat → Rat → List KI → List Rat → List (List Rat) → List KI → List LStep
    | 0, _, _, _, _, _ => []
    | k + 1, a, X, c, A, R =>
      match lohSearchStep fs D mode iters a (a + h) X c A R with
      | none => []
      | some s => s :: go k (a + h) s.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.1
  go N t0 (boxes bs0) (midQ bs0) (idM fs.length) (lohR0 bs0)


/-! ### Variable steps

The step sizes come from a list `hs` (any positive rationals; the search uses `H, H/2, H/4, …`).
Each certificate step carries the index of its step size, so the expressions (`lohData`) are built
once per step size. The checker is the same step check as `lohCheck`. -/

/-- A step with the index of its step size in `hs`. -/
abbrev LStepV := Nat × LStep

def lohDefault : LohData := ⟨[], [], [], []⟩

/-- Certificate run with the step sizes `hs` (`Ds = hs.map (lohData fs p)`). -/
def lohRunV (fs : List IExpr) (Ds : List LohData) (hs : List Rat) :
    Rat → List KI → List Rat → List (List Rat) → List KI → List LStepV → Option (Rat × List KI)
  | a, X, _, _, _, [] => some (a, X)
  | a, X, c, A, R, (k, s) :: cs =>
    bif Nat.blt k hs.length &&
        lohStepOK fs (Ds.getD k lohDefault) a (a + hs.getD k 0) X c A R s then
      lohRunV fs Ds hs (a + hs.getD k 0) s.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.1 cs
    else none

/-- **Checker with variable steps.** As `lohCheck`; step `i` has size `hs[kᵢ]`. -/
def lohCheckV (fs : List IExpr) (p : Nat) (t0 : Rat) (hs : List Rat) (bs0 : List (Rat × Rat))
    (cs : List LStepV) (t1 : Rat) (goal tube : List (Rat × Rat)) : Bool :=
  Nat.beq bs0.length fs.length && Nat.beq goal.length fs.length && Nat.blt 0 p &&
  (tube.isEmpty || (Nat.beq tube.length fs.length && allInRat (boxes bs0) tube &&
    cs.all fun s => allInRat s.2.1 tube)) &&
  match lohRunV fs (hs.map (lohData fs p)) hs t0 (boxes bs0) (midQ bs0) (idM fs.length)
      (lohR0 bs0) cs with
  | none => false
  | some (te, X) => decide (te = t1) && allInRat X goal

/-- `H, H/2, …, H/2^J`. -/
def dyadicSteps (H : Rat) (J : Nat) : List Rat := (List.range (J + 1)).map fun j => H / 2 ^ j

/-- Largest width of a box (search only). -/
def maxWidth (Ks : List KI) : Float :=
  Ks.foldl (fun m K => let w := kf K.hi - kf K.lo; if w > m || w.isNaN then w else m) 0

/-- **Adaptive search** (untrusted): steps from `hs` (decreasing) until `t1`. A step size is
rejected when the Picard search fails or when the remainder box is wider than `tol·h`; after an
easy step (remainder below `tol·h/16`) the next step tries the next larger size. -/
def lohSearchV (fs : List IExpr) (p mode iters : Nat) (t0 t1 : Rat) (hs : List Rat) (tol : Float)
    (bs0 : List (Rat × Rat)) (maxSteps : Nat) : List LStepV :=
  let Ds := hs.map (lohData fs p)
  let L := hs.length
  -- smallest index `≥ j` whose step fits into `rem`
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
      let D := Ds.getD j lohDefault
      match lohSearchStep fs D mode iters a (a + h) X c A R with
      | none => tryStep a X c A R (j + 1) f
      | some st =>
        let E := D.rem.map (evalKO (KI.ofRatInterval a (a + h) :: st.1))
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
        (j', s) :: go k (a + hs.getD j' 0) s.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.1
          (if easy && j' > 0 then j' - 1 else j')
  go maxSteps t0 (boxes bs0) (midQ bs0) (idM fs.length) (lohR0 bs0) 0

/-! ### Bounds for existence and uniqueness -/

/-- **Field and Jacobian bounds on the tube.** On `[t0, t1] × tube`, every component `fᵢ` is
defined and lies in `[-L, L]`, and every partial derivative `∂fᵢ/∂yⱼ` lies in `[-M, M]`. This
gives a Lipschitz constant `n·M` (sup norm) for the field on the tube. -/
def lipOK (fs : List IExpr) (t0 t1 : Rat) (tube : List (Rat × Rat)) (M L : Rat) : Bool :=
  let env := KI.ofRatInterval t0 t1 :: boxes tube
  Nat.beq tube.length fs.length && decide (t0 ≤ t1) &&
  fs.all fun f => domOK env f && inRat (evalKO env f) (-L, L) &&
    (List.range fs.length).all fun j => inRat (evalKO env (f.deriv (j + 1))) (-M, M)

/-- Untrusted helper: the smallest bounds of the form `2^k` (`k ≥ -20`) that `lipOK` accepts,
as `(M, L)`; `none` if the domain check fails or no bound up to `2^60` works. -/
def lipFind (fs : List IExpr) (t0 t1 : Rat) (tube : List (Rat × Rat)) : Option (Rat × Rat) :=
  let pows := (List.range 81).map fun k => (2 : Rat) ^ k / 2 ^ 20
  let env := KI.ofRatInterval t0 t1 :: boxes tube
  let okL := fun L => fs.all fun f => domOK env f && inRat (evalKO env f) (-L, L)
  let okM := fun M => fs.all fun f =>
    (List.range fs.length).all fun j => inRat (evalKO env (f.deriv (j + 1))) (-M, M)
  match pows.find? okM, pows.find? okL with
  | some M, some L => some (M, L)
  | _, _ => none

end Interval64.KF
