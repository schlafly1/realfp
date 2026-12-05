/-
Polynomial vector fields for the Lohner step: the Lie derivatives `L^q yₖ` as sparse polynomials
with rational coefficients (collected monomials), instead of symbolic expression trees, whose size
grows exponentially with `q`. `polyOf` recognises fields built from `var`, `rat`, `+`, `-`, `·`,
negation and natural powers; `lohDataP` then builds the Taylor map and the remainder of any order
as (small) expressions. Soundness: `RealFPMathlib/ODEPoly.lean`.
-/
import Interval64.Kernel.ODELohner

namespace Interval64.KF

/-- Exponent vector (variable `i` has exponent `m[i]`, missing entries are `0`). -/
abbrev Mono := List Nat
/-- Sparse polynomial: a list of (coefficient, monomial). -/
abbrev Poly := List (Rat × Mono)

def monoAdd : Mono → Mono → Mono
  | [], b => b
  | x :: a, [] => x :: a
  | x :: a, y :: b => (x + y) :: monoAdd a b

/-- Add `c·m` to `P` (merging an equal monomial). -/
def pInsert (c : Rat) (m : Mono) : Poly → Poly
  | [] => [(c, m)]
  | (d, m') :: P => if m' = m then (c + d, m) :: P else (d, m') :: pInsert c m P

def pAdd (P Q : Poly) : Poly := Q.foldl (fun acc t => pInsert t.1 t.2 acc) P

def pScale (c : Rat) (P : Poly) : Poly := P.map fun t => (c * t.1, t.2)

def pMul (P Q : Poly) : Poly :=
  P.foldl (fun acc s => Q.foldl (fun acc t => pInsert (s.1 * t.1) (monoAdd s.2 t.2) acc) acc) []

def pVar (i : Nat) : Poly := [(1, List.replicate i 0 ++ [1])]
def pConst (c : Rat) : Poly := [(c, [])]

def pPow (P : Poly) : Nat → Poly
  | 0 => pConst 1
  | k + 1 => pMul (pPow P k) P

/-- Drop zero coefficients. -/
def pClean (P : Poly) : Poly := P.filter fun t => t.1 ≠ 0

/-- `∂/∂yⱼ`. -/
def pDeriv (P : Poly) (j : Nat) : Poly :=
  pClean (P.foldl (fun acc t => pInsert (t.1 * (t.2.getD j 0 : Rat)) (t.2.modify j (· - 1)) acc) [])

/-- The polynomial of a field expression (`none` if it is not polynomial). -/
def polyOf : IExpr → Option Poly
  | .var i => some (pVar i)
  | .rat q => some (pConst q)
  | .add a b => do return pAdd (← polyOf a) (← polyOf b)
  | .sub a b => do return pAdd (← polyOf a) (pScale (-1) (← polyOf b))
  | .mul a b => do return pClean (pMul (← polyOf a) (← polyOf b))
  | .neg a => do return pScale (-1) (← polyOf a)
  | .pow a k => do return pClean (pPow (← polyOf a) k)
  | _ => none

/-- Lie derivative: `∂P/∂t + Σⱼ ∂P/∂yⱼ·Fⱼ` (variable `0` is time, `j + 1` is `yⱼ`). -/
def pLie (F : List Poly) (P : Poly) : Poly :=
  pClean ((List.range F.length).foldl
    (fun acc j => pAdd acc (pMul (pDeriv P (j + 1)) (F.getD j []))) (pDeriv P 0))

def pIter (F : List Poly) : Nat → Poly → Poly
  | 0, P => P
  | q + 1, P => pLie F (pIter F q P)

/-- The polynomial fields of `fs` (`none` unless all are polynomial). -/
def polyFs (fs : List IExpr) : Option (List Poly) := fs.mapM polyOf

/-- Taylor map of coordinate `k` as one polynomial: `Σ_{q<p} h^q/q!·L^q yₖ` (`L` = `pLie F`). -/
def phiP (F : List Poly) (p : Nat) (h : Rat) (k : Nat) : Poly :=
  pClean ((List.range p).foldl
    (fun acc q => pAdd acc (pScale (h ^ q / (factN q : Rat)) (pIter F q (pVar (k + 1))))) [])

/-- Remainder polynomial `h^p/p!·L^p yₖ`. -/
def remP (F : List Poly) (p : Nat) (h : Rat) (k : Nat) : Poly :=
  pScale (h ^ p / (factN p : Rat)) (pIter F p (pVar (k + 1)))

/-! ### Expressions with their constants in the environment

Interval evaluation of a rational constant (`.rat q`) rounds `q` exactly each time, which is
slow. A polynomial is therefore turned into an expression whose coefficients are the variables
`0, …, m-1`, evaluated on `K ++ env` where `K` holds the coefficients as intervals (computed
once); the variable `i` of the polynomial is the variable `m + i` of the expression. -/

/-- An expression with its constants: `(e, qs, Ks)`, evaluated on `Ks ++ env` (`Ks = qs.map
KI.ofRat`). -/
abbrev CE := IExpr × List Rat × List KI

def ce0 : CE := (.rat 0, [], [])

/-- Monomial `m` (exponents of variables `i, i+1, …`, shifted by `off`); `none` if constant. -/
def monoEo (off : Nat) : Nat → Mono → Option IExpr
  | _, [] => none
  | i, e :: m =>
    let f : Option IExpr :=
      if e = 0 then none else some (if e = 1 then .var (off + i) else .pow (.var (off + i)) e)
    match f, monoEo off (i + 1) m with
    | none, g => g
    | some f, none => some f
    | some f, some g => some (.mul f g)

/-- `Σᵢ var(i)·monoᵢ` over the terms from index `i` on. -/
def toEo (off : Nat) : Nat → Poly → IExpr
  | _, [] => .rat 0
  | i, [t] => match monoEo off 0 t.2 with
    | none => .var i
    | some g => .mul (.var i) g
  | i, t :: P => .add (match monoEo off 0 t.2 with
    | none => .var i
    | some g => .mul (.var i) g) (toEo off (i + 1) P)

def toCE (P : Poly) : CE := (toEo P.length 0 P, P.map (·.1), P.map fun t => KI.ofRat t.1)

/-- Data for one step size: Taylor map `phi`, remainder `rem`, and `∂φₖ/∂yⱼ` at `k·n + j`. -/
structure LohDataP where
  phi : List CE
  rem : List CE
  dphi : List CE

/-- Lie polynomials `L^q yₖ` for `q ≤ p`, `k < n` (independent of the step size). -/
def liePolys (F : List Poly) (p : Nat) : List (List Poly) :=
  (List.range F.length).map fun k => (List.range (p + 1)).map fun q => pIter F q (pVar (k + 1))

/-- Taylor polynomial of coordinate `k` from the Lie polynomials `Ls[k][q] = L^q yₖ`. -/
def phiL (Ls : List (List Poly)) (p : Nat) (h : Rat) (k : Nat) : Poly :=
  pClean ((List.range p).foldl
    (fun acc q => pAdd acc (pScale (h ^ q / (factN q : Rat)) ((Ls.getD k []).getD q []))) [])

/-- Remainder polynomial of coordinate `k`. -/
def remL (Ls : List (List Poly)) (p : Nat) (h : Rat) (k : Nat) : Poly :=
  pScale (h ^ p / (factN p : Rat)) ((Ls.getD k []).getD p [])

/-- `lohDataP` from precomputed Lie polynomials `Ls[k][q]`. -/
def lohDataPL (n : Nat) (Ls : List (List Poly)) (p : Nat) (h : Rat) : LohDataP :=
  let phis := (List.range n).map (phiL Ls p h)
  { phi := phis.map toCE
    rem := (List.range n).map fun k => toCE (remL Ls p h k)
    dphi := (List.range (n * n)).map fun q => toCE (pDeriv (phis.getD (q / n) []) (q % n + 1)) }

variable [ExtTbl]

/-- Evaluate a `CE` on a base environment. -/
def ceval (env : List KI) (e : CE) : KI := evalKO (e.2.2 ++ env) e.1

/-! ### Step check -/

def lohBoxesP (n : Nat) (D : LohDataP) (a b : Rat) (X : List KI) (c : List Rat)
    (A : List (List Rat)) (R B R' : List KI) (c' : List Rat) (A' Ai' : List (List Rat)) :
    List KI × List KI :=
  let T0 := KI.ofRat a
  let C := c.map KI.ofRat
  let envT := KI.ofRatInterval a b :: B
  let envM := T0 :: hullL X C
  let E := D.rem.map (ceval envT)
  let envR := D.phi.map (ceval (T0 :: C)) ++ E ++ R ++ D.dphi.map (ceval envM)
  let Rc := (List.range n).map fun i => evalKO envR (rexpE n A Ai' c' i)
  let Xc := (List.range n).map fun i =>
    KI.meet (evalKO R' (affE n c' A' i))
      (evalKO [ceval (T0 :: X) (D.phi.getD i ce0), E.getD i zeroK] (.add (.var 0) (.var 1)))
  (Rc, Xc)

/-- **Step check** (polynomial data). -/
def lohStepOKP (fs : List IExpr) (D : LohDataP) (a b : Rat) (X : List KI) (c : List Rat)
    (A : List (List Rat)) (R : List KI) (s : LStep) : Bool :=
  let n := fs.length
  let (B, X', R', c', A', Ai') := s
  let bx := lohBoxesP n D a b X c A R B R' c' A' Ai'
  decide (a < b) && Nat.beq c.length n && Nat.beq R.length n &&
    picardOKO fs (KI.ofRatInterval a b) (KI.ofRatInterval 0 (b - a)) X B &&
    allSub bx.1 R' && allSub bx.2 X' && matIdOK n A' Ai'

def lohDefaultP : LohDataP := ⟨[], [], []⟩

def lohRunP (fs : List IExpr) (Ds : List LohDataP) (hs : List Rat) :
    Rat → List KI → List Rat → List (List Rat) → List KI → List LStepV → Option (Rat × List KI)
  | a, X, _, _, _, [] => some (a, X)
  | a, X, c, A, R, (k, s) :: cs =>
    bif Nat.blt k hs.length &&
        lohStepOKP fs (Ds.getD k lohDefaultP) a (a + hs.getD k 0) X c A R s then
      lohRunP fs Ds hs (a + hs.getD k 0) s.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.1 cs
    else none

/-- The data for every step size, if the field is polynomial. -/
def lohDatasP (fs : List IExpr) (p : Nat) (hs : List Rat) : Option (List LohDataP) :=
  match polyFs fs with
  | none => none
  | some F =>
    let Ls := liePolys F p
    some (hs.map (lohDataPL fs.length Ls p))

/-- **Checker, polynomial fields** (variable steps, any order `p ≥ 1`). Same inputs and meaning
as `lohCheckV`; fails if a component of `fs` is not a polynomial in `t, y`. -/
def lohCheckP (fs : List IExpr) (p : Nat) (t0 : Rat) (hs : List Rat) (bs0 : List (Rat × Rat))
    (cs : List LStepV) (t1 : Rat) (goal tube : List (Rat × Rat)) : Bool :=
  Nat.beq bs0.length fs.length && Nat.beq goal.length fs.length && Nat.blt 0 p &&
  (tube.isEmpty || (Nat.beq tube.length fs.length && allInRat (boxes bs0) tube &&
    cs.all fun s => allInRat s.2.1 tube)) &&
  match lohDatasP fs p hs with
  | none => false
  | some Ds =>
    match lohRunP fs Ds hs t0 (boxes bs0) (midQ bs0) (idM fs.length) (lohR0 bs0) cs with
    | none => false
    | some (te, X) => decide (te = t1) && allInRat X goal

/-! ### Search (untrusted) -/

def lohSearchStepP (fs : List IExpr) (D : LohDataP) (mode iters : Nat) (a b : Rat) (X : List KI)
    (c : List Rat) (A : List (List Rat)) (R : List KI) : Option LStep :=
  let n := fs.length
  match findBO fs (KI.ofRatInterval a b) (KI.ofRatInterval 0 (b - a)) X iters (X.map widenK) with
  | none => none
  | some B =>
    let T0 := KI.ofRat a
    let C := c.map KI.ofRat
    let envT := KI.ofRatInterval a b :: B
    let envM := T0 :: hullL X C
    let P := D.phi.map (ceval (T0 :: C))
    let E := D.rem.map (ceval envT)
    let J := D.dphi.map (ceval envM)
    let c' := (List.range n).map fun k =>
      midK (evalKO [P.getD k zeroK, E.getD k zeroK] (.add (.var 0) (.var 1)))
    let Jm : Nat → Nat → Float := fun k j =>
      let K := J.getD (k * n + j) zeroK
      (kf K.lo + kf K.hi) / 2
    let M := mulRound n Jm A
    let A1 := if mode == 1 then qrRound n M fun l =>
      let K := R.getD l zeroK; kf K.hi - kf K.lo + 1e-300 else M
    let (A', Ai') := match invQ n A1 with
      | some Ai => (A1, Ai)
      | none => (idM n, idM n)
    let envR := P ++ E ++ R ++ J
    let R' := (List.range n).map fun i => evalKO envR (rexpE n A Ai' c' i)
    let X' := (List.range n).map fun i =>
      KI.meet (evalKO R' (affE n c' A' i))
        (evalKO [ceval (T0 :: X) (D.phi.getD i ce0), E.getD i zeroK] (.add (.var 0) (.var 1)))
    some (B, X', R', c', A', Ai')

/-- **Adaptive search** for `lohCheckP` (as `lohSearchV`). -/
def lohSearchPW (fs : List IExpr) (p mode iters : Nat) (t0 t1 : Rat) (hs : List Rat) (tol : Float)
    (bs0 : List (Rat × Rat)) (maxSteps : Nat)
    (wcap : Float) : List LStepV :=
  match lohDatasP fs p hs with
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
      let D := Ds.getD j lohDefaultP
      match lohSearchStepP fs D mode iters a (a + h) X c A R with
      | none => tryStep a X c A R (j + 1) f
      | some st =>
        let E := D.rem.map (ceval (KI.ofRatInterval a (a + h) :: st.1))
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

/-- `lohSearchPW` without a width cap (the run stops only at `t1`, after `maxSteps` steps, or when no
step size works). -/
def lohSearchP (fs : List IExpr) (p mode iters : Nat) (t0 t1 : Rat) (hs : List Rat) (tol : Float)
    (bs0 : List (Rat × Rat)) (maxSteps : Nat) : List LStepV :=
  lohSearchPW fs p mode iters t0 t1 hs tol bs0 maxSteps 1e300

end Interval64.KF
