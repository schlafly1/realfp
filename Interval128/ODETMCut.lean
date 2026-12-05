/-
Taylor-model **domain splitting** in the middle of a run (`docs/ODE.md`).

The state of `tmCheckP` is `x = T(u) + A·r`, `u ∈ [-1, 1]ⁿ`, `r ∈ R`. Re-boxing the enclosure at a
time cut loses the dependence on `u`; instead, `tmCutT d s T` splits the `u`-domain in coordinate
`d`: the half `s·uᵈ ≥ 0` (`s = ±1`) is reparametrised by `uᵈ = (vᵈ + s)/2`, `vᵈ ∈ [-1, 1]`, and
`T` is composed with this substitution **exactly** (rational polynomials). `A` and `R` are
unchanged. The halves `uᵈ ≤ 0` and `uᵈ ≥ 0` cover `[-1, 1]`, so there is no cover check.

A certificate `TmTree` is a tree of steps:

* `done`: the run ends here (the time must be `t1`, the enclosure in `goal`);
* `step s next`: one `tmStepOK` step, then `next`;
* `cut d l r`: split the `u`-domain in coordinate `d`; `l` continues with `uᵈ ≤ 0`, `r` with
  `uᵈ ≥ 0`, both from the current time and boxes.

`tmTreeCheck` checks it; `tmCutSearch` (untrusted) builds it. `tmTreeSplitCheck` uses `tmTreeCheck`
as the leaf checker of `splitCheck` (initial-box splits as well). Soundness:
`RealFPMathlib/ODETMCut.lean`.
-/
import Interval64.Kernel.ODETM
import Interval128.ODESplit

namespace Interval64.KF

/-- `uᵈ = (vᵈ + s)/2` as a polynomial in `v`. -/
def pAffHalf (d : Nat) (s : Rat) : Poly := [(1 / 2, List.replicate d 0 ++ [1]), (s / 2, [])]

/-- One term `c·u^m` with `uᵈ := Q(v)`. -/
def pSubstTerm (d : Nat) (Q : Poly) (t : Rat × Mono) : Poly :=
  pScale t.1 (pMul [(1, t.2.set d 0)] (pPow Q (t.2.getD d 0)))

/-- `P` with `uᵈ := Q(v)` (exact). -/
def pSubst (d : Nat) (Q : Poly) (P : Poly) : Poly :=
  P.foldl (fun acc t => pAdd acc (pSubstTerm d Q t)) []

/-- The Taylor model on the half `s·uᵈ ≥ 0` of the `u`-domain, reparametrised to `[-1, 1]`. -/
def tmCutT (d : Nat) (s : Rat) (T : List Poly) : List Poly :=
  T.map fun P => pClean (pSubst d (pAffHalf d s) P)

/-- A Taylor-model certificate with domain splits. -/
inductive TmTree where
  | done
  | step (s : TStepV) (next : TmTree)
  | cut (d : Nat) (l r : TmTree)
  deriving Inhabited, Repr

variable [ExtTbl]

/-- Check a `TmTree` from the state `(a, X, T, A, R)`. -/
def tmTreeGo (fs : List IExpr) (M N : Nat) (Ds : List LohDataT) (hs : List Rat) (t1 : Rat)
    (goal tube : List (Rat × Rat)) :
    TmTree → Rat → List KI → List Poly → List (List Rat) → List KI → Bool
  | .done, a, X, _, _, _ => decide (a = t1) && allInRat X goal
  | .step (k, s) nx, a, X, T, A, R =>
    Nat.blt k hs.length &&
      tmStepOK fs M N (Ds.getD k lohDefaultT) a (a + hs.getD k 0) X T A R s &&
      (tube.isEmpty || allInRat s.1 tube) &&
      tmTreeGo fs M N Ds hs t1 goal tube nx (a + hs.getD k 0) s.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.1
  | .cut d l r, a, X, T, A, R =>
    parAnd (fun _ => tmTreeGo fs M N Ds hs t1 goal tube l a X (tmCutT d (-1) T) A R)
      (fun _ => tmTreeGo fs M N Ds hs t1 goal tube r a X (tmCutT d 1 T) A R)

/-- **Checker, Taylor models with domain splits.** As `tmCheckP`, with a `TmTree`. -/
def tmTreeCheck (fs : List IExpr) (p M : Nat) (t0 : Rat) (hs : List Rat)
    (bs0 : List (Rat × Rat)) (tr : TmTree) (t1 : Rat) (goal tube : List (Rat × Rat)) : Bool :=
  Nat.beq bs0.length fs.length && Nat.beq goal.length fs.length && Nat.blt 0 p &&
  (tube.isEmpty || (Nat.beq tube.length fs.length && allInRat (boxes bs0) tube)) &&
  match lohDatasT fs p hs with
  | none => false
  | some Ds => tmTreeGo fs M (p + 2) Ds hs t1 goal tube tr t0 (boxes bs0) (tmInit bs0)
      (idM fs.length) (List.replicate fs.length (KI.ofRat 0))

/-- `splitCheck` with `tmTreeCheck` leaves (initial-box splits and domain splits). -/
def tmTreeSplitCheck (fs : List IExpr) (p M : Nat) (t0 : Rat) (hs : List Rat)
    (bs0 : List (Rat × Rat)) (cert : SplitCert TmTree) (t1 : Rat) (goal tube : List (Rat × Rat)) :
    Bool :=
  splitCheck (fun a b c g tr => tmTreeCheck fs p M a hs b tr c g tube) t0 bs0 t1 goal cert

/-! ### Search (untrusted) -/

/-- Width of `A·R` (floats, for the search). -/
def remWidth (A : List (List Rat)) (R : List KI) : Float :=
  A.foldl (fun m row =>
    let w := (row.zip R).foldl (fun acc (q, K) => acc + Float.abs (ratF q) * (kf K.hi - kf K.lo)) 0
    if w > m || w.isNaN then w else m) 0

/-- The `u`-coordinate to split: the largest coefficient mass `Σ |c|·mᵈ` over the terms of degree
`≥ 2` (all terms if there are none). -/
def cutDim (n : Nat) (T : List Poly) : Nat :=
  let mass (d : Nat) (nl : Bool) : Float := T.foldl (fun acc P => P.foldl (fun acc t =>
    if !nl || monoDeg t.2 ≥ 2 then acc + Float.abs (ratF t.1) * (t.2.getD d 0).toFloat else acc)
    acc) 0
  let best (nl : Bool) : Nat × Float := (List.range n).foldl (fun (acc : Nat × Float) d =>
    let m := mass d nl; if m > acc.2 then (d, m) else acc) (0, 0)
  let b := best true
  if b.2 > 0 then b.1 else (best false).1

/-- One search step from a state (as `tmSearchW`'s `tryStep`). -/
def tmTryStep (fs : List IExpr) (M N : Nat) (Ds : List LohDataT) (hs : List Rat) (mode iters : Nat)
    (tol : Float) (a : Rat) (X : List KI) (T : List Poly) (A : List (List Rat)) (R : List KI) :
    Nat → Nat → Option (Nat × TStep × Bool)
  | _, 0 => none
  | j, f + 1 =>
    let L := hs.length
    if j ≥ L then none else
    let h := hs.getD j 0
    let D := Ds.getD j lohDefaultT
    match findBO fs (KI.ofRatInterval a (a + h)) (KI.ofRatInterval 0 h) X iters (X.map widenK) with
    | none => tmTryStep fs M N Ds hs mode iters tol a X T A R (j + 1) f
    | some B =>
      let E := D.base.rem.map (ceval (KI.ofRatInterval a (a + h) :: B))
      let w := maxWidth E
      let lim := tol * ratF h
      if (w > lim || w.isNaN) && j + 1 < L then tmTryStep fs M N Ds hs mode iters tol a X T A R (j + 1) f
      else some (j, tmSearchStep fs M N D mode a (a + h) X T A R B, w < lim / 16)

/-- Largest step index whose size fits in `rem`. -/
def fitStep (hs : List Rat) (rem : Rat) : Nat → Nat → Nat
  | _, 0 => hs.length
  | j, f + 1 => if j < hs.length && hs.getD j 0 > rem then fitStep hs rem (j + 1) f else j

/-- **Domain-split search.** Steps as `tmSearch`; when the width of `A·R` after a step passes
`rlim` (and `depth > 0`), cut the `u`-domain before that step (coordinate `cutDim`) and continue
both halves with the limit `max rlim w · grow`. A run also ends (and the check will fail) when no
step size works or a step's enclosure is wider than `wcap`. `fuel` bounds the steps per path. -/
def tmCutGo (fs : List IExpr) (M N : Nat) (Ds : List LohDataT) (hs : List Rat) (mode iters : Nat)
    (tol : Float) (t1 : Rat) (grow wcap : Float) :
    Nat → Nat → Rat → List KI → List Poly → List (List Rat) → List KI → Nat → Float → TmTree
  | 0, _, _, _, _, _, _, _, _ => .done
  | f + 1, depth, a, X, T, A, R, j, rlim =>
    if a ≥ t1 then .done else
    let cutHere (w : Float) : TmTree :=
      let d := cutDim fs.length T
      let lim := (if w > rlim then w else rlim) * grow
      .cut d (tmCutGo fs M N Ds hs mode iters tol t1 grow wcap f (depth - 1) a X (tmCutT d (-1) T) A R j lim)
        (tmCutGo fs M N Ds hs mode iters tol t1 grow wcap f (depth - 1) a X (tmCutT d 1 T) A R j lim)
    let j0 := fitStep hs (t1 - a) j hs.length
    match tmTryStep fs M N Ds hs mode iters tol a X T A R j0 hs.length with
    | none => if depth > 0 then cutHere 0 else .done
    | some (j', s, easy) =>
      let w := remWidth s.2.2.2.2.1 s.2.2.1
      if depth > 0 && (w > rlim || w.isNaN) then cutHere w else
      if maxWidth s.2.1 > wcap then .step (j', s) .done else
      .step (j', s) (tmCutGo fs M N Ds hs mode iters tol t1 grow wcap f depth (a + hs.getD j' 0)
        s.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.1 (if easy && j' > 0 then j' - 1 else j') rlim)

/-- Search for `tmTreeCheck` from the box `bs0` (`rlim0`: first remainder limit). -/
def tmCutSearch (fs : List IExpr) (p M mode iters : Nat) (t0 t1 : Rat) (hs : List Rat)
    (tol : Float) (bs0 : List (Rat × Rat)) (maxSteps depth : Nat) (rlim0 grow wcap : Float) :
    TmTree :=
  match lohDatasT fs p hs with
  | none => .done
  | some Ds => tmCutGo fs M (p + 2) Ds hs mode iters tol t1 grow wcap maxSteps depth t0 (boxes bs0)
      (tmInit bs0) (idM fs.length) (List.replicate fs.length (KI.ofRat 0)) 0 rlim0

/-- Hull of the final boxes of a `TmTree` (untrusted; `[]` if none). -/
def tmTreeHull : TmTree → List KI → List (Rat × Rat)
  | .done, X => ratBox X
  | .step s nx, _ => tmTreeHull nx s.2.2.1
  | .cut _ l r, X => ratHull (tmTreeHull l X) (tmTreeHull r X)

/-- Number of `done` leaves and of steps. -/
def tmTreeSize : TmTree → Nat × Nat
  | .done => (1, 0)
  | .step _ nx => let q := tmTreeSize nx; (q.1, q.2 + 1)
  | .cut _ l r => let a := tmTreeSize l; let b := tmTreeSize r; (a.1 + b.1, a.2 + b.2)

/-- Final time of the first path (search diagnostics). -/
def tmTreeEnd (hs : List Rat) : TmTree → Rat → Rat
  | .done, a => a
  | .step s nx, a => tmTreeEnd hs nx (a + hs.getD s.1 0)
  | .cut _ l _, a => tmTreeEnd hs l a

end Interval64.KF
