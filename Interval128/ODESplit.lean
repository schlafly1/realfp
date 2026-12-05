/-
Splitting for ODE enclosures (`docs/ODE.md`): a certificate is a tree whose leaves are ordinary
certificates (`lohCheckP`, `lohCheckPD`, `tmCheckP`) and whose inner nodes

* `split d m l r` cut the current initial box at `yᵈ = m` (`l` gets `yᵈ ≤ m`, `r` gets `yᵈ ≥ m`);
  the two halves cover the box by construction, so no cover check is needed;
* `seq tm X a b` cut the time interval at `tm`: `a` must take the box to `X` at time `tm`, and `b`
  continues from `X` (which `b` may split again).

`splitCheck` only checks; `splitSearch` (untrusted) builds the tree: a piece runs until its
enclosure is wider than `wmax`, then (`mode = 1`) the run is cut at the last step under `wmax`
and the enclosure there is bisected along its widest coordinate (time re-splitting), or
(`mode = 0`) the initial box is bisected and both halves start again from `t₀`.
-/
import Interval64.Kernel.ODEPoly
import Interval64.Kernel.ODETM
import Interval128.ODEPoly

namespace Interval64.KF

/-- A split certificate with leaf certificates of type `C`. -/
inductive SplitCert (C : Type) where
  | leaf (c : C)
  | split (d : Nat) (m : Rat) (l r : SplitCert C)
  | seq (tm : Rat) (X : List (Rat × Rat)) (a b : SplitCert C)
  deriving Inhabited, Repr, Lean.ToExpr

/-- The box with the upper end of coordinate `d` replaced by `m`. -/
def boxSetHi (bs : List (Rat × Rat)) (d : Nat) (m : Rat) : List (Rat × Rat) :=
  bs.mapIdx fun i p => if i = d then (p.1, m) else p

/-- The box with the lower end of coordinate `d` replaced by `m`. -/
def boxSetLo (bs : List (Rat × Rat)) (d : Nat) (m : Rat) : List (Rat × Rat) :=
  bs.mapIdx fun i p => if i = d then (m, p.2) else p

/-- `a () && b ()`, with `a` run in a parallel task in compiled code (`Task.spawn`; in the logic,
and for the kernel, `Task.get (Task.spawn f) = f ()`, so `parAnd a b = (a () && b ())` by `rfl`). -/
def parAnd (a b : Unit → Bool) : Bool :=
  let t := Task.spawn a
  let y := b ()
  t.get && y

/-- **The split checker.** `chk t0 b t1 goal c` checks one leaf certificate `c` from the box `b`
at `t0` to `goal` at `t1`. -/
def splitCheck {C : Type} (chk : Rat → List (Rat × Rat) → Rat → List (Rat × Rat) → C → Bool) :
    Rat → List (Rat × Rat) → Rat → List (Rat × Rat) → SplitCert C → Bool
  | t0, b, t1, goal, .leaf c => chk t0 b t1 goal c
  | t0, b, t1, goal, .split d m l r =>
    parAnd (fun _ => splitCheck chk t0 (boxSetHi b d m) t1 goal l)
      (fun _ => splitCheck chk t0 (boxSetLo b d m) t1 goal r)
  | t0, b, t1, goal, .seq tm X a c =>
    decide (t0 ≤ tm) && decide (tm ≤ t1) && splitCheck chk t0 b tm X a &&
      splitCheck chk tm X t1 goal c

variable [ExtTbl]

/-- `splitCheck` with `lohCheckP` leaves. -/
def lohSplitCheckP (fs : List IExpr) (p : Nat) (t0 : Rat) (hs : List Rat) (bs0 : List (Rat × Rat))
    (cert : SplitCert (List LStepV)) (t1 : Rat) (goal tube : List (Rat × Rat)) : Bool :=
  splitCheck (fun a b c g cs => lohCheckP fs p a hs b cs c g tube) t0 bs0 t1 goal cert

/-- `splitCheck` with `lohCheckPD` leaves. -/
def lohSplitCheckPD (fs : List IExpr) (p : Nat) (t0 : Rat) (hs : List Rat)
    (bs0 : List (Rat × Rat)) (cert : SplitCert (List LStepV)) (t1 : Rat)
    (goal tube : List (Rat × Rat)) : Bool :=
  splitCheck (fun a b c g cs => lohCheckPD fs p a hs b cs c g tube) t0 bs0 t1 goal cert

/-- `splitCheck` with `tmCheckP` leaves. -/
def tmSplitCheck (fs : List IExpr) (p M : Nat) (t0 : Rat) (hs : List Rat) (bs0 : List (Rat × Rat))
    (cert : SplitCert (List TStepV)) (t1 : Rat) (goal tube : List (Rat × Rat)) : Bool :=
  splitCheck (fun a b c g cs => tmCheckP fs p M a hs b cs c g tube) t0 bs0 t1 goal cert

/-! ### Search (untrusted) -/

/-- The rational box of a list of `KI` (exact endpoints). -/
def ratBox (X : List KI) : List (Rat × Rat) := X.map fun K => (fRat (kf K.lo), fRat (kf K.hi))

/-- Index of the widest coordinate of a rational box. -/
def widestDim (b : List (Rat × Rat)) : Nat :=
  (b.zipIdx.foldl (fun (acc : Nat × Rat) (p, i) =>
    if p.2 - p.1 > acc.2 then (i, p.2 - p.1) else acc) (0, -1)).1

/-- Hull of two rational boxes (the first if the second is empty). -/
def ratHull (a b : List (Rat × Rat)) : List (Rat × Rat) :=
  if a.isEmpty then b else if b.isEmpty then a else
  a.zipWith (fun p q => (min p.1 q.1, max p.2 q.2)) b

/-- **Split search.** `srch t0 b t1 w` runs a leaf search (stopping after the first step whose
enclosure is wider than `w`), `lev`/`xOf` read a step's level and enclosure. A leaf is accepted
when it reaches `t1` with a final enclosure of width `≤ wmax`; runs are aborted at width `wcap`
(`mode = 0`; `wcap ≥ wmax` lets the enclosure grow in between) or at `wmax` (`mode = 1`). -/
def splitSearch {S : Type} (srch : Rat → List (Rat × Rat) → Rat → Float → List S)
    (lev : S → Nat) (xOf : S → List KI) (hs : List Rat) (wmax wcap : Float) (mode : Nat)
    (t1 : Rat) :
    Nat → Rat → List (Rat × Rat) → SplitCert (List S)
  | 0, t0, b => .leaf (srch t0 b t1 1e300)
  | f + 1, t0, b =>
    let cs := srch t0 b t1 (if mode == 1 then wmax else max wmax wcap)
    let te := cs.foldl (fun a s => a + hs.getD (lev s) 0) t0
    let Xl := match cs.getLast? with | some s => xOf s | none => []
    if te == t1 && maxWidth Xl ≤ wmax then .leaf cs else
    let bisect (t : Rat) (B : List (Rat × Rat)) : SplitCert (List S) :=
      let d := widestDim B
      let p := B.getD d (0, 0)
      let m := (p.1 + p.2) / 2
      .split d m (splitSearch srch lev xOf hs wmax wcap mode t1 f t (boxSetHi B d m))
        (splitSearch srch lev xOf hs wmax wcap mode t1 f t (boxSetLo B d m))
    -- the longest prefix whose enclosures stay under `wmax`
    let k := (cs.takeWhile fun s => maxWidth (xOf s) ≤ wmax).length
    if mode == 1 && k > 0 then
      let pre := cs.take k
      let tm := pre.foldl (fun a s => a + hs.getD (lev s) 0) t0
      let X := match pre.getLast? with | some s => ratBox (xOf s) | none => b
      .seq tm X (.leaf pre) (bisect tm X)
    else bisect t0 b

/-- Hull of the final enclosures of a split certificate, as a rational box (untrusted). -/
def splitHull {S : Type} (xOf : S → List KI) : SplitCert (List S) → List (Rat × Rat)
  | .leaf cs => match cs.getLast? with | some s => ratBox (xOf s) | none => []
  | .split _ _ l r => ratHull (splitHull xOf l) (splitHull xOf r)
  | .seq _ _ _ b => splitHull xOf b

/-- Number of leaves. -/
def splitLeaves {C : Type} : SplitCert C → Nat
  | .leaf _ => 1
  | .split _ _ l r => splitLeaves l + splitLeaves r
  | .seq _ _ a b => splitLeaves a + splitLeaves b

/-- Total number of steps. -/
def splitSteps {S : Type} : SplitCert (List S) → Nat
  | .leaf cs => cs.length
  | .split _ _ l r => splitSteps l + splitSteps r
  | .seq _ _ a b => splitSteps a + splitSteps b

/-- Split search with `lohSearchP` leaves. -/
def lohSplitSearchP (fs : List IExpr) (p mode iters : Nat) (t0 t1 : Rat) (hs : List Rat)
    (tol : Float) (bs0 : List (Rat × Rat)) (maxSteps : Nat) (wmax : Float) (smode depth : Nat)
    (wcap : Float) :
    SplitCert (List LStepV) :=
  splitSearch (fun a b c w => lohSearchPW fs p mode iters a c hs tol b maxSteps w) (·.1)
    (·.2.2.1) hs wmax wcap smode t1 depth t0 bs0

/-- Split search with `lohSearchPD` leaves. -/
def lohSplitSearchPD (fs : List IExpr) (p mode iters : Nat) (t0 t1 : Rat) (hs : List Rat)
    (tol : Float) (bs0 : List (Rat × Rat)) (maxSteps : Nat) (wmax : Float) (smode depth : Nat)
    (wcap : Float) :
    SplitCert (List LStepV) :=
  splitSearch (fun a b c w => lohSearchPDW fs p mode iters a c hs tol b maxSteps w) (·.1)
    (·.2.2.1) hs wmax wcap smode t1 depth t0 bs0

/-- Split search with `tmSearch` leaves. -/
def tmSplitSearch (fs : List IExpr) (p M mode iters : Nat) (t0 t1 : Rat) (hs : List Rat)
    (tol : Float) (bs0 : List (Rat × Rat)) (maxSteps : Nat) (wmax : Float) (smode depth : Nat)
    (wcap : Float) :
    SplitCert (List TStepV) :=
  splitSearch (fun a b c w => tmSearchW fs p M mode iters a c hs tol b maxSteps w) (·.1)
    (·.2.2.1) hs wmax wcap smode t1 depth t0 bs0

end Interval64.KF
