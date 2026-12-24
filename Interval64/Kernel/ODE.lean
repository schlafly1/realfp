/-
Verified enclosures of ODE solutions (Mathlib-free part).

The system is `x' = f(t, x)`, `x ∈ ℝⁿ`, with `f` given by `n` expressions `fs` over the variables
`var 0 = t`, `var (i+1) = xᵢ`. On a time grid `t₀ < t₁ < … < t_N` each step `[a, b]` (`h = b - a`)
uses

* an *a priori box* `B` (found by an untrusted search, `findB`) with the Picard inclusion
  `X + [0, h]·F([a, b], B) ⊂ int B` and `X ⊂ int B` (checked by `picardOK`); every solution
  starting in `X` then stays in `B` on `[a, b]`;
* an *end box* (computed, not guessed, by `nextX`): the first-order (Euler / mean value) enclosure
  `X + h·F([a, b], B)`, intersected for `ord = 2` with the second-order (Taylor–Lagrange) enclosure
  `X + h·f(a, X) + h²/2·(Lf)([a, b], B)` where `Lf = ∂ₜf + Σⱼ ∂ⱼf·fⱼ` is the derivative of `f`
  along the flow (`IExpr.tdiff`), when `f` is differentiable on the box (`domOK`).

`odeRun` runs the steps (search included: the soundness theorem holds for any boxes, so the
search needs no proof). Soundness over `ℝ`: `RealFPMathlib/ODE.lean`.
-/
import Interval64.Kernel.Deriv

namespace Interval64.KF

mutual
/-- Derivative along a curve: `var j ↦ vel[j]` (the velocity of variable `j`), chain rule
elsewhere (mirrors `IExpr.diff`, which is the case `vel = eᵢ`). -/
def IExpr.tdiff (vel : List IExpr) : IExpr → IExpr
  | .var j => vel.getD j (.rat 0)
  | .rat _ => .rat 0
  | .add a b => .add (a.tdiff vel) (b.tdiff vel)
  | .sub a b => .sub (a.tdiff vel) (b.tdiff vel)
  | .mul a b => .add (.mul (a.tdiff vel) b) (.mul a (b.tdiff vel))
  | .div a (.pow b (n + 1)) =>
    .div (.sub (.mul (a.tdiff vel) b) (.mul (.mul (.rat (n + 1 : Nat)) a) (b.tdiff vel)))
      (.pow b (n + 2))
  | .div a b => .div (.sub (.mul (a.tdiff vel) b) (.mul a (b.tdiff vel))) (.pow b 2)
  | .neg a => .neg (a.tdiff vel)
  | .inv a => .neg (.div (a.tdiff vel) (.pow a 2))
  | .sqrt a => .div (a.tdiff vel) (.mul (.rat 2) (.sqrt a))
  | .abs a => .mul (.div a (.abs a)) (a.tdiff vel)
  | .pow a n => .mul (.mul (.rat n) (.pow a (n - 1))) (a.tdiff vel)
  | .exp a => .mul (.exp a) (a.tdiff vel)
  | .log a => .div (a.tdiff vel) a
  | .sin a => .mul (.cos a) (a.tdiff vel)
  | .cos a => .neg (.mul (.sin a) (a.tdiff vel))
  | .pi => .rat 0
  | .atan a => .div (a.tdiff vel) (.add (.rat 1) (.pow a 2))
  | .atan2 _ _ => .rat 0
  | .sinh a => .mul (.cosh a) (a.tdiff vel)
  | .cosh a => .mul (.sinh a) (a.tdiff vel)
  | .tanh a => .div (a.tdiff vel) (.pow (.cosh a) 2)
  | .log2 a => .div (.div (a.tdiff vel) a) (.log (.rat 2))
  | .log10 a => .div (.div (a.tdiff vel) a) (.log (.rat 10))
  | .tan a => .div (a.tdiff vel) (.pow (.cos a) 2)
  | .asin a => .div (a.tdiff vel) (.sqrt (.sub (.rat 1) (.pow a 2)))
  | .acos a => .neg (.div (a.tdiff vel) (.sqrt (.sub (.rat 1) (.pow a 2))))
  | .matan _ => .rat 0
  | .ext _ d a => .mul (d.subst a.subst0) (a.tdiff vel)
  | .extN _ ds args => IExpr.tdiffExtN vel args ds args
def IExpr.tdiffExtN (vel : List IExpr) (args : List IExpr) : List IExpr → List IExpr → IExpr
  | [], _ | _, [] => .rat 0
  | [d], [a] => .mul (d.subst (IExpr.substL args)) (a.tdiff vel)
  | d :: ds, a :: as => .add (.mul (d.subst (IExpr.substL args)) (a.tdiff vel)) (IExpr.tdiffExtN vel args ds as)
end

/-- Derivative of `e(t, x(t))` along solutions of `x' = fs(t, x)` (`t` = `var 0`). -/
def lieDeriv (fs : List IExpr) (e : IExpr) : IExpr := (e.tdiff (.rat 1 :: fs)).dsimp

/-- Shift every variable up by two (room for `s` and `c` in front). -/
def shift2 (e : IExpr) : IExpr := e.subst fun j => .var (j + 2)

/-- `x₀ + s·c` on the box `[s, x₀, c]`. -/
def eulerE : IExpr := .add (.var 1) (.mul (.var 0) (.var 2))

/-- `x₀ᵢ + s·fᵢ(t, x₀) + s²/2·c` on the box `[s, c, t, x₀…]`. -/
def taylorE (f : IExpr) (i : Nat) : IExpr :=
  .add (.var (i + 3))
    (.add (.mul (.var 0) (shift2 f)) (.mul (.mul (.rat (1 / 2)) (.pow (.var 0) 2)) (.var 1)))

/-- Well-formed bit patterns. -/
def wfK (X : KI) : Bool := Nat.blt X.lo (2 ^ 64) && Nat.blt X.hi (2 ^ 64)

/-- `R` lies in the interior of `B` (both non-NaN). -/
def inK (R B : KI) : Bool :=
  wfK R && wfK B && !isNaN R.lo && !isNaN R.hi && !isNaN B.lo && !isNaN B.hi &&
    lt B.lo R.lo && lt R.hi B.hi

variable [ExtTbl]

/-- Interval of `fᵢ` on `[a, b] × B`. -/
def fBox (fs : List IExpr) (T : KI) (B : List KI) (i : Nat) : KI :=
  evalK (T :: B) (fs.getD i (.rat 0))

/-- Picard inclusion for the step with time box `T = [a, b]` and `S = [0, b - a]`. -/
def picardOK (fs : List IExpr) (T S : KI) (X B : List KI) : Bool :=
  Nat.beq X.length fs.length && Nat.beq B.length fs.length &&
    (List.range fs.length).all fun i =>
      inK (X.getD i zeroK) (B.getD i zeroK) &&
      inK (evalK [S, X.getD i zeroK, fBox fs T B i] eulerE) (B.getD i zeroK)

/-- Enclosure of `xᵢ(b)`; `T0 ∋ a`, `T = [a, b]`, `H ∋ b - a`. -/
def nextXi (fs : List IExpr) (ord : Nat) (T0 T H : KI) (X B : List KI) (i : Nat) : KI :=
  let e1 := evalK [H, X.getD i zeroK, fBox fs T B i] eulerE
  let f := fs.getD i (.rat 0)
  bif Nat.ble 2 ord && domOK (T :: B) f then
    KI.meet e1 (evalK (H :: evalK (T :: B) (lieDeriv fs f) :: T0 :: X) (taylorE f i))
  else e1

def nextX (fs : List IExpr) (ord : Nat) (T0 T H : KI) (X B : List KI) : List KI :=
  (List.range fs.length).map (nextXi fs ord T0 T H X B)

/-! ### Untrusted search for the a priori box -/

/-- Constant bit patterns for widening. -/
def tenthBits : Nat := (KI.ofRat (1 / 10)).hi
def relBits : Nat := (KI.ofRat (1 / 2 ^ 40)).hi
def tinyBits : Nat := (KI.ofRat (1 / 2 ^ 1000)).hi

/-- Widen an interval by `10 %` of its width plus a small relative and absolute margin. -/
def widenK (R : KI) : KI :=
  let w := KF.sub R.hi R.lo true
  let m := KF.add (magB R.lo) (magB R.hi) true
  let d := KF.add (KF.add (KF.mul w tenthBits true) (KF.mul m relBits true) true) tinyBits true
  ⟨KF.sub R.lo d false, KF.add R.hi d true⟩

/-- Iterate `B ← widen (X + [0, h]·F(T, B))` until the Picard inclusion holds. -/
def findB (fs : List IExpr) (T S : KI) (X : List KI) : Nat → List KI → Option (List KI)
  | 0, _ => none
  | k + 1, B =>
    bif picardOK fs T S X B then some B
    else findB fs T S X k ((List.range fs.length).map fun i =>
      widenK (KI.hull (X.getD i zeroK) (evalK [S, X.getD i zeroK, fBox fs T B i] eulerE)))

/-- One step `[a, b]` from the enclosure `X` of `x(a)`: the a priori box and the enclosure of
`x(b)`. -/
def odeStep (fs : List IExpr) (ord iters : Nat) (a b : Rat) (X : List KI) :
    Option (List KI × List KI) :=
  let T := KI.ofRatInterval a b
  let S := KI.ofRatInterval 0 (b - a)
  match findB fs T S X iters (X.map widenK) with
  | none => none
  | some B => some (B, nextX fs ord (KI.ofRat a) T (KI.ofRatInterval (b - a) (b - a)) X B)

/-- Coordinatewise hull. -/
def hullL (A B : List KI) : List KI := List.zipWith KI.hull A B

/-- Run the steps through the times `ts` (after `a`): the final time, the enclosure at the final
time, and the hull of all a priori boxes (a tube containing the solution on the whole range). -/
def odeRun (fs : List IExpr) (ord iters : Nat) :
    Rat → List KI → List KI → List Rat → Option (Rat × List KI × List KI)
  | a, X, tube, [] => some (a, X, tube)
  | a, X, tube, b :: ts =>
    bif decide (a < b) then
      match odeStep fs ord iters a b X with
      | none => none
      | some (B, X') => odeRun fs ord iters b X' (hullL tube B) ts
    else none

/-- Uniform grid `t₀ + (b - t₀)·k/N`, `k = 1 … N`. -/
def odeGrid (t0 t1 : Rat) (N : Nat) : List Rat :=
  (List.range N).map fun k => t0 + (t1 - t0) * ((k + 1 : Nat) : Rat) / (N : Rat)

/-- The enclosure `K` lies in `[lo, hi]`. -/
def inRat (K : KI) (b : Rat × Rat) : Bool :=
  wfK K && gGe (KI.ofRat b.1).hi K && gLe (KI.ofRat b.2).lo K

/-- Every enclosure in `Ks` lies in its rational box. -/
def allInRat (Ks : List KI) (bs : List (Rat × Rat)) : Bool :=
  Nat.beq Ks.length bs.length && (List.zipWith inRat Ks bs).all id

/-- **Checker.** From `x(t₀) ∈ bs0` along the times `ts` (ending at `t1`): `x(t1) ∈ goal`, and
`x(t) ∈ tube` for all `t ∈ [t₀, t1]`. Pass `tube = []` to skip the tube check. -/
def odeCheck (fs : List IExpr) (ord iters : Nat) (t0 : Rat) (bs0 : List (Rat × Rat))
    (ts : List Rat) (t1 : Rat) (goal tube : List (Rat × Rat)) : Bool :=
  Nat.beq bs0.length fs.length && Nat.beq goal.length fs.length &&
  match odeRun fs ord iters t0 (boxes bs0) (boxes bs0) ts with
  | none => false
  | some (te, X, Tb) =>
    decide (te = t1) && allInRat X goal &&
      (tube.isEmpty || (Nat.beq tube.length fs.length && allInRat Tb tube))

/-! ### Certificate mode (for `decide +kernel`)

With the search inside the checked term, the kernel's lazy evaluation passes each step's end box on
as an unevaluated term, which gets slow for long runs. In certificate mode the a priori boxes `B`
and the end boxes `X'` are literals (from `odeSearchC`, run natively by `ode_cert%`); each step
checks the Picard inclusion for `B` and that the computed end box lies in `X'`, then continues
from `X'`. -/

/-- `R ⊆ X` (both non-NaN). -/
def subK (R X : KI) : Bool :=
  wfK R && wfK X && !isNaN R.lo && !isNaN R.hi && !isNaN X.lo && !isNaN X.hi &&
    le X.lo R.lo && le R.hi X.hi

/-- Coordinatewise `⊆`, same lengths. -/
def allSub (R X : List KI) : Bool :=
  Nat.beq R.length X.length && (List.zipWith subK R X).all id

/-- Certificate run: steps to the times `ts` with the boxes `(B, X')` of `cs`. -/
def odeRunC (fs : List IExpr) (ord : Nat) :
    Rat → List KI → List Rat → List (List KI × List KI) → Option (Rat × List KI)
  | a, X, [], [] => some (a, X)
  | a, X, b :: ts, (B, X') :: cs =>
    bif decide (a < b) &&
        picardOK fs (KI.ofRatInterval a b) (KI.ofRatInterval 0 (b - a)) X B &&
        allSub (nextX fs ord (KI.ofRat a) (KI.ofRatInterval a b)
          (KI.ofRatInterval (b - a) (b - a)) X B) X'
    then odeRunC fs ord b X' ts cs
    else none
  | _, _, _, _ => none

/-- The untrusted search for `odeRunC` (run natively). -/
def odeSearchC (fs : List IExpr) (ord iters : Nat) :
    Rat → List KI → List Rat → List (List KI × List KI)
  | _, _, [] => []
  | a, X, b :: ts =>
    match odeStep fs ord iters a b X with
    | none => []
    | some (B, X') => (B, X') :: odeSearchC fs ord iters b X' ts

/-- **Certificate checker**: as `odeCheck`, with the boxes given by `cs`. -/
def odeCheckC (fs : List IExpr) (ord : Nat) (t0 : Rat) (bs0 : List (Rat × Rat))
    (ts : List Rat) (cs : List (List KI × List KI)) (t1 : Rat) (goal tube : List (Rat × Rat)) :
    Bool :=
  Nat.beq bs0.length fs.length && Nat.beq goal.length fs.length &&
  (tube.isEmpty || (Nat.beq tube.length fs.length && allInRat (boxes bs0) tube &&
    cs.all fun c => allInRat c.1 tube)) &&
  match odeRunC fs ord t0 (boxes bs0) ts cs with
  | none => false
  | some (te, X) => decide (te = t1) && allInRat X goal

end Interval64.KF
