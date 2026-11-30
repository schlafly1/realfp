import RealFPGridNative.TM

/-! # RealFP.Grid: second-order (Taylor model of order 2) leaves

A *format 3* certificate is the preorder bit string of a bisection tree whose leaves take two
bits: `1` = split (as before), `000` = natural enclosure, `001` = nested centred form (the format-2
leaf, `encF` with `cenOf`), `010` = **second-order leaf**. Code `011` is invalid.

Second-order leaf on the box `X` (`q2F`): let `p` be the centre (`centreBits`: the binary64
midpoint of every non-degenerate `Xₖ`, else `Xₖ.lo`) and `u = x − p`. By Taylor's theorem
(`RealFP.touch_expand_gen`, coordinate by coordinate)

  `f(x) = f(p) + Σₖ ∂ₖf(p)·uₖ + ½ uᵀ S u`,   `Sₖⱼ ∈ ∂ₖ∂ⱼf(X)` (interval Hessian on the box),

and by Gershgorin `s·uᵀSu ≥ Σₖ aₖ uₖ²` with `aₖ = s·Sₖₖ − Σ_{j≠k} |Sₖⱼ|` (`s = 1` for a lower
bound, `s = −1` for an upper bound). So `s·(f(x) − f(p)) ≥ Σₖ tₖ` with

  `tₖ = −gₖ² / (2aₖ)`               if the enclosure of `aₖ` is positive (`posK`),
  `tₖ = (s·gₖ)·uₖ + ½·aₖ·uₖ²`        otherwise,

`gₖ = ∂ₖf(p)`. The leaf checks the goal on the enclosure of `f(p) + s·Σₖ tₖ` (`bE`), every
interval computed by `evalFE` on compiled expressions, so the C checker can mirror it exactly.
Side conditions: `domConds` of `f` and of every `∂ₖf` on the box (`f` is `C²` there), and the
centre lies in the box (`cenOKF`).

Soundness: `RealFPGrid/TM2Sound.lean`. The C runtime `rfg_check_q2` (`c/grid_tape.c`) is
trusted, under `native_decide`, to compute `checkGridQSpec`. -/

open Interval64 Interval64.KF

namespace RealFP.Grid

/-- Sum of expressions (`.rat 0` for the empty list). -/
def sumQ : List IExpr → IExpr
  | [] => .rat 0
  | a :: t => .add a (sumQ t)

/-- Second partial `∂_{min}∂_{max} e` (as `Touch.hessE`). -/
def hessQ (e : IExpr) (k j : Nat) : IExpr := (e.deriv (max k j)).deriv (min k j)

/-- Gershgorin row `s·Hₖₖ − Σ_{j≠k} |Hₖⱼ|` in the Hessian variables `var (k * n + j)`. -/
def rowA (n k : Nat) (upper : Bool) : IExpr :=
  .sub (if upper then .neg (.var (k * n + k)) else .var (k * n + k))
    (sumQ ((List.range n).map fun j => if j = k then .rat 0 else .abs (.var (k * n + j))))

/-- Variables of the leaf expression: `0` = `f(p)`, `1 + k` = `∂ₖf(p)`, `1 + n + k` = `pₖ`,
`1 + 2n + k` = `xₖ`, `1 + 3n + k` = `aₖ`. -/
def termE (n k : Nat) (upper flag : Bool) : IExpr :=
  let G : IExpr := .var (1 + k)
  let U : IExpr := .sub (.var (1 + 2 * n + k)) (.var (1 + n + k))
  let A : IExpr := .var (1 + 3 * n + k)
  if flag then .neg (.div (.pow G 2) (.mul (.rat 2) A))
  else .add (.mul (if upper then .neg G else G) U) (.mul (.mul (.rat (1 / 2)) A) (.pow U 2))

def bE (n : Nat) (upper : Bool) (fl : List Bool) : IExpr :=
  let t := sumQ ((List.range n).map fun k => termE n k upper (fl.getD k false))
  if upper then .sub (.var 0) t else .add (.var 0) t

/-- The centre of a box side: the midpoint if `lo < hi`, else `lo` (bits). -/
def centreBits (X : Interval64) : Nat :=
  (if X.lo < X.hi then midF X.lo X.hi else X.lo).toBits.toNat

/-- Hessian enclosures on the box, row-major `n × n`. -/
def hessF [ExtTbl] (e : IExpr) (n : Nat) (env : List Interval64) : List Interval64 :=
  (List.range (n * n)).map fun t => evalFE env (compile (hessQ e (t / n) (t % n)))

/-- The second-order leaf check (see the module docstring). -/
def q2F [ExtTbl] (e : IExpr) (upper : Bool) (g : KI → Bool) (env : List Interval64) : Bool :=
  let n := env.length
  let ms := env.map centreBits
  (domConds e).all (condF env) &&
  (List.range n).all (fun k => cenOKF env e k (ms.getD k 0)) &&
  (List.range n).all (fun k => (domConds (e.deriv k)).all (condF env)) &&
  let P : List Interval64 := ms.map fun m => ⟨toFlC m, toFlC m⟩
  let H := hessF e n env
  let R := (List.range n).map fun k => evalFE H (compile (rowA n k upper))
  let fl := R.map fun r => posK (bitsOf r)
  let B := evalFE P (compile e) ::
    ((List.range n).map (fun k => evalFE P (compile (e.deriv k))) ++ (P ++ (env ++ R)))
  g (bitsOf (evalFE B (compile (bE n upper fl))))

/-- Format-3 tree: natural / centred leaves (`CenF`), second-order leaves, splits. -/
inductive QCert where
  | leaf (k : CenF)
  | q2
  | split (i m : Nat) (l r : QCert)
  deriving Inhabited

def checkQ [ExtTbl] (e : IExpr) (upper : Bool) (g : KI → Bool) : QCert → List Interval64 → Bool
  | .leaf k, env => g (bitsOf (encF e k env))
  | .q2, env => q2F e upper g env
  | .split i m l r, env =>
    !isNaN m && Nat.blt m (2 ^ 64) &&
      checkQ e upper g l (env.set i ⟨(env.getD i (toIC zeroK)).lo, toFlC m⟩) &&
      checkQ e upper g r (env.set i ⟨toFlC m, (env.getD i (toIC zeroK)).hi⟩)

/-- Format-3 preorder decoding (`1` split; leaves `000` natural, `001` centred, `010` second
order; the invalid code `011` decodes to a split at a NaN point, which fails). -/
partial def decQ (d : Nat) (s : ByteArray) (l : Nat) (env : Array Interval64) (pos : Nat) :
    QCert × Nat :=
  if !bitAtC s pos then
    let b1 := bitAtC s (pos + 1)
    let b2 := bitAtC s (pos + 2)
    (if b1 then (if b2 then .split 0 KF.qNaN default default else .q2)
     else .leaf (if b2 then cenOf env.toList else .nat), pos + 3)
  else
    let i := l % d
    let X := env.getD i zeroI
    let m := midF X.lo X.hi
    let (L, p1) := decQ d s (l + 1) (env.set! i ⟨X.lo, m⟩) (pos + 1)
    let (R, p2) := decQ d s (l + 1) (env.set! i ⟨m, X.hi⟩) p1
    (.split i m.toBits.toNat L R, p2)

def decodeGridQ (d l0 : Nat) (hex : String) (env : List Interval64) : QCert :=
  (decQ d hex.toUTF8 l0 env.toArray 0).1

def checkGridQSpec [ExtTbl] (e : IExpr) (upper : Bool) (c d l0 : Nat) (hex : String)
    (env : List Interval64) : Bool :=
  checkQ e upper (if upper then gLe c else gGe c) (decodeGridQ d l0 hex env) env

theorem checkQ_split_map [ExtTbl] (e : IExpr) (upper : Bool) (g : KI → Bool) (i m : Nat)
    (l r : QCert) (env : List KI) :
    checkQ e upper g (.split i m l r) (env.map toIC) =
      (!isNaN m && Nat.blt m (2 ^ 64) &&
        checkQ e upper g l ((env.set i ⟨(env.getD i zeroK).lo, m⟩).map toIC) &&
        checkQ e upper g r ((env.set i ⟨m, (env.getD i zeroK).hi⟩).map toIC)) := by
  simp only [checkQ, getD_map_toIC, List.map_set]
  rfl

/-- Format-3 grid check (the native C checker is attached with `implemented_by` below). -/
def checkGridQ [ExtTbl] (e : IExpr) (upper : Bool) (c d l0 : Nat) (hex : String)
    (env : List Interval64) : Bool :=
  checkGridQSpec e upper c d l0 hex env

theorem checkGridQ_eq [ExtTbl] (e : IExpr) (upper : Bool) (c d l0 : Nat) (hex : String)
    (env : List Interval64) :
    checkGridQ e upper c d l0 hex env =
      checkQ e upper (if upper then gLe c else gGe c) (decodeGridQ d l0 hex env) env := rfl

end RealFP.Grid
