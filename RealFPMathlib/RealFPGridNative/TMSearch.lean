import RealFPGridNative.Search
import RealFPGridNative.TM

/-! # RealFP.Grid: built-in search for format-2 (centred-form) certificates

Depth-first bisection like `searchGrid`, but a box that the natural enclosure does not prove is
tried with the nested centred form `encF e (cenOf env)` before it is split. Untrusted: the output
is checked by `checkGridT`. -/

open Interval64 Interval64.KF

namespace RealFP.Grid

structure SearchTSt where
  bits : Bits := {}
  boxes : Nat := 0
  cen : Nat := 0

partial def searchTAux [ExtTbl] (e : IExpr) (fe : FExpr) (g : KI → Bool) (d maxDepth maxBoxes : Nat)
    (l : Nat) (env : Array Interval64) (st : SearchTSt) : Bool × SearchTSt :=
  let st := { st with boxes := st.boxes + 1 }
  if g (bitsOf (evalFE env.toList fe)) then
    (true, { st with bits := st.bits.push false |>.push false })
  else if g (bitsOf (encF e (cenOf env.toList) env.toList)) then
    (true, { st with bits := st.bits.push false |>.push true, cen := st.cen + 1 })
  else if l ≥ maxDepth || st.boxes ≥ maxBoxes then (false, st)
  else
    let i := l % d
    let X := env.getD i zeroI
    let m := midF X.lo X.hi
    if m.isNaN then (false, st) else
    let st := { st with bits := st.bits.push true }
    let (ok, st) := searchTAux e fe g d maxDepth maxBoxes (l + 1) (env.set! i ⟨X.lo, m⟩) st
    if !ok then (false, st) else
    searchTAux e fe g d maxDepth maxBoxes (l + 1) (env.set! i ⟨m, X.hi⟩) st

/-- A format-2 certificate for `checkGridT e upper c d 0 · env` (hex, boxes, centred leaves), or
`none` with the number of boxes tried. -/
def searchGridT [ExtTbl] (e : IExpr) (upper : Bool) (c d : Nat) (env : List Interval64)
    (maxDepth maxBoxes : Nat) : Except Nat (String × Nat × Nat) :=
  let g := if upper then gLe c else gGe c
  let (ok, st) := searchTAux e (compile e) g d maxDepth maxBoxes 0 env.toArray {}
  if ok then .ok (st.bits.toHex, st.boxes, st.cen) else .error st.boxes

end RealFP.Grid
