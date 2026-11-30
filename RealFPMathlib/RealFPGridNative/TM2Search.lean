import RealFPGridNative.TMSearch
import RealFPGridNative.TM2

/-! # RealFP.Grid: built-in search for format-3 (second-order) certificates

As `searchGridT`, but a box that neither the natural nor the centred enclosure proves is tried
with the second-order leaf `q2F` before it is split. Untrusted: the output is checked by
`checkGridQ`. -/

open Interval64 Interval64.KF

namespace RealFP.Grid

structure SearchQSt where
  bits : Bits := {}
  boxes : Nat := 0
  cen : Nat := 0
  q2 : Nat := 0

partial def searchQAux [ExtTbl] (e : IExpr) (fe : FExpr) (upper : Bool) (g : KI → Bool)
    (d maxDepth maxBoxes : Nat) (l : Nat) (env : Array Interval64) (st : SearchQSt) :
    Bool × SearchQSt :=
  let st := { st with boxes := st.boxes + 1 }
  if g (bitsOf (evalFE env.toList fe)) then
    (true, { st with bits := st.bits.push false |>.push false |>.push false })
  else if g (bitsOf (encF e (cenOf env.toList) env.toList)) then
    (true, { st with bits := st.bits.push false |>.push false |>.push true, cen := st.cen + 1 })
  else if q2F e upper g env.toList then
    (true, { st with bits := st.bits.push false |>.push true |>.push false, q2 := st.q2 + 1 })
  else if l ≥ maxDepth || st.boxes ≥ maxBoxes then (false, st)
  else
    let i := l % d
    let X := env.getD i zeroI
    let m := midF X.lo X.hi
    if m.isNaN then (false, st) else
    let st := { st with bits := st.bits.push true }
    let (ok, st) := searchQAux e fe upper g d maxDepth maxBoxes (l + 1) (env.set! i ⟨X.lo, m⟩) st
    if !ok then (false, st) else
    searchQAux e fe upper g d maxDepth maxBoxes (l + 1) (env.set! i ⟨m, X.hi⟩) st

/-- A format-3 certificate for `checkGridQ e upper c d 0 · env` (hex, boxes, centred leaves,
second-order leaves), or `none` with the number of boxes tried. -/
def searchGridQ [ExtTbl] (e : IExpr) (upper : Bool) (c d : Nat) (env : List Interval64)
    (maxDepth maxBoxes : Nat) : Except Nat (String × Nat × Nat × Nat) :=
  let g := if upper then gLe c else gGe c
  let (ok, st) := searchQAux e (compile e) upper g d maxDepth maxBoxes 0 env.toArray {}
  if ok then .ok (st.bits.toHex, st.boxes, st.cen, st.q2) else .error st.boxes

end RealFP.Grid
