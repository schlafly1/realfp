import RealFPGridNative

/-! CPU-only tests of the format-4 C checker (`rfg_check_v` in `c/grid_tape.c`: disjunctions with
a per-leaf atom index, natural / centred / second-order leaves, monotonicity nodes with face
subtrees) against its Lean specification `checkGridVSpec`. Certificates come from the built-in
search `searchGridV`; then hex digits are mutated. Every comparison must agree, true or false;
the build fails (`#eval` throws) on any disagreement. Certificates longer than 4096 hex digits
exercise the threaded C path. -/

open Interval64 Interval64.KF RealFP.Grid

namespace RealFP.Grid.VTests

def envOf (bs : List (Rat × Rat)) : List Interval64 := (boxes bs).map toIC

/-- Search, check (spec and C must accept), then `nm` positions × 4 digit mutations. Returns the
hex length. -/
def runV (name : String) (as : List GAtom) (mono : Bool) (bs : List (Rat × Rat))
    (nm : Nat := 150) (params : Nat := 0) : IO Nat := do
  let env := envOf bs
  -- `params > 0`: the last `params` variables are parameters (never split; `d < env.length`)
  let d := bs.length - params
  match searchGridV as mono d env 60 2000000 with
  | .error n => throw <| .userError s!"{name}: no certificate ({n} boxes)"
  | .ok (hex, st) =>
    unless checkGridVSpec as d 0 hex none env && checkGridVImpl as d 0 hex none env do
      throw <| .userError s!"{name}: certificate rejected"
    let cs := hex.toList.toArray
    let mut bad := 0
    let mut rej := 0
    let step := max 1 (cs.size / nm)
    let mut k := 0
    while k < cs.size do
      for v in ['0', '3', '8', 'f'] do
        let h := String.ofList (cs.set! k v).toList
        let a := checkGridVSpec as d 0 h none env
        if a != checkGridVImpl as d 0 h none env then bad := bad + 1
        if !a then rej := rej + 1
      k := k + step
    if bad > 0 then throw <| .userError s!"{name}: {bad} disagreements"
    IO.println s!"{name}: {hex.length} hex, {st.leaves} leaves ({st.cen} centred, {st.q2} second-order, {st.mono} mono), mutants rejected {rej}"
    return hex.length

def x : IExpr := .var 0
def y : IExpr := .var 1
def z : IExpr := .var 2
def r2 : IExpr := .add (.mul x x) (.mul y y)
def lse : IExpr :=
  .sub (.log (.add (.add (.exp x) (.exp y)) (.exp z))) (.mul (.rat (1/3)) (.add (.add x y) z))

-- `xy − x² ≤ 1/4 + 1/100` on `[0,1]²`, monotonicity in `y`.
#eval discard <| runV "xy-x² mono" [⟨.sub (.mul x y) (.mul x x), true, 1/4 + 1/100, 0⟩] true [(0, 1), (0, 1)]
-- Annulus: `r² ≥ 1/4 ∨ r² ≤ 1/2` on `[-1,1]²`, mixed orders.
#eval discard <| runV "annulus" [⟨r2, false, 1/4, 0⟩, ⟨r2, true, 1/2, 2⟩] true [(-1, 1), (-1, 1)]
#eval discard <| runV "annulus no mono" [⟨r2, false, 1/4, 1⟩, ⟨r2, true, 1/2, 0⟩] false [(-1, 1), (-1, 1)]
-- Three atoms on `[0,1]³`.
#eval discard <| runV "3D disj3" [⟨.add (.add (.mul x x) (.mul y y)) (.mul z z), false, 3/10, 0⟩,
  ⟨.mul (.mul x y) z, true, 1/20, 1⟩, ⟨.add (.add x y) z, true, 6/5, 2⟩] true [(0, 1), (0, 1), (0, 1)]
-- Log-sum-exp, big certificate: threaded C path.
#eval do
  let n ← runV "lse3 ord1 mono tight" [⟨lse, false, 10986/10000 - 1/1000, 1⟩] true [(-2, 2), (-2, 2), (-2, 2)] 40
  unless n ≥ 4096 do throw <| IO.userError s!"lse3: {n} hex digits, threaded path not reached"
#eval discard <| runV "lse3 ord1 mono" [⟨lse, false, 109/100 - 1/64, 1⟩] true [(-2, 2), (-2, 2), (-2, 2)] 60
#eval discard <| runV "lse3 ord2" [⟨lse, false, 109/100 - 1/64, 2⟩] false [(-2, 2), (-2, 2), (-2, 2)] 60

end RealFP.Grid.VTests

namespace RealFP.Grid.VTests
-- Parallel search (`par := 3`: 8 forced subtrees spliced into one preorder certificate).
#eval do
  let env := envOf [(-2, 2), (-2, 2), (-2, 2)]
  let as : List GAtom := [⟨lse, false, 109/100 - 1/64, 1⟩]
  match searchGridV as true 3 env 60 2000000 128 3 with
  | .error n => throw <| IO.userError s!"par: no certificate ({n})"
  | .ok (hex, st) =>
    unless checkGridVSpec as 3 0 hex none env && checkGridVImpl as 3 0 hex none env do
      throw <| IO.userError "par: certificate rejected"
    IO.println s!"lse3 par 3: {hex.length} hex, {st.leaves} leaves"
end RealFP.Grid.VTests

namespace RealFP.Grid.VTests
-- Parameters (`interval_grid (param := …)`): the last variable is never split (`d < env.length`),
-- its whole interval enters every evaluation, centred forms included. Spec and C must agree.
def w : IExpr := .var 3
#eval discard <| runV "param: xy·h − x²·h, h thin" [⟨.sub (.mul (.mul x y) z) (.mul (.mul x x) z), true,
  (1/4 + 1/100) * (12317544220904/10^13), 1⟩] true
  [(0, 1), (0, 1), (12317544220903/10^13, 12317544220904/10^13)] 150 1
#eval discard <| runV "param: annulus·h ∨, wide h" [⟨.mul r2 z, false, 1/4, 0⟩, ⟨.mul r2 z, true, 3/4, 2⟩] true
  [(-1, 1), (-1, 1), (1, 3/2)] 150 1
#eval discard <| runV "param: lse3 + h·w, two params" [⟨.add lse (.mul z w), false, 109/100 - 1/64 - 1/1000, 1⟩] true
  [(-2, 2), (-2, 2), (-1/1000, 1/1000), (1/2, 1)] 60 2
#eval do
  -- threaded C path with a parameter
  let n ← runV "param: lse3 tight + h" [⟨.add lse (.mul (.rat (1/100)) w), false, 10986/10000 - 1/1000 + 1231/100000, 1⟩] true
    [(-2, 2), (-2, 2), (-2, 2), (12317544220903/10^13, 12317544220904/10^13)] 40 1
  unless n ≥ 4096 do throw <| IO.userError s!"param lse3: {n} hex digits, threaded path not reached"
#eval do
  -- the same tree is not valid when the parameter is a split variable: the C checker must still
  -- agree with the specification (here both read the bits with d = 3)
  let env := envOf [(0, 1), (0, 1), (1, 2)]
  let as : List GAtom := [⟨.sub (.mul (.mul x y) z) (.mul (.mul x x) z), true, (1/4 + 1/100) * 2, 1⟩]
  match searchGridV as true 2 env 60 2000000 with
  | .error n => throw <| IO.userError s!"param d=2: no certificate ({n})"
  | .ok (hex, _) =>
    unless checkGridVSpec as 2 0 hex none env && checkGridVImpl as 2 0 hex none env do
      throw <| IO.userError "param d=2: certificate rejected"
    unless checkGridVSpec as 3 0 hex none env == checkGridVImpl as 3 0 hex none env do
      throw <| IO.userError "param: d=3 reading disagrees"
    IO.println s!"param d=2 vs 3: {hex.length} hex; read with d=3: {checkGridVSpec as 3 0 hex none env}"
end RealFP.Grid.VTests
