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
    (nm : Nat := 150) (params : Nat := 0) (sr : Nat := 0) : IO Nat := do
  let env := envOf bs
  -- `params > 0`: the last `params` variables are parameters (never split; `d < env.length`)
  let d := bs.length - params
  match searchGridV as mono d env 60 2000000 (sr := sr) with
  | .error n => throw <| .userError s!"{name}: no certificate ({n} boxes)"
  | .ok (hex, st) =>
    unless checkGridVSpec as d 0 hex none env sr && checkGridVImpl as d 0 hex none env sr do
      throw <| .userError s!"{name}: certificate rejected"
    let cs := hex.toList.toArray
    let mut bad := 0
    let mut rej := 0
    let step := max 1 (cs.size / nm)
    let mut k := 0
    while k < cs.size do
      for v in ['0', '3', '8', 'f'] do
        let h := String.ofList (cs.set! k v).toList
        let a := checkGridVSpec as d 0 h none env sr
        if a != checkGridVImpl as d 0 h none env sr then bad := bad + 1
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

namespace RealFP.Grid.VTests
-- Format 4c (`interval_grid (split := widest)`, `sr = 1`): the decoder splits the widest split
-- variable (binary64 `hi - lo`, ties to the first in the rotation from `l % ds`). Spec `splitVarW`
-- and C `split_var` (rule passed in bits 8.. of `d`) must agree on certificates and mutants.
#eval discard <| runV "4c: xy-x² mono" [⟨.sub (.mul x y) (.mul x x), true, 1/4 + 1/100, 0⟩] true [(0, 1), (0, 1)] (sr := 1)
#eval discard <| runV "4c: annulus, wide x" [⟨r2, false, 1/4, 0⟩, ⟨r2, true, 1/2, 2⟩] true [(-4, 4), (-1, 1)] (sr := 1)
#eval discard <| runV "4c: 3D disj3, anisotropic" [⟨.add (.add (.mul x x) (.mul y y)) (.mul z z), false, 3/10, 0⟩,
  ⟨.mul (.mul x y) z, true, 1/20, 1⟩, ⟨.add (.add x y) z, true, 6/5, 2⟩] true [(0, 1), (0, 1/4), (0, 1)] (sr := 1)
#eval discard <| runV "4c: lse3 ord2" [⟨lse, false, 109/100 - 1/64, 2⟩] false [(-2, 2), (-1, 1), (-2, 2)] 60 (sr := 1)
#eval do
  let n ← runV "4c: lse3 ord1 mono tight (threaded)" [⟨lse, false, 10986/10000 - 1/1000, 1⟩] true [(-2, 2), (-2, 2), (-2, 2)] 40 (sr := 1)
  unless n ≥ 4096 do throw <| IO.userError s!"4c lse3: {n} hex digits, threaded path not reached"
#eval discard <| runV "4c: param lse3 + h·w" [⟨.add lse (.mul z w), false, 109/100 - 1/64 - 1/1000, 1⟩] true
  [(-2, 2), (-2, 2), (-1/1000, 1/1000), (1/2, 1)] 60 2 (sr := 1)
#eval do
  -- a 4c certificate read with the rotation rule (and a rotate one read with widest): spec and C
  -- must agree whatever the outcome; sr = 2 (no such rule) is not passed to C (Impl = spec)
  let env := envOf [(-4, 4), (-1, 1)]
  let as : List GAtom := [⟨r2, false, 1/4, 0⟩, ⟨r2, true, 1/2, 2⟩]
  match searchGridV as true 2 env 60 2000000 (sr := 1), searchGridV as true 2 env 60 2000000 with
  | .ok (hw, _), .ok (hr, _) =>
    for (nm, h, sr) in [("widest read as rotate", hw, 0), ("rotate read as widest", hr, 1)] do
      let a := checkGridVSpec as 2 0 h none env sr
      unless a == checkGridVImpl as 2 0 h none env sr do throw <| IO.userError s!"4c {nm}: disagree"
      IO.println s!"4c {nm}: {a}"
    unless checkGridVSpec as 2 0 hw none env 2 == checkGridVImpl as 2 0 hw none env 2 do
      throw <| IO.userError "4c: sr = 2 disagree"
    IO.println s!"4c widest {hw.length} hex vs rotate {hr.length} hex"
  | _, _ => throw <| IO.userError "4c cross: no certificate"
end RealFP.Grid.VTests

namespace RealFP.Grid.VTests
/-! Boxes with more than 16 variables (`gridMaxD = 32`, `RFG_MAXD` in `c/grid_tape.c`): the C
checker must agree with the specification on 17..32 variables; 33 runs the specification only.
Annulus in `x₀, x₁` plus small terms in every other variable. -/

/-- `r² + Σ_{i=2}^{n-1} xᵢ/1000` -/
def r2n (n : Nat) : IExpr :=
  (List.range (n - 2)).foldl (fun acc i => .add acc (.mul (.rat (1/1000)) (.var (i + 2)))) r2

def bigBox (n : Nat) : List (Rat × Rat) := [(-1, 1), (-1, 1)] ++ List.replicate (n - 2) (0, 1/100)

#eval discard <| runV "annulus d=18 widest" [⟨r2n 18, false, 1/4, 1⟩, ⟨r2n 18, true, 1/2, 1⟩] true
  (bigBox 18) 60 (sr := 1)
#eval discard <| runV "annulus d=32 widest" [⟨r2n 32, false, 1/4, 1⟩, ⟨r2n 32, true, 1/2, 2⟩] true
  (bigBox 32) 60 (sr := 1)
-- 20 variables, 4 of them parameters
#eval discard <| runV "annulus d=20 params" [⟨r2n 20, false, 1/4, 1⟩, ⟨r2n 20, true, 1/2, 0⟩] true
  (bigBox 20) 60 (params := 4) (sr := 1)
-- 17 variables, the cyclic rule (format 4): monotonicity nodes (`x`, `y` only appear)
#eval discard <| runV "xy-x² mono d=17 rotate" [⟨.sub (.mul x y) (.mul x x), true, 1/4 + 1/100, 1⟩] true
  (((bigBox 17).set 0 (0, 1)).set 1 (0, 1)) 60
-- 100 atoms (`gridMaxAtoms = 256`; was 64): `[0,1]` covered by 100 small intervals, one atom
-- each, so the leaves use 7- and 8-bit atom indices
def cellAtoms (n : Nat) (w : Rat) : List GAtom :=
  (List.range n).map fun (j : Nat) =>
    ⟨.pow (.sub x (.rat ((2 * (j : Rat) + 1) / (2 * (n : Rat))))) 2, true, w, 0⟩
#eval discard <| runV "100 cells" (cellAtoms 100 ((6/1000)^2)) false [(0, 1)] 60
#eval discard <| runV "200 cells" (cellAtoms 200 ((3/1000)^2)) false [(0, 1)] 40
-- 33 variables: above `gridMaxD`, `checkGridVImpl` is the specification
#eval do
  let env := envOf (bigBox 33)
  let as : List GAtom := [⟨r2n 33, false, 1/4, 1⟩, ⟨r2n 33, true, 1/2, 1⟩]
  match searchGridV as true 33 env 60 2000000 (sr := 1) with
  | .error n => throw <| IO.userError s!"d=33: no certificate ({n})"
  | .ok (hex, _) =>
    unless checkGridVSpec as 33 0 hex none env 1 && checkGridVImpl as 33 0 hex none env 1 do
      throw <| IO.userError "d=33: certificate rejected"
    IO.println s!"annulus d=33 (spec only): {hex.length} hex"
end RealFP.Grid.VTests
