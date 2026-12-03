import RealFPGridNative
import RealFPGridExamples.CheckerTests
import RealFPGridExamples.TMCheckerTests

/-! CPU-only tests of the format-3 C checker (`rfg_check_q2` in `c/grid_tape.c`: natural,
centred-form and second-order leaves) against its Lean specification `checkGridQSpec`: every
comparison must agree, true or false. The build fails (`#eval` throws) on any disagreement. -/

open Interval64 Interval64.KF RealFP.Grid RealFP.Grid.Tests RealFP.Grid.TMTests

namespace RealFP.Grid.Q2Tests

def agreeQ (e : IExpr) (upper : Bool) (c d l0 : Nat) (hex : String) (E : List Interval64) : Bool :=
  checkGridQ e upper c d l0 hex E == checkGridQSpec e upper c d l0 hex E

/-- `(x − 0.3)² + 2(y + 0.1)² + 0.1·x·y` (cross term; minimum ≈ −0.0031417). -/
def eQuad : IExpr :=
  .add (.add (.pow (.sub (.var 0) (.rat (3/10))) 2) (.mul (.rat 2) (.pow (.add (.var 1) (.rat (1/10))) 2)))
    (.mul (.rat (1/10)) (.mul (.var 0) (.var 1)))

/-- Expanded Rosenbrock `100y² − 200x²y + 100x⁴ + 1 − 2x + x²` (minimum 0 at (1, 1)). -/
def eRosen : IExpr :=
  .add (.add (.add (.mul (.rat 100) (.pow (.var 1) 2)) (.neg (.mul (.rat 200) (.mul (.pow (.var 0) 2) (.var 1)))))
    (.mul (.rat 100) (.pow (.var 0) 4))) (.add (.sub (.rat 1) (.mul (.rat 2) (.var 0))) (.pow (.var 0) 2))

/-- Bits of the complete tree of depth `k` whose leaves all have the 3-bit code `leaf`. -/
def fullQ (k : Nat) (leaf : Bool × Bool × Bool) : Bits :=
  go k {}
where
  go : Nat → Bits → Bits
  | 0, b => b.push leaf.1 |>.push leaf.2.1 |>.push leaf.2.2
  | k + 1, b => go k (go k (b.push true))

/-- Format-3 certificate from the built-in search, then all single-bit mutations of its first
`nb` bits. -/
def mutationTestQ (name : String) (e : IExpr) (upper : Bool) (c : Rat) (bs : List (Rat × Rat))
    (nb : Nat) : IO Unit := do
  let cb := if upper then (KI.ofRat c).lo else (KI.ofRat c).hi
  let E := env bs
  match searchGridQ e upper cb bs.length E 200 10000000 with
  | .error n => throw <| .userError s!"{name}: no certificate ({n} boxes)"
  | .ok (hex, n, nc, nq) =>
    unless checkGridQ e upper cb bs.length 0 hex E && checkGridQSpec e upper cb bs.length 0 hex E do
      throw <| .userError s!"{name}: certificate rejected"
    unless (tapeQOf e bs.length).isSome do throw <| .userError s!"{name}: no C tape"
    let mut bad := 0
    let mut falses := 0
    for i in [0:min nb (4 * hex.length)] do
      let h := flipBit hex i
      unless agreeQ e upper cb bs.length 0 h E do bad := bad + 1
      unless checkGridQSpec e upper cb bs.length 0 h E do falses := falses + 1
    if bad > 0 then throw <| .userError s!"{name}: {bad} disagreements"
    IO.println s!"{name}: {n} boxes ({nc} centred, {nq} second-order leaves), {hex.length} hex digits; {min nb (4 * hex.length)} mutations agree ({falses} rejected)"

/-- Random expressions with every tape operation, random boxes, bounds and hex strings, plus
complete trees with only second-order leaves. -/
def randomTestQ (n : Nat) : IO Unit := do
  let mut s := 777
  let mut bad := 0
  let mut trues := 0
  let mut qtrues := 0
  let mut taped := 0
  for _ in [0:n] do
    s := lcg s
    let d := (s >>> 40) % 3 + 1
    let (e, s1) := randExprT s 3 d
    s := s1
    let mut bs : List (Rat × Rat) := []
    for _ in [0:d] do
      s := lcg s
      let a : Int := ((s >>> 20) % 201 : Nat) - 100
      let w := (s >>> 45) % 50 + 1
      let sc : Rat := if (s >>> 10) % 4 == 0 then 1000000 else if (s >>> 10) % 4 == 1 then 1 / 128 else 1 / 7
      bs := bs ++ [((a : Rat) * sc, ((a + w : Int) : Rat) * sc)]
    s := lcg s
    let upper := (s >>> 30) % 2 == 0
    let c : Rat := ((((s >>> 35) % 2001 : Nat) : Int) - 1000 : Rat) / 100
    let cb := if upper then (KI.ofRat c).lo else (KI.ofRat c).hi
    let (hex, s2) := randHex s ((s >>> 50) % 12 + 1)
    s := s2
    if (tapeQOf e d).isSome then taped := taped + 1
    let E := env bs
    unless agreeQ e upper cb d 0 hex E do bad := bad + 1
    if checkGridQSpec e upper cb d 0 hex E then trues := trues + 1
    unless agreeQ e upper cb d 3 hex E do bad := bad + 1
    for k in [0, 1, 2 * d] do
      let full := (fullQ k (false, true, false)).toHex
      unless agreeQ e upper cb d 0 full E do bad := bad + 1
      if checkGridQSpec e upper cb d 0 full E then qtrues := qtrues + 1
  if bad > 0 then throw <| .userError s!"random (format 3): {bad} disagreements"
  IO.println s!"random (format 3): {n} expressions ({taped} on the C tape) × 5 certificates agree ({trues} random / {qtrues} all-second-order accepted)"

end RealFP.Grid.Q2Tests

open RealFP.Grid.Q2Tests RealFP.Grid.TMTests RealFP.Grid.Tests in
#eval do
  mutationTestQ "quadratic with cross term, format 3" eQuad false (-1/318) [(-1,1),(-1,1)] 400
  mutationTestQ "LSE3 (exp, log), format 3" lse3 false (109/100 - 1/256) [(-2,2),(-2,2),(-2,2)] 400
  mutationTestQ "Nesbitt (div), format 3" eNES false (3/2 - 1/64) [(-1,1),(-1,1),(-1,1)] 400
  mutationTestQ "sqrt x + log y - x y ≤ 5/4 (domain edges), format 3" eEdge true (5/4) [(0,2),(1/2,3)] 400
  mutationTestQ "Rosenbrock ≥ -1/100 (threaded), format 3" eRosen false (-1/100) [(-3/2,3/2),(-3/2,3/2)] 64
  randomTestQ 2000
