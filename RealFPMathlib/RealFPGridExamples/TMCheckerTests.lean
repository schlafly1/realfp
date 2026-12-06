import RealFPGridNative
import RealFPGridExamples.CheckerTests

/-! CPU-only tests of the format-2 C checker (`rfg_check_tm` in `c/grid_tape.c`, natural and
centred-form leaves) against its Lean specification `checkGridTSpec`: every comparison must agree,
true or false. The build fails (`#eval` throws) on any disagreement. -/

open Interval64 Interval64.KF RealFP.Grid RealFP.Grid.Tests

namespace RealFP.Grid.TMTests

def agreeT (e : IExpr) (upper : Bool) (c d l0 : Nat) (hex : String) (E : List Interval64) : Bool :=
  checkGridT e upper c d l0 hex E == checkGridTSpec e upper c d l0 hex E

def lse3 : IExpr :=
  .sub (.log (.add (.add (.exp (.var 0)) (.exp (.var 1))) (.exp (.var 2))))
    (.div (.add (.add (.var 0) (.var 1)) (.var 2)) (.rat 3))

/-- `√x + log y − x·y` on a box touching the domain edges (side conditions fail on some boxes). -/
def eEdge : IExpr := .sub (.add (.sqrt (.var 0)) (.log (.var 1))) (.mul (.var 0) (.var 1))

/-- `|x − 2y| + x·y`: the `abs` argument has one sign on `[-1,1] × [1,2]`, so centred-form leaves
use `|a|' = (a / |a|)·a'`. -/
def eAbs : IExpr := .add (.abs (.sub (.var 0) (.mul (.rat 2) (.var 1)))) (.mul (.var 0) (.var 1))

/-- `|x − y| + x·y` on `[0,1]²`: the argument crosses 0 (the side condition fails there; natural
enclosures). -/
def eAbs0 : IExpr := .add (.abs (.sub (.var 0) (.var 1))) (.mul (.var 0) (.var 1))

/-- Format-2 certificate from the built-in search, then all single-bit mutations of its first
`nb` bits. -/
def mutationTestT (name : String) (e : IExpr) (upper : Bool) (c : Rat) (bs : List (Rat × Rat))
    (nb : Nat) : IO Unit := do
  let cb := if upper then (KI.ofRat c).lo else (KI.ofRat c).hi
  let E := env bs
  match searchGridT e upper cb bs.length E 200 10000000 with
  | .error n => throw <| .userError s!"{name}: no certificate ({n} boxes)"
  | .ok (hex, n, nc) =>
    unless checkGridT e upper cb bs.length 0 hex E && checkGridTSpec e upper cb bs.length 0 hex E do
      throw <| .userError s!"{name}: certificate rejected"
    unless (tapeTOf e bs.length).isSome do throw <| .userError s!"{name}: no C tape"
    let mut bad := 0
    let mut falses := 0
    for i in [0:min nb (4 * hex.length)] do
      let h := flipBit hex i
      unless agreeT e upper cb bs.length 0 h E do bad := bad + 1
      unless checkGridTSpec e upper cb bs.length 0 h E do falses := falses + 1
    if bad > 0 then throw <| .userError s!"{name}: {bad} disagreements"
    IO.println s!"{name}: {n} boxes ({nc} centred leaves), {hex.length} hex digits; {min nb (4 * hex.length)} mutations agree ({falses} rejected)"

/-- Random expressions with every tape operation, random boxes, bounds and hex strings. -/
def randomTestTM (n : Nat) : IO Unit := do
  let mut s := 555
  let mut bad := 0
  let mut trues := 0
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
    if (tapeTOf e d).isSome then taped := taped + 1
    let E := env bs
    unless agreeT e upper cb d 0 hex E do bad := bad + 1
    if checkGridTSpec e upper cb d 0 hex E then trues := trues + 1
    unless agreeT e upper cb d 3 hex E do bad := bad + 1
    -- the all-centred tree of depth 2·d (hex "ff…" splits, then "01" leaves)
    let full := (String.ofList (List.replicate (d) 'f')) ++ "0"
    unless agreeT e upper cb d 0 full E do bad := bad + 1
  if bad > 0 then throw <| .userError s!"random (format 2): {bad} disagreements"
  IO.println s!"random (format 2): {n} expressions ({taped} on the C tape) × 3 certificates agree ({trues} accepted at depth 0)"

end RealFP.Grid.TMTests

open RealFP.Grid.TMTests RealFP.Grid.Tests in
#eval do
  mutationTestT "Nesbitt (div), format 2" eNES false (3/2 - 1/64) [(-1,1),(-1,1),(-1,1)] 400
  mutationTestT "power means (sqrt), format 2" ePM true (1/32) [(-1,1),(-1,1),(-1,1)] 400
  mutationTestT "LSE3 (exp, log), format 2" lse3 false (109/100 - 1/64) [(-2,2),(-2,2),(-2,2)] 400
  mutationTestT "sqrt x + log y - x y ≤ 5/4 on [0,2]x[1/2,3] (domain edges)" eEdge true (5/4) [(0,2),(1/2,3)] 400
  mutationTestT "LSE3 1/256 (threaded), format 2" lse3 false (109/100 - 1/256) [(-2,2),(-2,2),(-2,2)] 64
  mutationTestT "|x - 2y| + xy (abs, one sign), format 2" eAbs true (5 + 1/64) [(-1,1),(1,2)] 400
  mutationTestT "|x - y| + xy (abs crossing 0), format 2" eAbs0 true (1 + 1/64) [(0,1),(0,1)] 400
  randomTestTM 3000
