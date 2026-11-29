import RealFPGridNative

/-! CPU-only tests of the C checker (`c/grid_tape.c`) against its Lean specification
(`checkGridSpec`, compiled Lean): every comparison must agree, true or false. The build fails
(`#eval` throws) on any disagreement. No GPU, no tool, no Mathlib. -/

open Interval64 Interval64.KF RealFP.Grid

namespace RealFP.Grid.Tests

def sh (i : Nat) : IExpr := .add (.rat 2) (.var i)
def eNES : IExpr :=
  .add (.add (.div (sh 0) (.add (sh 1) (sh 2))) (.div (sh 1) (.add (sh 2) (sh 0)))) (.div (sh 2) (.add (sh 0) (sh 1)))
def ePM : IExpr :=
  .sub (.add (.add (.sqrt (sh 0)) (.sqrt (sh 1))) (.sqrt (sh 2)))
    (.sqrt (.mul (.rat 3) (.add (.add (sh 0) (sh 1)) (sh 2))))
/-- a polynomial with powers and negation on a non-dyadic box -/
def ePoly : IExpr :=
  .sub (.add (.pow (.var 0) 4) (.mul (.rat (7/3)) (.mul (.var 0) (.var 1)))) (.neg (.pow (.var 1) 3))

def env (bs : List (Rat × Rat)) : List Interval64 := (boxes bs).map toIC

/-- Flip bit `i` of a hex string. -/
def flipBit (s : String) (i : Nat) : String :=
  let b := s.toUTF8
  let j := i / 4
  if j ≥ b.size then s else
  let v := hexValC (b.get! j)
  let v' := v ^^^ (2 ^ (3 - i % 4))
  String.fromUTF8! (b.set! j (hexChar v'))

def agree (fe : FExpr) (upper : Bool) (c d l0 : Nat) (hex : String) (e : List Interval64) : Bool :=
  checkGrid fe upper c d l0 hex e == checkGridSpec fe upper c d l0 hex e

/-- Certificate from the built-in search, then all single-bit mutations of its first `nb` bits. -/
def mutationTest (name : String) (e : IExpr) (upper : Bool) (c : Rat) (bs : List (Rat × Rat))
    (nb : Nat) : IO Unit := do
  let fe := compile e
  let cb := if upper then (KI.ofRat c).lo else (KI.ofRat c).hi
  let E := env bs
  match searchGrid fe upper cb bs.length E 200 10000000 with
  | .error n => throw <| .userError s!"{name}: no certificate ({n} boxes)"
  | .ok (hex, n) =>
    unless checkGrid fe upper cb bs.length 0 hex E && checkGridSpec fe upper cb bs.length 0 hex E do
      throw <| .userError s!"{name}: certificate rejected"
    let mut bad := 0
    let mut falses := 0
    for i in [0:min nb (4 * hex.length)] do
      let h := flipBit hex i
      unless agree fe upper cb bs.length 0 h E do bad := bad + 1
      unless checkGridSpec fe upper cb bs.length 0 h E do falses := falses + 1
    if bad > 0 then throw <| .userError s!"{name}: {bad} disagreements"
    IO.println s!"{name}: {n} boxes, {hex.length} hex digits; {min nb (4 * hex.length)} mutations agree ({falses} rejected)"

/-- Deterministic pseudo-random numbers. -/
def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

partial def randExpr (s : Nat) (depth d : Nat) : IExpr × Nat :=
  let s := lcg s
  let k := (s >>> 33) % (if depth == 0 then 2 else 9)
  match k with
  | 0 => (.var ((s >>> 40) % d), s)
  | 1 =>
    let num : Int := ((s >>> 20) % 2001 : Nat) - 1000
    let den := (s >>> 45) % 97 + 1
    let ex := (s >>> 12) % 5
    (.rat ((num : Rat) / den * (if ex == 0 then ((10 ^ 150 : Nat) : Rat) else if ex == 1 then 1 / ((10 ^ 150 : Nat) : Rat) else 1)), s)
  | 2 => let (a, s) := randExpr s (depth - 1) d; let (b, s) := randExpr s (depth - 1) d; (.add a b, s)
  | 3 => let (a, s) := randExpr s (depth - 1) d; let (b, s) := randExpr s (depth - 1) d; (.sub a b, s)
  | 4 => let (a, s) := randExpr s (depth - 1) d; let (b, s) := randExpr s (depth - 1) d; (.mul a b, s)
  | 5 => let (a, s) := randExpr s (depth - 1) d; let (b, s) := randExpr s (depth - 1) d; (.div a b, s)
  | 6 => let (a, s) := randExpr s (depth - 1) d; (.neg a, s)
  | 7 => let (a, s) := randExpr s (depth - 1) d; (.pow a ((s >>> 50) % 7), s)
  | _ => let (a, s) := randExpr s (depth - 1) d; (.sqrt a, s)

def randHex (s : Nat) (len : Nat) : String × Nat := Id.run do
  let mut s := s
  let mut out := ByteArray.empty
  for _ in [0:len] do
    s := lcg s
    out := out.push (hexChar ((s >>> 37) % 16))
  return (String.fromUTF8! out, s)

def randomTest (n : Nat) : IO Unit := do
  let mut s := 12345
  let mut bad := 0
  let mut trues := 0
  for _ in [0:n] do
    s := lcg s
    let d := (s >>> 40) % 3 + 1
    let (e, s1) := randExpr s 4 d
    s := s1
    let mut bs : List (Rat × Rat) := []
    for _ in [0:d] do
      s := lcg s
      let a : Int := ((s >>> 20) % 201 : Nat) - 100
      let w := (s >>> 45) % 50 + 1
      let sc : Rat := if (s >>> 10) % 3 == 0 then ((10 ^ 100 : Nat) : Rat) else 1 / 7
      bs := bs ++ [((a : Rat) * sc, ((a + w : Int) : Rat) * sc)]
    s := lcg s
    let upper := (s >>> 30) % 2 == 0
    let c : Rat := (((s >>> 35) % 2001 : Nat) : Int) - 1000
    let cb := if upper then (KI.ofRat c).lo else (KI.ofRat c).hi
    let (hex, s2) := randHex s ((s >>> 50) % 12 + 1)
    s := s2
    let fe := compile e
    let E := env bs
    unless agree fe upper cb d 0 hex E do bad := bad + 1
    if checkGridSpec fe upper cb d 0 hex E then trues := trues + 1
    -- also a subtree start depth l0 > 0
    unless agree fe upper cb d 3 hex E do bad := bad + 1
  if bad > 0 then throw <| .userError s!"random: {bad} disagreements"
  IO.println s!"random: {n} expressions × 2 start depths agree ({trues} accepted at depth 0)"


/-! ### Elementary functions (tape ops 9–12) -/

/-- Random expressions with every elementary function of the tape. -/
partial def randExprT (s : Nat) (depth d : Nat) : IExpr × Nat :=
  let s := lcg s
  let k := (s >>> 33) % (if depth == 0 then 3 else 24)
  let un (f : IExpr → IExpr) : IExpr × Nat := let (a, s) := randExprT s (depth - 1) d; (f a, s)
  let bin (f : IExpr → IExpr → IExpr) : IExpr × Nat :=
    let (a, s) := randExprT s (depth - 1) d; let (b, s) := randExprT s (depth - 1) d; (f a b, s)
  match k with
  | 0 => (.var ((s >>> 40) % d), s)
  | 1 => (IExpr.rat (((((s >>> 20) % 2001 : Nat) : Int) - 1000 : Rat) / (((s >>> 45) % 97 + 1 : Nat) : Rat)), s)
  | 2 => (.pi, s)
  | 3 => bin .add | 4 => bin .sub | 5 => bin .mul | 6 => bin .div
  | 7 => un .exp | 8 => un .log | 9 => un .sin | 10 => un .cos | 11 => un .atan
  | 12 => un .sinh | 13 => un .cosh | 14 => un .tanh | 15 => un .log2 | 16 => un .log10
  | 17 => un .tan | 18 => un .asin | 19 => un .acos | 20 => un .abs | 21 => un .inv
  | 22 => bin .atan2
  | _ => un .sqrt

def randomTestT (n : Nat) : IO Unit := do
  let mut s := 987654321
  let mut bad := 0
  let mut trues := 0
  let mut taped := 0
  for _ in [0:n] do
    s := lcg s
    let d := (s >>> 40) % 3 + 1
    let (e, s1) := randExprT s 4 d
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
    let fe := compile e
    if (toTape fe).isSome then taped := taped + 1
    let E := env bs
    unless agree fe upper cb d 0 hex E do bad := bad + 1
    if checkGridSpec fe upper cb d 0 hex E then trues := trues + 1
    unless agree fe upper cb d 3 hex E do bad := bad + 1
  if bad > 0 then throw <| .userError s!"random (elementary functions): {bad} disagreements"
  IO.println s!"random (elementary functions): {n} expressions ({taped} on the C tape) × 2 start depths agree ({trues} accepted at depth 0)"

/-- `f (var 0)` on the one-variable box `X`, compared endpoint by endpoint: the checker's goal
`hi ≤ c` / `c ≤ lo` at `c` = the specification's endpoint and at its neighbour must agree, so
the C endpoints equal the specification's bit for bit. -/
def endpointAgree (f : IExpr) (X : Interval64) : Bool :=
  let fe := compile f
  let r := evalFE [X] fe
  let hi := r.hi.toBits.toNat
  let lo := r.lo.toBits.toNat
  -- neighbours in the order of `KF.le` on bit patterns: pattern ± 1 (sign handled by the spec)
  [hi, hi + 1, hi - 1, lo, lo + 1, lo - 1].all fun c =>
    c ≥ 2 ^ 64 || (agree fe true c 1 0 "0" [X] && agree fe false c 1 0 "0" [X])

/-- Endpoints near multiples of π/2 (the sin / cos fast test and its fallback), and generic. -/
def trigTest (n : Nat) : IO Unit := do
  let mut s := 4242
  let mut bad := 0
  let hp : Float := 1.5707963267948966
  for i in [0:n] do
    s := lcg s
    let k : Float := (((s >>> 20) % 4000001 : Nat).toFloat - 2000000.0) *
      (if i % 3 == 0 then 1.0 else if i % 3 == 1 then 0.001 else 1.0e-6)
    s := lcg s
    let near : Float := ((s >>> 11) % 2000001 : Nat).toFloat * 1.0e-6 - 1.0
    let eps : Float := near * (if (s >>> 3) % 4 == 0 then 1.0e-12 else if (s >>> 3) % 4 == 1 then 1.0e-6 else 1.0)
    let a := (k.round) * hp + eps
    s := lcg s
    let w : Float := ((s >>> 13) % 1000001 : Nat).toFloat * 1.0e-6 *
      (if (s >>> 5) % 3 == 0 then 1.0e-9 else if (s >>> 5) % 3 == 1 then 1.0 else 10.0)
    let X : Interval64 := ⟨a, a + w⟩
    for f in [IExpr.sin (.var 0), .cos (.var 0), .exp (.var 0), .log (.var 0), .atan (.var 0),
              .tanh (.var 0), .abs (.var 0), .inv (.var 0)] do
      unless endpointAgree f X do bad := bad + 1
  -- special values
  for X in [(⟨0, 0⟩ : Interval64), ⟨-0.0, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨1e-320, 1e-300⟩, ⟨-Float.inf, 0⟩,
            ⟨0, Float.inf⟩, ⟨-Float.inf, Float.inf⟩, ⟨1, Float.inf⟩, ⟨Float.inf, Float.inf⟩,
            ⟨2, 1⟩, ⟨-2, -1⟩, ⟨1e300, 1e308⟩, ⟨-710, 710⟩, ⟨1048575, 1048577⟩, ⟨0.0/0.0, 1⟩] do
    for f in [IExpr.sin (.var 0), .cos (.var 0), .exp (.var 0), .log (.var 0), .atan (.var 0),
              .sinh (.var 0), .cosh (.var 0), .tanh (.var 0), .log2 (.var 0), .log10 (.var 0),
              .tan (.var 0), .asin (.var 0), .acos (.var 0), .abs (.var 0), .inv (.var 0),
              .atan2 (.var 0) (.rat 1), .atan2 (.rat (-1)) (.var 0)] do
      unless endpointAgree f X do bad := bad + 1
  if bad > 0 then throw <| .userError s!"elementary endpoints: {bad} disagreements"
  IO.println s!"elementary endpoints: {n} intervals × 8 functions and 16 special intervals × 17 agree bit for bit"

end RealFP.Grid.Tests

open RealFP.Grid.Tests in
#eval do
  mutationTest "Nesbitt (div)" eNES false (3/2 - 1/16) [(-1,1),(-1,1),(-1,1)] 400
  mutationTest "power means (sqrt)" ePM true (1/16) [(-1,1),(-1,1),(-1,1)] 400
  mutationTest "polynomial, box [1/3,7/5]x[-2/7,5/11]" ePoly false (-1/3) [(1/3, 7/5), (-2/7, 5/11)] 400
  -- a larger certificate: the multithreaded path of the C checker
  mutationTest "Nesbitt 1/64 (threaded)" eNES false (3/2 - 1/64) [(-1,1),(-1,1),(-1,1)] 64
  randomTest 3000
  randomTestT 3000
  trigTest 20000
  -- a threaded check with elementary functions: exp (sin (x + y)) ≤ e + 1/32 on [-3,3]^2, with
  -- sin (x + y) written as sin x cos y + cos x sin y
  mutationTest "exp (sin x cos y + cos x sin y) (threaded)"
    (.exp (.add (.mul (.sin (.var 0)) (.cos (.var 1))) (.mul (.cos (.var 0)) (.sin (.var 1))))) true
    (27495 / 10000) [(-3,3),(-3,3)] 64
