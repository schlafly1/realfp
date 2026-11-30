import RealFPGridNative

/-! Search tool vs checker on random elementary-function problems (not part of any build):
every certificate the tool (`grid/build/realfp-grid`, engine `$RFG_ENGINE`, default cpu) finds must
pass the C checker and its Lean specification. Run from `RealFPMathlib/`:
`RFG_ENGINE=gpu64 lake lean ../grid/tests/ToolTest.lean`. With `RFG_TAYLOR=1` the problems are
format 2 (`problemTextT`, centred-form leaves) and the certificates are checked by `checkGridT`
(C) and `checkGridTSpec`; with `RFG_TAYLOR=2`, format 3 (`problemTextQ`, second-order leaves),
`checkGridQ` and `checkGridQSpec`. -/

open Interval64 Interval64.KF RealFP.Grid

namespace RealFP.Grid.ToolTest

def env (bs : List (Rat × Rat)) : List Interval64 := (boxes bs).map toIC

def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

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


def run (n : Nat) : IO Unit := do
  let tool := (← IO.getEnv "REALFP_GRID").getD "../grid/build/realfp-grid"
  let eng := (← IO.getEnv "RFG_ENGINE").getD "cpu"
  let tayS := (← IO.getEnv "RFG_TAYLOR")
  let tay := tayS.isSome
  let q2 := tayS == some "2"
  let mut s := 123456789
  let mut found := 0
  let mut tried := 0
  let mut bad := 0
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
      let sc : Rat := if (s >>> 10) % 4 == 0 then 1 / 10 else if (s >>> 10) % 4 == 1 then 1 / 128 else 1 / 37
      bs := bs ++ [((a : Rat) * sc, ((a + w : Int) : Rat) * sc)]
    let fe := compile e
    let E := env bs
    let R := evalFE E fe
    if !(R.lo.isFinite && R.hi.isFinite) || R.lo == R.hi then continue
    s := lcg s
    let upper := (s >>> 30) % 2 == 0
    -- sampled range (point intervals on a 9^d grid), then a margin of 2-20% of the sampled width
    let mut lo := R.hi
    let mut hi := R.lo
    for k in [0:9 ^ d] do
      let pt := (List.range d).map fun i =>
        let X := E.getD i zeroI
        let x := X.lo + (X.hi - X.lo) * ((k / 9 ^ i) % 9).toFloat / 8
        (⟨x, x⟩ : Interval64)
      let P := evalFE pt fe
      if P.lo.isFinite && P.hi.isFinite then
        if P.lo < lo then lo := P.lo
        if P.hi > hi then hi := P.hi
    if !(lo ≤ hi) then continue
    let t := 0.02 + 0.18 * ((s >>> 35) % 1000).toFloat / 1000
    let cf := if upper then hi + t * (hi - lo) else lo - t * (hi - lo)
    let cb := cf.toBits.toNat
    let some prob := if q2 then problemTextQ e upper cb E else if tay then problemTextT e upper cb E
      else problemText fe upper cb E | continue
    tried := tried + 1
    let pp := s!"/tmp/rfg-tooltest.problem"
    let cp := s!"/tmp/rfg-tooltest.cert"
    IO.FS.writeFile pp prob
    let out ← IO.Process.output { cmd := tool, args := #["prove", pp, "-o", cp, "--engine", eng,
      "--depth", "36", "--max-boxes", "300000", "--cap", "1000000"] }
    if out.exitCode != 0 then continue
    let txt ← IO.FS.readFile cp
    let some hex := (txt.splitOn "\n").find? (fun l => !l.isEmpty && !l.startsWith "#") | continue
    found := found + 1
    let ok := if q2 then checkGridQ e upper cb d 0 hex E && checkGridQSpec e upper cb d 0 hex E
      else if tay then checkGridT e upper cb d 0 hex E && checkGridTSpec e upper cb d 0 hex E
      else checkGrid fe upper cb d 0 hex E && checkGridSpec fe upper cb d 0 hex E
    unless ok do
      bad := bad + 1
      IO.println s!"REJECTED: {repr e} on {bs}, upper {upper}, c {cf}"
  IO.println s!"tool ({eng}{if q2 then ", taylor 2" else if tay then ", taylor" else ""}) vs checker: {tried} problems, {found} certificates found, {bad} rejected"
  if bad > 0 then throw <| .userError "tool certificates rejected by the checker"

end RealFP.Grid.ToolTest

#eval show IO Unit from do
  let n := ((← IO.getEnv "RFG_N").bind String.toNat?).getD 400
  RealFP.Grid.ToolTest.run n
