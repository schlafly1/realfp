/- Temporary smoke test for linCheck128 / eigCheck128. Not part of the library. -/
import Interval64.LinSolve128
import Interval64.LinEig128

open Interval64 Interval64.Lin Interval128

def sameBitsOrNaN (a b : Float) : Bool :=
  a.toBits == b.toBits || (a.isNaN && b.isNaN)

def xorshift (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  s ^^^ (s <<< 17)

def randFloat (s : UInt64) (special : Bool) : Float :=
  if special && s % 17 == 0 then
    if s % 3 == 0 then Float.nan else if s % 3 == 1 then Float.inf else -Float.inf
  else
    let k : Int := ((s % 20001).toNat : Int) - 10000
    Float.ofInt k / 17.0

def sci (x : Float) : String :=
  if x.isNaN then "nan" else if x.isInf then (if x < 0 then "-inf" else "inf")
  else if x == 0 then "0"
  else
    let ax := if x < 0 then -x else x
    let e := ax.log10.floor
    let m := ax / (10.0 ^ e)
    let s := if x < 0 then "-" else ""
    s ++ toString m ++ "e" ++ toString e

def timeMs {α} (f : Unit → α) : IO (α × Float) := do
  let t0 ← IO.monoNanosNow
  let x := f ()
  let t1 ← IO.monoNanosNow
  return (x, (t1 - t0).toFloat / 1e6)

def hilb64 (n : Nat) : IMat := IMat.ofFn n fun i j => ofRat (1 / (i + j + 1 : Rat))
def hilb128 (n : Nat) : IMat128 := ratMat128 n fun i j => 1 / (i + j + 1 : Rat)

def main : IO Unit := do
  -- 1. linOut128C vs linSpec128, including specials.
  let mut s : UInt64 := 0x1234ABCD
  let mut nCases := 0
  let mut bad := 0
  for n in [0, 1, 2, 3, 5] do
    for m in [1, 2] do
      for rep in [0:3] do
        let special := rep % 2 == 1
        let mut lh : Array Float := #[]
        let mut ll : Array Float := #[]
        let mut uh : Array Float := #[]
        let mut ul : Array Float := #[]
        for _ in [0:n*n] do
          s := xorshift s; let a := randFloat s special
          s := xorshift s; let b := randFloat s special
          lh := lh.push (min a b); uh := uh.push (max a b)
          s := xorshift s; ll := ll.push (randFloat s special / 4096)
          s := xorshift s; ul := ul.push (randFloat s special / 4096)
        let A : IMat128 := ⟨n, ⟨lh⟩, ⟨ll⟩, ⟨uh⟩, ⟨ul⟩⟩
        let mut blh : Array Float := #[]
        let mut bll : Array Float := #[]
        let mut buh : Array Float := #[]
        let mut bul : Array Float := #[]
        for _ in [0:n*m] do
          s := xorshift s; let a := randFloat s special
          s := xorshift s; let b := randFloat s special
          blh := blh.push (min a b); buh := buh.push (max a b)
          s := xorshift s; bll := bll.push (randFloat s special / 4096)
          s := xorshift s; bul := bul.push (randFloat s special / 4096)
        let B : IRect128 := ⟨n, m, ⟨blh⟩, ⟨bll⟩, ⟨buh⟩, ⟨bul⟩⟩
        let rnd := fun (s0 : UInt64) (len : Nat) => Id.run do
          let mut s1 := s0
          let mut h : Array Float := #[]
          let mut l : Array Float := #[]
          for _ in [0:len] do
            s1 := xorshift s1; h := h.push (randFloat s1 special)
            s1 := xorshift s1; l := l.push (randFloat s1 special / 4096)
          return (s1, FloatArray.mk h, FloatArray.mk l)
        let (s1, Rhi, Rlo) := rnd s (n*n)
        let (s2, Xthi, Xtlo) := rnd s1 (n*m)
        let (s3, D) := Id.run do
          let mut s1 := s2
          let mut v : Array Float := #[]
          for _ in [0:m] do
            s1 := xorshift s1; v := v.push (randFloat s1 special)
          return (s1, FloatArray.mk v)
        s := s3
        let R : DDRect := ⟨n, n, Rhi, Rlo⟩
        let Xt : DDRect := ⟨n, m, Xthi, Xtlo⟩
        let x := linOut128C A B R Xt D
        let y := linSpec128 A B R Xt D
        nCases := nCases + 1
        if x.size != y.size then bad := bad + 1
        else for k in [0:x.size] do
          if !sameBitsOrNaN x[k]! y[k]! then bad := bad + 1
  IO.println s!"linOut128C vs linSpec128: {nCases} cases, {bad} mismatches"

  -- 2. mulXPOut128C vs mulXPSpec128
  let mut nM := 0
  let mut badM := 0
  s := 0xBEEF
  for n in [0, 1, 2, 3, 5] do
    for _ in [0:3] do
      let mut lh : Array Float := #[]
      let mut ll : Array Float := #[]
      let mut uh : Array Float := #[]
      let mut ul : Array Float := #[]
      let mut xh : Array Float := #[]
      let mut xl : Array Float := #[]
      for _ in [0:n*n] do
        s := xorshift s; let a := randFloat s false
        s := xorshift s; let b := randFloat s false
        lh := lh.push (min a b); uh := uh.push (max a b)
        s := xorshift s; ll := ll.push (randFloat s false / 4096)
        s := xorshift s; ul := ul.push (randFloat s false / 4096)
        s := xorshift s; xh := xh.push (randFloat s false)
        s := xorshift s; xl := xl.push (randFloat s false / 4096)
      let A : IMat128 := ⟨n, ⟨lh⟩, ⟨ll⟩, ⟨uh⟩, ⟨ul⟩⟩
      let X : DDRect := ⟨n, n, ⟨xh⟩, ⟨xl⟩⟩
      let u := mulXPOut128C A X
      let v := mulXPSpec128 A X
      nM := nM + 1
      if u.size != v.size then badM := badM + 1
      else for k in [0:u.size] do
        if !sameBitsOrNaN u[k]! v[k]! then badM := badM + 1
  IO.println s!"mulXPOut128C vs mulXPSpec128: {nM} cases, {badM} mismatches"

  -- 3. Hilbert solve: binary64 vs 128
  IO.println "Hilbert solveCheck / solveCheck128:"
  for n in [1:21] do
    let ok64 := solveCheck (hilb64 n) (IRect.eye n)
    let ok128 := solveCheck128 (hilb128 n) (IRect128.eye n)
    let c := mkLinCert128 (hilb128 n) (IRect128.eye n)
    let out := linOut128 (hilb128 n) (IRect128.eye n) c.R c.Xt c.D
    let alpha := (List.range n).foldl (fun s i => max s (fget out (3 * (n * n) + i))) 0
    let w : Option Float :=
      if ok128 then
        let E := solveEncl128 (hilb128 n) (IRect128.eye n)
        some <| (List.range (n*n)).foldl (fun s i => max s (E[i]!.hi - E[i]!.lo)) 0
      else none
    IO.println s!"  n={n}  lin64={ok64}  lin128={ok128}  alpha={sci alpha}  wmax={w.map sci}"

  -- 4. Hilbert PD
  IO.println "Hilbert eigIsPD / eigIsPD128:"
  for n in [1:21] do
    let ok64 := eigIsPD (hilb64 n)
    let ok128 := eigIsPD128 (hilb128 n)
    let okE := eigOK128 (hilb128 n)
    let w : Option (Float × Float × Float) :=
      if okE then
        let g := eigI128 (hilb128 n)
        let mw := (List.range n).foldl (fun s i =>
          let e := g.getD i ⟨0,0⟩
          max s (e.hi - e.lo)) 0
        some (mw, lamMinLo g, lamMaxHi g)
      else none
    match w with
      | none => IO.println s!"  n={n}  pd64={ok64}  pd128={ok128}  eigOK128={okE}"
      | some (mw, lmn, lmx) =>
        IO.println s!"  n={n}  pd64={ok64}  pd128={ok128}  eigOK128={okE}  wmax={sci mw}  lmin={sci lmn}  lmax={sci lmx}"

  -- 5. Timings and the first failing Hilbert size past 20.
  IO.println "Times (ms), binary64 vs Interval128:"
  for n in [11, 12, 16, 20] do
    let (ok64s, t64s) ← timeMs fun _ => solveCheck (hilb64 n) (IRect.eye n)
    let (ok128s, t128s) ← timeMs fun _ => solveCheck128 (hilb128 n) (IRect128.eye n)
    let (ok64e, t64e) ← timeMs fun _ => eigIsPD (hilb64 n)
    let (ok128e, t128e) ← timeMs fun _ => eigIsPD128 (hilb128 n)
    IO.println s!"  n={n}  solve64={ok64s} {sci t64s}ms  solve128={ok128s} {sci t128s}ms  pd64={ok64e} {sci t64e}ms  pd128={ok128e} {sci t128e}ms"
  IO.println "Hilbert past n=20 (first failure of solveCheck128 / eigIsPD128):"
  for n in [21:26] do
    let (okS, tS) ← timeMs fun _ => solveCheck128 (hilb128 n) (IRect128.eye n)
    let (okE, tE) ← timeMs fun _ => eigIsPD128 (hilb128 n)
    IO.println s!"  n={n}  lin128={okS} {sci tS}ms  pd128={okE} {sci tE}ms"
