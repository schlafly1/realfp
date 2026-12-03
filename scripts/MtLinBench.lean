/- End-to-end timing of the trusted linear-algebra checks from Lean, to compare thread counts
   (`c/iv64_threads.h`): run once with `IV64_THREADS=1` and once without, and compare.
   `lake exe mtlin_bench [n ...]`. Each line ends with a hash of the check's output floats
   (bit patterns), which must be the same for every thread count. Not part of the library. -/
import Interval64

open Interval64 Interval64.Lin

def xorshift (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  s ^^^ (s <<< 17)

def timeMs {α} (f : Unit → α) : IO (α × Float) := do
  let t0 ← IO.monoNanosNow
  let x := f ()
  let t1 ← IO.monoNanosNow
  return (x, (t1 - t0).toFloat / 1e6)

/-- Random symmetric, diagonally shifted matrix with entries in `[-1, 1]`, radius `r`. -/
def randSym (n : Nat) (seed : UInt64) (r : Float) : IMat := Id.run do
  let mut s := seed
  let mut v : Array Float := Array.replicate (n * n) 0
  for i in [0:n] do
    for j in [i:n] do
      s := xorshift s
      let x := (s >>> 11).toFloat / 9007199254740992.0 * 2 - 1
      let x := if i == j then x + Float.sqrt n.toFloat else x
      v := (v.set! (i * n + j) x).set! (j * n + i) x
  return ⟨n, FloatArray.mk (v.map (· - r)), FloatArray.mk (v.map (· + r))⟩

/-- FNV-1a over the bit patterns. -/
def hashFA (a : FloatArray) : UInt64 := Id.run do
  let mut h : UInt64 := 1469598103934665603
  for x in a.data do
    h := (h ^^^ x.toBits) * 1099511628211
  return h

def fmt (x : Float) : String := toString ((x * 10).round / 10)

def main (args : List String) : IO Unit := do
  let thr := (← IO.getEnv "IV64_THREADS").getD "default"
  IO.println s!"IV64_THREADS={thr}"
  let ns := if args.isEmpty then [100, 200, 500] else args.map String.toNat!
  for n in ns do
    let A := randSym n 0x9E3779B9 1e-12
    let one : IRect := ⟨n, 1, FloatArray.mk (Array.replicate n 1), FloatArray.mk (Array.replicate n 1)⟩
    let eye := IRect.eye n
    let (c1, tc1) ← timeMs fun _ => mkLinCert A one
    let (o1, tk1) ← timeMs fun _ => linOut A one c1.R c1.Xt c1.D
    let (c2, tc2) ← timeMs fun _ => mkLinCert A eye
    let (o2, tk2) ← timeMs fun _ => linOut A eye c2.R c2.Xt c2.D
    let (o3, tk3) ← timeMs fun _ => mulXPOut A c2.R
    let (d, td) ← timeMs fun _ => mkDetCert A
    let (o4, tk4) ← timeMs fun _ => detRho A (permArr n d.sw) d.XL d.XU
    let (x, tx) ← timeMs fun _ => Mat.approxX A
    let (o5, tk5) ← timeMs fun _ => Mat.pdMargins A x
    IO.println s!"n={n} solve m=1: cert {fmt tc1} ms, check {fmt tk1} ms [{hashFA o1}]"
    IO.println s!"n={n} inverse m=n: cert {fmt tc2} ms, check {fmt tk2} ms [{hashFA o2}]"
    IO.println s!"n={n} mulXP: {fmt tk3} ms [{hashFA o3}]"
    IO.println s!"n={n} det: cert {fmt td} ms, detRho {fmt tk4} ms [{hashFA o4}]"
    IO.println s!"n={n} PD: approxX {fmt tx} ms, pdMargins {fmt tk5} ms [{hashFA o5}]"
