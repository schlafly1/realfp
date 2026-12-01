/- End-to-end benchmark of the opt-in GPU path (`Interval64.LinGpu`, `LinGpu128`) against the
   CPU path, from Lean (`lake exe gpulin_lean_bench [n ...]`). Not part of the library.
   Kernel-level numbers for large n: tests/gpulin (docs/LINALG.md, "GPU"). -/
import Interval64.LinGpu128

open Interval64 Interval64.Lin Interval128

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

def fmt (x : Float) : String :=
  let r := (x * 10).round / 10
  toString r

def main (args : List String) : IO Unit := do
  IO.println s!"GPU path: {← gpuStatus}"
  let ns := if args.isEmpty then [100, 200, 500] else args.map String.toNat!
  for n in ns do
    let A := randSym n 0x9E3779B9 1e-12
    let B := IRect.eye n
    -- binary64 solve (inverse): certificate + check
    let (c1, tc1) ← timeMs fun _ => mkLinCert A B
    let (ok1, tk1) ← timeMs fun _ => linCheck A B c1.R c1.Xt c1.D
    let (c2, tc2) ← timeMs fun _ => mkLinCertGpu A B
    let (ok2, tk2) ← timeMs fun _ => linCheckGpu A B c2.R c2.Xt c2.D
    let (ok3, tk3) ← timeMs fun _ => linCheckGpu A B c1.R c1.Xt c1.D
    IO.println s!"n={n} inverse b64: CPU cert {fmt tc1} ms + check {fmt tk1} ms ({ok1}); GPU cert {fmt tc2} ms + check {fmt tk2} ms ({ok2}); GPU check of the CPU cert {fmt tk3} ms ({ok3})"
    -- binary64 eigenvalues (PD)
    let (p1, tp1) ← timeMs fun _ => eigIsPD A
    let (p2, tp2) ← timeMs fun _ => eigIsPDGpu A
    IO.println s!"n={n} eigIsPD b64: CPU {fmt tp1} ms ({p1}); GPU {fmt tp2} ms ({p2})"
    -- double-double (the CPU version runs the Lean spec, as under native_decide)
    if n ≤ 200 then
      let A2 := IMat128.ofIMat A
      let B2 := IRect128.eye n
      let (q1, tq1) ← timeMs fun _ => solveCheck128 A2 B2
      let (q2, tq2) ← timeMs fun _ => solveCheck128Gpu A2 B2
      IO.println s!"n={n} inverse dd: CPU (Lean spec) {fmt tq1} ms ({q1}); GPU {fmt tq2} ms ({q2})"
      let (e1, te1) ← timeMs fun _ => eigIsPD128 A2
      let (e2, te2) ← timeMs fun _ => eigIsPD128Gpu A2
      IO.println s!"n={n} eigIsPD dd: CPU (Lean spec) {fmt te1} ms ({e1}); GPU {fmt te2} ms ({e2})"
