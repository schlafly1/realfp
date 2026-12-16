/-
Benchmark: verified singular-value bounds (`svBounds`, `svMinGt`, `svMaxLt`,
`Interval64/LinCount.lean`). `lo < σ_min ≤ σ_max < hi` for every real matrix in the box;
`cond₂ ≤ hi / lo`. Reference values (`svApprox`) are the untrusted Jacobi singular values.
Run (after `lake build Interval64:shared`):
  lake env lean --load-dynlib=.lake/build/lib/libleaninterval64.so \
    --plugin=.lake/build/lib/librealfp__core_Interval64.so scripts/SVBench.lean
-/
import Interval64
open Interval64 Interval64.Lin Interval64.Mat

def hsh (k : Nat) : Int :=
  let m := 4294967296
  let x := (k * 0x9E3779B1 + 0x7F4A7C15) % m
  let x := x ^^^ (x >>> 15); let x := (x * 0x2C1B3C6D) % m
  let x := x ^^^ (x >>> 12); let x := (x * 0x297A2D39) % m
  let x := x ^^^ (x >>> 15)
  (x % 2001 : Nat) - 1000

def rndSym (n : Nat) (r : Float) : IMat :=
  IMat.ofFn n fun i j =>
    let a := Float.ofInt (hsh (if i ≤ j then i * n + j else j * n + i))
    ⟨a - r, a + r⟩

def hilb (n : Nat) : IMat := IMat.ofFn n fun i j => ofRat (1 / ((i + j + 1 : Nat) : Rat))

/-- Nonsymmetric random integer matrix in `[-1000, 1000]`, radius `r`. -/
def rnd (n : Nat) (r : Float) : IMat :=
  IMat.ofFn n fun i j => let a := Float.ofInt (hsh (i * n + j + 7)); ⟨a - r, a + r⟩

def qF (q : Rat) : Float := Float.ofInt q.num / Float.ofNat q.den

def fmt (x : Float) : String :=
  if x.isInf || x.isNaN then "fail" else if x == 0 then "0" else
  let e := Float.floor (Float.log10 x.abs)
  let m := x / Float.pow 10 e
  s!"{(Float.round (m * 10)) / 10}e{e.toInt64}"

def time {α} (f : Unit → α) : IO (α × Float) := do
  let t0 ← IO.monoNanosNow
  let x := f ()
  let t1 ← IO.monoNanosNow
  return (x, (t1 - t0).toFloat / 1e6)

def ms (x : Float) : String := toString ((Float.round (x * 10)) / 10)

def row (name : String) (A : IMat) : IO Unit := do
  let n := A.n
  let sv := svApprox A
  let (b, t) ← time fun _ => svBounds A
  match b with
  | some (lo, hi) =>
    let smin := sv.get! 0
    let smax := sv.get! (n - 1)
    let rlo := if lo == 0 then "fail" else fmt ((smin - qF lo) / smin)
    let cond := if lo == 0 then "fail" else fmt (qF hi / qF lo)
    IO.println s!"| {name} | {n} | {fmt smin} | {rlo} | {fmt smax} | {fmt ((qF hi - smax) / smax)} | {cond} | {ms t} |"
  | none => IO.println s!"| {name} | {n} | - | fail | - | fail | fail | {ms t} |"

def main : IO Unit := do
  IO.println "| matrix | n | σ_min ≈ | rel gap lo | σ_max ≈ | rel gap hi | cond₂ ≤ | ms |"
  IO.println "|---|---|---|---|---|---|---|---|"
  for n in [10, 50, 100] do row "random" (rnd n 0)
  for n in [10, 50] do row "random, radius 1e-9" (rnd n 1e-9)
  for n in [4, 6, 8, 10, 11, 12] do row "Hilbert" (hilb n)

#eval main
