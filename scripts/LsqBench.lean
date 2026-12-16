/-
Benchmark: verified least squares (`lsqSolve`, Rump's augmented system + `linCheck`) vs the
naive interval normal equations (`gramI` of `[A | b]`, then interval Gaussian elimination).
Run (after `lake build Interval64:shared Interval128:shared`):
  lake env lean --load-dynlib=.lake/build/lib/libleaninterval64.so \
    --plugin=.lake/build/lib/librealfp__core_Interval64.so \
    --plugin=.lake/build/lib/librealfp__core_Interval128.so --run scripts/LsqBench.lean
-/
import Interval64
import Interval64.LinLsq128
open Interval64 Interval64.Lin

def hsh (k : Nat) : Int :=
  let m := 4294967296
  let x := (k * 0x9E3779B1 + 0x7F4A7C15) % m
  let x := x ^^^ (x >>> 15); let x := (x * 0x2C1B3C6D) % m
  let x := x ^^^ (x >>> 12); let x := (x * 0x297A2D39) % m
  let x := x ^^^ (x >>> 15)
  (x % 2001 : Nat) - 1000

def time {α} (f : Unit → α) : IO (α × Float) := do
  let t0 ← IO.monoNanosNow
  let x := f ()
  let t1 ← IO.monoNanosNow
  return (x, (t1 - t0).toFloat / 1e6)

def fmt (x : Float) : String :=
  if x.isInf || x.isNaN then "fail" else if x == 0 then "0" else
  let e := (Float.floor (Float.log10 x))
  let m := x / Float.pow 10 e
  let m2 := Float.round (m * 10) / 10
  s!"{(m2 * 10).toUInt64.toNat / 10}.{(m2 * 10).toUInt64.toNat % 10}e{if e < 0 then "-" else ""}{(e.abs).toUInt64.toNat}"

def ms (x : Float) : String :=
  if x < 10 then s!"{(Float.round (x * 10)).toUInt64.toNat / 10}.{(Float.round (x * 10)).toUInt64.toNat % 10}"
  else s!"{(Float.round x).toUInt64.toNat}"

def maxRel (xs : Array Interval64) : Float :=
  xs.foldl (fun s e =>
    let w := e.hi - e.lo
    if w.isNaN then Float.inf else max s (w / max 1e-300 ((e.hi + e.lo) / 2).abs)) 0

/-- Naive: interval normal equations via `gramI [A | b]`, then interval Gaussian elimination. -/
def naive (A b : IRect) : Array Interval64 :=
  let n := A.cols
  let Ab := IRect.ofFn A.rows (n + 1) fun i j => if j < n then A.get i j else b.get i 0
  let G := gramI Ab
  let N : IMat := IMat.ofFn n fun i j => G.get i j
  let rhs : IRect := IRect.ofFn n 1 fun i _ => G.get i n
  let g := igeSolve N rhs
  (Array.range n).map fun k => ⟨fget g (2 * k), fget g (2 * k + 1)⟩

def row (name : String) (A b : IRect) (A2 : IRect128 := IRect128.ofIRect A) (b2 : IRect128 := IRect128.ofIRect b) : IO Unit := do
  let (r, t) ← time fun _ => lsqSolve A b
  let w := if r.ok then maxRel r.x else Float.inf
  -- the 128-bit path is only run on small systems (m + n ≤ 150)
  let small := A.rows + A.cols ≤ 150
  let (r2, t2) ← time fun _ =>
    if small then lsqSolve128 A2 b2 else ⟨false, 0, #[], #[]⟩
  let w2 := if r2.ok then maxRel r2.x else Float.inf
  let (g, tg) ← time fun _ => naive A b
  let wg := maxRel g
  IO.println s!"| {name} | {A.rows}×{A.cols} | {r.ok} | {ms t} | {fmt w} | {if small then toString r2.ok else "-"} | {if small then ms t2 else "-"} | {if small then fmt w2 else "-"} | {ms tg} | {fmt wg} |"

def rndA (m n : Nat) (rad : Float) : IRect :=
  IRect.ofFn m n fun i j =>
    let v := Float.ofInt (hsh (i * n + j))
    ⟨v - rad * v.abs, v + rad * v.abs⟩

def rndB (m : Nat) : IRect := IRect.ofFn m 1 fun i _ => let v := Float.ofInt (hsh (100000 + i)); ⟨v, v⟩

def main : IO Unit := do
  IO.println "| matrix | size | verified | ms | max rel width | 128 ok | 128 ms | 128 width | naive ms | naive width |"
  IO.println "|---|---|---|---|---|---|---|---|---|---|"
  for (m, n) in [(20, 5), (100, 20), (200, 50), (400, 100)] do
    row "random int" (rndA m n 0) (rndB m)
  for (m, n) in [(20, 5), (100, 20), (200, 50)] do
    row "random, radius 1e-9" (rndA m n 1e-9) (rndB m)
  for n in [6, 8, 10, 12, 14] do
    let m := 60
    -- Vandermonde on [0, 1]: nodes i/(m-1)
    let A := ratRect m n fun i j => ((i : Rat) / (m - 1 : Nat)) ^ j
    let b := ratRect m 1 fun i _ => (1 : Rat) / (1 + (i : Rat))
    row s!"Vandermonde deg {n - 1}" A b (ratRect128 m n fun i j => ((i : Rat) / (m - 1 : Nat)) ^ j)
      (ratRect128 m 1 fun i _ => (1 : Rat) / (1 + (i : Rat)))
  for n in [6, 8, 10, 12, 14] do
    let m := 30
    let A := ratRect m n fun i j => (1 : Rat) / (i + j + 1 : Nat)
    row "Hilbert-like" A (ratRect m 1 fun _ _ => 1) (ratRect128 m n fun i j => (1 : Rat) / (i + j + 1 : Nat))
      (ratRect128 m 1 fun _ _ => 1)

