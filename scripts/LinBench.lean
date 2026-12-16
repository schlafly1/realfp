/-
Benchmark: verified linear systems (`Interval64.Lin`) vs naive interval Gaussian elimination.
Run (after `lake build Interval64:shared`):
  lake env lean --load-dynlib=.lake/build/lib/libleaninterval64.so \
    --plugin=.lake/build/lib/librealfp__core_Interval64.so scripts/LinBench.lean
-/
import Interval64
open Interval64 Interval64.Lin

def hsh (k : Nat) : Int :=
  let m := 4294967296
  let x := (k * 0x9E3779B1 + 0x7F4A7C15) % m
  let x := x ^^^ (x >>> 15); let x := (x * 0x2C1B3C6D) % m
  let x := x ^^^ (x >>> 12); let x := (x * 0x297A2D39) % m
  let x := x ^^^ (x >>> 15)
  (x % 2001 : Nat) - 1000

/-- Random `n × n` point matrix (integers in [-1000, 1000]), or with relative radius `r`. -/
def rnd (n : Nat) (r : Float) : IMat :=
  let a := FloatArray.ofFn (n * n) fun k => Float.ofInt (hsh k)
  ⟨n, FloatArray.ofFn (n * n) (fun k => fget a k - r * (fget a k).abs),
      FloatArray.ofFn (n * n) (fun k => fget a k + r * (fget a k).abs)⟩

def ones (n : Nat) : IRect := ⟨n, 1, FloatArray.ofFn n (fun _ => 1), FloatArray.ofFn n (fun _ => 1)⟩

/-- Max over entries of width / |midpoint| (∞ if any entry is NaN). -/
def maxRelW (lo hi : Nat → Float) (len : Nat) : Float :=
  (List.range len).foldl (fun s k =>
    let w := hi k - lo k
    if w.isNaN then Float.inf else max s (w / max 1e-300 ((hi k + lo k) / 2).abs)) 0

def time {α} (f : Unit → α) : IO (α × Float) := do
  let t0 ← IO.monoNanosNow
  let x := f ()
  let t1 ← IO.monoNanosNow
  return (x, (t1 - t0).toFloat / 1e6)

/-- `x` in short scientific notation (`fail` for ∞). -/
def fmt (x : Float) : String :=
  if x.isInf || x.isNaN then "fail" else if x == 0 then "0" else
  let e := (Float.floor (Float.log10 x))
  let m := x / Float.pow 10 e
  let m2 := Float.round (m * 10) / 10
  s!"{(m2 * 10).toUInt64.toNat / 10}.{(m2 * 10).toUInt64.toNat % 10}e{if e < 0 then "-" else ""}{(e.abs).toUInt64.toNat}"

def ms (x : Float) : String :=
  if x < 10 then s!"{(Float.round (x * 10)).toUInt64.toNat / 10}.{(Float.round (x * 10)).toUInt64.toNat % 10}"
  else s!"{(Float.round x).toUInt64.toNat}"

def row (name : String) (A : IMat) (B : IRect) : IO Unit := do
  let n := A.n
  let (c, tc) ← time fun _ => mkLinCert A B
  let (ok, tv) ← time fun _ => linCheck A B c.R c.Xt c.D
  let out := linOut A B c.R c.Xt c.D
  let w := if ok then maxRelW (fun k => (enclOf B.cols out k 0).lo) (fun k => (enclOf B.cols out k 0).hi) n
    else Float.inf
  let (g, tg) ← time fun _ => igeSolve A B
  let wg := maxRelW (fun k => fget g (2 * k)) (fun k => fget g (2 * k + 1)) n
  let (dc, tdc) ← time fun _ => mkDetCert A
  let (dok, tdv) ← time fun _ => detCheck A dc
  IO.println s!"| {name} | {n} | {ok} | {ms tc} | {ms tv} | {fmt w} | {ms tg} | {fmt wg} | {dok} | {ms (tdc + tdv)} |"

def main : IO Unit := do
  IO.println "| matrix | n | verified | cert ms | check ms | max rel width | IGE ms | IGE max rel width | det ok | det ms |"
  IO.println "|---|---|---|---|---|---|---|---|---|---|"
  for n in [10, 50, 100, 200, 400, 800] do
    row "random int" (rnd n 0) (ones n)
  for n in [10, 50, 100, 200] do
    row "random, radius 1e-9" (rnd n 1e-9) (ones n)
  for n in [4, 6, 8, 10, 11, 12] do
    let A := IMat.ofFn n fun i j => ofRat (1 / (i + j + 1 : Rat))
    row "Hilbert" A (ones n)

#eval main
