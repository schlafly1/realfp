/-
Benchmark: verified eigenvalue enclosures (`Interval64.Lin.eigCheck`) vs naive
Gershgorin disks of A itself (`naiveGersh`).
Run (after `lake build Interval64:shared`):
  lake env lean --load-dynlib=.lake/build/lib/libleaninterval64.so \
    --plugin=.lake/build/lib/librealfp__core_Interval64.so scripts/EigBench.lean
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

/-- Random symmetric `n × n` point matrix (integers in [-1000, 1000]), or with
    absolute radius `r` on every entry (then symmetrised by using `min(i,j)` keys). -/
def rndSym (n : Nat) (r : Float) : IMat :=
  IMat.ofFn n fun i j =>
    let a := Float.ofInt (hsh (if i ≤ j then i * n + j else j * n + i))
    ⟨a - r, a + r⟩

def maxWidth (gs : Array Interval64) : Float :=
  (List.range gs.size).foldl (fun s i =>
    let e := gs.getD i ⟨0, 0⟩
    let w := e.hi - e.lo
    if w.isNaN then Float.inf else max s w) 0

def time {α} (f : Unit → α) : IO (α × Float) := do
  let t0 ← IO.monoNanosNow
  let x := f ()
  let t1 ← IO.monoNanosNow
  return (x, (t1 - t0).toFloat / 1e6)

def fmt (x : Float) : String :=
  if x.isInf || x.isNaN then "fail" else if x == 0 then "0" else
  let e := Float.floor (Float.log10 x.abs)
  let m := x / Float.pow 10 e
  let m2 := Float.round (m * 10) / 10
  s!"{(m2 * 10).toUInt64.toNat / 10}.{(m2 * 10).toUInt64.toNat % 10}e{if e < 0 then "-" else ""}{(e.abs).toUInt64.toNat}"

def ms (x : Float) : String :=
  if x < 10 then s!"{(Float.round (x * 10)).toUInt64.toNat / 10}.{(Float.round (x * 10)).toUInt64.toNat % 10}"
  else s!"{(Float.round x).toUInt64.toNat}"

def row (name : String) (A : IMat) : IO Unit := do
  let n := A.n
  let (c, tc) ← time fun _ => mkEigCert A
  let (ok, tv) ← time fun _ => eigCheck A c
  let gs := eigEncl A c
  let w := if ok then maxWidth gs else Float.inf
  let (ng, tg) ← time fun _ => naiveGersh A
  let wn := maxWidth ng
  IO.println s!"| {name} | {n} | {ok} | {ms tc} | {ms tv} | {fmt w} | {eigDisjoint gs} | {eigPos gs} | {ms tg} | {fmt wn} |"

def main : IO Unit := do
  IO.println "| matrix | n | verified | cert ms | check ms | max width | disjoint | PD | naive ms | naive max width |"
  IO.println "|---|---|---|---|---|---|---|---|---|---|"
  for n in [10, 50, 100, 200] do
    row "random sym" (rndSym n 0)
  for n in [10, 50, 100] do
    row "random, radius 1e-9" (rndSym n 1e-9)
  for n in [4, 6, 8, 10, 11, 12, 16, 20] do
    let A := IMat.ofFn n fun i j => ofRat (1 / (i + j + 1 : Rat))
    row "Hilbert" A
  -- clustered: three equal evs at 1 and one at 10, plus a tiny off-diagonal
  let Cl := IMat.ofFn 4 fun i j =>
    if i == j then ofRat (if i == 3 then 10 else 1)
    else ofRat (1 / 1000000000000)
  row "cluster 1,1,1,10" Cl

#eval main
