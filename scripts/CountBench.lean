/-
Benchmark: verified eigenvalue counting (`Interval64.Lin`, `Interval64/LinCount.lean`):
tight two-sided bounds (`eigBnds`), separation (`eigSeparated`), eigenvector bounds
(`mkEigVec` / `eigVecCertOK`) against the Gershgorin enclosures of `eigCheck` (`eigI`).
Run (after `lake build Interval64:shared`):
  lake env lean --load-dynlib=.lake/build/lib/libleaninterval64.so \
    --plugin=.lake/build/lib/librealfp__core_Interval64.so scripts/CountBench.lean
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

/-- `Q D Q` with the Householder `Q = I - (2/n) 1 1ᵀ` and `D = diag(1, 1+ε, 1+2ε, 4, 5, …)`:
    a dense rational matrix with a cluster of three eigenvalues near `1` (gaps `ε`). -/
def clus (n : Nat) (eps : Rat) : IMat :=
  let d : Nat → Rat := fun k => if k < 3 then 1 + eps * k else (k + 1 : Nat)
  let q : Nat → Nat → Rat := fun i j => (if i = j then 1 else 0) - 2 / n
  IMat.ofFn n fun i j => ofRat ((List.range n).foldl (fun s k => s + q i k * d k * q k j) 0)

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

def maxWG (gs : Array Interval64) : Float :=
  gs.foldl (fun s e => let w := e.hi - e.lo; if w.isNaN then Float.inf else max s w) 0

def row (name : String) (A : IMat) (vec : Bool) : IO Unit := do
  let (gok, tg) ← time fun _ => eigOK A
  let g := eigI A
  let (b, tb) ← time fun _ => eigBnds A
  let (sep, ts) ← time fun _ => eigSeparated A
  let tw := match b with
    | some bs => bs.foldl (fun s (lo, hi) => max s (qF (hi - lo))) 0
    | none => Float.inf
  let ev ← if vec && sep then do
      let X := eigX A
      let (r, tv) ← time fun _ => (List.range A.n).foldl (fun s k =>
        let c := mkEigVec A k
        if eigVecCertOK A X c then max s (qF c.e) else Float.inf) 0
      pure s!"{fmt r} ({ms tv} ms)"
    else pure "-"
  IO.println s!"| {name} | {A.n} | {gok} | {fmt (maxWG g)} | {ms tg} | {b.isSome} | {fmt tw} | {ms tb} | {sep} | {ms ts} | {ev} |"

def pdRow (n : Nat) : IO Unit := do
  let A := hilb n
  let (a, ta) ← time fun _ => eigIsPD A
  let (b, tb) ← time fun _ => eigCountPD A
  let (c, tc) ← time fun _ => Mat.isPD A
  IO.println s!"| Hilbert | {n} | {a} ({ms ta}) | {b} ({ms tb}) | {c} ({ms tc}) |"

def main : IO Unit := do
  IO.println "| matrix | n | eigOK | Gershgorin max width | ms | eigBnds | tight max width | ms | separated | ms | eigenvector max e (ms) |"
  IO.println "|---|---|---|---|---|---|---|---|---|---|---|"
  for n in [10, 50, 100, 200] do row "random sym" (rndSym n 0) (n ≤ 100)
  for n in [10, 50, 100] do row "random, radius 1e-9" (rndSym n 1e-9) (n ≤ 50)
  for n in [4, 8, 11, 12] do row "Hilbert" (hilb n) true
  for (nm, e) in [("1e-6", (1 : Rat) / (10 : Rat)^6), ("1e-10", 1 / (10 : Rat)^10), ("1e-13", 1 / (10 : Rat)^13),
      ("1e-17", 1 / (10 : Rat)^17)] do
    row s!"cluster gap {nm}" (clus 10 e) false
  IO.println ""
  IO.println "| cluster gap | separated | 3 eigenvalues in (1/2, 2) | ms |"
  IO.println "|---|---|---|---|"
  for (nm, e) in [("1e-6", (1 : Rat) / (10 : Rat)^6), ("1e-10", 1 / (10 : Rat)^10), ("1e-13", 1 / (10 : Rat)^13),
      ("1e-17", 1 / (10 : Rat)^17), ("0", 0)] do
    let A := clus 10 e
    let (c, tc) ← time fun _ => eigCountIn A (1/2) 2 3
    IO.println s!"| {nm} | {eigSeparated A} | {c} | {ms tc} |"
  IO.println ""
  IO.println "| matrix | n | eigIsPD (ms) | eigCountPD (ms) | Mat.isPD (ms) |"
  IO.println "|---|---|---|---|---|"
  for n in [8, 10, 11, 12, 13] do pdRow n

#eval main
