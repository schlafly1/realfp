/-
Benchmark: verified eigenvalue enclosures for general real matrices (`Interval64.Lin.nsCheck`) vs
naive Gershgorin disks of `A` itself. Run (after `lake build Interval64:shared`):
  lake env lean --load-dynlib=.lake/build/lib/libleaninterval64.so \
    --plugin=.lake/build/lib/librealfp__core_Interval64.so --run scripts/EigNsBench.lean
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

/-- Random `n × n` matrix with entries `hsh / 1000 ∈ [-1, 1]` (shifted on the diagonal by `shift`),
    with absolute radius `r` on every entry. -/
def rndNs (n : Nat) (shift r : Float) : IMat :=
  IMat.ofFn n fun i j =>
    let a := Float.ofInt (hsh (i * n + j)) / 1000 + (if i == j then shift else 0)
    ⟨a - r, a + r⟩

/-- Block diagonal of 2×2 rotations with angles `θ_k = 0.1 + 0.3 k` scaled by `ρ`. -/
def rotBlocks (n : Nat) (rho : Float) : IMat :=
  IMat.ofFn n fun i j =>
    let k := i / 2
    let th := 0.1 + 0.3 * k.toFloat
    let c := rho * Float.cos th; let s := rho * Float.sin th
    let v : Float := if i / 2 == j / 2 && i < n - n % 2 then
      (if i == j then c else if i % 2 == 0 then -s else s) else if i == j then rho else 0
    ⟨v, v⟩

/-- Companion matrix of `Π_{k=1..n} (x + k/s)`: last row of coefficients. -/
def companion (n : Nat) (s : Float) : IMat :=
  let coef : Array Float := Id.run do
    let mut p : Array Float := #[1]   -- p[d] = coefficient of x^d, building Π (x + r_k)
    for k in [1:n+1] do
      let r := k.toFloat / s
      let mut q : Array Float := Array.replicate (p.size + 1) 0
      for d in [0:p.size] do
        q := q.set! (d + 1) (q[d + 1]! + p[d]!)
        q := q.set! d (q[d]! + r * p[d]!)
      p := q
    return p
  IMat.ofFn n fun i j =>
    let v : Float := if i + 1 < n then (if j == i + 1 then 1 else 0) else -(coef[j]!)
    ⟨v, v⟩

/-- Jordan block with eigenvalue `l`. -/
def jordan (n : Nat) (l : Float) : IMat :=
  IMat.ofFn n fun i j => let v : Float := if i == j then l else if j == i + 1 then 1 else 0; ⟨v, v⟩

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

/-- Largest disk radius plus centre-box widths. -/
def maxRad (ds : Array NsDisk) : Float :=
  ds.foldl (fun s d =>
    let w := d.r + (d.re.hi - d.re.lo) + (d.im.hi - d.im.lo)
    if w.isNaN then Float.inf else max s w) 0

/-- Largest Re λ bound, largest |λ| bound. -/
def maxRe (ds : Array NsDisk) : Float := ds.foldl (fun s d => max s (dRe d).hi) (-Float.inf)
def maxMod (ds : Array NsDisk) : Float := ds.foldl (fun s d => max s (dMod d).hi) 0

def naiveRad (A : IMat) : Float := (naiveGersh A).foldl (fun s g => max s ((g.hi - g.lo) / 2)) 0

def row (name : String) (A : IMat) : IO Unit := do
  let n := A.n
  let (c, tc) ← time fun _ => mkNsCert A
  let (ok, tv) ← time fun _ => nsCheck A c
  let ds := nsDisks A c
  let w := if ok then maxRad ds else Float.inf
  let (wn, tg) ← time fun _ => naiveRad A
  IO.println s!"| {name} | {n} | {ok} | {ms tc} | {ms tv} | {fmt w} | {if ok then fmt (maxMod ds) else "-"} | {ms tg} | {fmt wn} |"

def main : IO Unit := do
  IO.println "| matrix | n | verified | cert ms | check ms | max disk radius | max |λ| bound | naive ms | naive max radius |"
  IO.println "|---|---|---|---|---|---|---|---|---|"
  for n in [10, 50, 100, 200] do
    row "random nonsymmetric" (rndNs n 0 0)
  for n in [10, 50, 100] do
    row "random, box radius 1e-9" (rndNs n 0 1e-9)
  for n in [10, 50, 100] do
    row "rotation blocks (ρ=0.9)" (rotBlocks n 0.9)
  for n in [5, 8, 10, 12] do
    row "companion Π(x + k/2)" (companion n 2)
  for n in [5, 10, 15, 20] do
    row "companion Π(x + k) (Wilkinson-like)" (companion n 1)
  for n in [3, 5, 8] do
    row "Jordan block (λ=0.5, defective)" (jordan n 0.5)
  IO.println ""
  for (n, sh) in [(10, -4.0), (50, -9.0), (100, -13.0)] do
    let A := rndNs n sh 0
    let (h, th) ← time fun _ => hurwitzCheck A
    IO.println s!"hurwitz random n={n} shift={sh}: {h} ({ms th} ms)"
  for (n, sh) in [(10, 0.0), (50, 0.0), (100, 0.0)] do
    let A := rndNs n sh 0
    let A := IMat.ofFn n fun i j => let e := A.get i j; let k := 1.0 / (2.0 * (Float.sqrt n.toFloat)); ⟨e.lo * k, e.hi * k⟩
    let (h, th) ← time fun _ => schurCheck A
    IO.println s!"schur random/(2√n) n={n}: {h} ({ms th} ms)"

#eval main
