/- Profile / benchmark of the counting, singular-value, nonsymmetric and least-squares checks
   (CPU vs GPU, `lake exe gpucount_bench <what> n ...`). Not part of the library. -/
import Interval64

open Interval64 Interval64.Lin Interval64.Mat

def xorshift (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  s ^^^ (s <<< 17)

def timeMs {α} (f : Unit → α) : IO (α × Float) := do
  let t0 ← IO.monoNanosNow
  let x := f ()
  let t1 ← IO.monoNanosNow
  return (x, (t1 - t0).toFloat / 1e6)

def rnd01 (n : Nat) (seed : UInt64) : Array Float := Id.run do
  let mut s := seed
  let mut v : Array Float := Array.mkEmpty n
  for _ in [0:n] do
    s := xorshift s
    v := v.push ((s >>> 11).toFloat / 9007199254740992.0 * 2 - 1)
  return v

/-- Random symmetric matrix, entries in `[-1, 1]`, radius `r`. -/
def randSym (n : Nat) (seed : UInt64) (r : Float) : IMat := Id.run do
  let u := rnd01 (n * n) seed
  let mut v : Array Float := Array.replicate (n * n) 0
  for i in [0:n] do
    for j in [i:n] do
      let x := u[i * n + j]!
      v := (v.set! (i * n + j) x).set! (j * n + i) x
  return ⟨n, FloatArray.mk (v.map (· - r)), FloatArray.mk (v.map (· + r))⟩

/-- Random nonsymmetric `rows × cols` rectangle (`[-1, 1]`, radius `r`). -/
def randRect (rows cols : Nat) (seed : UInt64) (r : Float) : IRect :=
  let v := rnd01 (rows * cols) seed
  ⟨rows, cols, FloatArray.mk (v.map (· - r)), FloatArray.mk (v.map (· + r))⟩

def randMat (n : Nat) (seed : UInt64) (r : Float) : IMat :=
  let R := randRect n n seed r
  ⟨n, R.lo, R.hi⟩

def fmt (x : Float) : String := toString ((x * 10).round / 10)

def prof (what : String) (n : Nat) : IO Unit := do
  match what with
  | "count" =>
    let A := randSym n 7 1e-12
    let (X, t1) ← timeMs fun _ => eigX A
    let (cd, t2) ← timeMs fun _ => congrData A X
    let (_, t3) ← timeMs fun _ => countAt cd 0 (onesF n)
    let ts := sepPoints n (eigMu A)
    let (ok, t4) ← timeMs fun _ => eigSepCheck A X ts
    IO.println s!"count n={n}: eigX(Jacobi) {fmt t1} ms; congrData(2 mulXP) {fmt t2} ms (M00 {cd.M.lo[0]!}); one countAt {fmt t3} ms; eigSepCheck ({n+1} queries) {fmt t4} ms ({ok})"
  | "sv" =>
    let A := randMat n 11 1e-12
    let (J, t0) ← timeMs fun _ => jwI A
    let (X, t1) ← timeMs fun _ => eigX J
    let (cd, t2) ← timeMs fun _ => congrData J X
    let (_, t3) ← timeMs fun _ => countAt cd 0 (onesF (2 * n))
    let (r, t4) ← timeMs fun _ => svBounds A
    IO.println s!"sv n={n}: jwI {fmt t0} ms (J00 {J.lo[0]!}); eigX(J, Jacobi 2n) {fmt t1} ms; congrData(J) {fmt t2} ms (M00 {cd.M.lo[0]!}); one countAt(2n) {fmt t3} ms; svBounds total {fmt t4} ms ({r.isSome})"
  | "ns" =>
    let A := randMat n 13 1e-12
    let (raw, t1) ← timeMs fun _ => approxEigNsF n A.midF
    let Xr := nsXr n raw
    let Xi := nsXi n raw
    let (B, t2) ← timeMs fun _ => nsB A Xr Xi
    let E := IMat.ofFloats (2 * n) (embX n Xr Xi)
    let (lc, t3) ← timeMs fun _ => mkLinCert E B
    let c : NsCert := ⟨Xr, Xi, lc.R, lc.Xt, lc.D⟩
    let (ok, t4) ← timeMs fun _ => nsCheck A c
    let (_, t5) ← timeMs fun _ => nsDisks A c
    IO.println s!"ns n={n}: approxEigNs {fmt t1} ms; nsB(2 mulXP) {fmt t2} ms ({B.lo[0]!}); mkLinCert(2n, m=n) {fmt t3} ms; nsCheck {fmt t4} ms ({ok}); nsDisks {fmt t5} ms"
  | "lsq" =>
    let A := randRect (2 * n) n 17 1e-12
    let b := randRect (2 * n) 1 19 1e-12
    let (al, t1) ← timeMs fun _ => chooseAlpha A
    let (c, t2) ← timeMs fun _ => lsqCert al A (lsRhs A.rows A.cols b)
    let (ok, t3) ← timeMs fun _ => lsqCheck al A b c.R c.Xt c.D
    let (g, t4) ← timeMs fun _ => gramI A
    let (ok2, t5) ← timeMs fun _ => sigMinGt A (1/10)
    IO.println s!"lsq {2*n}x{n}: chooseAlpha {fmt t1} ms ({al}); lsqCert(aug {3*n}) {fmt t2} ms; lsqCheck {fmt t3} ms ({ok}); gramI {fmt t4} ms ({g.lo[0]!}); sigMinGt {fmt t5} ms ({ok2})"
  | _ => IO.println s!"unknown {what}"

/-- End-to-end CPU-path vs GPU-path timing with result equality (`e2e<what> n`). The CPU path runs
    its C kernels with `IV64_THREADS` threads; `REALFP_NO_GPU=1` runs the GPU-path code on the C
    fallback kernels. `SKIP_CPU=1`: time the GPU path only. -/
def e2e (what : String) (n : Nat) : IO Unit := do
  let skip := (← IO.getEnv "SKIP_CPU").isSome
  let cmp {α : Type} (name : String) (eq : α → α → Bool) (c g : Unit → α) : IO Unit := do
    let (b, tg) ← timeMs g
    if skip then
      IO.println s!"{what} n={n} {name}: gpu-path {fmt tg} ms (cpu skipped)"
    else
      let (a, tc) ← timeMs c
      IO.println s!"{what} n={n} {name}: cpu {fmt tc} ms, gpu-path {fmt tg} ms, speedup {fmt (tc / tg)}x, same={eq a b}"
  match what with
  | "e2ecount" =>
    let A := randSym n 7 1e-12
    let (X, tx) ← timeMs fun _ => eigX A
    IO.println s!"{what} n={n} eigX(Jacobi, untrusted, shared) {fmt tx} ms"
    let ts := sepPoints n (eigMu A)
    cmp s!"eigSepCheck({n+1} queries)" (· == ·) (fun _ => eigSepCheck A X ts) (fun _ => eigSepCheckGpu A X ts)
    let qs : List CountQ := [((1 : Rat) / 3, onesF n, n / 2)]
    cmp "countsOK(1 query)" (· == ·) (fun _ => countsOK A X qs) (fun _ => countsOKGpu A X qs)
  | "e2ebnds" =>
    let A := randSym n 7 1e-12
    cmp "eigBnds" (· == ·) (fun _ => eigBnds A) (fun _ => eigBndsGpu A)
  | "e2esv" =>
    let A := randMat n 11 1e-12
    cmp "svBounds" (· == ·) (fun _ => svBounds A) (fun _ => svBoundsGpu A)
    cmp "svMinGt" (· == ·) (fun _ => svMinGt A (1/1000000)) (fun _ => svMinGtGpu A (1/1000000))
  | "e2ens" =>
    let A := randMat n 13 1e-12
    let (c, tc) ← timeMs fun _ => mkNsCert A
    IO.println s!"{what} n={n} mkNsCert(untrusted, shared) {fmt tc} ms"
    cmp "nsCheck" (· == ·) (fun _ => nsCheck A c) (fun _ => nsCheckGpu A c)
    cmp "nsOK(incl. certificate)" (· == ·) (fun _ => nsOK A) (fun _ => nsOKGpu A)
  | "e2elsq" =>
    let A := randRect (2 * n) n 17 1e-12
    let b := randRect (2 * n) 1 19 1e-12
    -- lsqSolve: the untrusted certificate (`approxInv` of size 3n) dominates; small n only
    if n ≤ 400 then
      cmp s!"lsqSolve({2*n}x{n}).ok" (· == ·) (fun _ => (lsqSolve A b).ok) (fun _ => (lsqSolveGpu A b).ok)
    let sameM (G1 G2 : IMat) : Bool := G1.lo.size == G2.lo.size &&
      (List.range G1.lo.size).all fun k =>
        (G1.lo[k]!).toBits == (G2.lo[k]!).toBits && (G1.hi[k]!).toBits == (G2.hi[k]!).toBits
    cmp s!"gramI({2*n}x{n})" sameM (fun _ => gramI A) (fun _ => gramIGpu A)
    cmp "sigMinGt" (· == ·) (fun _ => sigMinGt A (1/10)) (fun _ => sigMinGtGpu A (1/10))
  | _ => IO.println s!"unknown {what}"

def main (args : List String) : IO Unit := do
  match args with
  | what :: ns =>
    for n in ns do
      if what.startsWith "e2e" then e2e what n.toNat! else prof what n.toNat!
  | [] => IO.println "usage: gpucount_bench count|sv|ns|lsq|e2ecount|e2ebnds|e2esv|e2ens|e2elsq n ..."
