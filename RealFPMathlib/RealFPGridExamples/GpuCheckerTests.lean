import RealFPGridNative

/-! Tests of the opt-in GPU check `gpuCheckV` (`rfg_gpu_check_v`: the C walk with the leaves of
GPU-capable atoms evaluated by the CUDA kernel `c/grid_gpu_kernel.cu`) against the Lean
specification `checkGridVSpec`, as `VCheckerTests.lean` does for the CPU checker: certificates from
`searchGridV`, then hex-digit mutants; every comparison must agree (the build fails otherwise).
Atoms use the operations the kernel implements (`atan`, `acos`, `sqrt`, `inv`, `abs`, `pow`, …) and
one CPU-only atom (`exp`) mixed in. Without a GPU (no driver / NVRTC, or `RFG_NO_GPU=1`) the same
function runs the CPU checker, so these tests then check the argument passing and the fallback.
With `RFG_GPU_VERIFY=1` every GPU batch is also compared with the CPU bit for bit. -/

open Interval64 Interval64.KF RealFP.Grid

namespace RealFP.Grid.GpuTests

def envOf (bs : List (Rat × Rat)) : List Interval64 := (boxes bs).map toIC

def runG (name : String) (as : List GAtom) (mono : Bool) (bs : List (Rat × Rat))
    (nm : Nat := 100) : IO Nat := do
  let env := envOf bs
  let d := bs.length
  match searchGridV as mono d env 60 2000000 with
  | .error n => throw <| .userError s!"{name}: no certificate ({n} boxes)"
  | .ok (hex, st) =>
    unless checkGridVSpec as d 0 hex none env && gpuCheckV as d 0 hex none env do
      throw <| .userError s!"{name}: certificate rejected"
    let cs := hex.toList.toArray
    let mut bad := 0
    let mut rej := 0
    let step := max 1 (cs.size / nm)
    let mut k := 0
    while k < cs.size do
      for v in ['0', '3', '8', 'f'] do
        let h := String.ofList (cs.set! k v).toList
        let a := checkGridVSpec as d 0 h none env
        if a != gpuCheckV as d 0 h none env then bad := bad + 1
        if !a then rej := rej + 1
      k := k + step
    -- a wrong bound must be rejected
    let tight := as.map fun a => { a with c := if a.upper then a.c - 1 else a.c + 1 }
    if gpuCheckV tight d 0 hex none env then throw <| .userError s!"{name}: wrong bound accepted"
    if bad > 0 then throw <| .userError s!"{name}: {bad} disagreements"
    IO.println s!"{name}: {hex.length} hex, {st.leaves} leaves ({st.cen} centred, {st.mono} mono), mutants rejected {rej}"
    return hex.length

def x : IExpr := .var 0
def y : IExpr := .var 1
def r2 : IExpr := .add (.mul x x) (.mul y y)

def z : IExpr := .var 2
def q : IExpr := .sub (.mul x y) (.mul x x)   -- max y²/4 on [0,1]², at x = y/2

-- atan (ord 1, centred leaves): atan(xy − x²) ≤ atan(1/4) + 6·10⁻⁴
#eval discard <| runG "atan(xy-x²)" [⟨.atan q, true, 2456/10000, 1⟩] false [(0, 1), (0, 1)]
-- acos + sqrt: acos(xy − x²) + sqrt(1 + y) ≥ acos(1/4) + 1 (y ≥ 0), natural and centred leaves
#eval discard <| runG "acos(xy-x²)+sqrt(1+y)" [⟨.add (.acos q) (.sqrt (.add (.rat 1) y)), false, 23170/10000, 1⟩] false
  [(0, 1), (0, 1)]
-- inv, abs, natural leaves: 1/(1 + |xy − x²|) ≥ 1/2 − 10⁻³ (|xy − x²| ≤ 1)
#eval discard <| runG "1/(1+|xy-x²|)" [⟨.inv (.add (.rat 1) (.abs q)), false, 499/1000, 0⟩] false [(0, 1), (0, 1)]
-- a CPU-only atom (exp) and a GPU atom (atan) in one disjunction, with monotonicity nodes
#eval discard <| runG "exp r² ≥ 1.28 ∨ atan r² ≤ 0.47" [⟨.exp r2, false, 128/100, 1⟩, ⟨.atan r2, true, 47/100, 1⟩]
  true [(-1, 1), (-1, 1)]
-- big certificate (threaded path): atan(xy − x² + yz − z²) ≤ atan(1/2) + 10⁻³ on [0,1]³,
-- natural leaves
#eval do
  let n ← runG "atan 3D tight" [⟨.atan (.add q (.sub (.mul y z) (.mul z z))), true, 46465/100000, 0⟩] false
    [(0, 1), (0, 1), (0, 1)] 40
  unless n ≥ 4096 do throw <| IO.userError s!"atan 3D tight: {n} hex digits, threaded path not reached"

-- a second-order tape longer than 4096 instructions (`maxTapeLen`; on the GPU the register files
-- of such tapes are in global memory): Σₖ₌₁¹⁰⁰ atan(k/100 · (xy − x² + yz − z²)) ≤ 0.3% over the
-- maximum (at xy − x² + yz − z² = 1/2) on [0,1]³
def longSum : IExpr :=
  (List.range 100).foldl (fun acc (k : Nat) =>
    .add acc (.atan (.mul (.rat (((k + 1 : Nat) : Rat) / 100)) (.add q (.sub (.mul y z) (.mul z z)))))) (.rat 0)
#eval do
  let some (code, _, _, _, _) := tapeVOf longSum 2 3 | throw <| IO.userError "long tape: not compiled"
  let n := code.size / 3
  unless n > 4096 do throw <| IO.userError s!"long tape: only {n} instructions"
  IO.println s!"long tape: {n} instructions (order 2, d = 3)"
#eval discard <| runG "long second-order tape" [⟨longSum, true, 2435/100, 2⟩] false
  [(0, 1), (0, 1), (0, 1)] 8

/-! ### Format 4c (`sr = 1`, the widest split rule)

`runGR`: a certificate searched with `sr = 1`, then the GPU check, the CPU check (`checkGridV`,
the C checker) and the Lean specification must agree on it, on its hex-digit mutants and with a
tightened bound; the same certificate read with the rotation (`sr = 0`) must get the same answer
from all three as well (a widest certificate is in general not a rotation one). -/

def runGR (name : String) (as : List GAtom) (mono : Bool) (bs : List (Rat × Rat))
    (nm : Nat := 100) : IO Nat := do
  let env := envOf bs
  let d := bs.length
  match searchGridV as mono d env 60 2000000 (sr := 1) with
  | .error n => throw <| .userError s!"{name}: no certificate ({n} boxes)"
  | .ok (hex, st) =>
    unless checkGridVSpec as d 0 hex none env 1 && gpuCheckV as d 0 hex none env 1 &&
        checkGridV as d 0 hex none env 1 do
      throw <| .userError s!"{name}: widest certificate rejected"
    let r0 := checkGridVSpec as d 0 hex none env 0
    unless r0 == gpuCheckV as d 0 hex none env 0 && r0 == checkGridV as d 0 hex none env 0 do
      throw <| .userError s!"{name}: sr = 0 reading disagrees"
    unless !gpuCheckV as d 0 hex none env 2 do throw <| .userError s!"{name}: sr = 2 accepted"
    let cs := hex.toList.toArray
    let mut bad := 0
    let mut rej := 0
    let step := max 1 (cs.size / nm)
    let mut k := 0
    while k < cs.size do
      for v in ['0', '3', '8', 'f'] do
        let h := String.ofList (cs.set! k v).toList
        let a := checkGridVSpec as d 0 h none env 1
        if a != gpuCheckV as d 0 h none env 1 || a != checkGridV as d 0 h none env 1 then
          bad := bad + 1
        if !a then rej := rej + 1
      k := k + step
    let tight := as.map fun a => { a with c := if a.upper then a.c - 1 else a.c + 1 }
    if gpuCheckV tight d 0 hex none env 1 || checkGridV tight d 0 hex none env 1 then
      throw <| .userError s!"{name}: wrong bound accepted"
    if bad > 0 then throw <| .userError s!"{name}: {bad} disagreements"
    IO.println s!"{name} (widest): {hex.length} hex, {st.leaves} leaves ({st.cen} centred, {st.mono} mono), sr = 0 reading {r0}, mutants rejected {rej}"
    return hex.length

-- a skewed box (x ∈ [0, 4], y ∈ [0, 1]: the widest rule and the rotation differ)
#eval discard <| runGR "atan(xy/4-x²/16)" [⟨.atan (.sub (.mul (.mul (.rat (1/4)) x) y)
    (.mul (.rat (1/16)) (.mul x x))), true, 2456/10000, 1⟩] false [(0, 4), (0, 1)]
#eval discard <| runGR "exp r² ≥ 1.28 ∨ atan r² ≤ 0.47" [⟨.exp r2, false, 128/100, 1⟩, ⟨.atan r2, true, 47/100, 1⟩]
  true [(-1, 1), (-1, 1)]
#eval do
  let n ← runGR "atan 3D tight, skewed" [⟨.atan (.add (.sub (.mul (.rat (1/4)) (.mul x y)) (.mul (.rat (1/16)) (.mul x x)))
      (.sub (.mul y z) (.mul z z))), true, 46465/100000, 0⟩] false [(0, 4), (0, 1), (0, 1)] 40
  unless n ≥ 4096 do throw <| IO.userError s!"atan 3D tight, skewed: {n} hex digits, threaded path not reached"

end RealFP.Grid.GpuTests

/-! ### Above the GPU limits (N=6 preparation)

The GPU kernels support at most 16 variables and 64 atoms (`RFG_GPU_MAXD`, `cap[64]`); the C
checker itself accepts 32 / 256 (`gridMaxD`, `gridMaxAtoms`). Above the GPU limits `gpuCheckV` must
run the check on the CPU threads (one note on stderr) and agree with the specification, on the
certificate, its mutants and a tightened bound. -/

namespace RealFP.Grid.GpuTests

/-- `atan(x₀² + x₁²) + Σ_{i≥2} xᵢ/1000` on `[-1,1]² × [0,1/100]^(n-2)` -/
def atanN (n : Nat) : IExpr :=
  (List.range (n - 2)).foldl (fun acc (i : Nat) => .add acc (.mul (.rat (1/1000)) (.var (i + 2)))) (.atan r2)

def boxN (n : Nat) : List (Rat × Rat) := [(-1, 1), (-1, 1)] ++ List.replicate (n - 2) (0, 1/100)

-- 18 and 32 variables (GPU limit 16), widest split rule (the rotation would split all variables):
-- atan(r²) + small ≥ 0.3 ∨ ≤ 0.79
#eval discard <| runGR "18 vars (CPU fallback)" [⟨atanN 18, false, 3/10, 1⟩, ⟨atanN 18, true, 79/100, 1⟩] true (boxN 18) 60
#eval discard <| runGR "32 vars (CPU fallback)" [⟨atanN 32, false, 3/10, 0⟩, ⟨atanN 32, true, 79/100, 1⟩] false (boxN 32) 60

/-- `k` cells covering `[0,1]`: atom `j` is `(x − (2j+1)/2k)² ≤ w` -/
def cellAtoms (k : Nat) (w : Rat) : List GAtom :=
  (List.range k).map fun (j : Nat) =>
    ⟨.pow (.sub x (.rat ((2 * (j : Rat) + 1) / (2 * (k : Rat))))) 2, true, w, 0⟩

-- 100 and 200 atoms (GPU limit 64)
#eval discard <| runG "100 atoms (CPU fallback)" (cellAtoms 100 ((6/1000)^2)) false [(0, 1)] 40
#eval discard <| runG "200 atoms (CPU fallback)" (cellAtoms 200 ((3/1000)^2)) false [(0, 1)] 30
end RealFP.Grid.GpuTests
