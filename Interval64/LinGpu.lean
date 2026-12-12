/-
Opt-in GPU path for the verified linear solver and the eigenvalue check
(`docs/LINALG.md`, "GPU"). CPU paths (`linCheck`, `eigCheck`, …) are unchanged.

**Trusted part.** `linOutGpu` and `mulXPOutGpu` *are* the Lean specifications `linSpec` and
`mulXPSpec`; only their `@[implemented_by]` differs (`c/iv64_gpu.c`: CUDA kernels compiled with
NVRTC at run time, CPU kernel if there is no usable GPU). The GPU kernels are bit-identical to the
CPU kernels (one thread per entry, the same operations from the same headers, the same summation
order), so the trust story is that of every other `@[implemented_by]` kernel: `native_decide`
trusts the compiled code, here the GPU kernel, the CUDA driver and NVRTC as well. The
differential tests (`Interval64Test`, `tests/gpulin`) compare GPU, CPU and the Lean spec.
Every check here is definitionally the CPU check (`linCheckGpu_eq`, `eigCheckGpu_eq`, …),
so the soundness theorems apply unchanged (`RealFPMathlib/LinGpu.lean`).

**Untrusted part.** `mkLinCertGpu` / `mkEigCertGpu` compute certificates with round-to-nearest
GPU helpers (`mulRNGpu`, `refineRNGpu`; opaque, CPU loops without a GPU). A bad certificate
can only make the check fail.
-/
import Interval64.LinSolve
import Interval64.LinEig

namespace Interval64
namespace Lin

open Mat

/-! ### Status -/

@[extern "iv64_gpu_status"]
opaque gpuStatusImpl (u : Unit) : String

/-- `gpuStatus` in the pure-Lean build. -/
def gpuStatusPure : IO String := pure "cpu: pure-Lean build (no C code, no GPU)"

/-- `gpuLastUsed` in the pure-Lean build. -/
def gpuLastUsedPure : IO Bool := pure false

/-- `"gpu: <device> (sm_XY)"` if the GPU path is usable, else `"cpu: <reason>"`
    (no driver, no NVRTC, no device, `REALFP_NO_GPU` set, …). Diagnostics only. -/
@[iv64_pure gpuStatusPure]
def gpuStatus : IO String := pure (gpuStatusImpl ())

@[extern "iv64_gpu_last_used"]
opaque gpuLastUsedImpl (u : Unit) : Bool

/-- Whether the last GPU-path call actually ran on the GPU (tests, benchmarks). -/
@[iv64_pure gpuLastUsedPure]
def gpuLastUsed : IO Bool := pure (gpuLastUsedImpl ())

/-! ### Trusted: the same specifications, GPU kernels attached -/

/-- GPU implementation of `linSpec` (`c/iv64_gpu.c`; CPU kernel if no GPU). -/
@[extern "iv64_lin_check_gpu"]
opaque linImplGpu (A : @& IMat) (B : @& IRect) (R Xt D : @& FloatArray) : FloatArray

/-- `linSpec`, run on the GPU. -/
@[iv64_by linImplGpu]
def linOutGpu (A : @& IMat) (B : @& IRect) (R Xt D : @& FloatArray) : FloatArray :=
  linSpec A B R Xt D

theorem linOutGpu_eq : linOutGpu = linOut := rfl

/-- `linCheck` with the GPU kernel. -/
def linCheckGpu (A : IMat) (B : IRect) (R Xt D : FloatArray) : Bool :=
  decide (0 < B.cols) && B.rows == A.n &&
    allFinite R (A.n * A.n) && allFinite Xt (A.n * B.cols) && allFinite D B.cols &&
    tOK A.n B.cols (linOutGpu A B R Xt D) D

theorem linCheckGpu_eq : linCheckGpu = linCheck := rfl

/-- GPU implementation of `mulXPSpec`. -/
@[extern "iv64_mul_xp_gpu"]
opaque mulXPImplGpu (A : @& IMat) (X : @& FloatArray) : FloatArray

/-- `mulXPSpec`, run on the GPU. -/
@[iv64_by mulXPImplGpu]
def mulXPOutGpu (A : @& IMat) (X : @& FloatArray) : FloatArray := mulXPSpec A X

theorem mulXPOutGpu_eq : mulXPOutGpu = mulXPOut := rfl

/-- `mulXP` with the GPU kernel. -/
def mulXPGpu (A : IMat) (X : FloatArray) : IRect :=
  let o := mulXPOutGpu A X
  { rows := A.n, cols := A.n
    lo := FloatArray.ofFn (A.n * A.n) fun k => fget o (2 * k)
    hi := FloatArray.ofFn (A.n * A.n) fun k => fget o (2 * k + 1) }

theorem mulXPGpu_eq : mulXPGpu = mulXP := rfl

/-- `eigC` with the GPU kernels. -/
def eigCGpu (A : IMat) (c : EigCert) : Array Interval64 :=
  let n := A.n
  let out := linOutGpu (IMat.ofFloats n c.X) (mulXPGpu A c.X) c.R c.Xt c.D
  Array.ofFn (n := n * n) fun p => enclOf n out (p.val / n) (p.val % n)

theorem eigCGpu_eq : eigCGpu = eigC := rfl

/-- `eigEncl` with the GPU kernels. -/
def eigEnclGpu (A : IMat) (c : EigCert) : Array Interval64 :=
  let n := A.n
  let C := eigCGpu A c
  Array.ofFn (n := n) fun i => gEncl n C i.val

theorem eigEnclGpu_eq : eigEnclGpu = eigEncl := rfl

/-- `eigCheck` with the GPU kernels. -/
def eigCheckGpu (A : IMat) (c : EigCert) : Bool :=
  let n := A.n
  n == 0 ||
    (allFinite c.X (n * n) &&
      linCheckGpu (IMat.ofFloats n c.X) (mulXPGpu A c.X) c.R c.Xt c.D &&
      gFinite n (eigCGpu A c))

theorem eigCheckGpu_eq : eigCheckGpu = eigCheck := rfl

/-! ### Double-double kernels (flat arrays; wrapped in `Interval64.LinGpu128`)

These take plain `FloatArray`s so that they live in the precompiled `Interval64` library,
where `native_decide` finds them. -/

/-- GPU `linSpec128` on flat arrays: `A` (`lh ll uh ul`, `n × n`), `B` (`n × m`),
    `R` (`hi lo`), `Xt` (`hi lo`), `D`. -/
@[extern "iv64_lin_check128_gpu"]
opaque lin128GpuRaw (n m : @& Nat) (Alh All Auh Aul Blh Bll Buh Bul Rhi Rlo Xhi Xlo D : @& FloatArray) :
    FloatArray

/-- The GPU kernels do not exist in the pure-Lean build (`linOut128Gpu` is then the plain
    specification and never reaches this function). -/
def lin128GpuF_unavailable (_n _m : Nat) (_Alh _All _Auh _Aul _Blh _Bll _Buh _Bul _Rhi _Rlo _Xhi _Xlo _D : FloatArray) :
    FloatArray := panic! "realfp: GPU kernels are not available in the pure-Lean build"

@[iv64_pure lin128GpuF_unavailable]
def lin128GpuF (n m : Nat) (Alh All Auh Aul Blh Bll Buh Bul Rhi Rlo Xhi Xlo D : FloatArray) :
    FloatArray :=
  lin128GpuRaw n m Alh All Auh Aul Blh Bll Buh Bul Rhi Rlo Xhi Xlo D

/-- GPU `mulXPSpec128` on flat arrays. -/
@[extern "iv64_mul_xp128_gpu"]
opaque mulXP128GpuRaw (n : @& Nat) (Alh All Auh Aul Xhi Xlo : @& FloatArray) : FloatArray

def mulXP128GpuF_unavailable (_n : Nat) (_Alh _All _Auh _Aul _Xhi _Xlo : FloatArray) : FloatArray :=
  panic! "realfp: GPU kernels are not available in the pure-Lean build"

@[iv64_pure mulXP128GpuF_unavailable]
def mulXP128GpuF (n : Nat) (Alh All Auh Aul Xhi Xlo : FloatArray) : FloatArray :=
  mulXP128GpuRaw n Alh All Auh Aul Xhi Xlo

/-! ### Untrusted: certificates -/

/-- `R b` in round to nearest on the GPU (untrusted; CPU loops without a GPU). -/
@[extern "iv64_mul_rn_gpu"]
opaque mulRNGpuImpl (n m : @& Nat) (R b : @& FloatArray) : FloatArray

/-- `Xt + R (b - a Xt)` in round to nearest on the GPU (untrusted). -/
@[extern "iv64_refine_rn_gpu"]
opaque refineRNGpuImpl (n m : @& Nat) (a R b Xt : @& FloatArray) : FloatArray

@[iv64_pure mulF]
def mulRNGpu (n m : Nat) (R b : FloatArray) : FloatArray := mulRNGpuImpl n m R b
@[iv64_pure refineF]
def refineRNGpu (n m : Nat) (a R b Xt : FloatArray) : FloatArray := refineRNGpuImpl n m a R b Xt

/-- `chooseD` with the GPU kernel (definitionally `chooseD`). -/
def chooseDGpu (A : IMat) (B : IRect) (R Xt : FloatArray) : FloatArray :=
  let n := A.n
  let m := B.cols
  let out := linOutGpu A B R Xt (FloatArray.ofFn m fun _ => 0)
  let alpha := (List.range n).foldl (fun s i => max s (fget out (3 * (n * m) + i))) 0
  FloatArray.ofFn m fun l =>
    let beta := (List.range n).foldl (fun s i => max s (fget out (3 * (i * m + l)))) 0
    if alpha < 1 then bumpUp (2 * beta / (1 - alpha)) else 0

/-- A certificate like `mkLinCert`, with the products on the GPU (untrusted). -/
def mkLinCertGpu (A : IMat) (B : IRect) : LinCert :=
  let n := A.n
  let m := B.cols
  let a := A.midF
  let b := B.midF
  let R := approxInvF n a
  let x0 := mulRNGpu n m R b
  let x1 := refineRNGpu n m a R b x0
  let Xt := refineRNGpu n m a R b x1
  ⟨R, Xt, chooseDGpu A B R Xt⟩

/-- `linCheck` with a fresh certificate, on the GPU. -/
def solveCheckGpu (A : IMat) (B : IRect) : Bool :=
  let c := mkLinCertGpu A B
  linCheckGpu A B c.R c.Xt c.D

/-- The enclosure of `A X = B` from a fresh GPU certificate (meaningful when
    `solveCheckGpu A B = true`). -/
def solveEnclGpu (A : IMat) (B : IRect) : Array Interval64 :=
  let c := mkLinCertGpu A B
  let out := linOutGpu A B c.R c.Xt c.D
  Array.ofFn (n := A.n * B.cols) fun p => enclOf B.cols out (p.val / B.cols) (p.val % B.cols)

/-- `certWithin` with the GPU kernel. -/
def certWithinGpu (A : IMat) (B : IRect) (c : LinCert) (bnds : List Bound) : Bool :=
  linCheckGpu A B c.R c.Xt c.D && boundsOK A.n B.cols (linOutGpu A B c.R c.Xt c.D) bnds

theorem certWithinGpu_eq : certWithinGpu = certWithin := rfl

/-- `solveWithin` on the GPU. -/
def solveWithinGpu (A : IMat) (B : IRect) (bnds : List Bound) : Bool :=
  certWithinGpu A B (mkLinCertGpu A B) bnds

/-- An eigenvalue certificate like `mkEigCert`, with the products on the GPU (untrusted). -/
def mkEigCertGpu (A : IMat) : EigCert :=
  let n := A.n
  let X := eigVecs n (approxEigF n (midSym A))
  let lc := mkLinCertGpu (IMat.ofFloats n X) (mulXPGpu A X)
  ⟨X, lc.R, lc.Xt, lc.D⟩

/-- `eigOK` on the GPU. -/
def eigOKGpu (A : IMat) : Bool := eigCheckGpu A (mkEigCertGpu A)

/-- Gershgorin intervals from a fresh GPU certificate (meaningful when `eigOKGpu A`). -/
def eigIGpu (A : IMat) : Array Interval64 := eigEnclGpu A (mkEigCertGpu A)

/-- `lamMinGe` on the GPU. -/
def lamMinGeGpu (A : IMat) (s : Rat) : Bool :=
  let c := mkEigCertGpu A
  eigCheckGpu A c && (List.range A.n).all fun i => (eigEnclGpu A c).getD i zeroI |>.loGe s

/-- `lamMaxLe` on the GPU. -/
def lamMaxLeGpu (A : IMat) (s : Rat) : Bool :=
  let c := mkEigCertGpu A
  eigCheckGpu A c && (List.range A.n).all fun i => (eigEnclGpu A c).getD i zeroI |>.hiLe s

/-- `eigIsPD` on the GPU. -/
def eigIsPDGpu (A : IMat) : Bool :=
  let c := mkEigCertGpu A
  eigCheckGpu A c && eigPos (eigEnclGpu A c)

/-- `eigCertWithin` with the GPU kernels. -/
def eigCertWithinGpu (A : IMat) (c : EigCert) (bnds : List EigBound) : Bool :=
  eigCheckGpu A c && eigBoundsOK A.n (eigEnclGpu A c) bnds

theorem eigCertWithinGpu_eq : eigCertWithinGpu = eigCertWithin := rfl

/-- `eigWithin` on the GPU. -/
def eigWithinGpu (A : IMat) (bnds : List EigBound) : Bool :=
  eigCertWithinGpu A (mkEigCertGpu A) bnds

end Lin
end Interval64
