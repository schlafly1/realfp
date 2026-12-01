/-
Opt-in GPU path for the double-double residual checks (`linCheck128`, `eigCheck128`).
Same design as `Interval64.LinGpu`: `linOut128Gpu` and `mulXPOut128Gpu` are the Lean
specifications `linSpec128` / `mulXPSpec128` with a GPU kernel attached by
`@[implemented_by]` (bit-identical to the CPU kernel; CPU if there is no GPU), and every
check here is definitionally the CPU check (`linCheck128Gpu_eq`, `eigCheck128Gpu_eq`).

Unlike `linOut128` (the plain Lean spec under `native_decide`), `linOut128Gpu` reaches its
kernel through `lin128GpuF` in the precompiled `Interval64` library, so `native_decide` runs
the compiled kernel (GPU, or the CPU kernel).
-/
import Interval64.LinGpu
import Interval64.LinSolve128
import Interval64.LinEig128

namespace Interval64
namespace Lin

open Mat

/-- Kernel call behind `linOut128Gpu`. -/
def linImpl128GpuW (A : IMat128) (B : IRect128) (R Xt : DDRect) (D : FloatArray) : FloatArray :=
  lin128GpuF A.n B.cols A.lh A.ll A.uh A.ul B.lh B.ll B.uh B.ul R.hi R.lo Xt.hi Xt.lo D

/-- `linSpec128`, run on the GPU. -/
@[implemented_by linImpl128GpuW]
def linOut128Gpu (A : IMat128) (B : IRect128) (R Xt : DDRect) (D : FloatArray) : FloatArray :=
  linSpec128 A B R Xt D

theorem linOut128Gpu_eq : linOut128Gpu = linOut128 := rfl

/-- `linCheck128` with the GPU kernel. -/
def linCheck128Gpu (A : IMat128) (B : IRect128) (R Xt : DDRect) (D : FloatArray) : Bool :=
  decide (0 < B.cols) && B.rows == A.n &&
    allFiniteDD R (A.n * A.n) && allFiniteDD Xt (A.n * B.cols) && allFinite D B.cols &&
    tOK A.n B.cols (linOut128Gpu A B R Xt D) D

theorem linCheck128Gpu_eq : linCheck128Gpu = linCheck128 := rfl

/-- Kernel call behind `mulXPOut128Gpu`. -/
def mulXPImpl128GpuW (A : IMat128) (X : DDRect) : FloatArray :=
  mulXP128GpuF A.n A.lh A.ll A.uh A.ul X.hi X.lo

/-- `mulXPSpec128`, run on the GPU. -/
@[implemented_by mulXPImpl128GpuW]
def mulXPOut128Gpu (A : IMat128) (X : DDRect) : FloatArray := mulXPSpec128 A X

theorem mulXPOut128Gpu_eq : mulXPOut128Gpu = mulXPOut128 := rfl

/-- `mulXP128` with the GPU kernel. -/
def mulXP128Gpu (A : IMat128) (X : DDRect) : IRect128 :=
  let o := mulXPOut128Gpu A X
  IRect128.ofFn A.n A.n fun i l =>
    let p := 4 * (i * A.n + l)
    ⟨fget o p, fget o (p + 1), fget o (p + 2), fget o (p + 3)⟩

theorem mulXP128Gpu_eq : mulXP128Gpu = mulXP128 := rfl

/-- `eigC128` with the GPU kernels. -/
def eigC128Gpu (A : IMat128) (c : EigCert128) : Array Interval64 :=
  let n := A.n
  let out := linOut128Gpu (IMat128.ofDD n c.X) (mulXP128Gpu A c.X) c.R c.Xt c.D
  Array.ofFn (n := n * n) fun p => enclOf n out (p.val / n) (p.val % n)

theorem eigC128Gpu_eq : eigC128Gpu = eigC128 := rfl

/-- `eigEncl128` with the GPU kernels. -/
def eigEncl128Gpu (A : IMat128) (c : EigCert128) : Array Interval64 :=
  let n := A.n
  let C := eigC128Gpu A c
  Array.ofFn (n := n) fun i => gEncl n C i.val

theorem eigEncl128Gpu_eq : eigEncl128Gpu = eigEncl128 := rfl

/-- `eigCheck128` with the GPU kernels. -/
def eigCheck128Gpu (A : IMat128) (c : EigCert128) : Bool :=
  let n := A.n
  n == 0 ||
    (allFiniteDD c.X (n * n) &&
      linCheck128Gpu (IMat128.ofDD n c.X) (mulXP128Gpu A c.X) c.R c.Xt c.D &&
      gFinite n (eigC128Gpu A c))

theorem eigCheck128Gpu_eq : eigCheck128Gpu = eigCheck128 := rfl

/-! ### Untrusted: certificates (definitionally the CPU ones) -/

/-- `chooseD128` with the GPU kernel. -/
def chooseD128Gpu (A : IMat128) (B : IRect128) (R Xt : DDRect) : FloatArray :=
  let n := A.n
  let m := B.cols
  let out := linOut128Gpu A B R Xt (FloatArray.ofFn m fun _ => 0)
  let alpha := (List.range n).foldl (fun s i => max s (fget out (3 * (n * m) + i))) 0
  FloatArray.ofFn m fun l =>
    let beta := (List.range n).foldl (fun s i => max s (fget out (3 * (i * m + l)))) 0
    if alpha < 1 then bumpUp (2 * beta / (1 - alpha)) else 0

/-- `mkLinCert128` with `chooseD128Gpu`. -/
def mkLinCert128Gpu (A : IMat128) (B : IRect128) : LinCert128 :=
  let n := A.n
  let m := B.cols
  let a := A.midDD
  let b := B.midDD
  let R := approxInvDD a
  let x0 := mulDDF n m R b
  let x1 := refineDDF n m a R b x0
  let Xt := refineDDF n m a R b x1
  ⟨R, Xt, chooseD128Gpu A B R Xt⟩

theorem mkLinCert128Gpu_eq : mkLinCert128Gpu = mkLinCert128 := rfl

/-- `mkEigCert128` with the GPU kernels. -/
def mkEigCert128Gpu (A : IMat128) : EigCert128 :=
  let n := A.n
  let m := A.midDD
  let X := eigVecsDD n (approxEigDDF n m.hi m.lo)
  let lc := mkLinCert128Gpu (IMat128.ofDD n X) (mulXP128Gpu A X)
  ⟨X, lc.R, lc.Xt, lc.D⟩

theorem mkEigCert128Gpu_eq : mkEigCert128Gpu = mkEigCert128 := rfl

/-- `linCheck128` with a fresh certificate, on the GPU. -/
def solveCheck128Gpu (A : IMat128) (B : IRect128) : Bool :=
  let c := mkLinCert128Gpu A B
  linCheck128Gpu A B c.R c.Xt c.D

/-- `eigOK128` on the GPU. -/
def eigOK128Gpu (A : IMat128) : Bool := eigCheck128Gpu A (mkEigCert128Gpu A)

theorem eigOK128Gpu_eq : eigOK128Gpu = eigOK128 := rfl

/-- `eigI128` on the GPU. -/
def eigI128Gpu (A : IMat128) : Array Interval64 := eigEncl128Gpu A (mkEigCert128Gpu A)

/-- `eigWithin128` on the GPU. -/
def eigWithin128Gpu (A : IMat128) (bnds : List EigBound) : Bool :=
  let c := mkEigCert128Gpu A
  eigCheck128Gpu A c && eigBoundsOK A.n (eigEncl128Gpu A c) bnds

theorem eigWithin128Gpu_eq : eigWithin128Gpu = eigWithin128 := rfl

/-- `lamMinGe128` on the GPU. -/
def lamMinGe128Gpu (A : IMat128) (s : Rat) : Bool :=
  let c := mkEigCert128Gpu A
  eigCheck128Gpu A c && (List.range A.n).all fun i => (eigEncl128Gpu A c).getD i zeroI |>.loGe s

theorem lamMinGe128Gpu_eq : lamMinGe128Gpu = lamMinGe128 := rfl

/-- `lamMaxLe128` on the GPU. -/
def lamMaxLe128Gpu (A : IMat128) (s : Rat) : Bool :=
  let c := mkEigCert128Gpu A
  eigCheck128Gpu A c && (List.range A.n).all fun i => (eigEncl128Gpu A c).getD i zeroI |>.hiLe s

theorem lamMaxLe128Gpu_eq : lamMaxLe128Gpu = lamMaxLe128 := rfl

/-- `eigIsPD128` on the GPU. -/
def eigIsPD128Gpu (A : IMat128) : Bool :=
  let c := mkEigCert128Gpu A
  eigCheck128Gpu A c && eigPos (eigEncl128Gpu A c)

theorem eigIsPD128Gpu_eq : eigIsPD128Gpu = eigIsPD128 := rfl

end Lin
end Interval64
