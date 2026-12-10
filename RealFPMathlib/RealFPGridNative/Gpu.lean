import RealFPGridNative.Disj

/-! # RealFP.Grid: opt-in GPU check of format-4 certificates (TRUSTED: an explicit axiom)

`gpuCheckV` is `checkGridVImpl` (`RealFPGridNative/Disj.lean`) with the C call replaced by
`gpuCheckTapeV` (`rfg_gpu_check_v` in `c/grid_tape.c`): the same certificate walk, but the
natural / centred leaves of atoms built from `+ - * / neg pow sqrt abs inv atan acos` are evaluated in
batches by a CUDA kernel (`c/grid_gpu_kernel.cu`, compiled with NVRTC at run time; exact directed
rounding with the `__dadd_rd`-style intrinsics, `-fmad=false -ftz=false`, no fast math, CORE-MATH's
`cr_atan` and `cr_acos` ported operation by operation). Without a usable GPU it is the CPU check.

**Trust.** `gpuCheckTapeV` is an `opaque` external function, so the kernel knows nothing about
its value, and `native_decide` on `gpuCheckV … = true` proves only that the compiled code
returned `true`. The link to the specification is the axiom `gpu_check_trusted`: *if the GPU
check accepts, the specification `checkGridVSpec` holds.* It is consistent (an `opaque` constant
may be interpreted by any function, e.g. one returning `false`; then the axiom is vacuous), and
it is true exactly when the GPU kernel, the CUDA driver/NVRTC and the GPU hardware compute what
the C code computes. Every theorem proved this way shows `RealFP.Grid.gpu_check_trusted` in
`#print axioms`; theorems proved with the CPU checker (`proveV`, plain `native_decide`) do not.
To recheck such a theorem on the CPU, prove it again without `(check := gpu)`. See the trust
model in `docs/GPU.md`. -/

namespace RealFP.Grid

open Interval64 Interval64.KF

/-- The GPU runtime for format 4 (`c/grid_tape.c`, `rfg_gpu_check_v`): the arguments of
`checkTapeVExt`. Opaque: the logic does not know its value (see `gpu_check_trusted`). -/
@[extern "rfg_gpu_check_v"]
opaque gpuCheckTapeV (codes : @& Array ByteArray) (kss : @& Array FloatArray)
  (outss : @& Array ByteArray) (condss : @& Array ByteArray) (mt : @& ByteArray)
  (qk : @& FloatArray) (d : UInt32) (l0 : UInt32) (act : UInt32) (hex : @& String)
  (box : @& FloatArray) (fns : @& Array (Interval64 → Interval64))
  (atan2 : @& (Interval64 → Interval64 → Interval64)) : Bool

/-- The GPU check of a format-4 certificate: `checkGridVImpl` with the GPU runtime; `false`
whenever the C runtime does not apply (no fallback to the Lean specification). Boxes of more than
16 variables or problems with more than 64 atoms (up to `gridMaxD` / `gridMaxAtoms`) are accepted
and checked by the C runtime on the CPU threads: the GPU kernels do not support them. `sr`: the split
rule, as for `checkGridV` (`0` format 4, `1` format 4c, `splitVarW`; the C code gets
`d + 256 * sr`). -/
def gpuCheckV [ExtTbl] (as : List GAtom) (d l0 : Nat) (hex : String) (act : Option Nat)
    (env : List Interval64) (sr : Nat := 0) : Bool :=
  let a := match act with | none => 0 | some j => j + 1
  match tapesV as env.length with
  | some (cs, ks, os, ds, mt) =>
      if d ≤ env.length && 0 < d && env.length ≤ gridMaxD && 0 < as.length && as.length ≤ gridMaxAtoms &&
          l0 < 2 ^ 20 && a < 2 ^ 32 && sr ≤ 1 then
        gpuCheckTapeV cs ks os ds mt q2Consts (d + 256 * sr).toUInt32 l0.toUInt32 a.toUInt32 hex
          (boxFA env) Tape.unaryFns Tape.atan2Fn
      else false
  | none => false

/-- **Trusted (GPU).** If the GPU check accepts a format-4 (or, `sr = 1`, format-4c) certificate,
the certificate specification with the same split rule holds. This is the only way GPU results
enter proofs; see the module docstring and `docs/GPU.md`. -/
axiom gpu_check_trusted [ExtTbl] (as : List GAtom) (d l0 : Nat) (hex : String)
    (act : Option Nat) (env : List Interval64) (sr : Nat) :
    gpuCheckV as d l0 hex act env sr = true → checkGridVSpec as d l0 hex act env sr = true

end RealFP.Grid
