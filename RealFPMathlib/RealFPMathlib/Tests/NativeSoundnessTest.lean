/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Interval64
import Interval128
import RealFPGridX.VPureBatch

/-! # Regression tests for native-mode soundness

Verifies that:
1. Hardware / build / environment / mutable-state status queries live in `IO` so they cannot be
   reduced by `rfl` or `native_decide` to prove `False` when C and Lean disagree or when
   environment variables (`REALFP_NO_GPU=1`) change between builds.
2. The original `backendId () = 2` reproducer is rejected as a type error.
3. `evalLeafBatchGpu` (`iv-gpu`) falls back to the CPU flat-tape evaluator when no CUDA GPU is
   available (including under `REALFP_NO_GPU=1`), matching `evalLeafBatchCpu` and
   `evalLeafBatchSpec` instead of returning `false`.
-/

namespace RealFP.NativeSoundnessTest

/-! ### 1. Status and impure C functions have `IO` types -/

#check (Interval64.Directed.backendId : Unit → IO UInt8)
#check (Interval64.Directed.backendIdC : Unit → IO UInt8)
#check (Interval64.Directed.hasAvx512f : Unit → IO Bool)
#check (Interval64.Directed.hasAvx512fC : Unit → IO Bool)
#check (Interval64.Directed.avx512fAvailable : IO Bool)
#check (Interval64.Directed.backendOk : Unit → IO Bool)
#check (Interval64.Directed.backendOkC : Unit → IO Bool)
#check (Interval64.Directed.backendName : IO String)
#check (Interval64.Directed.debugReset : UInt64 → IO UInt64)
#check (Interval64.Directed.debugCount : UInt64 → IO UInt64)
#check (Interval64.Directed.selftestReport : Unit → IO UInt64)
#check (Interval64.Directed.selftestReportC : Unit → IO UInt64)
#check (Interval64.Directed.runCBenches : Unit → IO UInt64)
#check (Interval64.Directed.runCBenchesC : Unit → IO UInt64)
#check (Interval64.NativeLoad.nativeOk : IO Bool)
#check (Interval128.backendId : Unit → IO UInt8)
#check (Interval128.backendIdC : Unit → IO UInt8)
#check (Interval64.Lin.gpuStatus : IO String)
#check (Interval64.Lin.gpuStatusImpl : Unit → IO String)
#check (Interval64.Lin.gpuLastUsed : IO Bool)
#check (Interval64.Lin.gpuLastUsedImpl : Unit → IO Bool)

/-! ### 2. The `backendId () = 2` reproducer is rejected as a type error -/

open Lean Elab Command in
run_cmd do
  let st ← get
  let ok ← try
    elabCommand (← `(command|
      example : Interval64.Directed.backendId () = (2 : UInt8) := rfl))
    pure (!(← get).messages.hasErrors)
  catch _ =>
    pure false
  set st
  if ok then
    throwError "regression: Interval64.Directed.backendId () = 2 unexpectedly elaborated!"

/-! ### 2b. `nextUp (-0)` / `nextDown (+0)`: the C code agrees with the Lean definition
(it used to return `+0` / `-0`, which made `native_decide` contradict the kernel) -/

example : (Interval64.Directed.nextUp (Float.ofBits 0x8000000000000000)).toBits = 1 := by
  decide +kernel
example : (Interval64.Directed.nextUp (Float.ofBits 0x8000000000000000)).toBits = 1 := by
  native_decide
example : (Interval64.Directed.nextDown (Float.ofBits 0)).toBits = 0x8000000000000001 := by
  decide +kernel
example : (Interval64.Directed.nextDown (Float.ofBits 0)).toBits = 0x8000000000000001 := by
  native_decide

/-! ### 3. Runtime IO ABI smoke check -/

#eval show IO Unit from do
  let id64 ← Interval64.Directed.backendId ()
  let id128 ← Interval128.backendId ()
  let ok ← Interval64.Directed.backendOk ()
  let _avx ← Interval64.Directed.hasAvx512f ()
  let name ← Interval64.Directed.backendName
  let _r0 ← Interval64.Directed.debugReset 0
  let _c0 ← Interval64.Directed.debugCount 0
  let _gst ← Interval64.Lin.gpuStatus
  let _glu ← Interval64.Lin.gpuLastUsed
  unless ok do throw (IO.userError s!"backendOk failed for {name} (id64={id64}, id128={id128})")
  unless id64 ≤ 2 && id128 ≤ 2 do
    throw (IO.userError s!"unexpected backend id: id64={id64}, id128={id128}")

/-! ### 4. `iv-gpu` (`evalLeafBatchGpu`) agrees with `evalLeafBatchSpec` even without a GPU -/

section IvGpuFallback

open Interval64 Interval64.KF RealFP.Grid RealFP.Grid.WPure RealFP.Grid.VPure

private def testAtom : GAtom :=
  { e := .var 0, upper := false, c := 0, ord := 0 }

private def testAtoms : List GAtom := [testAtom]
private def testATs : Array AT := buildATs testAtoms 1
private def testPT : PackedTapes := packATs testAtoms testATs

private def posTask : LeafTask := { env := #[⟨1.0, 2.0⟩], tag := 0 }
private def negTask : LeafTask := { env := #[⟨-2.0, -1.0⟩], tag := 0 }

#guard evalLeafBatchSpec testAtoms testATs #[posTask] == true
#guard evalLeafBatchSpec testAtoms testATs #[negTask] == false

theorem ivgpu_pos_cpu : evalLeafBatchCpu testAtoms testATs testPT 1 #[posTask] = true := by
  native_decide
theorem ivgpu_neg_cpu : evalLeafBatchCpu testAtoms testATs testPT 1 #[negTask] = false := by
  native_decide

theorem ivgpu_pos_gpu : evalLeafBatchGpu testAtoms testATs testPT 1 #[posTask] = true := by
  native_decide
theorem ivgpu_neg_gpu : evalLeafBatchGpu testAtoms testATs testPT 1 #[negTask] = false := by
  native_decide

end IvGpuFallback

end RealFP.NativeSoundnessTest
