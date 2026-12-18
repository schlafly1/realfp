import RealFPGrid
import RealFPGridExamples.QuickStart
import RealFPGridExamples.Disjunction
import RealFPGridExamples.Elementary
import RealFPGridExamples.Taylor
import RealFPGridExamples.Taylor2
import RealFPGridExamples.GpuCheck
import RealFPGridExamples.Fast
import RealFPGridExamples.Strict
import RealFPGridExamples.CampaignDemo
import RealFPGridExamples.Matan
import RealFPGridExamples.SplitWidest
import RealFPGridExamples.KernelGrid
import RealFPGridExamples.VPureCheck

/-! Axiom audit of the grid libraries (`RealFPGridNative`, `RealFPGrid`, `RealFPGridExamples`):
every theorem declared in them may use only `propext`, `Classical.choice`, `Quot.sound` and
`native_decide` axioms, except that the GPU axiom `RealFP.Grid.gpu_check_trusted` is allowed in
`RealFP.Grid.proveVGpu`, `RealFP.Grid.proveVGpuR`, `RealFP.Grid.GpuExamples.*` (the opt-in `(check := gpu)` proofs) and
`RealFP.Grid.FastExamples.gpu_*` (`(check := auto)` on a machine with a GPU) only. `sorryAx` is never allowed. The build fails otherwise. -/

open Lean Elab Command

namespace RealFP.Grid.AxiomAudit

def standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def isNative (a : Name) : Bool :=
  a == `Lean.ofReduceBool || a == `Lean.trustCompiler || a.components.any fun c => c == `_native

def gridModule (m : Name) : Bool :=
  (`RealFPGridNative).isPrefixOf m || (`RealFPGrid).isPrefixOf m || (`RealFPGridExamples).isPrefixOf m

elab "#grid_audit_axioms" : command => do
  let env ← getEnv
  let mut bad : Array MessageData := #[]
  let mut nThm := 0
  let mut nNative := 0
  let mut gpu : Array Name := #[]
  for (n, ci) in env.constants.toList do
    unless ci matches .thmInfo _ do continue
    if n.isInternal then continue
    let some idx := env.getModuleIdxFor? n | continue
    unless gridModule env.header.moduleNames[idx.toNat]! do continue
    nThm := nThm + 1
    let ax ← liftCoreM <| collectAxioms n
    let extra := ax.toList.filter fun a => !standard.contains a
    if extra.any isNative then nNative := nNative + 1
    let gpuOK := n == ``RealFP.Grid.proveVGpu || n == ``RealFP.Grid.proveVGpuR || (`RealFP.Grid.GpuExamples).isPrefixOf n ||
      ((`RealFP.Grid.FastExamples).isPrefixOf n && n.getString!.startsWith "gpu_")
    if extra.contains ``RealFP.Grid.gpu_check_trusted then gpu := gpu.push n
    let disallowed := extra.filter fun a => !(isNative a || (gpuOK && a == ``RealFP.Grid.gpu_check_trusted))
    unless disallowed.isEmpty do bad := bad.push m!"{n}: {disallowed}"
  let gpuS := gpu.qsort (·.toString < ·.toString)
  if bad.isEmpty then
    logInfo m!"grid axiom audit passed: {nThm} theorems; {nNative} use native_decide; \
      {gpu.size} use the GPU axiom RealFP.Grid.gpu_check_trusted: {gpuS.toList}"
  else
    throwError m!"grid axiom audit FAILED for {bad.size} theorem(s):\n{MessageData.joinSep bad.toList "\n"}"

#grid_audit_axioms

end RealFP.Grid.AxiomAudit
