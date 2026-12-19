import Lean

/-! # `#grid_trust_report`: which theorems trust the GPU

```
#grid_trust_report                      -- the theorems of the current file
#grid_trust_report MyProject Flyspeck.Ineqs   -- the theorems of these modules (name prefixes)
```

For every theorem in scope it collects the axioms (as `#print axioms`) and sorts the theorems by
trust level:

* **standard**: `propext`, `Classical.choice`, `Quot.sound` only (the kernel checked everything);
* **native_decide**: also `Lean.ofReduceBool` / `Lean.trustCompiler` (the compiled C checker of
  realfp is trusted; every `interval_grid` proof is at least this);
* **GPU**: also `RealFP.Grid.gpu_check_trusted` (a certificate was checked by the GPU kernel)
  or `RealFP.Grid.VPure.gpu_tape_batch_trusted` (leaf batches of the Lean walker were checked by
  the GPU kernel, trust tier `iv-gpu`);
* **sorry** / other axioms: listed separately (never produced by `interval_grid`).

The GPU theorems are listed by name; rerun them on the CPU with `REALFP_GRID_CHECK=cpu`
(`scripts/grid_recheck_cpu.sh`, no edits to the proof files) to remove the axiom
(`docs/Flyspeck.md`). The script `scripts/grid_trust_report.sh` runs this command for a list of
modules. -/

open Lean Elab Command

namespace RealFP.Grid.Trust

def standardAx : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def nativeAx (a : Name) : Bool :=
  a == `Lean.ofReduceBool || a == `Lean.trustCompiler || a.components.any fun c => c == `_native

def gpuAx : Name := `RealFP.Grid.gpu_check_trusted
def gpuAxs : List Name := [`RealFP.Grid.gpu_check_trusted, `RealFP.Grid.VPure.gpu_tape_batch_trusted]

/-- Equation lemmas generated for definitions (`f.eq_1`, `f.eq_def`): not user theorems. -/
def isEqnLemma (n : Name) : Bool :=
  match n with
  | .str _ s => s == "eq_def" || (s.startsWith "eq_" && (s.drop 3).all Char.isDigit)
  | _ => false

syntax (name := gridTrustReport) "#grid_trust_report" (ppSpace ident)* : command

@[command_elab gridTrustReport] def elabGridTrustReport : CommandElab := fun stx => do
  let prefixes := stx[1].getArgs.map (·.getId)
  let env ← getEnv
  let inScope (n : Name) : Bool :=
    match env.getModuleIdxFor? n with
    | none => prefixes.isEmpty   -- declared in the current file
    | some idx =>
      let m := env.header.moduleNames[idx.toNat]!
      prefixes.any (·.isPrefixOf m)
  let mut nStd := 0
  let mut nNat := 0
  let mut gpu : Array Name := #[]
  let mut other : Array MessageData := #[]
  for (n, ci) in env.constants.toList do
    unless ci matches .thmInfo _ do continue
    if n.isInternal || isEqnLemma n then continue
    unless inScope n do continue
    let ax ← liftCoreM <| collectAxioms n
    let extra := ax.toList.filter fun a => !standardAx.contains a
    let hasGpu := extra.any (gpuAxs.contains ·)
    if hasGpu then gpu := gpu.push n
    let rest := extra.filter fun a => !nativeAx a && !gpuAxs.contains a
    if !rest.isEmpty then other := other.push m!"{n}: {rest}"
    else if hasGpu then pure ()
    else if extra.isEmpty then nStd := nStd + 1
    else nNat := nNat + 1
  let total := nStd + nNat + gpu.size + other.size
  let scope := if prefixes.isEmpty then "this file" else s!"modules {prefixes.toList}"
  let gpuS := gpu.qsort (·.toString < ·.toString)
  let gpuMsg := if gpu.isEmpty then m!"none" else
    MessageData.joinSep (gpuS.toList.map fun n => m!"  {n}") "\n"
  let otherMsg := if other.isEmpty then m!"" else
    m!"\nother axioms (sorry, user axioms) in {other.size} theorem(s):\n" ++
      MessageData.joinSep other.toList "\n"
  logInfo m!"grid trust report ({scope}): {total} theorems; {nStd} standard axioms only; \
    {nNat} native_decide (no GPU); {gpu.size} use the GPU axiom {gpuAx}:\n{gpuMsg}{otherMsg}"

end RealFP.Grid.Trust
