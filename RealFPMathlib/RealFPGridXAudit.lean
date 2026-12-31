import RealFPGridX
import RealFPGridXSound
import RealFPGridXTests

/-! # Axiom audit of the generic format-5 grid libraries (`RealFPGridX*`)

The default audit (`RealFPMathlib/AxiomAudit.lean`) covers the Mathlib layer `RealFPMathlib/*`; the
grid libraries are not in it. This audit covers **every theorem declared in a module of
`RealFPGridX`, `RealFPGridXSound`, and `RealFPGridXTests`, and of the generic `RealFPGrid.Stages`** and fails the build if one depends on an
axiom other than `propext`, `Classical.choice`, `Quot.sound`, except that theorems declared in
`RealFPGridXTests.*` (tests and benchmarks) may also use `native_decide` axioms. `sorryAx` is never
allowed. Build: `lake build RealFPGridXAudit`. The info message lists every audited theorem. -/

open Lean Elab Command

namespace RealFP.GridXAudit

abbrev Memo := Std.HashMap Name NameSet

/-- Axioms a constant depends on (memoised over the whole environment). -/
partial def axiomsOf (env : Environment) (n : Name) : StateM Memo NameSet := do
  if let some s := (← get)[n]? then return s
  modify (·.insert n {})  -- cycle guard
  let some ci := env.find? n | return {}
  let mut acc : NameSet := {}
  if ci matches .axiomInfo _ then acc := acc.insert n
  let body : Option Expr := match ci with
    | .defnInfo v => some v.value
    | .thmInfo v => some v.value
    | .opaqueInfo v => some v.value
    | _ => none
  let refs := ci.type.getUsedConstants ++ (body.map (·.getUsedConstants)).getD #[]
  let refs := match ci with
    | .inductInfo v => refs ++ v.ctors.toArray
    | .ctorInfo v => refs.push v.induct
    | .recInfo v => refs.push v.getMajorInduct
    | _ => refs
  for r in refs do
    for a in (← axiomsOf env r) do acc := acc.insert a
  modify (·.insert n acc)
  return acc

def standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def isNative (a : Name) : Bool :=
  a == `Lean.ofReduceBool || a == `Lean.trustCompiler ||
    a.components.any fun c => c == `_native


def inGridX (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  let m := env.header.moduleNames[idx.toNat]!
  if (`RealFPGridX).isPrefixOf m || (`RealFPGridXSound).isPrefixOf m ||
      (`RealFPGridXTests).isPrefixOf m || (`RealFPGrid.Stages).isPrefixOf m then some m else none

elab "#realfp_gridx_audit_axioms" : command => do
  let env ← getEnv
  let mut memo : Memo := {}
  let mut bad : Array MessageData := #[]
  let mut lines : Array String := #[]
  let mut nNative := 0
  for (n, ci) in env.constants.toList do
    if n.isInternal then continue
    unless ci matches .thmInfo _ do continue
    let some m := inGridX env n | continue
    let (ax, mm) := (axiomsOf env n).run memo
    memo := mm
    let nativeOK := (`RealFPGridXTests).isPrefixOf m
    let extra := ax.toList.filter fun a => !standard.contains a
    let nat := extra.any isNative
    if nat then nNative := nNative + 1
    let disallowed := extra.filter fun a => !(nativeOK && isNative a)
    lines := lines.push s!"{n} [{m}]{if nat then " +native_decide" else ""}"
    unless disallowed.isEmpty do
      bad := bad.push m!"{n}: {disallowed}"
  let sorted := lines.qsort (· < ·)
  if bad.isEmpty then
    logInfo m!"GridX axiom audit passed: {sorted.size} theorems; {nNative} (RealFPGridXTests only) use native_decide, all others only propext, Classical.choice, Quot.sound\n{"\n".intercalate sorted.toList}"
  else
    throwError m!"GridX axiom audit FAILED for {bad.size} theorem(s):\n{MessageData.joinSep bad.toList "\n"}"

#realfp_gridx_audit_axioms

end RealFP.GridXAudit
