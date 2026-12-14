import RealFPGridX
import RealFPGridXSound
import RealFPGridN6
import RealFPGridN6Sound
import RealFPGridN6Tests
import RealFPGridN6Sound.Problem6Stages

/-! # Axiom audit of the N=6 additions (DRAFT, wip-n6mvs)

The default audit (`RealFPMathlib/AxiomAudit.lean`) covers the Mathlib layer `RealFPMathlib/*`; the
grid libraries are not in it. This audit covers **every theorem declared in a module of
`RealFPGridN6`, `RealFPGridN6Sound` and `RealFPGridN6Tests`, of the generic format-5 libraries `RealFPGridX` and `RealFPGridXSound` (moved out of `RealFPGridN6*` on wip-generic), and of the generic `RealFPGrid.Stages`** and fails the build if one depends on an
axiom other than `propext`, `Classical.choice`, `Quot.sound`, except that theorems declared in
`RealFPGridN6Tests.*` (tests and benchmarks) may also use `native_decide` axioms. `sorryAx` is never
allowed. Build: `lake build RealFPGridN6Audit`. The info message lists every audited theorem. -/

open Lean Elab Command

namespace RealFP.N6Audit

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


def inN6 (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  let m := env.header.moduleNames[idx.toNat]!
  if (`RealFPGridN6).isPrefixOf m || (`RealFPGridN6Sound).isPrefixOf m ||
      (`RealFPGridX).isPrefixOf m || (`RealFPGridXSound).isPrefixOf m ||
      (`RealFPGridN6Tests).isPrefixOf m || (`RealFPGrid.Stages).isPrefixOf m then some m else none

elab "#realfp_n6_audit_axioms" : command => do
  let env ← getEnv
  let mut memo : Memo := {}
  let mut bad : Array MessageData := #[]
  let mut lines : Array String := #[]
  let mut nNative := 0
  for (n, ci) in env.constants.toList do
    if n.isInternal then continue
    unless ci matches .thmInfo _ do continue
    let some m := inN6 env n | continue
    let (ax, mm) := (axiomsOf env n).run memo
    memo := mm
    let nativeOK := (`RealFPGridN6Tests).isPrefixOf m
    let extra := ax.toList.filter fun a => !standard.contains a
    let nat := extra.any isNative
    if nat then nNative := nNative + 1
    let disallowed := extra.filter fun a => !(nativeOK && isNative a)
    lines := lines.push s!"{n} [{m}]{if nat then " +native_decide" else ""}"
    unless disallowed.isEmpty do
      bad := bad.push m!"{n}: {disallowed}"
  let sorted := lines.qsort (· < ·)
  if bad.isEmpty then
    logInfo m!"N6 axiom audit passed: {sorted.size} theorems; {nNative} (RealFPGridN6Tests only) use native_decide, all others only propext, Classical.choice, Quot.sound\n{"\n".intercalate sorted.toList}"
  else
    throwError m!"N6 axiom audit FAILED for {bad.size} theorem(s):\n{MessageData.joinSep bad.toList "\n"}"

#realfp_n6_audit_axioms

end RealFP.N6Audit
