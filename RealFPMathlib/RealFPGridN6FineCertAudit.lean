import RealFPGridN6FineCert

/-! # Axiom audit of the N=6 refinement certificate (DRAFT, wip-n6-fine)

Covers every theorem declared in `RealFPGridN6FineCert` and in the generated `RealFPGridN6FineGen.*`
modules. Allowed: `propext`, `Classical.choice`, `Quot.sound`, and `native_decide` axioms created in
`RealFPGridN6FineGen.Recs*` and `RealFPGridN6FineGen.Hdr` and, from the coarse table certificate, `RealFPGridN6TabGen.Rows*` / `Hdr` (so `native_decide` is used only there). `sorryAx` is never allowed. The info
message lists every audited theorem and the axioms of the final theorems. Build:
`lake build RealFPGridN6FineCertAudit`. -/

open Lean Elab Command

namespace RealFP.N6FineCertAudit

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
  if (`RealFPGridN6FineGen).isPrefixOf m || m == `RealFPGridN6FineCert then some m else none

/-- A `native_decide` axiom is allowed only if it was created in a certificate module
(`RealFPGridN6FineGen.Recs*` or `RealFPGridN6FineGen.Hdr`), i.e. `native_decide` is used only there;
theorems elsewhere (`Assemble`, the final theorem) may depend on those axioms. -/
def certModule (env : Environment) (a : Name) : Bool :=
  match env.getModuleIdxFor? a with
  | some idx =>
    let m := env.header.moduleNames[idx.toNat]!
    m == `RealFPGridN6FineGen.Hdr || ((`RealFPGridN6FineGen).isPrefixOf m && (m.getString!).startsWith "Recs") ||
      m == `RealFPGridN6TabGen.Hdr || ((`RealFPGridN6TabGen).isPrefixOf m && (m.getString!).startsWith "Rows")
  | none => false

elab "#realfp_n6_finecert_audit" : command => do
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
    let extra := ax.toList.filter fun a => !standard.contains a
    let nat := extra.any isNative
    if nat then nNative := nNative + 1
    let disallowed := extra.filter fun a => !(isNative a && certModule env a)
    lines := lines.push s!"{n} [{m}]{if nat then " +native_decide" else ""}"
    unless disallowed.isEmpty do
      bad := bad.push m!"{n}: {disallowed}"
  let sorted := lines.qsort (· < ·)
  if bad.isEmpty then
    logInfo m!"N6 refinement-certificate axiom audit passed: {sorted.size} theorems; {nNative} depend on native_decide axioms, all created in RealFPGridN6FineGen.Recs*/Hdr or RealFPGridN6TabGen.Rows*/Hdr, all others only propext, Classical.choice, Quot.sound\n{"\n".intercalate sorted.toList}"
  else
    throwError m!"N6 refinement-certificate axiom audit FAILED for {bad.size} theorem(s):\n{MessageData.joinSep bad.toList "\n"}"

#realfp_n6_finecert_audit

#print axioms RealFP.N6.FineCertD2.fine_cert
#print axioms RealFP.N6.FineCertD2.tab_d2f_hT
#print axioms RealFP.N6.FineCertD2.tab_d2f_hR
#print axioms RealFP.N6.FineCertD2.proveX_d2f
#print axioms RealFP.N6.FineCertD2.proveCampaignX_d2f

end RealFP.N6FineCertAudit
