import RealFPGridN6TabCert

/-! # Axiom audit of the N=6 table certificate (DRAFT, wip-n6-tabcert)

Covers every theorem declared in `RealFPGridN6TabCert` and in the generated `RealFPGridN6TabGen.*`
modules. Allowed: `propext`, `Classical.choice`, `Quot.sound`, and `native_decide` axioms created in
`RealFPGridN6TabGen.Rows*` and `RealFPGridN6TabGen.Hdr` (so `native_decide` is used only there). `sorryAx` is never allowed. The info
message lists every audited theorem and the axioms of the final theorems. Build:
`lake build RealFPGridN6TabCertAudit`. -/

open Lean Elab Command

namespace RealFP.N6TabCertAudit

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
  if (`RealFPGridN6TabGen).isPrefixOf m || m == `RealFPGridN6TabCert then some m else none

/-- A `native_decide` axiom is allowed only if it was created in a certificate module
(`RealFPGridN6TabGen.Rows*` or `RealFPGridN6TabGen.Hdr`), i.e. `native_decide` is used only there;
theorems elsewhere (`Assemble`, the final theorem) may depend on those axioms. -/
def certModule (env : Environment) (a : Name) : Bool :=
  match env.getModuleIdxFor? a with
  | some idx =>
    let m := env.header.moduleNames[idx.toNat]!
    m == `RealFPGridN6TabGen.Hdr || ((`RealFPGridN6TabGen).isPrefixOf m && (m.getString!).startsWith "Rows")
  | none => false

elab "#realfp_n6_tabcert_audit" : command => do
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
    logInfo m!"N6 table-certificate axiom audit passed: {sorted.size} theorems; {nNative} depend on native_decide axioms, all created in RealFPGridN6TabGen.Rows*/Hdr, all others only propext, Classical.choice, Quot.sound\n{"\n".intercalate sorted.toList}"
  else
    throwError m!"N6 table-certificate axiom audit FAILED for {bad.size} theorem(s):\n{MessageData.joinSep bad.toList "\n"}"

#realfp_n6_tabcert_audit

#print axioms RealFP.N6.TabCertD2.tab_d2_cert
#print axioms RealFP.N6.TabCertD2.tab_d2_hT
#print axioms RealFP.N6.TabCertD2.tab_d2_hR
#print axioms RealFP.N6.TabCertD2.proveCampaignX_d2

end RealFP.N6TabCertAudit
