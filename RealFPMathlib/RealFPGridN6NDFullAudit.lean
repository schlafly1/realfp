import RealFPGridND
import RealFPGridNDSound
import RealFPGridN6NDFull

/-! # Axiom audit of the full native_decide campaign theorem (DRAFT, wip-n6-ndfull)

Every theorem declared in a module of RealFPGridND, RealFPGridNDSound (generic; formerly RealFPGridN6ND, RealFPGridN6NDSound), RealFPGridN6NDGen and in
RealFPGridN6NDFull may depend only on propext, Classical.choice, Quot.sound and native_decide axioms created in
the generated check modules RealFPGridN6NDGen.<group>.C* / L* / Opens, RealFPGridN6NDGen.Link, the table
certificate's RealFPGridN6TabGen.Rows* / Hdr or the refinement certificate's RealFPGridN6FineGen.Recs* / Hdr.
sorryAx is never allowed. Prints the native_decide axioms of the final theorem counted by source.
Build: lake build RealFPGridN6NDFull. -/

open Lean Elab Command

namespace RealFP.N6NDFullAudit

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



def inND (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  let m := env.header.moduleNames[idx.toNat]!
  if (`RealFPGridND).isPrefixOf m || (`RealFPGridNDSound).isPrefixOf m ||
      (`RealFPGridN6ND).isPrefixOf m || (`RealFPGridN6NDSound).isPrefixOf m || (`RealFPGridN6NDGen).isPrefixOf m ||
      m == `RealFPGridN6NDFull then some m else none

/-- A native_decide axiom is allowed only if it was created in a generated check module. -/
def certModule (env : Environment) (a : Name) : Bool :=
  match env.getModuleIdxFor? a with
  | some idx =>
    let m := env.header.moduleNames[idx.toNat]!
    ((`RealFPGridN6NDGen).isPrefixOf m && ((m.getString!).startsWith "C" || (m.getString!).startsWith "L" || m.getString! == "Opens")) ||
      m == `RealFPGridN6NDGen.Link ||
      m == `RealFPGridN6FineGen.Hdr || ((`RealFPGridN6FineGen).isPrefixOf m && (m.getString!).startsWith "Recs") ||
      m == `RealFPGridN6TabGen.Hdr || ((`RealFPGridN6TabGen).isPrefixOf m && (m.getString!).startsWith "Rows")
  | none => false

elab "#realfp_n6_ndfull_audit" : command => do
  let env ← getEnv
  let mut memo : Memo := {}
  let mut bad : Array MessageData := #[]
  let mut lines : Array String := #[]
  let mut nNative := 0
  for (n, ci) in env.constants.toList do
    if n.isInternal then continue
    unless ci matches .thmInfo _ do continue
    let some m := inND env n | continue
    let (ax, mm) := (axiomsOf env n).run memo
    memo := mm
    let extra := ax.toList.filter fun a => !standard.contains a
    let nat := extra.filter isNative
    if !nat.isEmpty then nNative := nNative + 1
    let disallowed := extra.filter fun a => !(isNative a && certModule env a)
    lines := lines.push s!"{n} [{m}]{if nat.isEmpty then "" else s!" +{nat.length} native_decide"}"
    unless disallowed.isEmpty do
      bad := bad.push m!"{n}: {disallowed}"
  let sorted := lines.qsort (· < ·)
  if bad.isEmpty then
    logInfo m!"N6 native_decide full-campaign axiom audit passed: {sorted.size} theorems; {nNative} depend on native_decide axioms, all created in RealFPGridN6NDGen.*.C*/L*/Opens, RealFPGridN6NDGen.Link, RealFPGridN6TabGen.Rows*/Hdr or RealFPGridN6FineGen.Recs*/Hdr, all others only propext, Classical.choice, Quot.sound
(theorem list omitted: {sorted.size} entries)"
  else
    throwError m!"N6 native_decide full-campaign axiom audit FAILED for {bad.size} theorem(s):\n{MessageData.joinSep bad.toList "\n"}"

#realfp_n6_ndfull_audit

/-- The axioms of the final theorem, counted by the module that creates them. -/
elab "#realfp_n6_ndfull_count" : command => do
  let env ← getEnv
  let (ax, _) := (axiomsOf env ``RealFP.N6.NDFull.n6_campaign_box0).run {}
  let mut cnt : Std.HashMap String Nat := {}
  for a in ax.toList do
    let src := match env.getModuleIdxFor? a with
      | some idx =>
        let m := env.header.moduleNames[idx.toNat]!
        if (`RealFPGridN6NDGen).isPrefixOf m then
          let s := m.getString!
          if s.startsWith "C" then "NDGen C*" else if s == "Link" then "NDGen Link" else if s.startsWith "L" then "NDGen L*" else s!"NDGen {s}"
        else if (`RealFPGridN6TabGen).isPrefixOf m then "TabGen" else if (`RealFPGridN6FineGen).isPrefixOf m then "FineGen"
        else toString m
      | none => "builtin"
    let key := if standard.contains a then toString a else src
    cnt := cnt.insert key ((cnt.getD key 0) + 1)
  let rows := (cnt.toList.map fun (k, v) => s!"{k}: {v}").toArray.qsort (· < ·)
  logInfo m!"n6_campaign_box0: {ax.toList.length} axioms\n{"\n".intercalate rows.toList}"

#realfp_n6_ndfull_count

#print axioms RealFP.Grid.ND.nd_sound
#print axioms RealFP.Grid.ND.nd_sound_opens
#print axioms RealFP.Grid.ND.nd_sound_closed
#print axioms RealFP.N6.NDFull.n6_campaign_box0

end RealFP.N6NDFullAudit
