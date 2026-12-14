import RealFPGridXSound.Stages
import RealFPGridX.Shards

/-! # Sharded campaign stages: specification and soundness (DRAFT, wip-n6-shards)

Generic (any format-5 problem `P`, tables `Ts`), built on `chainOpen` / `campaignOpen_soundXD` /
`Stage` (`RealFPGrid/Stages.lean`, `RealFPGridXSound/Stages.lean`, wip-n6-stages).

* **Per-root chain.** Each root `r = (depth, box)` has its own chain of passes (pass 1 = one tree on
  `r`; pass `p + 1` = one tree per open leaf of pass `p`, in preorder; any number of passes),
  evaluated by `chainOpen`, which may leave open boxes. `rootChainOK D r passes`: every closed leaf
  passes `leafOKX D`; `rootChainOpens r passes`: the open boxes left.
* **Stage.** `stageOK D roots chains`: the conjunction over roots (`stageOK_iff`), so a driver may
  evaluate it root by root, in parallel; `stageOpens`: the open boxes in root order.
* **Shards and overrides.** Entries of shard manifests (`base`, concatenated) and override manifests
  (`ovr`) name a root position; `resolveKeys` (exactly one base entry per root, overrides win);
  `shardStageOK` / `shardOpens`: the stage of the resolved chains.

Theorems: `rootChainOK_sound`, `stage_sound`, `shard_sound` (every point of a root: `XHolds` or in an
open box), `shardStage` (as a `Stage`, for `stages_sound`), `shard_then_sound` (later passes close the
open boxes: `XHolds` on every root, via `campaign_soundXD`). -/

open Interval64 Interval64.Spec Interval64.KF RealFP.Grid

set_option linter.concreteInstances false

namespace RealFP.Grid

/-- One root's chain decodes (`chainOpen` is `some`) and every closed leaf passes `leafOKX`. -/
def rootChainOK [ExtTbl] {P : XProb} {Ts : List XTab} (D : XData P Ts) (r : Nat × List KI)
    (passes : List (List PTree)) : Bool :=
  match chainOpen splitOK kLower kUpper CLeaf.isOpen passes [r.2] with
  | some (ls, _) => ls.all (leafOKX D)
  | none => false

/-- The open boxes one root's chain leaves (preorder of its last pass). -/
def rootChainOpens (r : Nat × List KI) (passes : List (List PTree)) : List (List KI) :=
  match chainOpen splitOK kLower kUpper CLeaf.isOpen passes [r.2] with
  | some (_, os) => os
  | none => []

/-- A stage: one chain per root, every root accepted. -/
def stageOK [ExtTbl] {P : XProb} {Ts : List XTab} (D : XData P Ts) :
    List (Nat × List KI) → List (List (List PTree)) → Bool
  | [], [] => true
  | r :: rs, c :: cs => rootChainOK D r c && stageOK D rs cs
  | _, _ => false

/-- The open boxes of a stage, in root order. -/
def stageOpens : List (Nat × List KI) → List (List (List PTree)) → List (List KI)
  | r :: rs, c :: cs => rootChainOpens r c ++ stageOpens rs cs
  | _, _ => []

/-- The N=6 convention for a root left open: its chain is one pass-1 tree that is a single `open`
record (the driver's `openMode = stub` enforces this; soundness does not need it). -/
def isOpenStub : List (List PTree) → Bool
  | [[.leaf .opn]] => true
  | _ => false

/-- A manifest entry: the root position it is for and that root's chain (decoded chunks). -/
structure SEntry where
  k : Nat
  passes : List (List PTree)

/-- The chains of a sharded stage over `n` roots, overrides winning. -/
def shardChains (n : Nat) (base ovr : List SEntry) : Option (List (List (List PTree))) :=
  (resolveKeys n (base.map (·.k)) (ovr.map (·.k))).map fun a =>
    a.toList.map fun (o, i) => if o then (ovr.getD i ⟨0, []⟩).passes else (base.getD i ⟨0, []⟩).passes

/-- **A sharded stage is accepted**: the entries resolve and the stage passes `stageOK`. -/
def shardStageOK [ExtTbl] {P : XProb} {Ts : List XTab} (D : XData P Ts) (roots : List (Nat × List KI))
    (base ovr : List SEntry) : Bool :=
  match shardChains roots.length base ovr with
  | some cs => stageOK D roots cs
  | none => false

/-- The open boxes a sharded stage leaves for the next stage. -/
def shardOpens (roots : List (Nat × List KI)) (base ovr : List SEntry) : List (List KI) :=
  match shardChains roots.length base ovr with
  | some cs => stageOpens roots cs
  | none => roots.map Prod.snd

end RealFP.Grid

namespace RealFP.Grid

variable {P : XProb} {Ts : List XTab}

theorem rootChainOK_sound (D : XData P Ts) (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T)
    (r : Nat × List KI) (c : List (List PTree)) (h : rootChainOK D r c = true) :
    ∀ xs, KMem r.2 xs → XHolds P Ts xs ∨ ∃ o ∈ rootChainOpens r c, KMem o xs := by
  intro xs hx
  unfold rootChainOK at h
  unfold rootChainOpens
  cases hc : chainOpen splitOK kLower kUpper CLeaf.isOpen c [r.2] with
  | none => rw [hc] at h; simp at h
  | some p =>
    obtain ⟨ls, os⟩ := p
    rw [hc] at h
    exact campaignOpen_soundXD D hT hR c [r] ls os hc h r (List.mem_singleton_self _) xs hx

theorem stage_sound (D : XData P Ts) (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T) :
    ∀ (roots : List (Nat × List KI)) (cs : List (List (List PTree))), stageOK D roots cs = true →
      ∀ r ∈ roots, ∀ xs, KMem r.2 xs → XHolds P Ts xs ∨ ∃ o ∈ stageOpens roots cs, KMem o xs
  | [], _, _, r, hr, _, _ => by simp at hr
  | r0 :: rs, [], h, _, _, _, _ => by simp [stageOK] at h
  | r0 :: rs, c :: cs, h, r, hr, xs, hx => by
    simp only [stageOK, Bool.and_eq_true] at h
    simp only [stageOpens, List.mem_append]
    rcases List.mem_cons.1 hr with rfl | hr
    · rcases rootChainOK_sound D hT hR r c h.1 xs hx with h1 | ⟨o, ho, hox⟩
      · exact Or.inl h1
      · exact Or.inr ⟨o, Or.inl ho, hox⟩
    · rcases stage_sound D hT hR rs cs h.2 r hr xs hx with h1 | ⟨o, ho, hox⟩
      · exact Or.inl h1
      · exact Or.inr ⟨o, Or.inr ho, hox⟩

/-- `stageOK` is the conjunction over the roots (what the parallel driver evaluates). -/
theorem stageOK_iff (D : XData P Ts) :
    ∀ (roots : List (Nat × List KI)) (cs : List (List (List PTree))),
      stageOK D roots cs = true ↔ roots.length = cs.length ∧ ∀ p ∈ roots.zip cs, rootChainOK D p.1 p.2 = true
  | [], [] => by simp [stageOK]
  | [], _ :: _ => by simp [stageOK]
  | _ :: _, [] => by simp [stageOK]
  | r :: rs, c :: cs => by
    simp only [stageOK, Bool.and_eq_true, stageOK_iff D rs cs, List.length_cons, List.zip_cons_cons,
      List.mem_cons, forall_eq_or_imp, Nat.add_right_cancel_iff]
    tauto

/-- **Sharded stage**: every point of a root satisfies `XHolds` or lies in a listed open box. -/
theorem shard_sound (D : XData P Ts) (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T)
    (roots : List (Nat × List KI)) (base ovr : List SEntry) (h : shardStageOK D roots base ovr = true) :
    ∀ r ∈ roots, ∀ xs, KMem r.2 xs → XHolds P Ts xs ∨ ∃ o ∈ shardOpens roots base ovr, KMem o xs := by
  unfold shardStageOK at h
  unfold shardOpens
  cases hs : shardChains roots.length base ovr with
  | none => rw [hs] at h; simp at h
  | some cs =>
    rw [hs] at h
    exact stage_sound D hT hR roots cs h

/-- An accepted sharded stage as a `Stage` (wip-n6-stages): domain = the roots, claim = `XHolds P Ts`,
remainder = the open boxes `shardOpens`. -/
def shardStage (D : XData P Ts) (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T)
    (roots : List (Nat × List KI)) (base ovr : List SEntry) (h : shardStageOK D roots base ovr = true) :
    Stage (List ℝ) where
  dom := InSome kiSys (roots.map Prod.snd)
  claim := XHolds P Ts
  rest := InSome kiSys (shardOpens roots base ovr)
  valid xs := fun ⟨b, hb, hx⟩ => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hb
    rcases shard_sound D hT hR roots base ovr h r hr xs hx with h1 | ⟨o, ho, hox⟩
    · exact Or.inl h1
    · exact Or.inr ⟨o, ho, hox⟩

/-- **Sharded stage, then later passes** (reduces to `campaign_soundXD`). -/
theorem shard_then_sound (D : XData P Ts) (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T)
    (roots : List (Nat × List KI)) (base ovr : List SEntry) (h : shardStageOK D roots base ovr = true)
    (passes : List (List PTree)) (opens' : List (Nat × List KI)) (ho : opens'.map Prod.snd = shardOpens roots base ovr)
    (ls : List (List KI × CLeaf)) (hc : campaignLeavesD passes opens' = some ls) (hl : ls.all (leafOKX D) = true) :
    ∀ r ∈ roots, ∀ xs, KMem r.2 xs → XHolds P Ts xs := by
  intro r hr xs hx
  rcases shard_sound D hT hR roots base ovr h r hr xs hx with h1 | ⟨o, hom, hox⟩
  · exact h1
  · rw [← ho] at hom
    obtain ⟨o', ho', rfl⟩ := List.mem_map.1 hom
    exact campaign_soundXD D hT hR passes opens' ls hc hl o' ho' xs hox

end RealFP.Grid
