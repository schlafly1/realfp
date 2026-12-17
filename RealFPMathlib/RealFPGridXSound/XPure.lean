/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RealFPGridX.XPure
import RealFPGridXSound.W
import RealFPGridXSound.Shards

/-! # Soundness of the pure-Lean format-5 checker (choices (2) and (3), docs/PHASE3_XPURE.md)

* `checkGridXPureF_holds`: an accepted pure check of a tree on a box proves `XHolds P Ts` at every point
  of the box. The tape validator's verdict gives `BuilderOK` (`WV.builderOK_of_valid`), hence the leaf
  faithfulness of the fuel walk (`leafFaith_of_builder`), hence (`checkGridWPureF_true`) a W tree that the
  specification `checkW` accepts; `checkW_sound` and `wholds_ofX` conclude.
* `proveXPure`: the same on rational boxes; `leafOKXP_sound`: for campaign leaves.
* Copies, with `XPData` / `leafOKXP`, of the campaign, stage and shard drivers
  (RealFPGridXSound/Roots.lean, Stages.lean, Shards.lean), in namespace `RealFP.Grid.XP`. The C-checker
  files are unchanged. -/

open Interval64 Interval64.Spec Interval64.KF RealFP.Grid RealFP.Grid.WPure

set_option linter.concreteInstances false

namespace RealFP.Grid.XP

/-- **Soundness of the pure format-5 check** on a box `env`. -/
theorem checkGridXPureF_holds {P : XProb} {Ts : List XTab} (D : XPData P Ts)
    (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T) (l0 : Nat) (hex : String)
    (env : List KI) (hw : ∀ X ∈ env, WF X) (xs : List ℝ)
    (hxs : List.Forall₂ (fun x X => x ∈ (toI X).toSet) xs env)
    (h : checkGridXPureF D l0 hex (env.map toIC) = true) : XHolds P Ts xs := by
  simp only [checkGridXPureF, Bool.and_eq_true] at h
  have hV : WV.builderValid D.D D.ws = true := by rw [← D.okEq]; exact h.1
  obtain ⟨hok, -, -, h'⟩ := checkGridWPureF_true D.D
    (leafFaith_of_builder (WV.builderOK_of_valid D.D D.ws hV)) l0 hex _ h.2
  have hok' : ∀ T ∈ Ts, XTab.ok T = true := by
    have := D.D.okEq
    rw [hok] at this
    exact List.all_eq_true.mp this.symm
  have hT' : ∀ T ∈ Ts, T.hdr.ok = true ∧ TabCert T.qs T.hdr T.L :=
    fun T hTm => ⟨XTab.ok_hdr (hok' T hTm), hT T hTm⟩
  refine (wholds_ofX P Ts xs).1 ?_
  rcases h' with h' | ⟨c, hc⟩
  · simp only [checkGridW, Bool.and_eq_true] at h'
    exact checkW_sound _ Ts hT' hR _ env xs hw hxs h'.2
  · exact checkW_sound _ Ts hT' hR c env xs hw hxs hc

/-- **The pure format-5 check on rational boxes** (the pure `proveX`). -/
theorem proveXPure {P : XProb} {Ts : List XTab} (D : XPData P Ts)
    (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T) (bs : List (ℚ × ℚ)) (l0 : Nat)
    (hex : String) (h : checkGridXPureF D l0 hex ((boxes bs).map toIC) = true)
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : XHolds P Ts xs :=
  checkGridXPureF_holds D hT hR l0 hex (boxes bs) (boxes_wf bs) xs (RealFP.boxes_mem hxs) h

/-- A closed campaign leaf accepted by `leafOKXP` proves `XHolds` on its box (the pure `leafOKX_sound`). -/
theorem leafOKXP_sound {P : XProb} {Ts : List XTab} (D : XPData P Ts)
    (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T) (p : List KI × CLeaf)
    (h : leafOKXP D p = true) : ∀ xs, KMem p.1 xs → XHolds P Ts xs := by
  intro xs ⟨hw, hxs⟩
  obtain ⟨env, k⟩ := p
  cases k with
  | opn => simp [leafOKXP] at h
  | job l0 hex =>
    simp only [leafOKXP] at h
    exact checkGridXPureF_holds D hT hR l0 hex env hw xs hxs h

/-! ### Campaigns (copies of RealFPGridXSound/Roots.lean with `leafOKXP`) -/

/-- **Format-5 campaign over a root list** (mode B): `XHolds` on every root. -/
theorem campaign_soundX {P : XProb} {Ts : List XTab} (D : XPData P Ts)
    (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T) (passes : List (List PTree)) (roots : List (List KI))
    (ls : List (List KI × CLeaf)) (hc : campaignLeavesN passes roots = some ls)
    (hl : ls.all (leafOKXP D) = true) :
    ∀ env ∈ roots, ∀ xs, KMem env xs → XHolds P Ts xs := by
  intro env henv xs hx
  refine chain_sound kiSys CLeaf.isOpen (XHolds P Ts) passes roots ls hc ?_ env henv xs hx
  intro p hp ys hy
  exact XP.leafOKXP_sound D hT hR p (List.all_eq_true.1 hl p hp) ys hy


/-- **Format-5 campaign on the rational box0** (mode A: pass 0 is the above tree). -/
theorem proveCampaignX {P : XProb} {Ts : List XTab} (D : XPData P Ts)
    (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T) (bs : List (ℚ × ℚ)) (passes : List (List PTree))
    (ls : List (List KI × CLeaf)) (hc : campaignLeaves passes (boxes bs) = some ls)
    (hl : ls.all (leafOKXP D) = true) (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : XHolds P Ts xs :=
  XP.campaign_soundX D hT hR passes [boxes bs] ls hc hl _ (List.mem_singleton_self _) xs
    ⟨boxes_wf bs, RealFP.boxes_mem hxs⟩


/-- **[D4] Campaign over depth-annotated roots**: `XHolds` on every root. -/
theorem campaign_soundXD {P : XProb} {Ts : List XTab} (D : XPData P Ts)
    (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T) (passes : List (List PTree)) (roots : List (Nat × List KI))
    (ls : List (List KI × CLeaf)) (hc : campaignLeavesD passes roots = some ls)
    (hl : ls.all (leafOKXP D) = true) :
    ∀ r ∈ roots, ∀ xs, KMem r.2 xs → XHolds P Ts xs := by
  intro r hr xs hx
  exact XP.campaign_soundX D hT hR passes (roots.map Prod.snd) ls hc hl r.2 (List.mem_map_of_mem hr) xs hx


/-! ### Stages (copies of RealFPGridXSound/Stages.lean) -/

/-- **Soundness of a format-5 campaign with open leaves**: at every point of every root,
`XHolds P Ts` holds or the point lies in an open box. -/
theorem campaignOpen_soundXD {P : XProb} {Ts : List XTab} (D : XPData P Ts)
    (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T) (passes : List (List PTree))
    (roots : List (Nat × List KI)) (ls : List (List KI × CLeaf)) (opens : List (List KI))
    (hc : campaignOpenD passes roots = some (ls, opens)) (hl : ls.all (leafOKXP D) = true) :
    ∀ r ∈ roots, ∀ xs, KMem r.2 xs → XHolds P Ts xs ∨ ∃ o ∈ opens, KMem o xs :=
  fun r hr xs hx => chainOpen_sound kiSys CLeaf.isOpen (XHolds P Ts) passes (roots.map Prod.snd) ls
    opens (by exact hc) (fun p hp ys hy => XP.leafOKXP_sound D hT hR p (List.all_eq_true.1 hl p hp) ys hy) r.2
    (List.mem_map_of_mem hr) xs hx


/-- **A format-5 stage**: domain = the roots, claim = `XHolds P Ts`, remainder = the open boxes. -/
def xStage {P : XProb} {Ts : List XTab} (D : XPData P Ts) (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T)
    (passes : List (List PTree)) (roots : List (Nat × List KI)) (ls : List (List KI × CLeaf))
    (opens : List (List KI)) (hc : campaignOpenD passes roots = some (ls, opens))
    (hl : ls.all (leafOKXP D) = true) : Stage (List ℝ) :=
  boxStage kiSys CLeaf.isOpen (XHolds P Ts) passes (roots.map Prod.snd) ls opens (by exact hc)
    (fun p hp ys hy => XP.leafOKXP_sound D hT hR p (List.all_eq_true.1 hl p hp) ys hy)


@[simp] theorem xStage_dom {P : XProb} {Ts : List XTab} (D : XPData P Ts) hT hR passes roots ls opens hc
    hl : (XP.xStage (P := P) (Ts := Ts) D hT hR passes roots ls opens hc hl).dom =
      InSome kiSys (roots.map Prod.snd) := rfl

@[simp] theorem xStage_claim {P : XProb} {Ts : List XTab} (D : XPData P Ts) hT hR passes roots ls opens
    hc hl : (XP.xStage (P := P) (Ts := Ts) D hT hR passes roots ls opens hc hl).claim = XHolds P Ts := rfl

@[simp] theorem xStage_rest {P : XProb} {Ts : List XTab} (D : XPData P Ts) hT hR passes roots ls opens hc
    hl : (XP.xStage (P := P) (Ts := Ts) D hT hR passes roots ls opens hc hl).rest = InSome kiSys opens := rfl


/-- **Two format-5 stages** (mode A): stage 1 (problem `P1`, tables `Ts1`) on roots containing
`boxes bs` leaves the open boxes `opens1`; each of them is a root of stage 2 (problem `P2`,
tables `Ts2`), which leaves nothing open. If both claims imply `Q`, then `Q` holds on `bs`. -/
theorem proveTwoStagesX {P1 P2 : XProb} {Ts1 Ts2 : List XTab} (D1 : XPData P1 Ts1)
    (D2 : XPData P2 Ts2) (hT1 : ∀ T ∈ Ts1, TabCert T.qs T.hdr T.L) (hR1 : ∀ T ∈ Ts1, RefCertO T)
    (hT2 : ∀ T ∈ Ts2, TabCert T.qs T.hdr T.L) (hR2 : ∀ T ∈ Ts2, RefCertO T) (Q : List ℝ → Prop)
    (hQ1 : ∀ xs, XHolds P1 Ts1 xs → Q xs) (hQ2 : ∀ xs, XHolds P2 Ts2 xs → Q xs)
    (passes1 : List (List PTree)) (roots1 : List (Nat × List KI)) (ls1 : List (List KI × CLeaf))
    (opens1 : List (List KI)) (hc1 : campaignOpenD passes1 roots1 = some (ls1, opens1))
    (hl1 : ls1.all (leafOKXP D1) = true)
    (passes2 : List (List PTree)) (roots2 : List (Nat × List KI)) (ls2 : List (List KI × CLeaf))
    (hc2 : campaignOpenD passes2 roots2 = some (ls2, [])) (hl2 : ls2.all (leafOKXP D2) = true)
    (hlink : opens1.all (fun o => (roots2.map Prod.snd).contains o) = true)
    (bs : List (ℚ × ℚ)) (h0 : boxes bs ∈ roots1.map Prod.snd)
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : Q xs :=
  two_stages_sound Q (XP.xStage D1 hT1 hR1 passes1 roots1 ls1 opens1 hc1 hl1)
    (XP.xStage D2 hT2 hR2 passes2 roots2 ls2 [] hc2 hl2) (rest_sub_dom_of_all kiSys hlink) (rest_nil kiSys)
    (fun x _ h => hQ1 x h) (fun x _ h => hQ2 x h) xs (inSome_boxes h0 hxs)


/-! ### Shards (copies of RealFPGridXSound/Shards.lean) -/

section
variable {P : XProb} {Ts : List XTab}

/-- One root's chain decodes (`chainOpen` is `some`) and every closed leaf passes `leafOKXP`. -/
def rootChainOK [ExtTbl] {P : XProb} {Ts : List XTab} (D : XPData P Ts) (r : Nat × List KI)
    (passes : List (List PTree)) : Bool :=
  match chainOpen splitOK kLower kUpper CLeaf.isOpen passes [r.2] with
  | some (ls, _) => ls.all (leafOKXP D)
  | none => false


/-- A stage: one chain per root, every root accepted. -/
def stageOK [ExtTbl] {P : XProb} {Ts : List XTab} (D : XPData P Ts) :
    List (Nat × List KI) → List (List (List PTree)) → Bool
  | [], [] => true
  | r :: rs, c :: cs => XP.rootChainOK D r c && XP.stageOK D rs cs
  | _, _ => false


/-- **A sharded stage is accepted**: the entries resolve and the stage passes `XP.stageOK`. -/
def shardStageOK [ExtTbl] {P : XProb} {Ts : List XTab} (D : XPData P Ts) (roots : List (Nat × List KI))
    (base ovr : List SEntry) : Bool :=
  match shardChains roots.length base ovr with
  | some cs => XP.stageOK D roots cs
  | none => false


theorem rootChainOK_sound (D : XPData P Ts) (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T)
    (r : Nat × List KI) (c : List (List PTree)) (h : XP.rootChainOK D r c = true) :
    ∀ xs, KMem r.2 xs → XHolds P Ts xs ∨ ∃ o ∈ rootChainOpens r c, KMem o xs := by
  intro xs hx
  unfold XP.rootChainOK at h
  unfold rootChainOpens
  cases hc : chainOpen splitOK kLower kUpper CLeaf.isOpen c [r.2] with
  | none => rw [hc] at h; simp at h
  | some p =>
    obtain ⟨ls, os⟩ := p
    rw [hc] at h
    exact XP.campaignOpen_soundXD D hT hR c [r] ls os hc h r (List.mem_singleton_self _) xs hx


theorem stage_sound (D : XPData P Ts) (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T) :
    ∀ (roots : List (Nat × List KI)) (cs : List (List (List PTree))), XP.stageOK D roots cs = true →
      ∀ r ∈ roots, ∀ xs, KMem r.2 xs → XHolds P Ts xs ∨ ∃ o ∈ stageOpens roots cs, KMem o xs
  | [], _, _, r, hr, _, _ => by simp at hr
  | r0 :: rs, [], h, _, _, _, _ => by simp [XP.stageOK] at h
  | r0 :: rs, c :: cs, h, r, hr, xs, hx => by
    simp only [XP.stageOK, Bool.and_eq_true] at h
    simp only [stageOpens, List.mem_append]
    rcases List.mem_cons.1 hr with rfl | hr
    · rcases XP.rootChainOK_sound D hT hR r c h.1 xs hx with h1 | ⟨o, ho, hox⟩
      · exact Or.inl h1
      · exact Or.inr ⟨o, Or.inl ho, hox⟩
    · rcases XP.stage_sound D hT hR rs cs h.2 r hr xs hx with h1 | ⟨o, ho, hox⟩
      · exact Or.inl h1
      · exact Or.inr ⟨o, Or.inr ho, hox⟩


/-- `XP.stageOK` is the conjunction over the roots (what the parallel driver evaluates). -/
theorem stageOK_iff (D : XPData P Ts) :
    ∀ (roots : List (Nat × List KI)) (cs : List (List (List PTree))),
      XP.stageOK D roots cs = true ↔ roots.length = cs.length ∧ ∀ p ∈ roots.zip cs, XP.rootChainOK D p.1 p.2 = true
  | [], [] => by simp [XP.stageOK]
  | [], _ :: _ => by simp [XP.stageOK]
  | _ :: _, [] => by simp [XP.stageOK]
  | r :: rs, c :: cs => by
    simp only [XP.stageOK, Bool.and_eq_true, XP.stageOK_iff D rs cs, List.length_cons, List.zip_cons_cons,
      List.mem_cons, forall_eq_or_imp, Nat.add_right_cancel_iff]
    tauto


/-- **Sharded stage**: every point of a root satisfies `XHolds` or lies in a listed open box. -/
theorem shard_sound (D : XPData P Ts) (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T)
    (roots : List (Nat × List KI)) (base ovr : List SEntry) (h : XP.shardStageOK D roots base ovr = true) :
    ∀ r ∈ roots, ∀ xs, KMem r.2 xs → XHolds P Ts xs ∨ ∃ o ∈ shardOpens roots base ovr, KMem o xs := by
  unfold XP.shardStageOK at h
  unfold shardOpens
  cases hs : shardChains roots.length base ovr with
  | none => rw [hs] at h; simp at h
  | some cs =>
    rw [hs] at h
    exact XP.stage_sound D hT hR roots cs h


/-- An accepted sharded stage as a `Stage` (wip-n6-stages): domain = the roots, claim = `XHolds P Ts`,
remainder = the open boxes `shardOpens`. -/
def shardStage (D : XPData P Ts) (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T)
    (roots : List (Nat × List KI)) (base ovr : List SEntry) (h : XP.shardStageOK D roots base ovr = true) :
    Stage (List ℝ) where
  dom := InSome kiSys (roots.map Prod.snd)
  claim := XHolds P Ts
  rest := InSome kiSys (shardOpens roots base ovr)
  valid xs := fun ⟨b, hb, hx⟩ => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hb
    rcases XP.shard_sound D hT hR roots base ovr h r hr xs hx with h1 | ⟨o, ho, hox⟩
    · exact Or.inl h1
    · exact Or.inr ⟨o, ho, hox⟩


/-- **Sharded stage, then later passes** (reduces to `XP.campaign_soundXD`). -/
theorem shard_then_sound (D : XPData P Ts) (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T)
    (roots : List (Nat × List KI)) (base ovr : List SEntry) (h : XP.shardStageOK D roots base ovr = true)
    (passes : List (List PTree)) (opens' : List (Nat × List KI)) (ho : opens'.map Prod.snd = shardOpens roots base ovr)
    (ls : List (List KI × CLeaf)) (hc : campaignLeavesD passes opens' = some ls) (hl : ls.all (leafOKXP D) = true) :
    ∀ r ∈ roots, ∀ xs, KMem r.2 xs → XHolds P Ts xs := by
  intro r hr xs hx
  rcases XP.shard_sound D hT hR roots base ovr h r hr xs hx with h1 | ⟨o, hom, hox⟩
  · exact h1
  · rw [← ho] at hom
    obtain ⟨o', ho', rfl⟩ := List.mem_map.1 hom
    exact XP.campaign_soundXD D hT hR passes opens' ls hc hl o' ho' xs hox


end

end RealFP.Grid.XP
