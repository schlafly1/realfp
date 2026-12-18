/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RealFPGridXSound.Refine
import RealFPGrid.Campaign
import RealFPGridX.VPureTab

/-! # Soundness of the pure-Lean format-4 / 4c checker

From `checkGridVPureF_sound` (RealFPGridX/VPure.lean: validated tapes + accepted walk give a tree that `checkV`
accepts) and `checkV_sound` (RealFPGrid/DisjSound.lean), every conclusion of the C-checker theorems:

* `proveVPure`: a format-4 / 4c certificate on rational boxes (as `proveV` / `proveVR`);
* `leafOKRP_sound`, `campaign_soundRP`, `proveCampaignRP`: campaigns (as `leafOKR_sound`, `campaign_soundR`,
  `proveCampaignR`, RealFPGrid/Campaign.lean);
* `cellOK_of_jobP`, `rowsOK_of_checkP`: pair tables (`TabCert`, as `rowsOK_of_check`, RealFPGridXSound/Tab.lean);
* `refCell_of_jobP`, `refRecsOK_of_checkP`: refinements (`RefCert`, as `refRecsOK_of_check`,
  RealFPGridXSound/Refine.lean).

Every theorem takes the validator's verdict `validV qs n A ws = true` (`native_decide` on the actual data). No
`sorry`; `#print axioms`: `propext`, `Classical.choice`, `Quot.sound`. -/

open Interval64 Interval64.Spec Interval64.KF RealFP.Grid RealFP.Grid.WPure

namespace RealFP.Grid.VPure

set_option linter.concreteInstances false

/-- An accepted pure check on a box of well-formed intervals proves some (allowed) atom at every point of it. -/
theorem checkGridVPureF_holds {as : List GAtom} {n : Nat} {A : Array AT} {ws : Array WV.TWit}
    (hV : validV as n A ws = true) {d l0 : Nat} {hex : String} {act : Option Nat} {env : List KI} {sr : Nat}
    (h : checkGridVPureF n as A d l0 hex act (env.map toIC) sr = true) (hw : ∀ X ∈ env, WF X) (xs : List ℝ)
    (hxs : List.Forall₂ (fun x X => x ∈ (toI X).toSet) xs env) : AnyHolds as xs := by
  obtain ⟨t, ht⟩ := checkGridVPureF_sound hV h
  obtain ⟨j, a, hj, -, hh⟩ := checkV_sound as t act env xs hw hxs ht
  exact anyHolds_of_mem hj hh

/-- **Disjunction on the boxes `bs`** from one format-4 (`sr = 0`) or format-4c (`sr = 1`) certificate, checked by the
pure-Lean checker (as `proveV` / `proveVR`). -/
theorem proveVPure (as : List GAtom) (A : Array AT) (ws : Array WV.TWit) (bs : List (ℚ × ℚ))
    (hV : validV as bs.length A ws = true) (d sr : Nat) (hex : String)
    (h : checkGridVPureF bs.length as A d 0 hex none ((boxes bs).map toIC) sr = true)
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : AnyHolds as xs :=
  checkGridVPureF_holds hV h (boxes_wf bs) xs (RealFP.boxes_mem hxs)

/-- One-shot pure-Lean proof of a format-4 (`sr = 0`) or format-4c (`sr = 1`) certificate on
rational boxes (as `proveV` / `proveVR`, for `interval_grid (check := vpure)`): builds and
validates the atom tapes and runs `checkGridVPureF` in one `native_decide`. -/
theorem proveVPureAuto (as : List GAtom) (bs : List (ℚ × ℚ)) (d sr : Nat) (hex : String)
    (h : checkGridVPure bs.length as d sr hex ((boxes bs).map toIC) = true)
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : AnyHolds as xs := by
  simp only [checkGridVPure, Bool.and_eq_true] at h
  exact proveVPure as (buildATs as bs.length) (genWitsV as bs.length (buildATs as bs.length)) bs
    h.1 d sr hex h.2 xs hxs

/-! ### Campaigns -/

theorem leafOKRP_sound {as : List GAtom} {n : Nat} {A : Array AT} {ws : Array WV.TWit}
    (hV : validV as n A ws = true) (d sr : Nat) (p : List KI × CLeaf)
    (h : leafOKRP n as A d sr p = true) : ∀ xs, KMem p.1 xs → AnyHolds as xs := by
  intro xs ⟨hw, hxs⟩
  obtain ⟨env, k⟩ := p
  cases k with
  | opn => simp [leafOKRP] at h
  | job l0 hex =>
    simp only [leafOKRP] at h
    exact checkGridVPureF_holds hV h hw xs hxs

/-- **Soundness of a campaign certificate**, jobs checked by the pure checker (as `campaign_soundR`). -/
theorem campaign_soundRP (as : List GAtom) (n : Nat) (A : Array AT) (ws : Array WV.TWit)
    (hV : validV as n A ws = true) (d sr : Nat) (passes : List (List PTree))
    (env0 : List KI) (ls : List (List KI × CLeaf)) (hc : campaignLeaves passes env0 = some ls)
    (hl : ls.all (leafOKRP n as A d sr) = true) :
    ∀ xs, KMem env0 xs → AnyHolds as xs := by
  intro xs hx
  refine chain_sound kiSys CLeaf.isOpen (AnyHolds as) passes [env0] ls hc ?_ env0
    (List.mem_singleton_self _) xs hx
  intro p hp ys hy
  exact leafOKRP_sound hV d sr p (List.all_eq_true.1 hl p hp) ys hy

/-- **A campaign certificate on rational boxes**, pure checker (as `proveCampaignR`). -/
theorem proveCampaignRP (as : List GAtom) (n : Nat) (A : Array AT) (ws : Array WV.TWit)
    (hV : validV as n A ws = true) (bs : List (ℚ × ℚ)) (d sr : Nat)
    (passes : List (List PTree)) (ls : List (List KI × CLeaf))
    (hc : campaignLeaves passes (boxes bs) = some ls) (hl : ls.all (leafOKRP n as A d sr) = true)
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : AnyHolds as xs :=
  campaign_soundRP as n A ws hV d sr passes (boxes bs) ls hc hl xs ⟨boxes_wf bs, RealFP.boxes_mem hxs⟩

/-! ### Pair tables -/

theorem cellOK_of_jobP {qs : List GAtom} {A : Array AT} {ws : Array WV.TWit} (hV : validV qs 3 A ws = true)
    {Th : TabHdr} {L : String} {i j : Nat} {hx : String}
    (hok : Th.ok = true) (h : checkGridVPureF 3 qs A 3 0 hx none ((cellBox Th L i j).map toIC) 1 = true) :
    CellOK qs Th L i j := by
  intro a b z ha hb hz
  simp only [TabHdr.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, h0⟩, h1⟩, hz64⟩, _⟩ := hok
  simp only [TabAxis.ok, Bool.and_eq_true, decide_eq_true_eq] at h0 h1
  have hw : ∀ X ∈ cellBox Th L i j, WF X := by
    intro X hX
    simp only [cellBox, List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl
    · exact wf_cellI _ _ h0.1.1.1.1.1.1.2 h0.1.1.1.1.1.2
    · exact wf_cellI _ _ h1.1.1.1.1.1.1.2 h1.1.1.1.1.1.2
    · exact ⟨hz64, Nat.mod_lt _ (by decide)⟩
  exact checkGridVPureF_holds hV h hw [a, b, z]
    (List.Forall₂.cons ha (List.Forall₂.cons hb (List.Forall₂.cons hz List.Forall₂.nil)))

theorem rowAux_soundP {qs : List GAtom} {A : Array AT} {ws : Array WV.TWit} (hV : validV qs 3 A ws = true)
    {Th : TabHdr} {L : String} {i : Nat}
    (hok : Th.ok = true) : ∀ (jobs : List String) (j0 : Nat), checkTabRowAuxP qs A Th L i j0 jobs = true →
      ∀ j, j0 ≤ j → j < Th.ax1.n → fb Th.zlo < tabEntry Th L i j → CellOK qs Th L i j := by
  intro jobs
  induction jobs with
  | nil =>
    intro j0 h j hj hjn _
    simp only [checkTabRowAuxP, beq_iff_eq] at h
    omega
  | cons hx t ih =>
    intro j0 h j hj hjn hz
    simp only [checkTabRowAuxP, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · simp only [hz, ↓reduceIte] at h
      exact cellOK_of_jobP hV hok h.1
    · exact ih (j0 + 1) h.2 j hlt hjn hz

/-- **Rows of jobs, pure checker**: an accepted `checkTabRowsP` certifies rows `i0 .. i0 + |rows|` (as
`rowsOK_of_check`; `TabCert qs Th L` is `RowsOK qs Th L 0 Th.ax0.n`). -/
theorem rowsOK_of_checkP {qs : List GAtom} {A : Array AT} {ws : Array WV.TWit} (hV : validV qs 3 A ws = true)
    {Th : TabHdr} {L : String}
    (hok : Th.ok = true) : ∀ (rows : List String) (i0 : Nat), checkTabRowsP qs A Th L i0 rows = true →
      RowsOK qs Th L i0 (i0 + rows.length) := by
  intro rows
  induction rows with
  | nil => intro i0 _; simpa using rowsOK_refl qs Th L i0
  | cons r t ih =>
    intro i0 h
    simp only [checkTabRowsP, Bool.and_eq_true] at h
    have h2 := ih (i0 + 1) h.2
    intro i hi1 hi2
    rcases Nat.eq_or_lt_of_le hi1 with rfl | hlt
    · intro j hj hz
      exact rowAux_soundP hV hok _ 0 h.1 j (Nat.zero_le _) hj hz
    · exact h2 i hlt (by simp only [List.length_cons] at hi2; omega)

/-! ### Refinements -/

theorem refCell_of_jobP {qs : List GAtom} {A : Array AT} {ws : Array WV.TWit} (hV : validV qs 3 A ws = true)
    {Thf : TabHdr} {Rf : XRef} {k a b : Nat} {hx : String}
    (hok : Thf.ok = true) (h : checkGridVPureF 3 qs A 3 0 hx none ((refBox Thf Rf k a b).map toIC) 1 = true) :
    RefCellOK qs Thf Rf k a b := by
  intro x y z hx' hy hz
  simp only [TabHdr.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, h0⟩, h1⟩, hz64⟩, _⟩ := hok
  simp only [TabAxis.ok, Bool.and_eq_true, decide_eq_true_eq] at h0 h1
  have hw : ∀ X ∈ refBox Thf Rf k a b, WF X := by
    intro X hX
    simp only [refBox, List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl
    · exact wf_cellI _ _ h0.1.1.1.1.1.1.2 h0.1.1.1.1.1.2
    · exact wf_cellI _ _ h1.1.1.1.1.1.1.2 h1.1.1.1.1.1.2
    · exact ⟨hz64, Nat.mod_lt _ (by decide)⟩
  exact checkGridVPureF_holds hV h hw [x, y, z]
    (List.Forall₂.cons hx' (List.Forall₂.cons hy (List.Forall₂.cons hz List.Forall₂.nil)))

theorem refRecAux_soundP {qs : List GAtom} {A : Array AT} {ws : Array WV.TWit} (hV : validV qs 3 A ws = true)
    {Thf : TabHdr} {Rf : XRef} {k : Nat}
    (hok : Thf.ok = true) : ∀ (jobs : List String) (t0 : Nat), checkRefRecAuxP qs A Thf Rf k t0 jobs = true →
      ∀ t, t0 ≤ t → t < Rf.sub * Rf.sub →
        fb Thf.zlo < fb (Rf.entry k (t / Rf.sub) (t % Rf.sub)) →
          RefCellOK qs Thf Rf k (t / Rf.sub) (t % Rf.sub) := by
  intro jobs
  induction jobs with
  | nil =>
    intro t0 h t ht htn _
    simp only [checkRefRecAuxP, beq_iff_eq] at h
    omega
  | cons hx rest ih =>
    intro t0 h t ht htn hz
    simp only [checkRefRecAuxP, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le ht with rfl | hlt
    · simp only [hz, ↓reduceIte] at h
      exact refCell_of_jobP hV hok h.1
    · exact ih (t0 + 1) h.2 t hlt htn hz

/-- **Records of jobs, pure checker**: an accepted `checkRefRecsP` certifies records `k0 .. k0 + |recs|` (as
`refRecsOK_of_check`; it is the last conjunct of `RefCert`). -/
theorem refRecsOK_of_checkP {qs : List GAtom} {A : Array AT} {ws : Array WV.TWit} (hV : validV qs 3 A ws = true)
    {Thf : TabHdr} {Rf : XRef}
    (hok : Thf.ok = true) : ∀ (recs : List String) (k0 : Nat), checkRefRecsP qs A Thf Rf k0 recs = true →
      RefRecsOK qs Thf Rf k0 (k0 + recs.length) := by
  intro recs
  induction recs with
  | nil => intro k0 _; simpa using refRecsOK_refl qs Thf Rf k0
  | cons r t ih =>
    intro k0 h
    simp only [checkRefRecsP, Bool.and_eq_true] at h
    have h2 := ih (k0 + 1) h.2
    intro k hk1 hk2
    rcases Nat.eq_or_lt_of_le hk1 with rfl | hlt
    · intro a ha b hb hz
      have hs : 0 < Rf.sub := by omega
      have hta : (a * Rf.sub + b) / Rf.sub = a := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt hb, Nat.zero_add]
      have htb : (a * Rf.sub + b) % Rf.sub = b := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
      have htn : a * Rf.sub + b < Rf.sub * Rf.sub := by nlinarith
      have := refRecAux_soundP hV hok _ 0 h.1 (a * Rf.sub + b) (Nat.zero_le _) htn (by rw [hta, htb]; exact hz)
      rw [hta, htb] at this
      exact this
    · exact h2 k hlt (by simp only [List.length_cons] at hk2; omega)

-- Axioms verified by RealFPGridN6Audit / RealFPGridN6Tests.VPure: [propext, Classical.choice, Quot.sound]

end RealFP.Grid.VPure
