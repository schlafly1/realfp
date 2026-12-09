import RealFPGrid.Pass
import RealFPGrid.DisjSound

/-! # RealFP.Grid: soundness of campaign certificates (`docs/Campaign.md`)

`kiSys`: realfp's boxes (`List KI`, bit patterns, each well formed) as a split system: a split
point that is not NaN and is a 64-bit pattern (`splitOK`) splits the box into two closed boxes
that cover it (`RealFP.split_mem`). With the generic `chain_sound` (`RealFPGrid/Pass.lean`) and
the format-4 soundness `checkV_sound` for the closed leaves:

* `campaign_sound`: if `campaignLeaves passes env0 = some ls` (a well formed chain of passes,
  checked by `decide`/`rfl`) and every closed leaf passes `leafOK` (the C checker, by
  `native_decide`, typically in many files), then some atom holds at every point of `env0`;
* `proveCampaign`: the same on the rational boxes `bs` (`InBoxes xs bs → AnyHolds as xs`).

Standard axioms only (plus the `native_decide` of the leaf checks, as for `proveV`). -/

open Interval64 Interval64.Spec Interval64.KF RealFP.IntervalTactic
open Interval64Proofs.FloatBits

namespace RealFP.Grid

set_option linter.concreteInstances false

/-- Membership of real points in a box of bit patterns (every interval well formed). -/
def KMem (env : List KI) (xs : List ℝ) : Prop :=
  (∀ X ∈ env, WF X) ∧ List.Forall₂ (fun x X => x ∈ (toI X).toSet) xs env

/-- realfp's boxes as a split system. -/
def kiSys : SplitSys (List KI) (List ℝ) Nat Nat where
  mem := KMem
  lower := kLower
  upper := kUpper
  ok := splitOK
  split := by
    intro env xs i m hok hx
    obtain ⟨hw, hxs⟩ := hx
    simp only [splitOK, Bool.and_eq_true, Bool.not_eq_true'] at hok
    obtain ⟨hn, hm⟩ := hok
    have hm' : m < 2 ^ 64 := Nat.blt_eq ▸ hm
    have hwi := getD_wf hw i
    have hxi := RealFP.getD_mem_toI hxs i
    unfold kLower kUpper
    generalize env.getD i zeroK = X at hxi hwi
    rcases RealFP.split_mem (lo := X.lo) (hi := X.hi) hm' hn hxi with h1 | h1
    · exact Or.inl ⟨set_wf hw i (Y := ⟨X.lo, m⟩) ⟨hwi.1, hm'⟩, RealFP.forall2_set hxs i h1⟩
    · exact Or.inr ⟨set_wf hw i (Y := ⟨m, X.hi⟩) ⟨hm', hwi.2⟩, RealFP.forall2_set hxs i h1⟩

/-- A closed leaf that passes `leafOK` proves some atom on its box. -/
theorem leafOK_sound (as : List GAtom) (d : Nat) (p : List KI × CLeaf) (h : leafOK as d p = true) :
    ∀ xs, KMem p.1 xs → AnyHolds as xs := by
  intro xs ⟨hw, hxs⟩
  obtain ⟨env, k⟩ := p
  cases k with
  | opn => simp [leafOK] at h
  | job l0 hex =>
    simp only [leafOK] at h
    rw [checkGridV_eq] at h
    obtain ⟨j, a, hj, -, hh⟩ := checkV_sound as _ none env xs hw hxs h
    exact anyHolds_of_mem hj hh

/-- **Soundness of a campaign certificate** on the box `env0`. -/
theorem campaign_sound (as : List GAtom) (d : Nat) (passes : List (List PTree)) (env0 : List KI)
    (ls : List (List KI × CLeaf)) (hc : campaignLeaves passes env0 = some ls)
    (hl : ls.all (leafOK as d) = true) :
    ∀ xs, KMem env0 xs → AnyHolds as xs := by
  intro xs hx
  refine chain_sound kiSys CLeaf.isOpen (AnyHolds as) passes [env0] ls hc ?_ env0
    (List.mem_singleton_self _) xs hx
  intro p hp ys hy
  exact leafOK_sound as d p (List.all_eq_true.1 hl p hp) ys hy

/-- **A campaign certificate on rational boxes**: some atom holds at every point of `bs`. -/
theorem proveCampaign (as : List GAtom) (bs : List (ℚ × ℚ)) (d : Nat) (passes : List (List PTree))
    (ls : List (List KI × CLeaf)) (hc : campaignLeaves passes (boxes bs) = some ls)
    (hl : ls.all (leafOK as d) = true) (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) :
    AnyHolds as xs :=
  campaign_sound as d passes (boxes bs) ls hc hl xs ⟨boxes_wf bs, RealFP.boxes_mem hxs⟩

/-! ### Format 4c campaigns (`leafOKR`, split rule `sr`) -/

/-- A closed leaf that passes `leafOKR` (any split rule `sr`) proves some atom on its box. -/
theorem leafOKR_sound (as : List GAtom) (d sr : Nat) (p : List KI × CLeaf)
    (h : leafOKR as d sr p = true) : ∀ xs, KMem p.1 xs → AnyHolds as xs := by
  intro xs ⟨hw, hxs⟩
  obtain ⟨env, k⟩ := p
  cases k with
  | opn => simp [leafOKR] at h
  | job l0 hex =>
    simp only [leafOKR] at h
    rw [checkGridV_eq (sr := sr)] at h
    obtain ⟨j, a, hj, -, hh⟩ := checkV_sound as _ none env xs hw hxs h
    exact anyHolds_of_mem hj hh

/-- **Soundness of a campaign certificate** whose sub-certificates use the split rule `sr`. -/
theorem campaign_soundR (as : List GAtom) (d sr : Nat) (passes : List (List PTree))
    (env0 : List KI) (ls : List (List KI × CLeaf)) (hc : campaignLeaves passes env0 = some ls)
    (hl : ls.all (leafOKR as d sr) = true) :
    ∀ xs, KMem env0 xs → AnyHolds as xs := by
  intro xs hx
  refine chain_sound kiSys CLeaf.isOpen (AnyHolds as) passes [env0] ls hc ?_ env0
    (List.mem_singleton_self _) xs hx
  intro p hp ys hy
  exact leafOKR_sound as d sr p (List.all_eq_true.1 hl p hp) ys hy

/-- **A campaign certificate on rational boxes**, split rule `sr` (`1`: format 4c). -/
theorem proveCampaignR (as : List GAtom) (bs : List (ℚ × ℚ)) (d sr : Nat)
    (passes : List (List PTree)) (ls : List (List KI × CLeaf))
    (hc : campaignLeaves passes (boxes bs) = some ls) (hl : ls.all (leafOKR as d sr) = true)
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : AnyHolds as xs :=
  campaign_soundR as d sr passes (boxes bs) ls hc hl xs ⟨boxes_wf bs, RealFP.boxes_mem hxs⟩

/-- `List.all` over a concatenation of groups (for generated proofs: one `native_decide` per
group file). -/
theorem all_append_of {α : Type} (f : α → Bool) (a b : List α) (ha : a.all f = true)
    (hb : b.all f = true) : (a ++ b).all f = true := by
  rw [List.all_append, ha, hb]; rfl

end RealFP.Grid
