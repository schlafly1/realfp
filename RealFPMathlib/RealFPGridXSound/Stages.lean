import RealFPGridXSound.Roots
import RealFPGrid.Stages

/-! # Format-5 stages (docs/stages.md)

The generic stage composition (`RealFPGrid/Stages.lean`) for format-5 campaigns:

* `campaignOpenD passes roots`: a format-5 campaign over depth-annotated roots (root list
  `draft 2`) whose last pass may keep open leaves: (closed leaves, open boxes).
* `campaignOpen_soundXD`: every root point satisfies `XHolds P Ts` or lies in an open box.
* `xStage`: such a checked campaign as a `Stage (List ℝ)` with claim `XHolds P Ts`.
* Weakening, so that stages with different problems reach one target: `GAtom.Holds_weaken` (a
  goal constant moved outwards), `FamWeaker` / `FamHolds_mono`, `XHolds_mono`,
  `XHolds_weaken_fams` (same plain and tab atoms, weaker families). -/

open Interval64 Interval64.Spec Interval64.KF RealFP.Grid

namespace RealFP.Grid

set_option linter.concreteInstances false

/-- **A campaign with open leaves left** over depth-annotated roots (the depths only decode the
pass-0 chunks, as for `campaignLeavesD`). -/
def campaignOpenD (passes : List (List PTree)) (roots : List (Nat × List KI)) :
    Option (List (List KI × CLeaf) × List (List KI)) :=
  chainOpen splitOK kLower kUpper CLeaf.isOpen passes (roots.map Prod.snd)

/-- A complete campaign is a `campaignOpenD` with no open box. -/
theorem campaignOpenD_of_campaignLeavesD (passes : List (List PTree)) (roots : List (Nat × List KI))
    (ls : List (List KI × CLeaf)) (h : campaignLeavesD passes roots = some ls) :
    campaignOpenD passes roots = some (ls, []) :=
  chainOpen_of_chainLeaves _ _ _ _ passes _ ls h

/-- **Soundness of a format-5 campaign with open leaves**: at every point of every root,
`XHolds P Ts` holds or the point lies in an open box. -/
theorem campaignOpen_soundXD {P : XProb} {Ts : List XTab} (D : XData P Ts)
    (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T) (passes : List (List PTree))
    (roots : List (Nat × List KI)) (ls : List (List KI × CLeaf)) (opens : List (List KI))
    (hc : campaignOpenD passes roots = some (ls, opens)) (hl : ls.all (leafOKX D) = true) :
    ∀ r ∈ roots, ∀ xs, KMem r.2 xs → XHolds P Ts xs ∨ ∃ o ∈ opens, KMem o xs :=
  fun r hr xs hx => chainOpen_sound kiSys CLeaf.isOpen (XHolds P Ts) passes (roots.map Prod.snd) ls
    opens (by exact hc) (fun p hp ys hy => leafOKX_sound D hT hR p (List.all_eq_true.1 hl p hp) ys hy) r.2
    (List.mem_map_of_mem hr) xs hx

/-- **A format-5 stage**: domain = the roots, claim = `XHolds P Ts`, remainder = the open boxes. -/
def xStage {P : XProb} {Ts : List XTab} (D : XData P Ts) (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T)
    (passes : List (List PTree)) (roots : List (Nat × List KI)) (ls : List (List KI × CLeaf))
    (opens : List (List KI)) (hc : campaignOpenD passes roots = some (ls, opens))
    (hl : ls.all (leafOKX D) = true) : Stage (List ℝ) :=
  boxStage kiSys CLeaf.isOpen (XHolds P Ts) passes (roots.map Prod.snd) ls opens (by exact hc)
    (fun p hp ys hy => leafOKX_sound D hT hR p (List.all_eq_true.1 hl p hp) ys hy)

@[simp] theorem xStage_dom {P : XProb} {Ts : List XTab} (D : XData P Ts) hT hR passes roots ls opens hc
    hl : (xStage (P := P) (Ts := Ts) D hT hR passes roots ls opens hc hl).dom =
      InSome kiSys (roots.map Prod.snd) := rfl
@[simp] theorem xStage_claim {P : XProb} {Ts : List XTab} (D : XData P Ts) hT hR passes roots ls opens
    hc hl : (xStage (P := P) (Ts := Ts) D hT hR passes roots ls opens hc hl).claim = XHolds P Ts := rfl
@[simp] theorem xStage_rest {P : XProb} {Ts : List XTab} (D : XData P Ts) hT hR passes roots ls opens hc
    hl : (xStage (P := P) (Ts := Ts) D hT hR passes roots ls opens hc hl).rest = InSome kiSys opens := rfl

/-- A point of the rational boxes `bs` is in the domain of a stage whose roots contain `boxes bs`
(mode A: stage 0 starts on box0). -/
theorem inSome_boxes {bs : List (ℚ × ℚ)} {roots : List (List KI)} (h : boxes bs ∈ roots)
    {xs : List ℝ} (hxs : RealFP.InBoxes xs bs) : InSome kiSys roots xs :=
  ⟨boxes bs, h, boxes_wf bs, RealFP.boxes_mem hxs⟩

/-! ### Weakening claims -/

/-- Moving an atom's goal constant outwards (down for `≥`, up for `≤`) weakens it. -/
theorem GAtom.Holds_weaken (a : GAtom) (c' : ℚ) (h : if a.upper then a.c ≤ c' else c' ≤ a.c)
    {xs : List ℝ} (ha : a.Holds xs) : ({ a with c := c' } : GAtom).Holds xs := by
  unfold GAtom.Holds GAtom.P at *
  cases hu : a.upper <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at h ha ⊢
  · exact le_trans (by exact_mod_cast h) ha
  · exact le_trans ha (by exact_mod_cast h)

/-- Family `F'` is weaker than `F`: the same rows, and every atom of `F'` follows from some atom
of `F`. -/
def FamWeaker (F F' : FamAtoms) : Prop :=
  F'.rows = F.rows ∧ ∀ a' ∈ F'.as, ∃ a ∈ F.as, ∀ xs, a.Holds xs → a'.Holds xs

theorem FamHolds_mono {F F' : FamAtoms} (h : FamWeaker F F') {xs : List ℝ} (hF : FamHolds F xs) :
    FamHolds F' xs := by
  obtain ⟨r, row, hr, hall⟩ := hF
  refine ⟨r, row, h.1 ▸ hr, fun ys hys a' ha' => ?_⟩
  obtain ⟨a, ha, himp⟩ := h.2 a' ha'
  exact himp _ (hall ys hys a ha)

/-- **Weakening a format-5 claim**, by cases. -/
theorem XHolds_mono {P P' : XProb} {Ts Ts' : List XTab} {xs : List ℝ}
    (hA : AnyHolds P.as xs → XHolds P' Ts' xs)
    (hTab : ∀ ta ∈ P.tabs, ∀ T, Ts[ta.tab]? = some T → TabAtomHolds ta T xs → XHolds P' Ts' xs)
    (hF : ∀ F ∈ P.fams, FamHolds F xs → XHolds P' Ts' xs) :
    XHolds P Ts xs → XHolds P' Ts' xs := by
  rintro (h | ⟨ta, hta, T, hT, h⟩ | ⟨F, hF', h⟩)
  · exact hA h
  · exact hTab ta hta T hT h
  · exact hF F hF' h

/-- **Same plain and tab atoms, weaker families**: the claim of `P` implies the claim of `P'`
(e.g. a wider collar). -/
theorem XHolds_weaken_fams {P P' : XProb} {Ts : List XTab} (has : P'.as = P.as)
    (htabs : P'.tabs = P.tabs) (hf : ∀ F ∈ P.fams, ∃ F' ∈ P'.fams, FamWeaker F F') {xs : List ℝ} :
    XHolds P Ts xs → XHolds P' Ts xs :=
  XHolds_mono (fun h => Or.inl (has ▸ h))
    (fun ta hta T hT h => Or.inr (Or.inl ⟨ta, htabs ▸ hta, T, hT, h⟩))
    (fun F hF h => by
      obtain ⟨F', hF', hw⟩ := hf F hF
      exact Or.inr (Or.inr ⟨F', hF', FamHolds_mono hw h⟩))

/-! ### Two format-5 stages on rational boxes -/

/-- **Two format-5 stages** (mode A): stage 1 (problem `P1`, tables `Ts1`) on roots containing
`boxes bs` leaves the open boxes `opens1`; each of them is a root of stage 2 (problem `P2`,
tables `Ts2`), which leaves nothing open. If both claims imply `Q`, then `Q` holds on `bs`. -/
theorem proveTwoStagesX {P1 P2 : XProb} {Ts1 Ts2 : List XTab} (D1 : XData P1 Ts1)
    (D2 : XData P2 Ts2) (hT1 : ∀ T ∈ Ts1, TabCert T.qs T.hdr T.L) (hR1 : ∀ T ∈ Ts1, RefCertO T)
    (hT2 : ∀ T ∈ Ts2, TabCert T.qs T.hdr T.L) (hR2 : ∀ T ∈ Ts2, RefCertO T) (Q : List ℝ → Prop)
    (hQ1 : ∀ xs, XHolds P1 Ts1 xs → Q xs) (hQ2 : ∀ xs, XHolds P2 Ts2 xs → Q xs)
    (passes1 : List (List PTree)) (roots1 : List (Nat × List KI)) (ls1 : List (List KI × CLeaf))
    (opens1 : List (List KI)) (hc1 : campaignOpenD passes1 roots1 = some (ls1, opens1))
    (hl1 : ls1.all (leafOKX D1) = true)
    (passes2 : List (List PTree)) (roots2 : List (Nat × List KI)) (ls2 : List (List KI × CLeaf))
    (hc2 : campaignOpenD passes2 roots2 = some (ls2, [])) (hl2 : ls2.all (leafOKX D2) = true)
    (hlink : opens1.all (fun o => (roots2.map Prod.snd).contains o) = true)
    (bs : List (ℚ × ℚ)) (h0 : boxes bs ∈ roots1.map Prod.snd)
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : Q xs :=
  two_stages_sound Q (xStage D1 hT1 hR1 passes1 roots1 ls1 opens1 hc1 hl1)
    (xStage D2 hT2 hR2 passes2 roots2 ls2 [] hc2 hl2) (rest_sub_dom_of_all kiSys hlink) (rest_nil kiSys)
    (fun x _ h => hQ1 x h) (fun x _ h => hQ2 x h) xs (inSome_boxes h0 hxs)

end RealFP.Grid
