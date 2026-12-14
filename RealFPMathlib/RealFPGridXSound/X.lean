import RealFPGridXSound.Tab
import RealFPGridXSound.Refine
import RealFPGridX.X

/-! # Soundness of the format-5 checker (DRAFT, N=6 minimal build)

* `XHolds P Ts xs`: some plain atom holds (`AnyHolds P.as xs`), or some tab atom's statement
  (`TabHolds`, docs/N6-draft.md §3.4) holds for its table, or for some family some row `r` has
  every atom holding at `xs ++ ys` for every `ys` in the row's box (§3.5).
* `checkX_sound`: an accepted `checkX` on a box gives `XHolds` at every point of the box, given
  `TabCert` for every table (and the header checks).
* `proveX`: from the C check `checkGridXT` (or the spec `checkGridX`) on rational boxes.
* (wip-n6-fine) The fine leaf: the same statement as the tab leaf (`fineOK_sound`), given
  `RefCertO` for every table (`RefCert` for its refinement, if any; `noRefs` when none has one). -/

open Interval64 Interval64.Spec Interval64.KF RealFP.Grid

namespace RealFP.Grid

set_option linter.concreteInstances false

/-- The statement of tab atom `ta` at `xs`, with table `T`. -/
def TabAtomHolds (ta : TabAtom) (T : XTab) (xs : List ℝ) : Prop :=
  match ta.ax with
  | [(s0, y0, x0, g0), (s1, y1, x1, g1)] =>
    TabHolds T.qs T.hdr g0 g1 (ta.w.denote xs) (s0.denote xs) (y0.denote xs) (x0.denote xs)
      (s1.denote xs) (y1.denote xs) (x1.denote xs)
  | _ => False

/-- The statement of a family at `xs`: some row whose every point `ys` makes all atoms hold at
`xs ++ ys`. -/
def FamHolds (F : FamAtoms) (xs : List ℝ) : Prop :=
  ∃ (r : Nat) (row : List KI), F.rows[r]? = some row ∧ ∀ ys : List ℝ,
    List.Forall₂ (fun y Y => y ∈ (toI Y).toSet) ys row → ∀ a ∈ F.as, a.Holds (xs ++ ys)

/-- What a format-5 certificate proves at a point. -/
def XHolds (P : XProb) (Ts : List XTab) (xs : List ℝ) : Prop :=
  AnyHolds P.as xs ∨ (∃ ta ∈ P.tabs, ∃ T, Ts[ta.tab]? = some T ∧ TabAtomHolds ta T xs) ∨
    ∃ F ∈ P.fams, FamHolds F xs

/-- A table's refinement, if any, is certified (`RefCert`, `RealFPGridXSound/Refine.lean`). -/
def RefCertO (T : XTab) : Prop := ∀ Rf, T.ref = some Rf → RefCert T.qs T.hdr Rf

theorem refCertO_of_none {T : XTab} (h : T.ref = none) : RefCertO T := fun Rf hR => by
  rw [h] at hR; cases hR

/-- Tables without refinements (e.g. `noRefs rfl`). -/
theorem noRefs {Ts : List XTab} (h : Ts.all (fun T => T.ref.isNone) = true) : ∀ T ∈ Ts, RefCertO T :=
  fun T hT => refCertO_of_none (Option.isNone_iff_eq_none.1 (List.all_eq_true.1 h T hT))

/-- The natural enclosure of an expression at a box contains its value. -/
theorem mem_evalFE {env : List KI} {xs : List ℝ} (hw : ∀ X ∈ env, WF X)
    (hxs : List.Forall₂ (fun x X => x ∈ (toI X).toSet) xs env) (e : IExpr) :
    e.denote xs ∈ (evalFE (env.map toIC) (compile e)).toSet := by
  rw [evalFE_map hw e]; exact (memK hw hxs e).1

theorem checkX_split_map (P : XProb) (Ts : List XTab) (i m : Nat) (l r : XCert) (env : List KI) :
    checkX P Ts (.split i m l r) (env.map toIC) =
      (!isNaN m && Nat.blt m (2 ^ 64) &&
        checkX P Ts l ((env.set i ⟨(env.getD i zeroK).lo, m⟩).map toIC) &&
        checkX P Ts r ((env.set i ⟨m, (env.getD i zeroK).hi⟩).map toIC)) := by
  simp only [checkX, getD_map_toIC, List.map_set]
  rfl

theorem tabOK_sound {P : XProb} {Ts : List XTab} {t : Nat} {env : List KI} {xs : List ℝ}
    (hT : ∀ T ∈ Ts, T.hdr.ok = true ∧ TabCert T.qs T.hdr T.L) (hw : ∀ X ∈ env, WF X)
    (hxs : List.Forall₂ (fun x X => x ∈ (toI X).toSet) xs env)
    (h : tabOK P Ts t (env.map toIC) = true) :
    ∃ ta ∈ P.tabs, ∃ T, Ts[ta.tab]? = some T ∧ TabAtomHolds ta T xs := by
  unfold tabOK at h
  cases hta : P.tabs[t]? with
  | none => simp [hta] at h
  | some ta =>
    simp only [hta] at h
    cases hT' : Ts[ta.tab]? with
    | none => simp [hT'] at h
    | some T =>
      simp only [hT'] at h
      refine ⟨ta, List.mem_of_getElem? hta, T, hT', ?_⟩
      obtain ⟨hok, hc⟩ := hT T (List.mem_of_getElem? hT')
      unfold TabAtomHolds
      split at h
      · rename_i s0 y0 x0 g0 s1 y1 x1 g1 hax
        rw [hax]
        exact tabLeafCore_sound hok hc h (mem_evalFE hw hxs _) (mem_evalFE hw hxs _)
          (mem_evalFE hw hxs _) (mem_evalFE hw hxs _) (mem_evalFE hw hxs _) (mem_evalFE hw hxs _)
          (mem_evalFE hw hxs _)
      · simp at h

theorem fineOK_sound {P : XProb} {Ts : List XTab} {t : Nat} {env : List KI} {xs : List ℝ}
    (hT : ∀ T ∈ Ts, T.hdr.ok = true ∧ TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T)
    (hw : ∀ X ∈ env, WF X) (hxs : List.Forall₂ (fun x X => x ∈ (toI X).toSet) xs env)
    (h : fineOK P Ts t (env.map toIC) = true) :
    ∃ ta ∈ P.tabs, ∃ T, Ts[ta.tab]? = some T ∧ TabAtomHolds ta T xs := by
  unfold fineOK at h
  cases hta : P.tabs[t]? with
  | none => simp [hta] at h
  | some ta =>
    simp only [hta] at h
    cases hT' : Ts[ta.tab]? with
    | none => simp [hT'] at h
    | some T =>
      simp only [hT'] at h
      cases hRf : T.ref with
      | none => simp [hRf] at h
      | some Rf =>
        simp only [hRf] at h
        refine ⟨ta, List.mem_of_getElem? hta, T, hT', ?_⟩
        have hm := List.mem_of_getElem? hT'
        obtain ⟨hok, hc⟩ := hT T hm
        have hr := hR T hm Rf hRf
        unfold TabAtomHolds
        split at h
        · rename_i s0 y0 x0 g0 s1 y1 x1 g1 hax
          rw [hax]
          exact fineLeaf_sound hok hc hr h (mem_evalFE hw hxs _) (mem_evalFE hw hxs _)
            (mem_evalFE hw hxs _) (mem_evalFE hw hxs _) (mem_evalFE hw hxs _) (mem_evalFE hw hxs _)
            (mem_evalFE hw hxs _)
        · simp at h

theorem famOK_sound {P : XProb} {f r : Nat} {env : List KI} {xs : List ℝ}
    (hw : ∀ X ∈ env, WF X) (hxs : List.Forall₂ (fun x X => x ∈ (toI X).toSet) xs env)
    (h : famOK P f r (env.map toIC) = true) : ∃ F ∈ P.fams, FamHolds F xs := by
  unfold famOK at h
  cases hF : P.fams[f]? with
  | none => simp [hF] at h
  | some F =>
    simp only [hF] at h
    cases hr : F.rows[r]? with
    | none => simp [hr] at h
    | some row =>
      simp only [hr, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨hrow, has⟩ := h
      refine ⟨F, List.mem_of_getElem? hF, r, row, hr, fun ys hys a ha => ?_⟩
      have hw' : ∀ X ∈ env ++ row, WF X := by
        intro X hX
        rcases List.mem_append.1 hX with hX | hX
        · exact hw X hX
        · have := hrow X hX
          simp only [rowOK, Bool.and_eq_true, Nat.blt_eq] at this
          exact ⟨this.1, this.2⟩
      have hxs' : List.Forall₂ (fun x X => x ∈ (toI X).toSet) (xs ++ ys) (env ++ row) :=
        List.rel_append hxs hys
      have hg := has a ha
      rw [← List.map_append, evalFE_map hw' a.e] at hg
      have m := memK hw' hxs' a.e
      rw [bitsOf_toI m.2] at hg
      exact a.g_sound _ m.2 (a.g_canon _ _ hg) _ m.1

/-- **Soundness of the format-5 checker.** -/
theorem checkX_sound (P : XProb) (Ts : List XTab)
    (hT : ∀ T ∈ Ts, T.hdr.ok = true ∧ TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T) :
    ∀ (c : XCert) (env : List KI) (xs : List ℝ), (∀ X ∈ env, WF X) →
      List.Forall₂ (fun x X => x ∈ (toI X).toSet) xs env →
      checkX P Ts c (env.map toIC) = true → XHolds P Ts xs := by
  intro c
  induction c with
  | plain v =>
    intro env xs hw hxs h
    obtain ⟨j, a, hj, -, hh⟩ := checkV_sound P.as v none env xs hw hxs h
    exact Or.inl (anyHolds_of_mem hj hh)
  | split i m l r ihl ihr =>
    intro env xs hw hxs h
    rw [checkX_split_map] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨hn, hm⟩, hcl⟩, hcr⟩ := h
    have hm' : m < 2 ^ 64 := Nat.blt_eq ▸ hm
    have hwi := getD_wf hw i
    have hx := RealFP.getD_mem_toI hxs i
    generalize env.getD i zeroK = X at hx hwi hcl hcr
    rcases RealFP.split_mem (lo := X.lo) (hi := X.hi) hm' hn hx with h1 | h1
    · exact ihl (env.set i ⟨X.lo, m⟩) xs (set_wf hw i (Y := ⟨X.lo, m⟩) ⟨hwi.1, hm'⟩)
        (RealFP.forall2_set hxs i (Y := ⟨X.lo, m⟩) h1) hcl
    · exact ihr (env.set i ⟨m, X.hi⟩) xs (set_wf hw i (Y := ⟨m, X.hi⟩) ⟨hm', hwi.2⟩)
        (RealFP.forall2_set hxs i (Y := ⟨m, X.hi⟩) h1) hcr
  | tab t =>
    intro env xs hw hxs h
    exact Or.inr (Or.inl (tabOK_sound hT hw hxs h))
  | fine t =>
    intro env xs hw hxs h
    exact Or.inr (Or.inl (fineOK_sound hT hR hw hxs h))
  | fam f r =>
    intro env xs hw hxs h
    exact Or.inr (Or.inr (famOK_sound hw hxs h))
  | auto =>
    intro env xs hw hxs h
    simp only [checkX, autoOK, Bool.or_eq_true, List.any_eq_true] at h
    rcases h with ⟨j, -, hj⟩ | ⟨t, -, ht⟩
    · obtain ⟨j', a, hj', -, hh⟩ := checkV_sound P.as (.leaf j .nat) none env xs hw hxs hj
      exact Or.inl (anyHolds_of_mem hj' hh)
    · exact Or.inr (Or.inl (tabOK_sound hT hw hxs ht))
  | bad => intro env xs _ _ h; simp [checkX] at h

/-- **[D4]** The auto leaf: an accepted auto leaf means some plain atom's natural leaf or some tab
leaf passes (so the existing leaf soundness applies). -/
theorem autoOK_cases [ExtTbl] {P : XProb} {Ts : List XTab} {env : List Interval64}
    (h : autoOK P Ts env = true) :
    (∃ j < P.as.length, checkV P.as none (.leaf j .nat) env = true) ∨
      ∃ t < P.tabs.length, tabOK P Ts t env = true := by
  simp only [autoOK, Bool.or_eq_true, List.any_eq_true, List.mem_range] at h
  exact h

/-- A valid table has a valid header. -/
theorem XTab.ok_hdr {T : XTab} (h : T.ok = true) : T.hdr.ok = true := by
  simp only [XTab.ok, Bool.and_eq_true] at h
  exact h.1.1.1

/-- **Format 5 on rational boxes**: an accepted `checkGridX` (the specification) and certified
tables give `XHolds` at every point of the box. -/
theorem proveXSpec (P : XProb) (Ts : List XTab) (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T)
    (bs : List (ℚ × ℚ)) (l0 : Nat) (hex : String)
    (h : checkGridX P Ts l0 hex ((boxes bs).map toIC) = true)
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : XHolds P Ts xs := by
  simp only [checkGridX, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hok, -⟩, -⟩, hc⟩ := h
  refine checkX_sound P Ts (fun T hTm => ⟨?_, hT T hTm⟩) hR _ _ xs (boxes_wf bs)
    (RealFP.boxes_mem hxs) hc
  have := hok T hTm
  exact XTab.ok_hdr this

/-- **Format 5 from the C checker** (`checkGridXT`, `native_decide`). -/
theorem proveX {P : XProb} {Ts : List XTab} (D : XData P Ts) (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T)
    (bs : List (ℚ × ℚ)) (l0 : Nat) (hex : String)
    (h : checkGridXT D l0 hex ((boxes bs).map toIC) = true)
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : XHolds P Ts xs :=
  proveXSpec P Ts hT hR bs l0 hex h xs hxs

end RealFP.Grid
