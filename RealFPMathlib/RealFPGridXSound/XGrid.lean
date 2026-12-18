/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RealFPGridX.XGrid
import RealFPGridXSound.W
import RealFPGridXSound.Roots

/-! # Soundness of the Extended Grid route for format-5 problems

A format-5 certificate accepted by the Extended Grid checker on `WProb.ofX P`
(`checkXGridOfXT`, `checkXGridOfX`, RealFPGridX/XGrid.lean) proves `XHolds P`: `proveW` gives
`WHolds (WProb.ofX P)`, and `wholds_ofX` turns it into `XHolds P`. -/

open Interval64 Interval64.KF RealFP.Grid

namespace RealFP.Grid

/-- **Format 5 through Extended Grid, specification**: an accepted `checkXGridOfX` and certified
tables give `XHolds P` at every point of the box. -/
theorem proveXGridOfXSpec (P : XProb) (Ts : List XTab) (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L)
    (hR : ∀ T ∈ Ts, RefCertO T) (bs : List (ℚ × ℚ)) (l0 : Nat) (hex : String)
    (h : checkXGridOfX P Ts l0 hex ((boxes bs).map toIC) = true)
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : XHolds P Ts xs :=
  (wholds_ofX P Ts xs).1 (proveWSpec (WProb.ofX P) Ts hT hR bs l0 hex h xs hxs)

/-- **Format 5 through Extended Grid, C checker** (`checkXGridOfXT` = `checkGridWT`, `native_decide`). -/
theorem proveXGridOfX {P : XProb} {Ts : List XTab} (D : WData (WProb.ofX P) Ts)
    (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T)
    (bs : List (ℚ × ℚ)) (l0 : Nat) (hex : String)
    (h : checkXGridOfXT D l0 hex ((boxes bs).map toIC) = true)
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : XHolds P Ts xs :=
  proveXGridOfXSpec P Ts hT hR bs l0 hex h xs hxs

/-- A closed campaign leaf accepted by `leafOKXGrid` proves `XHolds P` on its box. -/
theorem leafOKXGrid_sound {P : XProb} {Ts : List XTab} (D : WData (WProb.ofX P) Ts)
    (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T) (p : List KI × CLeaf)
    (h : leafOKXGrid D p = true) : ∀ xs, KMem p.1 xs → XHolds P Ts xs := by
  intro xs ⟨hw, hxs⟩
  obtain ⟨env, k⟩ := p
  cases k with
  | opn => simp [leafOKXGrid] at h
  | job l0 hex =>
    simp only [leafOKXGrid, checkXGridOfXT_eq, checkXGridOfX, checkGridW, Bool.and_eq_true,
      List.all_eq_true] at h
    obtain ⟨⟨⟨hok, -⟩, -⟩, hc⟩ := h
    refine (wholds_ofX P Ts xs).1 ?_
    exact checkW_sound (WProb.ofX P) Ts (fun T hTm => ⟨XTab.ok_hdr (hok T hTm), hT T hTm⟩) hR _ env xs
      hw hxs hc

end RealFP.Grid
