import RealFPGridXSound.W
import RealFPGridX.WPureProof
import RealFPGridX.WPureTape

/-! # Soundness of the pure-Lean W checker (PROTOTYPE, wip-purecheck)

`proveWPure`: an accepted `checkGridWPureF` proves `WHolds`, **given `LeafFaith`** (RealFPGridX/WPureProof.lean:
the pure leaf functions equal the specification's). No `sorry`. The remaining work is to discharge `LeafFaith`
for the data `ctxOf D` of `WData.build P Ts` (tape evaluation = tree evaluation). The decoder of the
specification (`decW`, a `partial def`) is not used: `checkW_sound` holds for every tree. -/

open Interval64 Interval64.Spec Interval64.KF RealFP.Grid Finset

namespace RealFP.Grid.WPure

set_option linter.concreteInstances false

theorem proveWPure {P : WProb} {Ts : List XTab} (D : WData P Ts)
    (hF : ∀ C, ctxOf D = some C → LeafFaith P Ts C)
    (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T) (bs : List (ℚ × ℚ)) (l0 : Nat)
    (hex : String) (h : checkGridWPureF D l0 hex ((boxes bs).map toIC) = true)
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : WHolds P Ts xs := by
  obtain ⟨hok, -, -, h'⟩ := checkGridWPureF_true D hF l0 hex _ h
  rcases h' with h' | ⟨c, hc⟩
  · exact proveWSpec P Ts hT hR bs l0 hex h' xs hxs
  · have hok' : ∀ T ∈ Ts, XTab.ok T = true := by
      have := D.okEq
      rw [hok] at this
      exact List.all_eq_true.mp this.symm
    exact checkW_sound P Ts (fun T hTm => ⟨XTab.ok_hdr (hok' T hTm), hT T hTm⟩) hR c _ xs
      (boxes_wf bs) (RealFP.boxes_mem hxs) hc

/-- **Soundness of the pure-Lean W checker, given the builder obligation** (`BuilderOK D`, RealFPGridX/WPureTape.lean:
the prebuilt tapes of `D` evaluate as the expression trees). Every other step is proved: the fuel walk equals the
specification's `checkW` on the decoded tree, the pure leaf rules equal the specification's from the tape facts, and
`checkW_sound` holds for every tree. -/
theorem proveWPure_builder {P : WProb} {Ts : List XTab} (D : WData P Ts) (hB : BuilderOK D)
    (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T) (bs : List (ℚ × ℚ)) (l0 : Nat)
    (hex : String) (h : checkGridWPureF D l0 hex ((boxes bs).map toIC) = true)
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : WHolds P Ts xs :=
  proveWPure D (leafFaith_of_builder hB) hT hR bs l0 hex h xs hxs

#print axioms proveWPure_builder
#print axioms proveWPure

end RealFP.Grid.WPure
