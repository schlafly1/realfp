import RealFPGridXSound.W
import RealFPGridX.WPureProof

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

end RealFP.Grid.WPure
