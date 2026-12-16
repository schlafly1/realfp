import RealFPGridXSound.WPure
import RealFPGridX.WTapeCheck

/-! # Soundness of the pure-Lean W checker with the tape validator (wip-purecheck)

`proveWPure_valid`: if the tape validator accepts every prebuilt tape of `D` (`WV.builderValid D ws`, a
`Bool` checked by `native_decide` on the actual data, with witnesses `ws` from the untrusted generator
`WV.genWits`) and the pure checker `checkGridWPureF` accepts the certificate, then `WHolds` holds on the
boxes. No `sorry`; the builder (`WData.build`, `partial def`s) stays unproved and untrusted. -/

open Interval64 Interval64.Spec Interval64.KF RealFP.Grid Finset

namespace RealFP.Grid.WPure

set_option linter.concreteInstances false

theorem proveWPure_valid {P : WProb} {Ts : List XTab} (D : WData P Ts) (ws : Array WV.TWit)
    (hV : WV.builderValid D ws = true)
    (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T) (bs : List (ℚ × ℚ)) (l0 : Nat)
    (hex : String) (h : checkGridWPureF D l0 hex ((boxes bs).map toIC) = true)
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : WHolds P Ts xs :=
  proveWPure_builder D (WV.builderOK_of_valid D ws hV) hT hR bs l0 hex h xs hxs

#print axioms proveWPure_valid

end RealFP.Grid.WPure
