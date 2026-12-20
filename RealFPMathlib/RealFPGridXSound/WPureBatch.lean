/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RealFPGridX.WPureBatch
import RealFPGridXSound.WPureValid

/-! # Soundness of the batched format-5W checker (`iv-tape`, `iv-gpu`)

* `proveWPureTape_valid`: `iv-tape` soundness on rational boxes (0 `sorry`, standard axioms only).
* `proveWPureGpu_valid`: `iv-gpu` soundness on rational boxes (0 `sorry`, reuses the single GPU
  axiom `RealFP.Grid.VPure.gpu_tape_batch_trusted`). -/

open Interval64 Interval64.Spec Interval64.KF RealFP.Grid RealFP.Grid.VPure

namespace RealFP.Grid.WPure

set_option linter.concreteInstances false

/-- **`iv-tape` soundness for format-5W** (validated tapes, rational boxes). -/
theorem proveWPureTape_valid {P : WProb} {Ts : List XTab} (D : WData P Ts) (ws : Array WV.TWit)
    (hV : WV.builderValid D ws = true) (pt : PackedTapes)
    (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T)
    (bs : List (ℚ × ℚ)) (l0 : Nat) (hex : String)
    (h : checkGridWPureTape D pt l0 hex ((boxes bs).map toIC) = true)
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : WHolds P Ts xs :=
  proveWPure_valid D ws hV hT hR bs l0 hex (checkGridWPureTape_sound D pt l0 hex _ h) xs hxs

/-- **`iv-gpu` soundness for format-5W** (validated tapes, rational boxes; uses
`RealFP.Grid.VPure.gpu_tape_batch_trusted`). -/
theorem proveWPureGpu_valid {P : WProb} {Ts : List XTab} (D : WData P Ts) (ws : Array WV.TWit)
    (hV : WV.builderValid D ws = true) (pt : PackedTapes)
    (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T)
    (bs : List (ℚ × ℚ)) (l0 : Nat) (hex : String)
    (h : checkGridWPureGpu D pt l0 hex ((boxes bs).map toIC) = true)
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : WHolds P Ts xs :=
  proveWPure_valid D ws hV hT hR bs l0 hex (checkGridWPureGpu_sound D pt l0 hex _ h) xs hxs

end RealFP.Grid.WPure
