/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RealFPGridX.XPureBatch
import RealFPGridXSound.XPure

/-! # Soundness of the batched format-5X checker (`iv-tape`, `iv-gpu`)

* `proveXPureTape`, `proveCampaignXTape`: `iv-tape` soundness (0 `sorry`, standard axioms only).
* `proveXPureGpu`, `proveCampaignXGpu`: `iv-gpu` soundness (0 `sorry`, reuses the single GPU
  axiom `RealFP.Grid.VPure.gpu_tape_batch_trusted`). -/

open Interval64 Interval64.Spec Interval64.KF RealFP.Grid RealFP.Grid.WPure RealFP.Grid.VPure

namespace RealFP.Grid.XP

set_option linter.concreteInstances false

/-- **`iv-tape` soundness for format-5X** (rational boxes). -/
theorem proveXPureTape {P : XProb} {Ts : List XTab} (D : XPDataB P Ts)
    (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T)
    (bs : List (ℚ × ℚ)) (l0 : Nat) (hex : String)
    (h : checkGridXPureTape D l0 hex ((boxes bs).map toIC) = true)
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : XHolds P Ts xs :=
  proveXPure D.base hT hR bs l0 hex (checkGridXPureTape_sound D l0 hex _ h) xs hxs

/-- **`iv-gpu` soundness for format-5X** (rational boxes; uses
`RealFP.Grid.VPure.gpu_tape_batch_trusted`). -/
theorem proveXPureGpu {P : XProb} {Ts : List XTab} (D : XPDataB P Ts)
    (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T)
    (bs : List (ℚ × ℚ)) (l0 : Nat) (hex : String)
    (h : checkGridXPureGpu D l0 hex ((boxes bs).map toIC) = true)
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : XHolds P Ts xs :=
  proveXPure D.base hT hR bs l0 hex (checkGridXPureGpu_sound D l0 hex _ h) xs hxs

/-- **`iv-tape` campaign soundness** (cross-tree batched). -/
theorem proveCampaignXTape {P : XProb} {Ts : List XTab} (D : XPDataB P Ts)
    (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T)
    (bs : List (ℚ × ℚ)) (passes : List (List PTree)) (ls : List (List KI × CLeaf))
    (hc : campaignLeaves passes (boxes bs) = some ls) (hl : leavesOKTape D ls = true)
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : XHolds P Ts xs :=
  proveCampaignX D.base hT hR bs passes ls hc (leavesOKTape_sound D ls hl) xs hxs

/-- **`iv-gpu` campaign soundness** (cross-tree batched; uses
`RealFP.Grid.VPure.gpu_tape_batch_trusted`). -/
theorem proveCampaignXGpu {P : XProb} {Ts : List XTab} (D : XPDataB P Ts)
    (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T)
    (bs : List (ℚ × ℚ)) (passes : List (List PTree)) (ls : List (List KI × CLeaf))
    (hc : campaignLeaves passes (boxes bs) = some ls) (hl : leavesOKGpu D ls = true)
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : XHolds P Ts xs :=
  proveCampaignX D.base hT hR bs passes ls hc (leavesOKGpu_sound D ls hl) xs hxs

end RealFP.Grid.XP
