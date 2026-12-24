/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RealFPGridN6NDGenGpu.Final
import RealFPGridN6FineCertPure
import RealFPGridN6Sound.Problem6Stages

/-! # The N=6 campaign on box0 by the `iv-gpu` batched GPU flat-tape checker (opt-in)

The `iv-gpu` counterpart of `RealFPGridN6NDFullPure.lean`: the same campaign (stage 0, the 187 bulk
shards, the 5 near-root chains, the links), from the generated gitignored modules
`RealFPGridN6NDGenGpu.*` (`sphere-packing/n6/realfp/gen_ndfull.py --iv-gpu`), checked by `XP.ND.Gpu.ndRange` /
`XP.ND.Gpu.ndLeafRange` (`RealFPGridND/CheckBatch.lean`) over the `--pure` table modules.
Uses standard axioms + `native_decide` + the single GPU axiom `RealFP.Grid.VPure.gpu_tape_batch_trusted`
(0 `sorry`). Not a default target. -/

open Interval64.KF RealFP.Grid RealFP.Grid.ND RealFP.N6 RealFP.N6.P6 RealFP.N6.TabCertD2Pure RealFP.N6.FineCertD2Pure

namespace RealFP.N6.NDFullGpu

/-- The 2.5° collar (cos² bound bits `0x3feff833f9e64369`). -/
def c25 : ℚ := (Interval64.Spec.bitsToRat? (0x3feff833f9e64369 : UInt64)).getD 0

theorem c25_le : c25 ≤ ({} : Goals).collar := by decide +kernel

theorem tabD2_eq : RealFPGridN6NDGenGpu.tabD2 = tab_d2_pure := rfl
theorem tabD2f_eq : RealFPGridN6NDGenGpu.tabD2f = tab_d2f_pure := rfl
theorem Pb_eq : RealFPGridN6NDGenGpu.Pb = n6Prob {} := rfl
theorem Pf_eq : RealFPGridN6NDGenGpu.Pf = n6Prob { collar := c25 } := rfl
theorem box0K_eq : RealFPGridN6NDGenGpu.box0K = box0Bits6.map fun p => (⟨p.1, p.2⟩ : KI) := rfl

/-- **The N=6 campaign theorem (2.5° collar, all of box0), `iv-gpu` checker.** -/
theorem n6_campaign_box0_gpu :
    ∀ xs : List ℝ, KMem (box0Bits6.map fun p => (⟨p.1, p.2⟩ : KI)) xs →
      XHolds (n6Prob { collar := c25 }) [tab_d2_pure] xs :=
  RealFPGridN6NDGenGpu.final tab_d2_hT (noRefs rfl) tab_d2f_hT tab_d2f_hR
    (fun xs => XHolds (n6Prob { collar := c25 }) [tab_d2_pure] xs)
    (fun _ h => n6_claim_weaken {} c25 c25_le false false [tab_d2_pure] h)
    (fun xs h => (xHolds_d2f_iff _ xs).1 h)

end RealFP.N6.NDFullGpu
