/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RealFPGridN6NDGenPure.Final
import RealFPGridN6FineCertPure
import RealFPGridN6Sound.Problem6Stages

/-! # The N=6 campaign on box0 by the pure-Lean checker (opt-in; choices (2) and (3))

The pure counterpart of `RealFPGridN6NDFull.lean`: the same campaign (stage 0, the 187 bulk shards, the 5 near-root
chains, the links), from the generated, gitignored modules `RealFPGridN6NDGenPure.*` (`sphere-packing/n6/realfp/gen_ndfull.py --pure`,
which checks every sha256 first), checked by the pure-Lean format-5 checker `XP.ND.ndRange` / `XP.ND.ndLeafRange`
(RealFPGridND/CheckPure.lean; soundness RealFPGridNDSound/NDPure.lean), over the pure table modules. No module here
imports a C grid checker. Which interval arithmetic the compiled checker runs on is a build setting
(`IV64_BACKEND=pure`: choice (2); normal build: choice (3), C interval kernels).

`n6_campaign_box0_pure` has the statement shape of `RealFP.N6.NDFull.n6_campaign_box0` with `tab_d2_pure` for `tab_d2`;
`tab_d2_pure.qs = RealFP.N6.PairTab.qs` and `tab_d2_pure.hdr = hdr6` by `rfl`. Not a default target.

Not built in full (2026-12-16): the pure walk on N=6 roots is roughly 50× the C checker (one bulk root). -/

open Interval64.KF RealFP.Grid RealFP.Grid.ND RealFP.N6 RealFP.N6.P6 RealFP.N6.TabCertD2Pure RealFP.N6.FineCertD2Pure

namespace RealFP.N6.NDFullPure

/-- The 2.5° collar (cos² bound bits `0x3feff833f9e64369`). -/
def c25 : ℚ := (Interval64.Spec.bitsToRat? (0x3feff833f9e64369 : UInt64)).getD 0

theorem c25_le : c25 ≤ ({} : Goals).collar := by decide +kernel

theorem tabD2_eq : RealFPGridN6NDGenPure.tabD2 = tab_d2_pure := rfl
theorem tabD2f_eq : RealFPGridN6NDGenPure.tabD2f = tab_d2f_pure := rfl
theorem Pb_eq : RealFPGridN6NDGenPure.Pb = n6Prob {} := rfl
theorem Pf_eq : RealFPGridN6NDGenPure.Pf = n6Prob { collar := c25 } := rfl
theorem box0K_eq : RealFPGridN6NDGenPure.box0K = box0Bits6.map fun p => (⟨p.1, p.2⟩ : KI) := rfl

/-- **The N=6 campaign theorem (2.5° collar, all of box0), pure-Lean checker.** Every point of box0 satisfies the
N=6 claim with the 2.5° collar and the pair table `tab_d2_pure`. -/
theorem n6_campaign_box0_pure :
    ∀ xs : List ℝ, KMem (box0Bits6.map fun p => (⟨p.1, p.2⟩ : KI)) xs →
      XHolds (n6Prob { collar := c25 }) [tab_d2_pure] xs :=
  RealFPGridN6NDGenPure.final tab_d2_hT (noRefs rfl) tab_d2f_hT tab_d2f_hR
    (fun xs => XHolds (n6Prob { collar := c25 }) [tab_d2_pure] xs)
    (fun _ h => n6_claim_weaken {} c25 c25_le false false [tab_d2_pure] h)
    (fun xs h => (xHolds_d2f_iff _ xs).1 h)

end RealFP.N6.NDFullPure
