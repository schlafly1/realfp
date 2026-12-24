import RealFPGridN6NDGen.Final
import RealFPGridN6FineCert
import RealFPGridN6Sound.Problem6Stages

/-! # DRAFT (wip-n6-ndfull): the N=6 campaign on box0 from all campaign data, by native_decide

The whole campaign of the realfp N=6 run (N6-ndfull.md, sphere-packing; realfp history 5caf049) as one Lean theorem:

* stage 0: the pass-0 chunk `pass0/cuts.chunk` on box0 (2.0° collar problem `n6Prob {}`, table `tab_d2`); its open
  boxes are exactly the root list `pass0/cuts.roots` (46,572 roots);
* bulk: the 187 shards of pass-1 chunks (with the caproots overrides), same problem; the open boxes left are
  among the 5 stage-2 roots `nearroots/stage2_roots.txt`;
* fine: the multi-pass chains of the 5 near roots (base `nearroots/manifest.txt` with the
  `nearroots/fine/manifest.txt` override) with the 2.5° collar and the refined table `tab_d2f`; nothing open;
* links: box0 is stage 0's root, the root list is the bulk shards' roots in order, the stage-2 list is the fine
  roots in order.

All chunk data is embedded verbatim in the generated, gitignored modules `RealFPGridN6NDGen.*` (written by
`sphere-packing/n6/realfp/gen_ndfull.py`, which checks every sha256 first). native_decide appears only in the generated
check modules (`C*`, `L*`, `Opens`, `Link`) and, through `tab_d2_hT` / `tab_d2f_hT` / `tab_d2f_hR`, in the table
and refinement certificates (`RealFPGridN6TabGen.Rows*` / `Hdr`, `RealFPGridN6FineGen.Recs*` / `Hdr`).
`RealFPGridN6NDFullAudit` checks this. -/

open Interval64.KF RealFP.Grid RealFP.Grid.ND RealFP.N6 RealFP.N6.P6 RealFP.N6.TabCertD2 RealFP.N6.FineCertD2

namespace RealFP.N6.NDFull

/-- The 2.5° collar (cos² bound bits `0x3feff833f9e64369`). -/
def c25 : ℚ := (Interval64.Spec.bitsToRat? (0x3feff833f9e64369 : UInt64)).getD 0

theorem c25_le : c25 ≤ ({} : Goals).collar := by decide +kernel

theorem tabD2_eq : RealFPGridN6NDGen.tabD2 = tab_d2 := rfl
theorem tabD2f_eq : RealFPGridN6NDGen.tabD2f = tab_d2f := rfl
theorem Pb_eq : RealFPGridN6NDGen.Pb = n6Prob {} := rfl
theorem Pf_eq : RealFPGridN6NDGen.Pf = n6Prob { collar := c25 } := rfl
theorem box0K_eq : RealFPGridN6NDGen.box0K = box0Bits6.map fun p => (⟨p.1, p.2⟩ : KI) := rfl

/-- **The N=6 campaign theorem (2.5° collar, all of box0).** Every point of box0 satisfies the N=6 claim
with the 2.5° collar and the pair table `tab_d2`. -/
theorem n6_campaign_box0 :
    ∀ xs : List ℝ, KMem (box0Bits6.map fun p => (⟨p.1, p.2⟩ : KI)) xs →
      XHolds (n6Prob { collar := c25 }) [tab_d2] xs :=
  RealFPGridN6NDGen.final tab_d2_hT (noRefs rfl) tab_d2f_hT tab_d2f_hR
    (fun xs => XHolds (n6Prob { collar := c25 }) [tab_d2] xs)
    (fun _ h => n6_claim_weaken {} c25 c25_le false false [tab_d2] h)
    (fun xs h => (xHolds_d2f_iff _ xs).1 h)

end RealFP.N6.NDFull
