import RealFPGridN6NDGen.S028.Assemble
import RealFPGridN6TabCert

/-! # DRAFT (wip-n6-ndpilot): one shard of the N=6 bulk stage as a `native_decide` theorem

Pilot for turning the campaign's compiled bulk run into Lean theorems (N6-ndpilot.md, sphere-packing; realfp history 5caf049). Shard s028 of the
bulk stage: roots 7000 … 7249 of `pass0/cuts.roots`, their pass-1 chunks (22.4 MB) embedded verbatim in the generated,
gitignored module `RealFPGridN6NDGen.S028.Data` (written by `sphere-packing/n6/realfp/gen_ndcert.py`, which checks every sha256 first).
`expTxt` lists the three roots left open as single-open stubs (7035, 7042, 7043), as in the compiled run.

native_decide: only in the generated `RealFPGridN6NDGen.S028.C*` (one `ndRange … = true` per module) and
`RealFPGridN6NDGen.S028.Opens` (root count and open boxes), and (through `tab_d2_hT`) the table certificate's
`RealFPGridN6TabGen.Rows*` / `Hdr`. This file and `Assemble` add none. -/

open RealFP.Grid RealFP.Grid.ND RealFP.N6 RealFP.N6.P6 RealFP.N6.TabCertD2

namespace RealFP.N6.NDPilot

theorem tabD2_eq : RealFPGridN6NDGen.tabD2 = tab_d2 := rfl
theorem Pb_eq : RealFPGridN6NDGen.Pb = n6Prob {} := rfl

/-- **Pilot (shard s028 of the bulk stage).** Every point of every root of the shard satisfies the bulk-stage
claim `XHolds (n6Prob {}) [tab_d2]` (2.0° collar problem, fnv 7f22e4c5bf7fbd96) or lies in one of the open
boxes listed in `expTxt`. -/
theorem pilot_s028 :
    ∀ r ∈ ndRoots (n6Prob {}).d RealFPGridN6NDGen.S028.rootsTxt, ∀ xs : List ℝ, KMem r.2 xs →
      XHolds (n6Prob {}) [tab_d2] xs ∨
        ∃ o ∈ (ndRoots (n6Prob {}).d RealFPGridN6NDGen.S028.expTxt).map Prod.snd, KMem o xs :=
  RealFPGridN6NDGen.S028.cert tab_d2_hT (noRefs rfl)

end RealFP.N6.NDPilot
