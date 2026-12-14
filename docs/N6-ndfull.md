# N=6 campaign as one native_decide theorem (DRAFT, branch wip-n6-ndfull)

> **wip-generic:** the generic parts of this work moved out of the `RealFPGridN6*` names (`RealFPGridX`, `RealFPGridXSound`, `RealFPGridND`, `RealFPGridNDSound`; namespace `RealFP.Grid` instead of `RealFP.N6`); the old module names are re-export shims and the old `RealFP.N6.<name>` names are aliases. See docs/generic-grid.md.

Follows docs/N6-ndpilot.md (one-shard pilot). All campaign data are embedded in generated Lean modules and
checked by `native_decide`; the generic soundness theorems compose them into one theorem.

## Statement (RealFPMathlib/RealFPGridN6NDFull.lean)

```lean
def c25 : ℚ := (Interval64.Spec.bitsToRat? (0x3feff833f9e64369 : UInt64)).getD 0

theorem RealFP.N6.NDFull.n6_campaign_box0 :
    ∀ xs : List ℝ, KMem (box0Bits6.map fun p => (⟨p.1, p.2⟩ : KI)) xs →
      XHolds (n6Prob { collar := c25 }) [tab_d2] xs
```

No hypotheses: the table and refinement certificates are discharged by `tab_d2_hT`, `tab_d2f_hT`,
`tab_d2f_hR`, `noRefs rfl`; the 2.0° bulk claim is weakened to 2.5° (`n6_claim_weaken`, `c25 ≤ collar` by
`decide +kernel`); the fine claim with `tab_d2f` is turned into `tab_d2` by `xHolds_d2f_iff`.

## Structure

* `grid/n6/gen_ndfull.py` (a thin wrapper: the generator is the generic `grid/gen_nd.py`, the N=6 layout `grid/n6/n6_nd_config.py`; the output is byte for byte that of the former monolithic script) writes `RealFPMathlib/RealFPGridN6NDGen/` (gitignored), after sha256 checks of every
  manifest, root list and chunk, and cross-checks of chunk headers, roots and boxes:
  * `Roots`: `rootsAll` (pass0/cuts.roots, 46,572 roots), `stage2Txt` (5 near roots).
  * groups `Z0` (pass-0 chunk on box0), `B000…B186` (bulk shards, caproots overrides), `F7035 F7042 F7043 F8643 F8651`
    (multi-pass fine chains, base manifest + fine override). Per group: `Roots`, `D<j>` (≤ 40 MB parts),
    `Blob`, `C<a>` (`ndRange` over small roots, ≈ 8 MB), `L<i>_<a>` (`ndLeafRange` over the closed leaves of a big
    root: Z0, all fine roots, bulk roots > 16 MB), `Opens` (`ndOpensOK` = root list for Z0, `ndOpensSubOK` ⊆ stage 2
    for bulk, `ndClosedOK` for fine; `ndLeafCount` of big roots), `Assemble` (cert; no native_decide).
  * `Link`: `ndLinkOK` (box0 = Z0's root; root list = bulk roots concatenated; stage 2 = fine roots concatenated).
  * `Final`: `ndCampaign` (no native_decide).
* Generic parts (committed): `RealFPGridND/Check.lean`, `RealFPGridNDSound/ND.lean`.

## Build (this box, 2026-12-13, 4 vCPU / 15 GB, LEAN_NUM_THREADS=3)

    python3 grid/n6/gen_ndfull.py         # 30 s, 1.1 GB RSS, 1450 files, 2.8 GB
    cd RealFPMathlib && LEAN_NUM_THREADS=3 lake build RealFPGridN6NDFull

* 1413 generated modules (372 C, 65 L, 193 Opens, …), 2,879,421,267 bytes of chunk data.
* Wall 35 min 12 s (TabGen/FineGen/Mathlib already built); 5509 s user + 740 s system CPU.
* Peak RSS per lean process 3.9 GB (audit; Final 3.6 GB; largest check module 2.7 GB);
  peak system memory in use 7.5 GB.
* Build output: 5.6 GB oleans + 6.0 GB IR (.c) under .lake/build.

## wip-generic check

The generated tree is unchanged by the module renames (it still imports the shims `RealFPGridN6ND.Check`, `RealFPGridN6NDSound.ND`). The refactored generator reproduced all 1444 files of a full run (2.9 GB) byte for byte against the former script, and matches the 1450 files on disk (the 6 extra there are the pilot shard S028).

## Axioms (RealFPGridN6NDFullAudit)

Audit passed: 1365 theorems; only propext, Classical.choice, Quot.sound and native_decide axioms created in
the generated check modules or the table/refinement certificates; no sorryAx. `n6_campaign_box0`: 775 axioms =
3 standard + 772 native_decide: NDGen C* 372, NDGen L* 65, NDGen Opens 216 (193 open-box checks + 23 leaf
counts), NDGen Link 1, TabGen 51, FineGen 67. (The audit's count line puts Link under "L*": 66.)
