# Refinements of pair tables (the fine leaf)

An `xgrid` (Extended Grid) pair table ([CertificateFormats.md §2.9.4](CertificateFormats.md#294-table-file-realfp-grid-table-1))
can be refined: each coarse cell is divided into `sub × sub` fine cells, and selected coarse cells
store their own fine entries. A **fine leaf** applies the tab-leaf rule on this fine grid, so a
producer can close a box with a finer bound where the coarse table is too weak. This is generic:
it works for any `xgrid` problem whose tables have a refinement.

No existing leaf code or file format changed: the fine leaf uses the tab-atom escape value that was
previously always rejected, so every previously accepted tree decodes as before.

The first use was the N=6 application, with the refinement `tab_fine_v2.refine` (base = `tab_d2`,
sub 4, fine axes 4800 × 4800, 117,128 refined coarse cells = 1,874,048 fine cells). The N=6 results
are kept below as an example.

## 1. Refine file and problem line
`RealFPGridX/RefineIO.lean` (namespace `RealFP.Grid.RefineIO`): `parseRefine` reads
`realfp-grid-refine 1` (checks the header, base, sub, axes, zlo, qs, cells, strictly increasing `C` lines,
finite entries); `refineText` emits it; `refineTab` attaches it to a table (base sha, zlo, sub·n).
`problemTextX` (`RealFPGridX/X.lean`) writes `refine <body sha> <n0f> <n1f> <sub>` right after the
`table` line when the table has a refinement. The file layout is in
[CertificateFormats.md §2.9.6](CertificateFormats.md#296-refinements-fine-leaf-and-realfp-grid-refine-1).
Example check (`sphere-packing/n6/realfp/ShardCheck.lean`, `stage=fine`): round trip `refineText = body`, and the N=6
problem file `n6_w25_fine.problem` byte for byte.

## 2. Leaf code and checker
Leaf `01110 E t`: after `01110` the checker reads `wt = wOf m` bits; if they are the escape value
`2^wt − 1` and `m < 2^wt`, it reads `wt` more bits `t` and the leaf is `.fine t`; otherwise the first
bits are the tab atom (plain tab leaf). Lean: `decX` / `checkX` case `.fine t => fineOK`; C: `walkX` /
`fine_leaf` in `c/grid_x.c`. The fine scan is the tab scan on the fine grid (`tabLeafCoreF (fineHdr Th Rf)
(fineBits Th L Rf)`): a refined coarse cell uses its record (binary search `XRef.find`), an unrefined one
inherits `L(I div sub, J div sub)`; a whole-axis range is allowed. `checkGridXT_eq` is still `rfl`.

C data (`xData`): appended after the family atoms: per table `mt` words `[has, sub, n0f, n1f, nrec]` and
4 floats (fine `hlo0 hhi0 hlo1 hhi1`); the `D` strings follow the `L` strings in `Ls`.

## 3. Soundness
`RealFPGridXSound/Refine.lean`: `fineLeaf_sound` — an accepted fine scan, a certified table
(`TabCert`) and a certified refinement (`RefCert`) give the tab leaf's statement `TabHolds`.
Inherited cells: the real fine cell lies in the real coarse cell. `RealFPGridXSound/X.lean`:
`fineOK_sound`, and `checkX_sound` / `proveXSpec` / `proveX` take the hypothesis
`hR : ∀ T ∈ Ts, RefCertO T` (`RefCertO T := ∀ Rf, T.ref = some Rf → RefCert T.qs T.hdr Rf`), threaded
through Roots, Stages and Shards; `noRefs rfl` discharges it for tables without a refinement.

## 4. Refinement certificate
Like the table certificate: a generator writes gitignored modules `Data`, `Hdr`, `Recs<k0>`, `Assemble`
(`native_decide` only in `Hdr` and `Recs*`), and a glue module assembles `RefCert` and applies `proveX`.
For the N=6 example the generator is `sphere-packing/n6/realfp/gen_finecert.py REFINE JOBS OUT` (modules
`RealFPGridN6FineGen/`), the glue is `RealFPGridN6FineCert.lean` (`tab_d2f`, `fine_cert`, `tab_d2f_hT`,
`tab_d2f_hR`, `proveX_d2f`, `proveCampaignX_d2f`, `xHolds_d2f_iff`), and the audit is
`RealFPGridN6FineCertAudit.lean`. Jobs: `sphere-packing/n6/realfp/fine_jobs.py` writes `realfp-grid-finejobs 1` files.
`sphere-packing/n6/realfp/FineRun.lean` runs the same `checkRefRecs` on every record directly (IO only, not part of the proof).
The pure-Lean variant (generators' `--pure`, the `iv` / `lean` tiers) is described in [PURE_LEAN.md](PURE_LEAN.md).

## 5. Sharded driver (passes 3/4, refs `@3:q/j`)
`RealFP.Grid.ShardIO` and `sphere-packing/n6/realfp/ShardCheck.lean`: 5-column manifest lines, extra accepted problem fnvs,
`stage=fine`, `nomanifests=1`, `nopass0=1`, `roots=path:sha`, `keymap`, `overridedir`, `expectopens`,
`problem`, `allowopen=none`. See [grid-shards.md](grid-shards.md) for the base driver.

## 6. Example results: the N=6 application (2026-12-13, this box)

**What was run.** The bulk checks below are *compiled checker runs* (Lean-compiled `ShardCheck` driver calling the C
checker `checkGridXT`), **not kernel proofs**. They are exactly the runs whose soundness the theorems of section 7 transfer
to the checker's verdict, under the usual trust in the compiled checker (`implemented_by` C tape walker).

Inputs (all sha256-verified by the driver; data files are not in the repository):
- table `tab_d2.table` body `9c8719bd5b785a80f3e619957505a1457ed91a549377a06f5d84f374f88dadaa`
- refinement `tab_fine_v2.refine` file `0922e0aced5fdf56653326cecad86bd111122b1583b4584feb45a0ff4ff4ac7a`,
  body `42be4b53b893f8972d5a7f0525b7605d9541e3ed7f674f8b435fca7c4a11a491`; emitted body = file body (round trip true)
- problem `n6_w25_fine.problem` `e0aeb4029c4b65ce612f4c46f9e45d4bdfc98338f551ed695f397eb4c2c320f7`, fnv `9fce1e5e73aa4a6b`
  (= `problemTextX` byte for byte); unrefined problem fnv `2189f55720b156f8`
- root list `nearroots/stage2_roots.txt` `8d41b2a8…d6d0`: 5 roots (keys 7035, 7042, 7043, 8643, 8651)
- base manifest `nearroots/manifest.txt` `e273ebb7…f90e9` (5947 entries); override manifest `nearroots/fine/manifest.txt`
  `a9d7386d…b1ca` (4890 entries, 12 replace base entries)

**Stage 1 (re-check of the pass-1 near-root boxes), with `expectopens`.** Problem fnv `7f22e4c5bf7fbd96`;
root list `pass0/cuts.roots` (46572 roots), manifest `stage1_open/manifest.txt` `e7c94c6d…c977`: 5 roots checked, 5 accepted,
0 rejected; the 5 open boxes left equal `stage2_roots.txt` (depths, boxes, order): true. 9 s wall, 3 jobs.

**Fine stage (passes 3/4).** 5 of 5 near roots accepted, 0 rejected, **0 open boxes left**. 10,825 chunks, 199,472,299 manifest
nodes, 620,525,514 chunk bytes, 3 jobs, wall 923.1 s (15 min 35 s real), summed per-root time 2166.3 s, 10.86 µs/node.

**Refinement records (IO check, not part of the proof).** `FineRun`: 117,128 of 117,128 records, 0 failures,
1,874,048 fine cells checked, 0 vacuous; 13 min 46 s real, 3 jobs.

**C vs coarse table, on the application's fine chunks (scratch test, not committed).** All 4,890 chunks, 175,605 job trees;
21,225 trees use at least one fine leaf (24,451,741 fine leaves; 20,244,258 tab leaves overall in the checked trees).
- **C checker accepted 175,605 of 175,605 trees, including all 21,225 fine-using trees.**
- With the coarse table alone (refinement not attached), the C checker accepts 154,380 trees: all 21,225 fine-using
  trees are rejected, so every fine leaf is needed. 36 min on one thread.
- This test did *not* compare C against the Lean specification checker `checkGridX` on these trees (that run was aborted as too slow).
  The equality `checkGridXT = checkGridX` is the theorem `checkGridXT_eq` (`rfl`), valid for the fine leaf too.

## 7. Axioms (`#print axioms`, Lean 4.36.0, this build)
- Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`): `fineLeaf_sound`, `fineOK_sound`, `stage_sound`,
  `shard_sound`, `shardStage`, `shard_then_sound`, `proveTwoStagesX`, `campaignOpen_soundXD`, `P6.n6_twoStages`,
  `FineCertD2.xHolds_d2f_iff`. These take `TabCert` and `RefCertO` as hypotheses.
- `FineCertD2.fine_cert`, `tab_d2f_hR`: standard + 67 `native_decide` axioms (66 modules `RealFPGridN6FineGen.Recs<k0>` + `Hdr`).
- `FineCertD2.tab_d2f_hT`, `tab_d2f_hTok`: standard + 51 `native_decide` axioms (the coarse table certificate: 50
  `RealFPGridN6TabGen.Rows*` + `Hdr`).
- `FineCertD2.proveX_d2f`, `proveCampaignX_d2f`: standard + 67 + 51 = 118 `native_decide` axioms.
- No `sorry`. `RealFPGridN6Audit` (341 theorems, includes `fineLeaf_sound`, `fineOK_sound`, the shard and stage theorems):
  passed, native_decide only in `RealFPGridN6Tests`. `RealFPGridN6FineCertAudit` (208 theorems): passed, every native_decide axiom
  was created in `RealFPGridN6FineGen.Recs*/Hdr` or `RealFPGridN6TabGen.Rows*/Hdr`.
- Trusted beyond the axioms: the compiled checker (C tape walker, `implemented_by`), as for every native_decide check in RealFP.

## 8. Building the generated modules (N=6 example)
`python3 sphere-packing/n6/realfp/fine_jobs.py …` writes the job files (134 files; 117,128 records, 2,048 jobs in the last, 0 vacuous), then
`python3 sphere-packing/n6/realfp/gen_finecert.py REFINE JOBS OUT` writes the gitignored `RealFPMathlib/RealFPGridN6FineGen/` (69 files: `Data`, `Hdr`,
66 × `Recs<k0>` of 1800 records, `Assemble`). On this box the build directory is on /var/tmp (/workspace is nearly full): build
the `Recs` modules three at a time (`lake build RealFPGridN6FineGen.Recs<k0> …`), then
`lake build RealFPGridN6FineGen.Assemble RealFPGridN6FineCert RealFPGridN6FineCertAudit`. Generated oleans: 182 MB.
