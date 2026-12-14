# N=6 fine leaf (table refinement) — DRAFT, branch wip-n6-fine

Implements math's proposal `producer/bulk/nearroots/fine/FINE_SPEC.md` for the refinement
`data/fine/tab_fine_v2.refine` (file sha256 `0922e0ac…ac7a`, body sha256 `42be4b53…a491`, base = `tab_d2`,
sub 4, fine axes 4800 × 4800, 117,128 refined coarse cells = 1,874,048 fine cells).
No existing leaf code or file format changed: the fine leaf uses the tab-atom escape value that was
previously always rejected, so every previously accepted tree decodes as before.

## 1. Refine file and problem line
`RealFPGridN6/RefineIO.lean` (namespace `RealFP.Grid.RefineIO`): `parseRefine` reads
`realfp-grid-refine 1` (checks the header, base, sub, axes, zlo, qs, cells, strictly increasing `C` lines,
finite entries); `refineText` emits it; `refineTab` attaches it to a table (base sha, zlo, sub·n).
`problemTextX` (`RealFPGridN6/X.lean`) writes `refine <body sha> 4800 4800 4` right after the `table`
line when the table has a refinement. Checked by `grid/n6/ShardCheck.lean` (`stage=fine`):
round trip `refineText = body`, problem file `n6_w25_fine.problem` byte for byte, fnv `9fce1e5e73aa4a6b`.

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
`RealFPGridN6Sound/Refine.lean`: `fineLeaf_sound` — an accepted fine scan, a certified table
(`TabCert`) and a certified refinement (`RefCert`) give the tab leaf's statement `TabHolds`.
Inherited cells: the real fine cell lies in the real coarse cell. `RealFPGridN6Sound/X.lean`:
`fineOK_sound`, and `checkX_sound` / `proveXSpec` / `proveX` take a new hypothesis
`hR : ∀ T ∈ Ts, RefCertO T` (`RefCertO T := ∀ Rf, T.ref = some Rf → RefCert T.qs T.hdr Rf`), threaded
through Roots, Stages, Problem6Stages and Shards; `noRefs rfl` discharges it for tables without a refinement.

## 4. Refinement certificate
Like the table certificate: `grid/n6/gen_finecert.py REFINE JOBS OUT` writes gitignored modules
`RealFPGridN6FineGen/{Data,Hdr,Recs<k0>,Assemble}.lean` (`native_decide` only in `Hdr` and `Recs*`);
`RealFPGridN6FineCert.lean`: `tab_d2f`, `fine_cert`, `tab_d2f_hT`, `tab_d2f_hR`, `proveX_d2f`,
`proveCampaignX_d2f`, `xHolds_d2f_iff`. Audit: `RealFPGridN6FineCertAudit.lean`.
Jobs: `grid/n6/fine_jobs.py` writes `realfp-grid-finejobs 1` files. `grid/n6/FineRun.lean` runs the
same `checkRefRecs` on every record directly (IO only, not part of the proof).

## 5. Sharded driver (passes 3/4, refs `@3:q/j`)
`RealFP.Grid.ShardIO` and `grid/n6/ShardCheck.lean`: 5-column manifest lines, extra accepted problem fnvs,
`stage=fine`, `nomanifests=1`, `nopass0=1`, `roots=path:sha`, `keymap`, `overridedir`, `expectopens`,
`problem`, `allowopen=none`. See docs/N6-shards.md for the base driver.
