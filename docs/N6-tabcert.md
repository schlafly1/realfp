# N=6 pair table: formal certificate (DRAFT, branch wip-n6-tabcert)

Final theorem (`RealFPMathlib/RealFPGridN6TabCert.lean`):

    theorem RealFP.N6.TabCertD2.tab_d2_cert : tab_d2.hdr.ok = true ∧ TabCert tab_d2.qs tab_d2.hdr tab_d2.L

with `tab_d2 : XTab := { qs := RealFP.N6.PairTab.qs, hdr := RealFP.N6.P6.hdr6, L := RealFPGridN6TabGen.tabL, sha := "9c8719bd…dadaa" }`.
Corollaries: `tab_d2_hTok` (the hypothesis of `tabOK_sound` for `[tab_d2]`), `tab_d2_hT` (the hypothesis of `proveX`,
`campaign_soundX`, `proveCampaignX`), `proveX_d2`, `proveCampaignX_d2` (those theorems with the table hypothesis discharged),
`Th_eq` (generated header = `hdr6`, rfl).

Note: the campaign must use the table list `[tab_d2]` (real L literal and qs), not `[table6 sha]` of Problem6 (L = "", qs = []).

## Generated modules (gitignored: they hold the table literal and the jobs)
`python3 grid/n6/gen_tabcert.py TABLE JOBS_DIR RealFPMathlib` writes `RealFPMathlib/RealFPGridN6TabGen/`:
Data.lean (Th, tabL; 23 MB), Hdr.lean (`Th_ok`, native_decide), Rows0 … Rows1176.lean (50 modules of 24 rows,
`ok<i0> : checkTabRows RealFP.N6.PairTab.T Th tabL i0 rows<i0> = true := by native_decide`), Assemble.lean (`cert`, by
`rowsOK_of_check` / `rowsOK_trans`, no native_decide). It first checks the table's format sha256, that every jobs file is for
this table (own sha256 and table line), and that the rows cover 0..1199 with 1200 jobs each. JOBS_DIR: the jobs of the
full table check (tab.py jobs, 24-row blocks; digests in notes/tabcheck/jobs.sha256), or regenerate them with tab.py jobs.

## Build (2026-12-13, this box)
On this box /workspace is nearly full, so `RealFPMathlib/.lake/build`, the root `.lake/build` and `RealFPMathlib/RealFPGridN6TabGen`
were symlinks to /var/tmp/realfp-tabcert (root disk). Row modules are built 3 at a time (about 1.5 GB each):
`lake build RealFPGridN6TabGen.Rows<i>` …, then `lake build RealFPGridN6TabCert` (glue and audit).
- dependencies (RealFPGridN6, RealFPGridN6Sound, Tapes) from scratch: 176 s wall; peak process RSS 3.6 GB
- Data + Hdr: 10 s (RSS 1.6 GB); one Rows module: about 16–20 s (RSS 1.5 GB)
- 50 Rows + Assemble + glue: about 7.5 min wall (578 s user CPU), 3 at a time; peak process RSS 3.4 GB (Assemble/glue import Mathlib)
- audit: 16 s. Generated oleans: 42 MB.

## Axioms
`#print axioms tab_d2_cert`: propext, Classical.choice, Quot.sound and 51 native_decide axioms
(`RealFPGridN6TabGen.Th_ok._native…`, `RealFPGridN6TabGen.ok<i0>._native…` for the 50 row modules). The audit
`RealFPGridN6TabCertAudit` (158 theorems) checks that every native_decide axiom was created in `RealFPGridN6TabGen.Rows*` or
`RealFPGridN6TabGen.Hdr`, i.e. native_decide is used only there. No sorry. Trusted beyond the axioms: the compiled checker
(C tape walker behind `checkGridVT`, `implemented_by`), as for every native_decide check in RealFP.

## Not part of the default build (merged to main)
`RealFPGridN6TabGen` (generated, gitignored) and `RealFPGridN6TabCert` (imports it) are plain `lean_lib`s of
`RealFPMathlib/lakefile.lean` with no `@[default_target]`; no other module, the default targets, CI or the existing audits
import them. A fresh clone therefore builds and audits without the generated files; `lake build RealFPGridN6TabCert`
fails there (missing `RealFPGridN6TabGen.Assemble`) until the modules are generated.

## How to generate and build the certificate
1. Get `tab_d2.table` (format sha256 `9c8719bd…dadaa`, math's `data/tab_d2.table`) and the jobs of the full table check
   (24-row blocks `rows_<i>.jobs`; digests in `notes/tabcheck/jobs.sha256`, or regenerate with `grid/n6/tab.py jobs`).
2. From the repository root: `python3 grid/n6/gen_tabcert.py TABLE JOBS_DIR RealFPMathlib`
   (writes `RealFPMathlib/RealFPGridN6TabGen/`, 23 MB `Data.lean` + `Hdr` + 50 `Rows*` + `Assemble`).
3. In `RealFPMathlib/`: `lake build RealFPGridN6TabGen.Hdr`, then the `RealFPGridN6TabGen.Rows<i>` modules, 2–3 at a time
   (about 1.5 GB RAM each), then `lake build RealFPGridN6TabCert` (glue and `RealFPGridN6TabCertAudit`).
   Disk: the build output is small (42 MB of oleans) but Mathlib's is not; put `.lake/build` on a disk with space if needed.

