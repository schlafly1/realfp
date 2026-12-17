# Phase 3 plan: pure-Lean format 5 (`checkGridX`) and the N=6 global wiring

Status (2026-12-16): Phase 2 is done (merged on `main`). The generic pure-Lean format-4 / 4c checker
`checkGridVPureF` is proved (no sorry, standard axioms) and smoke-tested under both interval backends. It
already gives `TabCert` / `RefCert` (pair tables, refinements) and format-4 campaigns through the pure
checker. This file plans the rest: format 5 (`XProb`, `checkGridX`), the campaign drivers, the generators,
and `lean-n6`. Everything stays opt-in, next to the C checkers. No certificate format changes.

## Key finding: the W pure checker already is a pure format-5 checker

* `WProb.ofX P` (RealFPGridX/W.lean) views a format-5 problem as an extended one with no new feature. The
  W.lean header states that the bit grammar and every leaf rule are then those of format 5 (tested against
  `checkGridX` on the format-5 test trees). `wholds_ofX` (RealFPGridXSound/W.lean, proved):
  `WHolds (WProb.ofX P) Ts xs ↔ XHolds P Ts xs`.
* The pure walk `walkW / walkWF` (RealFPGridX/WPure.lean, WPureProof.lean) handles split, cut, plain leaf,
  q2, mono, tab, fine, fam and auto nodes. Tab / fine / fam / auto leaves call the specification's
  `tabOK` / `fineOK` / `famOK` / `autoOKW`: pure Lean (`tabLeafCore` scans the index range). **No
  `rfg_x_tabq`**: that C range-minimum query is used only by the C checker (and a test).
* The fall-back of `checkGridWPureF` (when `ctxOf D = none`) is the specification `checkGridW` (pure Lean, a
  `partial def`), not the C checker `checkGridWT`. So no C grid code is reachable from the pure path.

So `proveWPure_valid` + `wholds_ofX` already proves `XHolds` from a pure check of a format-5 certificate. Phase 3
is mostly packaging, drivers and generators, plus speed work if measurements need it.

## 3a. `checkGridXPureF` and its soundness (realfp, ~300–500 lines)

New files (Mathlib-free part in `RealFPGridX`, soundness in `RealFPGridXSound`):

1. **RealFPGridX/XPure.lean** (~120 lines)
   * `XPData P Ts := WData (WProb.ofX P) Ts` with `XPData.build P Ts` (closed term, built once).
   * `checkGridXPureF (D : XPData P Ts) l0 hex env := checkGridWPureF D l0 hex env` (a definition, so the
     generated modules and the docs read as format 5).
   * `leafOKXP D (p : List KI × CLeaf)`: `leafOKX` (RealFPGridX/Roots.lean) with the pure checker.
   * `genWitsX D := WV.genWits D`, `validX D ws := WV.builderValid D ws`.
2. **RealFPGridXSound/XPure.lean** (~150–250 lines)
   * `proveXPure` (as `proveX`): `validX D ws = true` → `checkGridXPureF D 0 hex boxes = true` → `XHolds P Ts xs`, by
     `proveWPure_valid` then `(wholds_ofX ..).1`. Side goal `(WProb.ofX P).valid = true`: `WProb.valid` is in the guard of
     `checkGridWPureF`, so it comes out of `checkGridWPureF_true`.
   * `leafOKXP_sound`, `rootChainOKP_sound`, `stage_soundP`, `shard_soundP`: copies of RealFPGridXSound/Roots.lean and
     Shards.lean (~170 lines there) with `leafOKX` → `leafOKXP`; same `hT : ∀ T ∈ Ts, TabCert …` and `hR : ∀ T ∈ Ts,
     RefCertO T` hypotheses (from the Phase 2 pure table path, or from the C table path).
   * `campaignOpen_soundXDP`, `xStageP`, `proveTwoStagesXP`: the Stages.lean (~130 lines) parallels.
3. **RealFPGridND/CheckPure.lean** (~120 lines) + **RealFPGridNDSound/NDPure.lean** (~120 lines): `rootChainOKNP`,
   `ndRangeP`, `ndChunkLeavesOKP`, `ndLeafRangeP`, `ndLeafCountP` and `nd_soundP` / `nd_sound_opensP` / `nd_sound_closedP` /
   `nd_sound_subP` (copies of Check.lean / ND.lean, ~200 lines each, with `XData D` → `XPData D` and `leafOKX` → `leafOKXP`).
   Alternative with less duplication: generalise the drivers over a leaf test `chk : List KI × CLeaf → Bool` with
   a soundness hypothesis, and define both the C and the pure versions as instances. That changes no existing
   statement if the old names become `abbrev`s, but it touches existing files: only with Roger's yes.
4. **Tests** RealFPGridN6Tests/XPure.lean: the format-5 test trees of RealFPGridN6Tests/X*.lean (with tab, fine,
   fam, cut, auto leaves) through `checkGridXPureF`, agreement with `checkGridXT` (in a C-only file, as VPureVsC),
   tampered certificates rejected, `#print axioms`, both backends.

## Subtleties found in inspection

* **Grammar equality is tested, not proved.** Soundness does not need it (`checkW_sound` holds for every tree), but
  if W-under-`ofX` decoded some format-5 certificate differently, the pure check would just reject it. Phase 3
  must run the pure checker on all existing format-5 test trees and a slice of the N=6 campaign chunks
  before the full run.
* **Tab leaf cost.** `tabOK` compiles 7 `IExpr`s (`evalFE env (compile …)`) at every tab leaf, and `tabLeafCore` scans the
  whole index range; the C checker uses prebuilt tapes and a range-minimum query. If the N=6 slice shows tab
  leaves dominating, add prebuilt, validated tapes for the tab-atom expressions (`WV.tapeValid` already checks
  first-order tapes; the leaf equality is `TapeOK.val`), and optionally a proved sparse table for range minima
  (≈ 200–400 more lines).
* **Fine leaves** need `RefCertO T`; Phase 2's `refRecsOK_of_checkP` supplies `RefCert` through the pure checker.
* **Plain-atom tapes.** W uses the shared-graph builder (`tapesVW true`) and the proved validator; V reuses both.
  The X path should too (`WData.build` already does).
* **Choice (2) on Linux.** With `IV64_BACKEND=pure` the C grid libraries are still compiled, but the C grid checkers
  then fail at call time (`librealfpgrid.so: undefined symbol iv64_dir_cos_down`): a module that runs a C grid
  check cannot be built by a pure-backend build. So the pure generated modules must import no module whose
  `native_decide` runs a C checker (the Phase 2 smoke test had to copy its data for this reason).
* **Backend guards** as in lean-n6 `N6Pure/CheckC.lean` / `CheckLean.lean` (fail the build when `backendId` is wrong).
* **Fuel** `4 * utf8ByteSize + 2` as in W/V.
* **Speed (Phase 2 measurement).** On the 200 N=6 pair-table cells: C grid checker 15 ms, pure checker with C
  interval kernels 0.69 s (≈ 44×), pure checker with pure intervals 15.4 s (≈ 22× more). For the full table
  (1.44M cells) that is roughly 1.4 h of CPU for choice (3) and ~31 h for choice (2), before parallelism (the
  table is already split into row modules).

## 3b. Generators (`--pure`, ~1 day)

| Script | `--pure` output |
| --- | --- |
| `grid/n6/gen_tabcert.py` (+ `tab.py lean`) | rows modules `theorem ok<i0> : checkTabRowsP qs A Th tabL i0 rows = true := by native_decide`; a `Tapes` module with `def A := buildATs qs 3`, `def Ws := genWitsV qs 3 A`, `theorem tapes_ok : validV qs 3 A Ws = true`; Assemble with `rowsOK_of_checkP tapes_ok …`. Output dir `RealFPGridN6TabGenPure`. |
| `grid/n6/gen_finecert.py` | the same with `checkRefRecsP` / `refRecsOK_of_checkP` (`RealFPGridN6FineGenPure`). |
| `grid/gen_nd.py`, `grid/n6/n6_nd_config.py`, `gen_ndfull.py` | Common: `def Db : XPData Pb [tabD2] := XPData.build …`, `theorem Db_valid : validX Db (genWitsX Db) = true`; check modules `ndRangeP Db …` / `ndLeafRangeP`; Final through `nd_soundP` and the pure table certs. Output dir `RealFPGridN6NDGenPure` (the C tree is untouched). |

New `lean_lib` entries (`RealFPGridN6TabGenPure`, …) in RealFPMathlib/lakefile.lean, not default targets. The sha256
checks of the generators stay as they are.

## 3c. lean-n6 (sphere-packing, `wip-lean-n6`, ~0.5 day after 3a/3b)

* `N6Pure/GlobalC.lean` / `GlobalLean.lean`: the global campaign theorem through the pure modules
  (`n6_campaign_box0_pureC / _pureLean`), then `n6_main_pureC / n6_main_pureLean`: a copy of the composition in
  `N6/Final/Main.lean` with `local_L25_pure*` and the pure campaign. `N6/Statement.lean` is not touched.
* Backend guards; lake targets `N6PureGlobalC` / `N6PureGlobalLean` (not default); README section with trust and timings.

## Order and estimates

1. 3a files 1–2 and the format-5 tests (0.5–1 day).
2. A pilot: one N=6 campaign shard (`--only B028`) through the pure driver, both backends; measure (0.5 day).
3. 3a file 3 and 3b for the full campaign (1–2 days), then 3c (0.5 day).
4. Full runs: choice (3), then choice (2), on spark2 (runtime, not coding).

Not in Phase 3: merging to main, version bumps or tags, changing N6/Statement.lean or C-checker theorems,
deleting the superseded `checkGridWPure_eq` sorry, proving the tape builders (the validator stays the trust boundary).

## Status (2026-12-16)

* **3a done** (merged on `main`): `RealFPGridX/XPure.lean`, `RealFPGridXSound/XPure.lean`,
  `RealFPGridND/CheckPure.lean`, `RealFPGridNDSound/NDPure.lean`, tests `RealFPGridN6Tests/XPure*.lean`. Design as
  planned, with one change: `XPData` carries the validator verdict (`ok = WV.builderValid D ws`), so the drivers keep
  the C signature shape (`D`, `hT`, `hR`) and no per-theorem validator hypothesis is needed. Both backends verified.
* **3b done**: `--pure` (and `--backend-guard`) in gen_tabcert.py / tab.py, gen_finecert.py, gen_nd.py (config key
  `ndq`) / n6_nd_config.py (`make_config(pure=True)`) / gen_ndfull.py. Default output byte-identical.
* **3c (realfp half done)**, merged on `main`: opt-in assemblies `RealFPGridN6TabCertPure`,
  `RealFPGridN6FineCertPure`, `RealFPGridN6NDFullPure` (namespaces `TabCertD2Pure` / `FineCertD2Pure` /
  `NDFullPure`; theorem `n6_campaign_box0_pure` over `tab_d2_pure`). Non-default `lean_lib` targets; no C-checker
  file imports them. Stub type-check against trimmed `*GenPure` passed; scratch deleted. Full pure global builds
  not run (cost: docs/PURE_LEAN.md, "Measured cost on N=6 data": about 1,315 CPU-hours
  for choice (3) and about 3,860 CPU-hours for choice (2), extrapolated).
* **3c (lean-n6)**: merged on sphere-packing `main` (7d8d02d): `lean-n6/N6Pure/MainOfCerts.lean` (parameterized),
  `N6Pure/MainC.lean` (choice 3), `N6Pure/MainLean.lean` (choice 2), targets `N6PureMainOfCerts`, `N6PureMainC`,
  `N6PureMainLean`. See `lean-n6/N6Pure/README.md` there.
