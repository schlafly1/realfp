# The generic Extended Grid (`xgrid`): what another project can use

realfp's `xgrid` (Extended Grid) checkers are generic: an `xgrid` problem and tree, the tab, fine and fam leaves, a
refinement (fine leaf) format, sharded campaign stages, composing stages, and a `native_decide` embedding that
turns campaign data into Lean theorems. They apply to any box-search certificate written in `xgrid`, not to
one problem. The bit layouts are in [CertificateFormats.md §2.9](CertificateFormats.md#29-format-5-box-search-certificates-with-tables-families-cuts-and-campaigns).

They were first developed for the N=6 triangle-packing campaign (an application kept in
[sphere-packing](https://github.com/schlafly1/sphere-packing)); the generic modules then got generic names, and
only the N=6 problem, its table/refinement certificates and the N=6 glue theorems keep `N6` names. No certificate
format or leaf code changed in that renaming.

## Module map (old → new)

| old module | new module | lean_lib (precompiled?) |
|---|---|---|
| `RealFPGridN6.{ArgMod2, Split, Tapes, Tab, X, Refine, RefineIO, Roots, Sha256, Shards, ShardIO}` | `RealFPGridX.<same>` | `RealFPGridX` (yes, Mathlib-free) |
| `RealFPGridN6Sound.{ArgMod2, Tab, Refine, X, Roots, Stages, Shards}` | `RealFPGridXSound.<same>` | `RealFPGridXSound` (Mathlib) |
| `RealFPGridN6ND.Check` | `RealFPGridND.Check` | `RealFPGridND` (yes, Mathlib-free) |
| `RealFPGridN6NDSound.ND` | `RealFPGridNDSound.ND` | `RealFPGridNDSound` (Mathlib) |

(They are separate top-level names, not `RealFPGrid.*`: the precompiled native part must be its own library, as `RealFPGridNative` / `RealFPGrid` already are, and adding modules to those libraries would change what `lake build RealFPGrid` and the default audits cover. The `xgrid` libraries stay opt-in, like the N=6 ones.)
The old `RealFPGridN6*` compatibility shims and N=6-specific modules (`Problem6*`, `RealPath`, `Problem6Stages`,
`TabCert*`, `FineCert*`, `NDPilot*`, `NDFull*`) have since moved out of `realfp` into
[sphere-packing](https://github.com/schlafly1/sphere-packing) (`lean-n6/`). The generic format-5 tests and audit
remain here as `RealFPGridXTests` and `RealFPGridXAudit`.

Namespaces: the Lean declarations of the Mathlib part moved from `RealFP.N6` to `RealFP.Grid` (e.g.
`RealFP.Grid.XHolds`, `checkX_sound`, `TabCert`, `RefCert`, `rootChainOK_sound`, `campaign_soundXD`, `xStage`, `argMod2_mem`). The old
names `RealFP.N6.<name>` still resolve (98 aliases, `export` in the `RealFPGridN6Sound.*` shims). The native part was already in
`RealFP.Grid`, `RealFP.Grid.ND`, `RealFP.Grid.ShardIO`. N=6-specific declarations stay in `RealFP.N6.*` (`P6`, `TabCertD2`, `FineCertD2`, `NDFull`, `NDPilot`).
Moved to `sphere-packing/lean-n6/`: `RealFPGridN6.{Problem6, Problem6Rows, RealPath}`, `RealFPGridN6Sound.Problem6Stages`, `RealFPGridN6{TabCert, FineCert, NDPilot, NDFull}*`,
and `sphere-packing/n6/realfp/*` (the table / refinement certificate generators `gen_tabcert.py`, `gen_finecert.py` too).

## What the generic pieces do

* **Problem** (`RealFPGridX/X.lean`): `XProb` = plain atoms (`GAtom`, as in `grid`), pair-table atoms (`TabAtom`) and family atoms
  (`FamAtoms`) over `d` search variables; `XTab` = a pair table (header, `L` literal, the witness atoms `qs` it is certified for, optional refinement
  `XRef`). A problem with plain atoms only has `tabs = []`, `fams = []` and `Ts = []`: no table is needed.
* **Checker**: `checkX` (specification), `checkGridX`, and `checkGridXT` (C: `rfg_check_x`, `c/grid_x.c`; equal to the spec by `rfl`), the
  fine leaf (`RealFPGridX/Refine.lean`, Lean and C), roots/campaign passes (`Roots`), shard resolution and driver
  (`Shards`, `ShardIO`; [grid-shards.md](grid-shards.md)).
* **Soundness** (`RealFPGridXSound`): `checkX_sound`, `proveX` (given `TabCert` / `RefCertO` for every table; vacuous when there is none),
  `campaign_soundX[D]`, `proveCampaignX`, stages (`xStage`, `proveTwoStagesX`, `XHolds_weaken_fams`, with the generic `RealFPGrid.Stages`),
  shards (`rootChainOK_sound`, `shard_sound`, `shard_then_sound`).
* **native_decide embedding** (`RealFPGridND.Check`, `RealFPGridNDSound.ND`): `ndRange`, `ndLeafRange`, `ndOpensOK`, `ndOpensSubOK`, `ndClosedOK`, `ndLinkOK`
  on string literals `rootsTxt` and `blob`; `nd_sound`, `nd_sound_opens`, `nd_sound_sub`, `nd_sound_closed`, `ndCampaign` (standard axioms only).

## Using it for another problem

1. **State the problem** as an `XProb` (and `XTab`s) in a Mathlib-free module of your own, and `def D : XData P Ts := XData.build P Ts`
   (see `RealFPGridN6/Problem6.lean`, `RealFPGridN6NDGen/Common.lean` for N=6). If a table is used, certify it (`TabCert`: `sphere-packing/n6/realfp/gen_tabcert.py`
   is the N=6 instance of the pattern; `RefCert` likewise with `gen_finecert.py`).
2. **Run the campaign** with the producer (the `realfp-grid` tool, [grid-shards.md](grid-shards.md): root list, chunk files, shard manifests).
3. **Generate the modules** with `grid/gen_nd.py`, driven by a layout dict (a Python file defining `CONFIG`):

       python3 grid/gen_nd.py --config my_config.py --bulk CAMPAIGN_DIR --out RealFPMathlib [--only G1,G2]

   The N=6 layout is `sphere-packing/n6/realfp/n6_nd_config.py`; `sphere-packing/n6/realfp/gen_ndfull.py` is a 10-line wrapper around it. The config gives:
   `prefix` (module prefix and namespace of the generated modules), `tool` (name written in the headers), `imports` (the check and soundness modules),
   `opens`, `common(prefix)` (the text of your Mathlib-free `Common` modules defining `P`, `Ts`, `D` per group kind), `roots` (root-list files with sha256 and
   problem FNV), `kinds` (per group kind: the Lean names `D`, `P`, `T`, the open-box check, the soundness theorem), `stages` (the data sources:
   `single` chunk, `shards` with an override manifest, per-root `chains`) and `link`, `final` (functions returning the text of the link and composition
   modules). Every input file is sha256-checked and its headers cross-checked before anything is written; modules whose text is unchanged keep their
   mtime (no rebuild). For each group `G` it writes `G/Roots, G/D<j>, G/Blob, G/C<a>, G/L<i>_<a>, G/Opens, G/Assemble`
   (the only `native_decide` are in `C*`, `L*`, `Opens` and `Link`).
4. **Lakefile and glue**: add a `lean_lib` for the generated prefix (gitignore it: it contains data) and a glue module that states your theorem
   from the generated `Final` (pattern: `RealFPGridN6NDFull.lean`; the Pilot glue `RealFPGridN6NDPilot.lean` is the one-shard case).
5. **Audit**: copy `RealFPGridN6NDFullAudit.lean` and change the module prefixes; it must report only `propext`, `Classical.choice`, `Quot.sound` plus
   native_decide axioms created in the generated check modules (and your table certificates).

Import the generic modules directly (`import RealFPGridND.Check`, `import RealFPGridNDSound.ND`); `gen_ndfull.py --generic-imports` shows the
variant for N=6 (it differs from the default output only in those import lines and in not opening `RealFP.N6`).

## Limits

* `gen_nd.py` knows three group kinds with the stage shapes of the N=6 campaign: a top stage (`z0`, one pass-0 chunk, open boxes = the root list), a bulk
  stage (open boxes ⊆ a stage-2 root list) and a closing stage (`fine`, no open boxes); `ndCampaign`/`ndLinkOK` compose exactly these three. A
  one-stage campaign is the pilot pattern (`sphere-packing/n6/realfp/gen_ndcert.py`, `nd_sound_closed`); other compositions need a new `link`/`final` pair
  (and, for new shapes, a lemma next to `ndCampaign`). The loaders read the directory layout of the `realfp-grid` driver (`MANIFESTS.txt`, shard
  `manifest.json`/`manifest.txt`, override manifests, `nearroots/` chains).
* Everything in a check module is chunk format v5 (`# realfp-grid chunk v5`) and root lists `realfp-grid-roots 1` `draft 2`.

## Verification (renaming to generic names, 2026-12-14)

* Generators: the output of the refactored `gen_ndfull.py` (gen_nd.py + n6_nd_config.py) and `gen_ndcert.py` is byte for byte the output of the former
  scripts (full run: 1444 files, 2.9 GB, `diff -r` against the old script and against the 1450 files of the existing generated tree; pilot S028 identical).
* Builds: default `lake build` (AxiomAudit 4542, AxiomAuditCore 3994), `RealFPGridN6Audit` 341, `RealFPGridN6TabCertAudit` 159, `RealFPGridN6FineCertAudit` 208,
  `RealFPGridN6NDPilotAudit` 36, `RealFPGridN6NDFullAudit` 1365; `n6_campaign_box0`: 3 standard + 772 native_decide axioms (as before).
* All 714 declaration names of the old modules still resolve (616 unchanged, 98 through aliases).

For `grid` (Core Grid) goals proved via `interval_grid`, the pure-Lean checker is also available
directly as `interval_grid (check := iv)` /
`REALFP_GRID_CHECK=iv`; `(check := lean)` additionally requires the pure-Lean interval backend
([PURE_LEAN.md](PURE_LEAN.md)), and large `grid` goals can be sharded into parallel Lean
modules via `realfp-grid campaign` + `grid/campaign_lean.py [--check c|iv|lean]` and closed with
`interval_grid (use := MODULE.holds)` ([Campaign.md](Campaign.md)).

See also [n6-rebuild.md](n6-rebuild.md): where the rebuild instructions of the N=6 example are now (regenerating and
building its gitignored campaign modules TabGen, FineGen, NDGen, with inputs, sha256 values, times and memory).
