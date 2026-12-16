# experimental/splitexp: split-rule experiment (from branch wip-splitexp)

Source: branch `wip-splitexp`, tip `61efdb1` (`docs/SplitExperiment.md (interim)`, 2026-12-08),
8 commits on top of `8aa54b9`. Moved here on 2026-12-15 when the realfp repository was cleaned up
(approved by Roger Schlafly). The branch `wip-splitexp` is kept on GitHub.

The experiment adds opt-in `realfp-grid prove --split-rule R` rules (`widest`, `widestrel`, `sens`,
`hybrid`, `trial`, `sens2`), `--budget nodes` for `prove`, a `STATS` line and an `RFG_SPLITDBG` trace,
for search statistics only. A non-`rotate` rule writes no certificate. See `SplitExperiment.md`
(the branch's `docs/SplitExperiment.md`, copied unchanged).

The grid C changes are **not** applied to main's `grid/` sources. They are kept as patches:

* `splitexp-grid.patch`: the branch's diff of `grid/src/{cpu,disj,grid.hpp,main}.cpp` against its
  base `8aa54b9`. It does not apply to current main, because main later moved the split rule into
  `rfg_split_var` (format 4c `splitrule widest`).
* `splitexp-grid-on-main.patch`: the same changes ported to main 5f32239 (plus the merges of
  2026-12-15). One conflict was resolved: with no `--split-rule` (or `rotate`) the patched code calls
  main's `rfg_split_var(P.sr, ...)`, so format 4c problems keep their widest rule. Apply from the
  repository root with `git apply experimental/splitexp/splitexp-grid-on-main.patch`, then
  `grid/build.sh`. Checked on 2026-12-15: it applies, builds without warnings, and on
  `grid/tests/data/*.problem` (`--engine cpu` and `cpu-bfs`) the default and `--split-rule rotate`
  certificates are byte-identical to main's; `--split-rule widest` prints `STATS` and writes no
  certificate.

Scripts, copied unchanged from the branch's `experimental/splitexp/`: `run.sh` (resumable runner),
`queue_gx10.sh`, `queue_aegis.sh`, `table.py`. They need a tool built with the patch. The run outputs
(`res/*.txt`) and the Flyspeck/pilot problem sets on gx10 and aegis were never committed.
