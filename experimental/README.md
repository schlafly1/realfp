# experimental/

Material from the prototype and from benchmarking. None of it is part of the
library: nothing here is imported by `Interval64`, `Interval128`, `RealFPMathlib` or the
default grid libraries, and none of it is needed to use realfp. It is kept for
reference and for reproducing measurements quoted in the docs.

| Path | What it is |
|---|---|
| `Interval64Bench.lean` | Micro-benchmarks of the C kernels against the Lean spec (`lake exe interval64_bench`). |
| `Interval64Native.lean` | The original `native_decide` demo (`lake exe interval64_native`). |
| `bench/i128/` | C-level benchmark of the Interval128 kernels against Interval64 and (if installed) Arb: `experimental/bench/i128/run.sh`. |
| `bench/leancert/` | The goal statements of the LeanCert comparison, each closed by `realfp`, and a rerun script (`run.sh`, needs a built `RealFPMathlib`). Results are summarised in [docs/COMPARISONS.md](../docs/COMPARISONS.md). |
| `grid-split-q2/` | Split format-3 (second-order) certificates for `interval_grid`: the `Top` / `TopQ` glue, its soundness theorems, tests and the showcases `LSE6Q2` / `M6Q2`, moved out of `RealFPGridNative` / `RealFPGrid`. Lake library `RealFPGridSplitQ2` (not a default target). See `grid-split-q2/README.md`. |
| `gpu/` | CUDA prototype of interval evaluation on the GPU, with a Lean FFI demo; built by its own `build.sh`, not by Lake. See `gpu/README.md`. |
| `iv-gpu-opt/` | Dec 2026 `iv-gpu` FP32-vs-FP64 and speedup prototype benchmarks (register reuse, larger/async batches, `Task.spawn` tree walk) on `aegis`. See `iv-gpu-opt/README.md`. |
| `pilot-foursq/` | Four-squares pilot campaign (branch `wip-pilot`, tip `93800c5`): generator, format-4 problem, coverage and sanity checks, results. See `pilot-foursq/README.md`. |
| `splitexp/` | Split-rule experiment (branch `wip-splitexp`, tip `61efdb1`): runner scripts, `SplitExperiment.md`, and the grid C changes as patches (not applied to `grid/`). See `splitexp/README.md`. |

`grid-split-q2/` is the one directory here that is imported by Lean code in the Mathlib layer's
lakefile (library `RealFPGridSplitQ2`, `srcDir := "../experimental/grid-split-q2"`); nothing in the
default libraries imports it. The two Lake executables are still declared in the top-level `lakefile.lean`
(with `srcDir := "experimental"`), but they are not default targets and CI does
not build them.

**`maxHeartbeats 0`.** 74 of the repository's remaining `set_option maxHeartbeats 0` lines are in
this directory: `gpu/manybox/lean/` 51 (stress inputs for very large certificates) and
`bench/leancert/` 23 (the LeanCert comparison goals, which are timed). None is built by Lake or CI. They are
left as they are on purpose: a heartbeat limit would abort the slow side of a timing run, and
these inputs are kept as they were run.

- `display-old/`: the original body of `decimalOfRat` before it was split into the shared `decExp`/`decMant`/`decFmt`/`decParts` (wip-decout). Not built.
