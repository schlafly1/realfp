# realfp paper

`refs.bib` and five versions of an arXiv-style paper on realfp (pdflatex + bibtex;
arXiv-compatible packages only):

- `realfp.tex` / `realfp.pdf`: the **working draft**, which applies to the current `main`
  branch (marked as a draft in its title block). Edit this one. Build with `make` or
  `latexmk -pdf realfp.tex`.
- `realfp-v0.2.0.tex` / `realfp-v0.2.0.pdf`: the paper for release v0.2.0. **Frozen**; build
  with `make v0.2.0`.
- `realfp-v0.3.0.tex` / `realfp-v0.3.0.pdf`: the paper for release v0.3.0. **Frozen** (it
  applies to that version only; do not edit); build with `make v0.3.0`.
- `realfp-v0.3.1.tex` / `realfp-v0.3.1.pdf`: the paper for release v0.3.1. **Frozen** (it
  applies to that version only; do not edit); build with `make v0.3.1`.
- `realfp-v0.3.2.tex` / `realfp-v0.3.2.pdf`: the paper for release v0.3.2. **Frozen** (it
  applies to that version only; do not edit); build with `make v0.3.2`.

- `snippets/PaperSnippets.lean`: every Lean snippet in the paper; `make snippets`
  checks them (all kernel-checked, standard axioms, except the one `trust := native` demo).
- `snippets/PaperGridSnippets.lean` (+ its certificate cache `snippets/certs/`): the
  `interval_grid` snippets (opt-in GPU module, native_decide); check with
  `cd RealFPMathlib && lake build RealFPGrid && lake lean ../paper/snippets/PaperGridSnippets.lean`.
  Table 4 (grid timings, DGX Spark, 2026-11-27) is taken from docs/GPU.md.
  Tables 5–6 and the SOS / Taylor / linear-algebra numbers follow docs/TAYLOR.md,
  docs/SOS.md, docs/LINALG.md and docs/GPU.md (elementary-function rows).
- `bench/`: raw logs and goal files behind the benchmark tables (2026-11-25 unless the
  file name says otherwise; 8-vCPU Xeon VM with AVX-512, Lean/Mathlib v4.36.0, realfp 61f8eef).
  - `kernel-vs-native-*.txt`, `goals-kn/`: Table 1 (`goals-kn/run.sh`).
  - `kernel-whnf-*.log/md`, `KernelCellRealfp.lean`: Table 2 kernel rows, using FloatLib's
    `benchmarks/kernel/Harness.lean` (MIT, not copied here) for both libraries;
    `interval64_bench.log`: compiled rows (`lake exe interval64_bench`);
    `kernel-isdefeq-KF-vs-spec.log`: `bench/KB_kf.lean`.
  - `floatlib-shared-*.txt`, `goals-floatlib/`: FloatLib column of Table 3 (FloatLib d24844f).
    The LeanCert and realfp columns are `experimental/bench/leancert/results-2026-11-23.txt`
    and docs/COMPARISONS.md; `realfp-shared-2026-11-25.txt` is a rerun under machine load.
