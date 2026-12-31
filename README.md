# realfp

[![CI](https://github.com/schlafly1/realfp/actions/workflows/ci.yml/badge.svg)](https://github.com/schlafly1/realfp/actions/workflows/ci.yml)
[![Python](https://github.com/schlafly1/realfp/actions/workflows/python.yml/badge.svg)](https://github.com/schlafly1/realfp/actions/workflows/python.yml)

**realfp** is a Lean 4 library for proving facts about real numbers with interval
arithmetic. It uses hardware directed rounding (IEEE 754 binary64), so bounds
are both fast and rigorous. By default the tactics (`realfp`, `interval`, `realfp_complex`, roots,
integrals, sums, eventual bounds, `pos_def`, `realfp_sos`) are checked by the
Lean kernel and depend only on Lean's standard axioms (`propext`,
`Classical.choice`, `Quot.sound`). Small-matrix linear solve, inverse, determinant, and symmetric eigenvalues
(`RealFP.KLin`) and small Core Grid trees (`interval_grid (kernel := true)`)
also have kernel modes; large-matrix `Interval64.Lin` (singular values, least
squares, nonsymmetric eigenvalues, matrix exponential, sparse systems, and GPU
variants) and the native `interval_grid` / `xgrid` tiers have **no kernel
mode** and are closed with `native_decide`, which also trusts the Lean compiler
and the C (or GPU) kernels. The
per-feature table is in [docs/SOUNDNESS.md](docs/SOUNDNESS.md#which-features-the-kernel-checks).

Typical uses are inequalities over a box, existence or uniqueness of roots,
integral bounds, positive definiteness, and minima or maxima. When binary64's
16 digits are not enough, `(precision := 128)` switches the tactics to 128-bit
dyadic arithmetic (about 38 digits, still kernel-checked). The core library
(`realfp_core`) has no Mathlib dependency. The Mathlib layer (`realfp_mathlib`)
supplies theorems about `ℝ` and the tactics.

**Names.** The project, the GitHub repository and the PyPI package are `realfp`.
The Lake packages are `realfp_core` for the core (this directory; modules
`Interval64.*`, `Interval128.*`) and `realfp_mathlib` for the Mathlib layer
(`RealFPMathlib/`; modules `RealFPMathlib.*`). Downstream projects normally
`require realfp_mathlib`. The core package was originally called `interval64`;
it is now `realfp_core`, so a project that requires the core directly writes
`require realfp_core` (breaking change; see the migration note under
0.3.0 in the [CHANGELOG](CHANGELOG.md)). The Lean module and type names
(`Interval64`, `Interval128`) and the C file names are unchanged.

**What is in v0.2.0** ([CHANGELOG](CHANGELOG.md)):

- **Pure-Lean backend** ([docs/PURE_LEAN.md](docs/PURE_LEAN.md)): builds and runs with no C compiler,
  so native Windows works without WSL. When a C compiler is available the fast C kernels are used.
- **Finite sums**: `sum_bound` / `#realfp_sum` for `∑ i ∈ Finset.range N, f i` and `Icc`/`Ico`/`Ioc`/`Ioo`
  ([docs/FINITE_SUMS.md](docs/FINITE_SUMS.md)).
- **Eventual bounds**: `eventually_bound` / `#realfp_eventually` for `∀ n ≥ N`, `∀ x ≥ X`, `∀ᶠ … atTop`
  and `∃ N` ([docs/EVENTUAL_BOUNDS.md](docs/EVENTUAL_BOUNDS.md)).
- **Python package** ([docs/PYTHON.md](docs/PYTHON.md)): Python searches for the certificate and Lean
  checks it. It covers bounds, `minimize`, `integral`, finite sums, eventual bounds, linear algebra
  and SOS, plus **roots** (`root`, `root_system`, `no_root`) and the **128-bit** path
  (`precision=128`). It is on [PyPI](https://pypi.org/project/realfp/).
- **Multithreaded CPU kernels** for the verified linear algebra (`linCheck`, `mulXP`, `pdMargins`,
  `detRho`): 6–7× on 8 cores, bit-identical to the single-thread kernels
  ([docs/LINALG.md](docs/LINALG.md#multithreaded-cpu-kernels)).
- Verified linear algebra (solve, eigenvalues, singular values, least squares, nonsymmetric),
  sum-of-squares certificates and the opt-in GPU / many-box tools, which were added since v0.1.1.

**New in v0.3.2** ([CHANGELOG](CHANGELOG.md#032--2026-12-30)):

- **Soundness fix**: the packed tapes of `iv-tape` / `iv-gpu` now carry a proof that they belong to the atoms
  being proved. API change: `PackedFor.build` replaces `packATs`; `checkGridWPureBatchF` and `leavesOKBatch`
  take `D` first.
- **Grid hardening**: the grid C code aborts when out of memory, and the grid checkers recheck a C `false` with
  the Lean specification. CI now audits every native hook and runs randomized grid differential tests.

**New in v0.3.1** ([CHANGELOG](CHANGELOG.md#031--2026-12-24)):

- **Soundness fixes**: the C kernels `iv64_next_up` / `iv64_next_down` now agree with Lean at signed zero,
  and native status queries moved to `IO`, so `native_decide` can no longer contradict the kernel there.
- **Sum-of-squares upgrades**: a pure-Lean SDP solver with symmetry reduction, `realfp_sos?` witness printing,
  lifting of `ℕ`, `ℤ` and `ℚ` goals, and further certificate forms and escalation steps ([docs/SOS.md](docs/SOS.md)).
- **Hybrid SOS + interval grid** for polynomial bounds on a box: `interval (touch := sos)`, `realfp_hybrid`,
  and a fallback from `interval (touch := auto)` ([docs/SOS.md](docs/SOS.md)).
- **Complex intervals**: `realfp_complex`, automatic dispatch from `interval` and `realfp`, disk hypotheses
  with pruning, and complex inverse trigonometric and hyperbolic functions.
- **Registered functions**: smooth `Real.sinc` across `0`, and multi-argument `@[realfp_fn]` with `Real.logb`.
- **Kernel-checked linear algebra** for small matrices: solve, determinant and symmetric eigenvalues.
- Lean and Mathlib **v4.37.1**.

**New in v0.3.0** ([CHANGELOG](CHANGELOG.md#030--2026-12-21)):

- **Verified ODE enclosures** for `x' = f(t, x)`: Lohner and Taylor-model steps, splitting, existence and
  uniqueness ([docs/ODE.md](docs/ODE.md)).
- **Optimization certificates**: linear programs (exact and floating-point duals, interval data, batches,
  split trees, sparse certificates, in-process `realfp.lp_solve`), semidefinite programs, mixed-integer LPs,
  convex QPs/SOCPs, nonlinear minimum enclosures, Lyapunov stability, and Gram-matrix SOS certificates
  ([docs/LP.md](docs/LP.md), [docs/SDP.md](docs/SDP.md), [docs/Optimization.md](docs/Optimization.md), [docs/SOS.md](docs/SOS.md)).
- **Multivariate argmin/argmax localisation** for product boxes ([docs/REFERENCE.md](docs/REFERENCE.md)).
- **Matrix exponential and sparse (CSR) linear systems**, and GPU paths for counting, singular values,
  nonsymmetric checks and least squares ([docs/LINALG.md](docs/LINALG.md)).
- **`interval_grid` and `realfp-grid`**: disjunctions with monotonicity (format 4) and the widest split rule
  (format 4c), strict goals, fast mode, the GPU check `(check := gpu)`, crash-safe certificate files,
  multi-pass campaigns and sharding ([docs/GPU.md](docs/GPU.md), [docs/Campaign.md](docs/Campaign.md),
  [docs/grid-shards.md](docs/grid-shards.md)).
- **Trust tiers** `kernel`, `lean`, `iv`, `iv-tape`, `c`, `iv-gpu`, `gpu`, and the certificate formats
  **Core Grid** (`grid`) and **Extended Grid** (`xgrid`): pure-Lean grid checkers, and the batched leaf
  tiers `iv-tape` / `iv-gpu` for `grid` and `xgrid` ([docs/TRUST_MODELS.md](docs/TRUST_MODELS.md),
  [docs/PURE_LEAN.md](docs/PURE_LEAN.md), [docs/CertificateFormats.md](docs/CertificateFormats.md)).
- **GPU slot cap and out-of-memory retry** for parallel GPU checks (`RFG_GPU_SLOTS`, `RFG_GPU_OOM_RETRIES`;
  [docs/GPU.md](docs/GPU.md)).
- **Python `realfp.Interval64`**: binary64 interval arithmetic in Python, with batch, trig/arc, geometry,
  predicate, centered-form and small linear-solve kernels, and Lean result certificates
  ([docs/PYTHON_INTERVAL64.md](docs/PYTHON_INTERVAL64.md)).
- **JavaScript / WebAssembly API** `@realfp/interval` ([docs/WASM.md](docs/WASM.md)).
- **Wheels** for Linux, macOS and Windows on x86-64 and ARM64, built on GitHub Actions
  ([docs/PYPI.md](docs/PYPI.md#wheels-for-different-platforms)).
- **Breaking:** the core Lake package was renamed from `interval64` to `realfp_core`.

> **New to Lean?** Start with **[Getting started](docs/GETTING_STARTED.md)**: a
> step-by-step guide for Windows 11, Linux and macOS, from nothing installed to
> running the examples and proving your first theorem.

## Install

Starting from scratch (no Lean, no C compiler, no Mathlib project)? Follow
[docs/GETTING_STARTED.md](docs/GETTING_STARTED.md). The short version for Lean
users:

realfp targets Lean `leanprover/lean4:v4.37.1` and Mathlib `v4.37.1`. Your
project must use the same toolchain; copy `RealFPMathlib/lean-toolchain` into
the project.

> **Preview (Lean `v4.38.0-rc2`):** The supported toolchain remains the pinned Lean 4.37.1. An optional, non-blocking CI workflow ([`.github/workflows/lean-next.yml`](.github/workflows/lean-next.yml)) builds the core, proofs and tests, and the same RealFPMathlib targets as the Linux CI job, on Lean `v4.38.0-rc2` with Mathlib `v4.38.0-rc2`. Lean 4.38 rejects `native_decide` unless `trustEvalAsAxioms` is enabled. realfp's own lakefiles enable it automatically on Lean 4.38 and later; downstream projects on 4.38 that use native proofs probably need to enable it themselves with `-DtrustEvalAsAxioms=true` or their project's `leanOptions` (downstream projects have not been tested). Lean 4.38 also removes GMP in favor of pure-Lean bignums (`Lean.Runtime.Big`), and heavy kernel reductions (e.g., `Examples/Sinc.lean`) can need higher `maxHeartbeats`.

In a Mathlib project, add this to the lakefile, then run `lake update`,
`lake exe cache get`, and `lake build`:

```lean
import Lake
open Lake DSL

package «my_project»

-- Brings the core and Mathlib (v4.37.1) with it.
require realfp_mathlib from git
  "https://github.com/schlafly1/realfp" @ "v0.3.2" / "RealFPMathlib"

@[default_target]
lean_lib MyProject
```

With a local clone, use `require realfp_mathlib from "path/to/realfp/RealFPMathlib"`
instead. To build this repository itself:

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake build                          # core library, proofs, and tests
lake exe interval64_tests
cd RealFPMathlib && lake exe cache get && lake build
```

**C compiler.** For full speed the core compiles small C kernels, so a system C
compiler with the C library headers is needed, even in kernel mode (Lean's bundled
clang has no libc headers). Without one the pure-Lean backend is used instead. Lake uses `$CC` if set, else the first of `cc`, `gcc`,
`clang` it finds; gcc and clang both work. On Windows, WSL
gives the C speed (see [Getting started](docs/GETTING_STARTED.md#2-choose-your-path)); native
Windows, or any machine without a C compiler, selects the slower **pure-Lean backend**
automatically (`IV64_BACKEND=pure` forces it, `-Kbackend=c` forces C;
[docs/PURE_LEAN.md](docs/PURE_LEAN.md)).

- **x86-64.** The AVX-512 backend (embedded rounding) is used when the compiler
  reports AVX-512F for the host (`cc -march=native`); otherwise the portable
  backend is selected automatically. To force the portable backend, build with
  `lake -Kbackend=rnerr` or set `IV64_BACKEND=rnerr` (`IV64_BACKEND=avx512`
  forces AVX-512 without the check). The environment variable is required when
  another Lake package (such as `RealFPMathlib`) is the Lake root, because Lake
  does not forward `-K` options to required packages.
- **arm64** (including Apple Silicon). The portable round-to-nearest +
  exact-error-term backend is selected automatically.

Both backends produce bit-identical results; the theorems do not depend on
which one you use. GitHub Actions CI always builds the portable backend.

Run Lean through the editor, `lake build`, or `lake lean File.lean`. Plain
`lean` / `lake env lean` do not load the compiled code unless you pass every
`--load-dynlib` and `--plugin` flag that `lake lean` passes (two are not enough for the
LP, SOS and grid libraries); `lake exe realfp-lean-args File.lean` prints them, and the
tactics' error message gives the command. Do not set `precompileModules` in your own Mathlib project: the
core package already precompiles its modules.

### Python

```bash
pip install realfp               # from PyPI (0.3.2 once the v0.3.2 GitHub Release is published)
# or the development version of this repository:
# pip install "git+https://github.com/schlafly1/realfp.git#subdirectory=python"
python -c "import realfp; realfp.init('myproject', fetch=True)"    # Lean project that depends on realfp v0.3.2
```

You still need [elan](https://github.com/leanprover/elan); see [docs/PYTHON.md](docs/PYTHON.md) for the
Quickstart and [docs/PYPI.md](docs/PYPI.md) for how releases are made.

Since v0.3.0 the package also has `realfp.Interval64`, binary64 interval
arithmetic from Python with the same directed kernels as Lean's `Interval64`, and batch functions over
float64 buffers, including trig/arc functions, centered (mean-value) form, 2D/3D geometry
distance and intersection kernels, and 2x2 / 3x3 interval linear solves; see
[docs/PYTHON_INTERVAL64.md](docs/PYTHON_INTERVAL64.md).

The same kernels also build to WebAssembly, with a JavaScript/TypeScript API (`@realfp/interval`,
Node.js and browsers); see [docs/WASM.md](docs/WASM.md).

## Usage

```lean
import RealFPMathlib

-- `realfp` looks at the goal and picks a backend. The default
-- `trust := kernel` is checked by the Lean kernel (standard axioms only).
example : ∀ x ∈ Set.Icc (0 : ℝ) 1, Real.sin x ≤ x + 1/1000 := by realfp

example : ∃! x ∈ Set.Icc (1 : ℝ) 2, x ^ 2 = 2 := by realfp

-- 128-bit dyadic intervals, for bounds below binary64 resolution:
example : Real.pi < 3.14159265358979323846264338327951 := by realfp (precision := 128)

-- Faster on large certificates, but the proof then trusts the Lean
-- compiler and the C kernels:
--   example : … := by realfp (trust := native)
```

`import RealFPMathlib` brings in the theorems and the tactics. For exploration
you can also `#eval` interval expressions such as `Interval64.sqrt 2`.

## Documentation

- [API reference](https://schlafly1.github.io/realfp/) — browsable doc-gen4 docs, rebuilt on every push to `main`
- [Tutorial](docs/TUTORIAL.md) — hands-on guide; every snippet is compiled
- [Examples](docs/EXAMPLES.md) — short proofs of famous inequalities and constants
- [Reference](docs/REFERENCE.md) — operations, theorems, kernels, tactics, and precision 128
- [Comparisons](docs/COMPARISONS.md) — FloatLib, LeanCert, two research showcases, and notes on other Lean libraries
- [Limitations](docs/LIMITATIONS.md) — known gaps
- [Pure-Lean backend](docs/PURE_LEAN.md) — no C compiler / native Windows, speed and tests
- [Trust models](docs/TRUST_MODELS.md) — the grid trust tiers `kernel`, `lean`, `iv`, `iv-tape`, `c`, `iv-gpu`, `gpu`: what each trusts, how to select it, legacy names (`iv-tape` and `iv-gpu` cover `grid` and `xgrid`)
- [Verified linear algebra](docs/LINALG.md) — certified solutions of `A x = b`, inverse and determinant bounds, eigenvalue enclosures for real symmetric (point or interval) matrices, and complex-eigenvalue enclosures with spectral-radius / Hurwitz / Schur checks for nonsymmetric ones, and least-squares / minimum-norm solutions of rectangular systems with rank and `σ_min` / pseudo-inverse bounds (approximate inverse / Jacobi + interval contraction and Gershgorin, C kernels, multithreaded on the CPU with bit-identical results, `native_decide`); since v0.3.0: [opt-in GPU paths](docs/LINALG.md#counting-singular-values-nonsymmetric-and-least-squares-on-the-gpu) for counting, singular values, nonsymmetric and least squares (bit-identical to the CPU; measured on one GB10: Gram 100–900×, counting checks 12–200× end to end, `svBounds` / `lsqSolve` 2–6× because Jacobi / approximate inverse stay on the CPU); since v0.3.0: [matrix exponential](docs/LINALG.md#matrix-exponential) and [sparse / banded / triangular (CSR) systems](docs/LINALG.md#sparse-and-structured-matrices)
- [Verified ODE enclosures](docs/ODE.md) — `x' = f(t, x)` in ℝⁿ (second order by reduction): bounds on every solution at a time and on the whole range `[t₀, t₁]`, plus existence and uniqueness, proved from Mathlib's `HasDerivAt`; Picard a priori boxes, Euler / Taylor-2 steps, Lohner steps of high order for polynomial fields (`lohCheckP`, double-double `lohCheckPD`), Taylor models for wide initial boxes (`tmCheckP`), initial-box splits and Taylor-model domain cuts (`tmSplitCheck`, `tmTreeCheck`); double-double Taylor models and output boxes below `10⁻¹⁵` (`tmCheckPD`, `lohCheckPQ`; Lorenz `x(1)` to `10⁻²⁴`); kernel mode for polynomial fields, `native_decide` otherwise; [user guide](docs/ODE.md#user-guide) with worked examples (`Examples/ODEGuide.lean`); since v0.3.0
- [Linear programming certificates](docs/LP.md) — `realfp_lp`: linear bounds and infeasibility from linear hypotheses by exact LP duality, kernel-checked, with an exact simplex search tool (`lp/`, standard library only); large LPs (thousands of rows) by binary64 duals with rigorous Neumaier–Shcherbina bounds (`native_decide`); interval data (all real LPs in an enclosure), batches of LPs in one theorem, linear case-split trees; Python: `realfp.LP`, `realfp.prove_linear` ([PYTHON](docs/PYTHON.md#linear-and-semidefinite-programs-lp-sdp))
- [SDP bounds](docs/SDP.md) — `realfp_sdp`: weak-duality bounds for semidefinite programs (max-cut, Lovász theta), exact or binary64 certificates from `sdp/realfp_sdp.py`; Python: `realfp.SDP` ([PYTHON](docs/PYTHON.md#linear-and-semidefinite-programs-lp-sdp))
- [Certified optimization](docs/Optimization.md) — mixed-integer LPs (`realfp_milp`: branch-and-bound trees with LP-dual leaves, float or exact), convex QPs and SOCPs (`realfp_qp`: Clarabel dual certificates, exact cone multipliers, interval-Cholesky curvature), two-sided enclosures `sInf (f '' box) ∈ Set.Icc lo hi` (inner side by `realfp` or SOS), and Lyapunov / Stein stability certificates (kernel); Python `realfp.MILP`, `QP`, `enclose_min`/`enclose_max`, `lyapunov`; CLI `realfp milp|qp|enclose|lyapunov`
- [Sum-of-squares certificates](docs/SOS.md) — `realfp_sos`: exact polynomial inequalities, global or under polynomial hypotheses, with an untrusted SDP search tool (`sos/`)
- [Complex interval arithmetic & `realfp_complex`](docs/REFERENCE.md#complex-interval-arithmetic-and-realfp_complex) — proved-sound rectangular boxes `CBox` and kernel-reducible `KCBox` over `ℂ` (`RealFPMathlib/Complex.lean`, `ComplexTactic.lean`) with adaptive bisection for `+ - * / ^n ^k ^w conj exp sin cos tan sinh cosh tanh log sqrt`, `re`, `im`, `‖·‖`, `normSq`, `arg`, `≠ 0`, `e₁ ≠ e₂`, and `∈ CBox.ofRatRect`
- [Python package](docs/PYTHON.md) — search for certificates in Python (numpy, cvxpy), have Lean check them: `realfp.bound`, `solve`, `eigenvalues`, `prove_sos`, `finite_sum`, `eventually`, `python -m realfp check` (source in [`python/`](python/); `pip install realfp`; [releasing](docs/PYPI.md))
- [Python `Interval64`](docs/PYTHON_INTERVAL64.md) — binary64 interval arithmetic in Python, bit-identical to Lean's `Interval64`: optional C11 CPython extension (`rn+err` or AVX-512) with ctypes and pure-Python fallbacks, tight division, `errstate(invalid=...)`, buffer-protocol `batch_*` functions (numpy optional), trig/arc functions, centered (mean-value) form, 2D/3D geometry distance/intersection kernels, 2x2 / 3x3 interval linear solves; since v0.3.0
- [JavaScript / WebAssembly](docs/WASM.md) — `@realfp/interval`: the binary64 interval kernels compiled to WebAssembly, scalar `Interval64`, `Float64Array` batch and geometry kernels, Lean's semantics; since v0.3.0
- [Finite sums](docs/FINITE_SUMS.md) — `sum_bound` / `#realfp_sum`: rigorous bounds on `∑ i ∈ Finset.range N, f i` (and `Icc`/`Ico`/`Ioc`/`Ioo`) for concrete `N`, kernel-checked up to hundreds of terms, `(trust := native)` up to millions, with harmonic, Basel and `exp`/`sin` examples
- [Eventual bounds](docs/EVENTUAL_BOUNDS.md) — `eventually_bound` / `#realfp_eventually`: bounds for all large `n : ℕ` or `x : ℝ` (`∀ n ≥ N`, `∀ᶠ … in atTop`, `∃ N`), via half-line interval certificates, substitutions and an induction step for sums and factorials; least certified cut-off with evidence; refuses false claims
- [GPU / many-box proofs](docs/GPU.md) — opt-in `interval_grid` and the `realfp-grid` search tool (CUDA or CPU) for problems needing 10⁵–10¹⁰ boxes; when to use it, trust, showcases
- [Long searches: crash-safe files, resume, campaigns](docs/Campaign.md) — sealed certificate files (atomic writes, SHA-256 trailer and sidecar), `realfp-grid verify` (integrity, decoding, replay, in constant memory), `batch --resume` / `--journal`, multi-pass campaigns (`realfp-grid campaign`, chunk files, resume, sharding) with a Lean chain theorem (`RealFP.Grid.proveCampaign`); since v0.3.0
- [Flyspeck guide: fast mode and trust levels](docs/Flyspeck.md) — the fastest way to prove Flyspeck-style inequalities: `set_option realfp.grid.fast true` (GPU or CPU search picked automatically, certificate cache, GPU check only for big certificates), batch mode for a project, `#grid_trust_report` / `scripts/grid_trust_report.sh` to list theorems that trusted the GPU, and `REALFP_GRID_CHECK=c` / `scripts/grid_recheck_cpu.sh` to recheck them on the CPU without edits; worked example Flyspeck 8293089898; since v0.3.0
- [Generic Extended Grid (`xgrid`)](docs/generic-grid.md) — `xgrid` box-search certificates for other projects: checkers, pair tables and refinements, sharded stages, `native_decide` embedding ([format reference](docs/CertificateFormats.md#29-format-5-box-search-certificates-with-tables-families-cuts-and-campaigns))
- [Taylor-model leaves for `interval_grid`](docs/TAYLOR.md) — `(taylor := true)` centred-form (first-order) and `(taylor := 2)` second-order Taylor-model leaves, 10²–10⁵× fewer boxes on small-margin bounds
- [High-dimensional grid searches](docs/N6Prep.md) — variable and disjunct limits of `grid`, overlap atoms, and the kernel-checked mode `interval_grid (kernel := true)`
- [Extended Grid (`xgrid`) extensions](docs/wleaf.md) — conjunctive atoms, the weighted-combination leaf, explicit cuts, parameters
- [Sharded campaign stages](docs/grid-shards.md) — root lists, shard / chain / override manifests, the Lean specification and the driver (`xgrid`)
- [Table refinements (fine leaf)](docs/grid-refinement.md) — refining `xgrid` pair tables, the fine leaf, refinement certificates
- [Composing certificate stages](docs/stages.md) — combining `xgrid` campaign stages with different problems into one theorem
- [N=6 campaign modules: rebuild instructions moved](docs/n6-rebuild.md) — where the N=6 rebuild notes went, and the generic `xgrid` pages that stay here
- [Pruned branches](docs/pruned-branches.md) — merged `wip-*` branches deleted from GitHub on 2026-12-14, with tip SHAs so they can be restored
- [Soundness](docs/SOUNDNESS.md) — what kernel and native mode trust, and how it is checked
- [Philosophy](docs/PHILOSOPHY.md) — design rationale

An index of these files is in [docs/](docs/README.md). The API reference
is published at <https://schlafly1.github.io/realfp/>; to generate it locally
with doc-gen4:

```bash
cd docbuild
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update doc-gen4   # first time, or after a Lean/Mathlib bump
lake build Interval64:docs Interval128:docs Interval64Proofs:docs RealFPMathlib:docs
```

The site root is `docbuild/.lake/build/doc/index.html`. Serve that directory
with `python3 -m http.server` (opening the files directly in a browser is
only partly functional). Details are in [docs/README.md](docs/README.md#api-reference-doc-gen4).

## License

realfp is licensed under the [Apache License 2.0](LICENSE). It includes
MIT-licensed code from CORE-MATH and FloatLib; see [NOTICE](NOTICE).
Changes are listed in the [CHANGELOG](CHANGELOG.md), and
[CONTRIBUTING](CONTRIBUTING.md) explains how to report bugs and contribute.
