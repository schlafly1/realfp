# realfp documentation

- [Features, packages and build details](FEATURES.md) — feature list, package names, toolchain and compiler options, and release highlights
- [Getting started](GETTING_STARTED.md) — install Lean, a C compiler and realfp on Windows 11 (WSL), Linux or macOS from scratch; run the examples; first theorem
- [Tutorial](TUTORIAL.md) — hands-on guide from setup to tactics and certificates; every snippet is compiled
- [Examples](EXAMPLES.md) — five short, self-contained proofs of famous inequalities and constants
- [Reference](REFERENCE.md) — operations, theorem names, kernels, backends, tactics, and [Precision 128](REFERENCE.md#precision-128-precision--128)
- [Comparisons](COMPARISONS.md) — measured comparisons with FloatLib, LeanCert, two research showcases, and notes on other Lean libraries
- [Limitations](LIMITATIONS.md) — known gaps (not soundness bugs), including the limits of precision 128
- [Larger kernel-checked linear algebra](KERNEL_LINALG.md) — purely kernel-checked (`decide +kernel`, standard axioms only) linear solve, inverse, determinant, positive-definiteness, symmetric and complex eigenvalues, least squares, matrix exponential (`NormedSpace.exp`), and sparse systems up to `n = 32` dense and `n = 128` sparse
- [Verified linear algebra](LINALG.md) — certified `A x = b`, inverse and determinant bounds, eigenvalue enclosures for real symmetric (point or interval) matrices, and complex-eigenvalue enclosures (Gershgorin, spectral radius, Hurwitz, Schur) for nonsymmetric ones; multithreaded CPU kernels; benchmarks against interval Gaussian elimination and naive Gershgorin
- [Verified PDE time-evolution enclosures](PDE.md) — rigorous Fourier–Galerkin time-evolution enclosures for the full infinite-dimensional 1D viscous Burgers' equation on the circle (2nd-order Duhamel + Zgliczyński viscous tail isolation), with scaled-integer certificate checking (`decide +kernel`, standard axioms only), Cole–Hopf cross-checks, and the Phase 2 roadmap for 2D Navier–Stokes vorticity on `T²`
- [Verified ODE enclosures](ODE.md) — first-order vector systems `x' = f(t, x)` (second order by reduction): every solution's value at a time and on a whole range, Picard a priori boxes + Euler/Taylor-2 steps, Lohner and Taylor-model steps of high order for polynomial fields, box splits and Taylor-model cuts (with a [user guide and worked examples](ODE.md#user-guide)), theorem in terms of Mathlib's `HasDerivAt`; on `main`, not yet in a release
- [Sum-of-squares certificates](SOS.md) — `realfp_sos`: exact rational SOS / Positivstellensatz certificates for polynomial inequalities; the `sos/` search tool
- [Linear programming certificates](LP.md) — `realfp_lp`: linear inequalities and infeasibility (Farkas) from linear hypotheses by exact LP duality, kernel-checked; matrix-form weak duality theorems; the `lp/` exact simplex (standard library only); phase 2: large LPs with binary64 duals and rigorous Neumaier–Shcherbina bounds (`native_decide`, HiGHS or a built-in float simplex); quick start, exact-vs-float guide, environment variables
- [SDP bounds](SDP.md) — `realfp_sdp`: rigorous weak-duality bounds for semidefinite programs (max-cut, Lovász theta) from Clarabel duals, Jansson-style eigenvalue correction, exact (`decide +kernel`) or binary64 (`native_decide`) checking
- [Python: LP / SDP wrappers](PYTHON.md#linear-and-semidefinite-programs-lp-sdp) — `realfp.LP`, `realfp.SDP`, `realfp.prove_linear`, CLI `realfp lp|sdp`
- [2D and improper integrals](INTEGRALS_2D_IMPROPER.md) — `integral2_bound` (2D rectangles, iterated and Fubini product form) and `improper_integral_bound` (infinite domains with explicit tails, `log`/`x^(-α)`/`1/√x` endpoint singularities, `x = u²` desingularization)
- [Complex analysis](COMPLEX_ANALYSIS.md) — `complex_zero_count` (kernel-checked polynomial root counting with multiplicity in disks and rectangles, plus Rouché's theorem), contour integral enclosures (`circleIntegral`, `rectIntegral`), and branch-cut enclosures (`arg`, `sqrt`, `log`)
- [Gamma and log-Gamma](GAMMA.md) — kernel-checked Stirling enclosures for Mathlib's `Real.Gamma` and `RealFP.lgamma`, with directed-rounding C kernels
- [Riemann zeta and Bessel functions](ZETA_BESSEL.md) — kernel-checked Euler–Maclaurin enclosures for `RealFP.zeta` (`s > 1`) and alternating-series enclosures for `RealFP.besselJ0` and `RealFP.besselJ1`, with directed-rounding C point kernels
- [Finite sums](FINITE_SUMS.md) — `sum_bound` / `#realfp_sum`: bounds on `∑ i ∈ Finset.range N, f i` for concrete `N`, kernel or native, pairwise-tree enclosures, harmonic/Basel/`exp`/`sin` examples
- [Eventual bounds](EVENTUAL_BOUNDS.md) — `eventually_bound` / `#realfp_eventually`: `∀ n ≥ N`, `∀ x ≥ X`, `∀ᶠ`, `∃ N` bounds; half-line certificates, `log`/`exp`/`1/t` substitutions, step method for sums and factorials, least cut-off; limits and LeanCert comparison
- [Python package](PYTHON.md) — `pip install realfp` (PyPI), or install from GitHub for changes after the release: numpy/cvxpy find the certificate, Lean checks it; bounds, roots and 128-bit, linear algebra, SOS, sums, integrals, eventual bounds, CLI; what `proved` means. [How releases are made](PYPI.md)
- [Python `Interval64`](PYTHON_INTERVAL64.md) — `realfp.Interval64` and `realfp.batch_*`: binary64 interval arithmetic in Python with Lean's directed kernels, backends and fallbacks, build flags, cross-platform test results; also trig/arc functions, centered (mean-value) form, 2D/3D geometry distance/intersection kernels, and 2x2 / 3x3 interval linear solves; since v0.3.0
- [JavaScript / WebAssembly](WASM.md) — `@realfp/interval`: WebAssembly build of the binary64 interval kernels, scalar and batch API, memory rules, verification; since v0.3.0
- [Taylor-model leaves](TAYLOR.md) — centred-form and second-order Taylor-model leaves for `interval_grid`
- [GPU / many-box proofs](GPU.md) — opt-in `interval_grid` + `realfp-grid` (CUDA or CPU): when to use it, trust, workflow, showcases with timings
- [Certificate formats](CertificateFormats.md) — the exact bit layouts, problem files, headers, cache keys and campaign files of the `interval_grid` certificates (Core Grid `grid`, including its single-inequality leaf kinds, and Extended Grid `xgrid` in §2.9), the other certificate kinds, versioning and known limits
- [Generic Extended Grid (`xgrid`)](generic-grid.md) — the generic `xgrid` checkers, refinements, sharded stages and `native_decide` embedding: modules, how another project uses them, limits
- [Sharded campaign stages](grid-shards.md) — root lists, shard / chain / override manifests, the Lean specification and the driver
- [Table refinements (fine leaf)](grid-refinement.md) — refining pair tables, the fine leaf, refinement certificates
- [Composing certificate stages](stages.md) — combining campaign stages with different problems into one theorem
- [Extended Grid (`xgrid`) extensions](wleaf.md) — conjunctive atoms, the weighted-combination leaf, explicit cuts, parameters
- [High-dimensional grid searches](N6Prep.md) — variable and disjunct limits, overlap atoms, kernel-checked mode (formerly "preparing realfp for N = 6")
- [Long searches: crash-safe files, resume, campaigns](Campaign.md) — sealed certificate files (atomic writes, SHA-256 trailer and sidecar), `realfp-grid verify`, `batch --resume` / `--journal`, multi-pass `grid` campaigns (`realfp-grid campaign`, chunk files, resume, sharding) with the Lean chain theorem `RealFP.Grid.proveCampaign` and `grid/campaign_lean.py --check c|iv|lean`
- [Flyspeck guide: fast mode and trust levels](Flyspeck.md) — fast `grid` proofs of Flyspeck-style inequalities: `set_option realfp.grid.fast true`, the certificate cache, batch mode, `#grid_trust_report`, and `REALFP_GRID_CHECK=c` to recheck GPU-checked theorems in the `c` tier
- [Certified optimization](Optimization.md) — mixed-integer LPs (`realfp_milp`), convex QPs and SOCPs (`realfp_qp`), two-sided enclosures of minima, Lyapunov / Stein stability certificates; Python and CLI wrappers
- [N=6 campaign modules: rebuild instructions moved](n6-rebuild.md) — where the N=6 rebuild notes went, and the generic `xgrid` pages that stay here
- [Pruned branches](pruned-branches.md) — merged `wip-*` branches deleted from GitHub on 2026-12-14, with tip SHAs so they can be restored
- [Pure-Lean backend](PURE_LEAN.md) — build and run without a C compiler (native Windows); emulated directed rounding, speed, tests, trust
- [Trust models](TRUST_MODELS.md) — the grid trust tiers `kernel`, `lean`, `iv`, `iv-tape`, `c`, `iv-gpu`, `gpu`: what each trusts, `#print axioms`, how to select it, legacy names
- [Soundness](SOUNDNESS.md) — what kernel and native mode trust; axiom audit, tests and CI
- [Philosophy](PHILOSOPHY.md) — design rationale
- [API reference](#api-reference-doc-gen4) — how to generate the browsable doc-gen4 HTML locally

The short project overview and install instructions are in the
[top-level README](../README.md).

## API reference (doc-gen4)

The Lean API docs are generated with [doc-gen4](https://github.com/leanprover/doc-gen4)
from a nested `docbuild/` Lake project, so a normal `lake build` of realfp does not
depend on the documentation generator. `doc-gen4` is pinned to `v4.37.1`, the same
Lean/Mathlib revision as this repository.

```bash
export PATH="$HOME/.elan/bin:$PATH"
# First time, and after changing Lean or Mathlib:
cd docbuild
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update doc-gen4
# Public libraries: Interval64, Interval128, Interval64Proofs, RealFPMathlib
lake build Interval64:docs Interval128:docs Interval64Proofs:docs RealFPMathlib:docs
```

The site root is `docbuild/.lake/build/doc/index.html`. Opening the files
directly in a browser is only partly functional (same-origin policy); serve
them instead:

```bash
cd docbuild/.lake/build/doc && python3 -m http.server
```

`doc-gen4` also builds HTML for the Lean core (`Init`, `Std`, `Lake`, `Lean`)
and, when documenting `RealFPMathlib`, for Mathlib and the other imported
packages. That output is large and is not committed (`.lake` is gitignored).
On GitHub Actions, a workflow that builds this site and deploys it to GitHub
Pages is kept as a draft until it can be pushed with a `workflow`-scoped
token. The repository is public, so GitHub Pages is available on the free plan.
