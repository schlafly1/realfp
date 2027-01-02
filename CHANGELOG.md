# Changelog

All notable changes to realfp are listed here. Versions follow
[Semantic Versioning](https://semver.org/); before 1.0 the API may still change
between minor versions.

## Unreleased

- **Verified PDE time-evolution enclosures (2D Navier–Stokes vorticity on `T²`, Phase 2).**
  Extended the Duhamel + infinite-dimensional first-exit PDE framework to the **full
  infinite-dimensional** 2D incompressible Navier–Stokes vorticity equation
  `ω_t + (u · ∇)ω = ν Δω` on `T²` in the odd-odd sine-sine invariant subspace with
  Biot–Savart (`RealFPMathlib/PDE/NavierStokes2D.lean`, `PDE/NavierStokes2DInt.lean`,
  `PDE/NavierStokes2DCert.lean`): `IsNS2DVortSol`, 2D shell-counting and `ℓ¹` tail bounds
  (`summable_abs_oddExt_and_tail_le`), low-mode convolution split (`nsNonlin_tail_bound`),
  sharp 3-part Zgliczyński high-mode tail-isolation bound (`nsNonlin_high_mode_bound`),
  scaled-integer checkers `ns2dIntCheck` / `ns2dCertCheck` + `ns2d_cert%`, and soundness
  theorems `RealFP.ns2dInt_sound` and `RealFP.ns2dCert_sound` (reusing
  `first_exit_infinite_II`). Added kernel-checked (`decide +kernel`) example `ns2d_nu025_T05`
  (`ν = 1/4`, `ω₀ = 0.1 sin(x)sin(y) + 0.1 sin(2x)sin(y)`, `T = 1/2`, `M = 5`, 25 modes,
  10 steps, widths `(1.6..2.8) × 10⁻⁵`, 103 s, proving strictly nonzero nonlinear cascade
  modes `w(1, 2) > 0` and `w(3, 2) < 0`, cross-checked against a 2D spectral RK4 solver) in
  `RealFPMathlib/Examples/PDENavierStokes2D.lean`, plus 5 fast kernel unit tests in
  `RealFPMathlib/Tests/PDETest.lean`. All theorems and examples use only the three standard
  axioms; zero `sorry`. Updated `docs/PDE.md`.

- **Verified PDE time-evolution enclosures (1D viscous Burgers, Phase 1).** Added a general
  Duhamel + infinite-dimensional first-exit framework (`RealFPMathlib/PDE/Basic.lean`,
  `PDE/IntInterval.lean`) and rigorous Fourier–Galerkin checkers and soundness theorems for the
  **full infinite-dimensional** Fourier-sine system of 1D viscous Burgers' equation
  `u_t + u u_x = ν u_xx` on the circle (`PDE/Burgers.lean`, `PDE/BurgersInt.lean`,
  `PDE/BurgersCert.lean`): `RealFP.burgers_sound`, `RealFP.burgersC_sound`,
  `RealFP.burgersInt_sound`, and certificate-driven `RealFP.burgersCert_sound` with
  `burgers_cert%`. All library theorems and `burgers_nu02_T1` (`ν = 0.2, u_0 = sin x, T = 1`,
  `N = 16`, 40 steps, widths `(1.0..3.5) × 10⁻³`, 77 s) are kernel-checked (`decide +kernel`)
  using only the three standard axioms; `burgers_nu01_T1` (`ν = 0.1, u_0 = sin x, T = 1`,
  `N = 24`, 100 steps, widths `(2.6..16.8) × 10⁻⁴`, ~0.9 s via `native_decide`) is included in
  `RealFPMathlib/Examples/PDEBurgers.lean` alongside fast kernel unit tests in
  `RealFPMathlib/Tests/PDETest.lean`. All enclosures are cross-checked against 40-digit exact
  Cole–Hopf solutions. Documentation in `docs/PDE.md`.

- **Precision-128 `arctan`, `atan2`, `tan`, `arcsin`, `arccos`, full-domain `log`, `I128TMF` `arcsin`/`arccos` integrals, and multivariate centred forms (`MCertQ`).**
  Wired 128-bit `DI.atan` into `Interval128.Dy.evalQ` and added 128-bit `DI.tan` (endpoint
  evaluation when `cos` excludes `0` on the interval, `[-∞, ∞]` near/across poles), `DI.asin`,
  `DI.acos` (cancellation-free near `±1` via `arctan` and `√((1 - x)(1 + x))`), `DI.atan2`
  (quadrant reduction + `[-π, π]` on the branch cut), and full-domain `DI.log` (negative
  intervals and intervals containing `0`), with soundness proofs (`mem_atan`, `mem_atan2`,
  `mem_tan`, `mem_asin`, `mem_acos`, `mem_log`) in `RealFPMathlib/I128DyTransc.lean`. Added
  `asinF`/`acosF` (`ok_asin`/`ok_acos`) to `RealFPMathlib/I128TMF.lean` for 128-bit Taylor-model
  `integral_bound`. Added 128-bit nested multivariate centred-form certificates
  (`ECertQ`, `encQ`, `MCertQ`, `checkMQ` in `Interval128/Dyadic.lean`; `encQ_mem`,
  `checkMQ_sound`, `proveM_le/lt/ge/gt` in `RealFPMathlib/I128Deriv.lean`) wired into
  `interval (precision := 128)` (`IntervalTactic.lean`). Extended `interval128_tests` to 194
  points (177 unary + 17 `atan2`) and 161 intervals against 50-digit `mpmath` references (0
  failures), and added 30+ digit trig/`atan2`/negative-`log` examples, 25-digit `arcsin`/`arccos`
  integrals, and a 2D centred-form tightness example in `Examples/Precision128.lean`. Only the
  standard three axioms; no `sorry`.

- **Augmented-system kernel least squares.** Added `lsqAugIntCheck`
  (`Interval64/Kernel/LinAlgInt.lean`), which certifies `min ‖A x - b‖₂` by solving the dense
  augmented system `[[I, A], [Aᵀ, 0]] [r; x] = [b; 0]` with `linSolveVecIntCheck`, and
  `lsqAugIntCheck_sound` (`RealFPMathlib/KLinAlgInt.lean`), with the same conclusions as
  `lsqIntCheck_sound`: full column rank, the normal equations, global `L²` optimality, and
  entrywise bounds on the least-squares solution. `lsqIntCheck` stays the fast path.
  `lsqAug_32x16` takes 12.1 s (normal equations `lsq_32x16`: 1.1 s). On a `5 × 4` matrix with
  `κ₂(A) ≈ 4.7·10⁹`, `lsqNormal_ill_fails` shows the normal-equations check rejects the `Float`
  certificate, while `lsqAug_ill` certifies the solution in 0.11 s. Tests `lsq_aug_3x2` and
  `reject_rank_deficient_aug`. Only the standard three axioms; no `sorry`.

- **Larger kernel-checked linear algebra (`RealFP.KLinInt`).** Added scaled-integer `List (List Int)`
  kernel checkers (`Interval64/Kernel/LinAlgInt.lean`), `Float` certificate generators and
  elaboration macros (`Interval64/Kernel/LinAlgIntCert.lean`), and full soundness proofs against
  Mathlib `Matrix` and `NormedSpace.exp` (`RealFPMathlib/KLinAlgInt.lean`, `KLinAlgIntExpm.lean`)
  with only the standard three axioms (`decide +kernel`, zero `sorry`, no `native_decide`).
  Scales dense linear solve to `n = 32` (2.44 s; `n = 8` is 0.08 s vs 2.28 s for `RealFP.KLin`,
  29× faster), inverse/determinant/`LDLᵀ` `PosDef`/symmetric eigenvalues to `n = 16`, least squares
  to `32 × 16` (1.18 s), nonsymmetric complex eigenvalues to `n = 16` (1.85 s), `NormedSpace.exp`
  to `n = 16` (5.50 s), and sparse tridiagonal `PosDef`/solve to `n = 128` (1.10 s).
  Examples in `RealFPMathlib/Examples/KLinAlgInt.lean`; documentation in `docs/KERNEL_LINALG.md`.

- **Riemann zeta and Bessel functions.** Added kernel-checked enclosures for `RealFP.zeta`
  (Mathlib's `riemannZeta`, for real arguments greater than 1) using Euler–Maclaurin bounds,
  and for `RealFP.besselJ0` and `RealFP.besselJ1` (from Mathlib's `Complex.besselJ`) using
  alternating power series. Added directed-rounding C hooks, C-versus-Lean randomized tests,
  Python expression-translator support, examples, tests, and
  [documentation](docs/ZETA_BESSEL.md). Kernel proofs use only standard axioms.

- **Certified complex analysis (`complex_zero_count`, contour integrals, branch cuts).** Added
  kernel-checked polynomial zero counting with multiplicity in open disks and open rectangles
  (`RealFPMathlib/ComplexZeroCount.lean`, `ComplexZeroCountTactic.lean`) using an adaptive
  4-half-plane winding-number certificate (`WindTree`), rational stereographic circle and
  piecewise-linear rectangle contours, and Rouché's theorem (`HasWind.rouche`). Added
  `circleIntegral` and `rectIntegral` real/imaginary reductions to 1D `intervalIntegral`s for
  `integral_bound` (`RealFPMathlib/ContourIntegral.lean`). Upgraded `CBox.carg`/`KCBox.carg`
  (tight upper-half-plane boundary on `(-∞, 0)`) and `CBox.csqrt`/`KCBox.csqrt` (exact
  algebraic half-angle formula `csqrt_mem_all`, sound everywhere including `0` and across
  `(-∞, 0)`), with examples, tests, axiom-audit wiring, and
  [documentation](docs/COMPLEX_ANALYSIS.md). All theorems use only standard Lean axioms.

- **Gamma and log-Gamma.** Added kernel-checked enclosures for Mathlib's `Real.Gamma`, including
  negative non-integer arguments, and for `RealFP.lgamma = Real.log ∘ Real.Gamma` on positive
  arguments, based on proved Stirling bounds. Added directed-rounding C hooks, C-versus-Lean
  randomized tests, Python expression-translator support, examples, tests, and
  [documentation](docs/GAMMA.md). Kernel proofs use only standard axioms.

- **2D and improper kernel integrals (`integral2_bound`, `improper_integral_bound`).** Added
  kernel-checked 2D rectangle integration (`RealFPMathlib/Integral2D.lean`,
  `RealFPMathlib/Integral2DTactic.lean`) using multivariate Taylor models (`mtmEval`) and
  adaptive binary split trees (`RectCert`), supporting both iterated
  `∫ x in a..b, ∫ y in c..d, f x y` and product-rectangle Bochner integrals
  `∫ p in Set.Icc a b ×ˢ Set.Icc c d, f p` (via Fubini). Added improper-integral splitting,
  dominating-tail (exponential, Gaussian, power-law), endpoint-singularity (`log`, `x^(-α)`,
  `1/√x`), and square-root desingularization (`x = u²`) lemmas
  (`RealFPMathlib/ImproperIntegral.lean`) plus the `improper_integral_bound` tactic
  (`RealFPMathlib/ImproperIntegralTactic.lean`), examples, unit tests, and documentation
  ([docs/INTEGRALS_2D_IMPROPER.md](docs/INTEGRALS_2D_IMPROPER.md)). All theorems are
  kernel-checked with standard axioms only.

- **Taylor-model + SOS hybrid (`realfp_taylor_sos`).** Added multivariate Taylor models
  (`RealFPMathlib/TaylorSOS.lean`) paired with exact Putinar sum-of-squares certificates
  (`RealFPMathlib/TaylorSOSTactic.lean`, `docs/TAYLOR_SOS.md`) for proving non-polynomial
  inequalities on boxes (`exp`, `log`, `sin`, `cos`, `sinh`, `cosh`, `sqrt`, `atan`, and
  rational/polynomial operations). Proved kernel-checked soundness (`ok_mtmEval`,
  `tsosOK_sound`, `checkTSOS_sound`, `proveTSOS_le`/`ge`/`lt`/`gt`) using only standard Lean
  axioms, with 2D and 3D tight-margin examples in `RealFPMathlib/Examples/TaylorSOS.lean`.

- **Stronger kernel integrals (`integral_bound`).** Added 128-bit dyadic `arctan` (`DI.atan`)
  and extended fixed-point Taylor models (`I128TMF`) to support `arctan`, `sqrt`, `sinh`,
  `cosh`, `tanh`, `tan`, `logb 2`, and `logb 10` (all kernel-checked with standard axioms
  only). `integral_bound` now proves paired `Set.Icc` / `And` bounds with a single certificate
  (2× faster), adds `K = 64` fixed-point precision, and automatically uses fixed-point Taylor
  models at default precision when symbolic-derivative quadrature (`KQuadShare`) fails or needs
  many transcendental cell evaluations (e.g. 12-digit `∫₀¹ arctan x` drops from ~170 s to ~7 s,
  and 16-digit enclosures of `∫₀¹ arctan x`, `∫₀¹ exp(-x²)`, and `∫₁² log x` prove in kernel
  mode). Documented that the LeanCert benchmark goal `p17` (`∫₀¹ arctan x ≤ 0.43882`) is
  mathematically false since `∫₀¹ arctan x dx = π/4 − (ln 2)/2 ≈ 0.4388245731 > 0.43882`.

- **Documentation.** Expanded `README.md` and organized it for three kinds of users: mathematicians
  proving numerical lemmas in Lean, programmers using the Python and JavaScript packages, and
  mathematicians working on large computer-assisted proofs.

- **CI maintenance.** Added an optional Lean 4.38 RC compatibility workflow and a Windows job for
  the RealFPMathlib library modules (pure-Lean backend); examples, tests and the full axiom audit run
  there only as a non-blocking step, because under the pure-Lean backend several examples exceed their
  heartbeat limits and the ODE examples take about an hour each. Python tests now also run when the Lean sources, C
  sources, build configuration or search tools they depend on change. GitHub Actions were updated
  to current major versions that run on Node 24.

- **Windows Mathlib build.** On native Windows the Mathlib layer now skips the optional grid C
  libraries (which use POSIX APIs) even when a C compiler is installed, consistent with the default
  pure-Lean backend. Setting `CC` explicitly still enables them.

- **Windows: disable precompiled Mathlib libraries by default.** Native Windows now interprets
  the LP, SOS and grid libraries in RealFPMathlib instead of building and loading DLLs, matching
  the core pure-Lean backend.

- **Python 3.14 wheels.** Added CPython 3.14 wheels on all six release platforms and updated
  cibuildwheel from v2.22 to v4.4. Python 3.9 through 3.13 wheels are retained.

- **Documentation.** Shortened `README.md` to an overview, installation, three checked examples,
  a trust summary and links; moved the detailed material to [docs/FEATURES.md](docs/FEATURES.md).
  The README, [Getting started](docs/GETTING_STARTED.md) and [Soundness](docs/SOUNDNESS.md#two-trust-tiers)
  now present two trust tiers, **kernel** and **native**, with a reference table of the grid trust
  models and certificate formats in Soundness. `scripts/check_tutorial_snippets.py` also checks the
  README examples.

## [0.3.2] — 2026-12-30

- **Soundness fix: packed tapes of `iv-tape` / `iv-gpu`.** The batch evaluators `evalLeafBatchCpu` and
  `evalLeafBatchGpu`, and the theorems on top of them (`proveVPureTape`, `proveWPureTape_valid`, … and their GPU
  versions), took packed tapes that nothing tied to the atoms being proved, while the C code runs on those tapes. With
  the tapes of `x ≤ 5` one could prove `x ≤ 0` on `[1, 2]`, and so `False`. The tapes now carry the proof that they
  belong to the problem (`PackedFor`, `PackedW`, as `TapesFor` and `WData` already did). `interval_grid` and `xgrid`
  always built matching tapes, so theorems proved with them are not affected. Also, a `false` of the CPU evaluator is
  now rechecked with the Lean definition, since the C code also returns `false` when it runs out of memory or does
  not accept the tapes. API change: build the tapes with `PackedFor.build as A` (was `packATs as A`);
  `checkGridWPureBatchF` and `leavesOKBatch` take the data `D` first. Regression tests are in
  `Tests/NativeSoundnessTest.lean`. Fixed in [#3](https://github.com/schlafly1/realfp/pull/3) (`2c21ed6`).

- **Grid C OOM hardening & GPU cache verification.** Allocation failures in `RealFPMathlib/c/grid_tape.c`
  and `grid_w.c` now abort (`rfg_oom`) instead of returning `false`, and all seven grid `@[implemented_by]`
  wrappers (`checkGrid`, `checkGridT`, `checkGridQ`, `checkGridV`, `checkGridVT`, `checkGridWT`,
  `checkGridXT`) recheck any C `false` with the Lean specification so C can never contradict Lean on
  unsupported inputs. In `RealFPMathlib/c/iv_tape_batch.c`, the `RFG_GPU_KEEP_CTX` GPU job cache now
  stores and `memcmp`-compares the full serialized tape bytes on an FNV-1a hash hit, rebuilding on
  mismatch.

- **Native-hook CI manifest and randomized grid differential tests.** Added `scripts/check_native_hooks.py`
  and `scripts/native_hooks.json` (run in CI) to audit every `@[iv64_by]` and `@[implemented_by]` hook,
  its differential test(s), and any underscore-prefixed arguments. Added reproducible randomized C-vs-Lean
  differential tests for grid formats 1–4 and `iv-tape` (including malformed tapes) in
  `RealFPMathlib/tests/GridDiffTest.lean` (`lake exe grid_diff_test`, run in CI).

- **Expanded axiom audit coverage.** `RealFPMathlib/AxiomAudit.lean` and `AxiomAuditCore.lean` now import
  `Examples.Complex`, `Examples.HybridSOS`, `Examples.KLinAlg`, `Examples.MultiArgExt`, and Tests
  `NativeSoundnessTest`, `SOSSolveTest`, `ComplexTacticTest`, `ComplexTest`, `ODETest`, and
  `PredicatesTest`.

- **Documentation fixes.** Updated stale statements in `README.md`, `docs/LIMITATIONS.md`,
  `docs/SOUNDNESS.md`, `docs/COMPARISONS.md`, `docs/SOS.md`, and `docs/REFERENCE.md` (kernel-checked
  small-matrix linear algebra `RealFP.KLin`, `iv-gpu` CPU fallback, in-Lean SOS solver with symmetry
  reduction, hybrid SOS + interval grid, complex intervals, and Lean 4.37.1 toolchain notes).

- **Build fix.** All grid C code is compiled as GNU C11, avoiding a link error with the glibc C23
  `__isoc23_strtol` symbol on newer compilers (`ccb067f`). The root lakefile passes
  `-DtrustEvalAsAxioms=true` on Lean 4.38 and later (`1ec1e42`).

- **npm.** The WebAssembly package `@realfp/interval` is published to npm by a GitHub Actions workflow on
  each GitHub Release (`a0e02b7`, `572c902`).

- **Paper.** `paper/realfp.tex` is the working draft for `main`; `paper/realfp-v0.3.2.tex` / `.pdf` is the
  frozen paper for this release.

## [0.3.1] — 2026-12-24

- **Soundness fix: `nextUp` / `nextDown` at signed zero.** The C kernels `iv64_next_up` / `iv64_next_down`
  returned `+0` for `nextUp (-0)` and `-0` for `nextDown (+0)`, while the Lean definitions (and IEEE 754) give
  the smallest subnormal of the matching sign, so `native_decide` could contradict the kernel and prove `False`.
  The C code now agrees. No other Lean definition in the library uses these two functions, so existing theorems are
  not affected. The differential tests now compare both functions with their Lean definitions.

- **Soundness fix: native status queries.** Native (compiled) status queries that `native_decide` could use
  were moved to `IO`, so they can no longer be evaluated inside a proof, and `iv-gpu` falls back to the CPU
  when no GPU is available (`51a2e29`). Regression checks are in `Tests/NativeSoundnessTest.lean`.

- **Sum-of-squares upgrades (pure Lean).** The SOS search no longer needs CSDP/FFI/BLAS: a pure-Lean SDP
  solver with symmetry reduction finds the certificates, `realfp_sos?` prints witnesses, and goals over
  `ℕ`, `ℤ` and `ℚ` are lifted to `ℝ` (`791784b`). Further certificate forms and escalation steps:
  triple constraint products, degree raising, the constraint-sum multiplier `qlin`, and facial reduction at
  rational zeros (`cb2412a`). See `docs/SOS.md`.

- **Hybrid SOS + interval grid for polynomial bounds on a box.** `TCert` gained a kernel-checked `.sos`
  leaf. Bisection closes subboxes away from the zeros with fast interval leaves and closes subboxes near a
  zero with local Putinar SOS certificates. Use `interval (touch := sos)`, `realfp (touch := sos)` or
  `realfp_hybrid`; `interval (touch := auto)` / `realfp (touch := auto)` fall back to it on polynomial goals,
  which also closes irrational-zero cases such as `x^4 - 4x^2 + 4 ≥ 0` on `[0, 3]`. Examples:
  `RealFPMathlib/Examples/HybridSOS.lean` (`9f4f428`).

- **Complex intervals.** Proved-sound `CBox` and kernel-reducible `KCBox` over `ℂ` (`602126a`), and the
  `realfp_complex` tactic, which checks bisection certificates with `decide +kernel` (`cae3c0b`).
  `interval` and `realfp` forward goals involving `ℂ` to `realfp_complex`; disk hypotheses
  (`‖z‖ ≤ r`, `‖z - z₀‖ ≤ r`, `Complex.normSq … ≤ r`) give the circumscribing square with kernel-checked
  subbox pruning; `Complex.arctan` and the principal-branch `RealFP.carcsin`, `carccos`, `carsinh`,
  `carcosh`, `cartanh` have sound enclosures (`92b037d`). Examples: `RealFPMathlib/Examples/Complex.lean`.

- **Registered functions.** Smooth `Real.sinc` on all of `ℝ`, with alternating Taylor enclosures near `0`,
  centred forms, touching bounds at `0`, and optimisation and `integral_bound` across `0`. Multi-argument
  `@[realfp_fn]` (`IExpr.extN`, `ExtFnN`, `ExtSoundN`), with the built-in two-argument `Real.logb`
  (`6c6acb1`). `RealFPGrid` handles the new `extN` case (`25fe3ee`).

- **Kernel-checked linear algebra for small matrices:** solve, determinant and symmetric eigenvalue bounds
  checked by the kernel (`6fe9461`).

- **Lean and Mathlib v4.37.1** (`4bd0fce`). Dyadic fixed-point arithmetic replaces hot `Rat`/`Nat.gcd` loops
  in the transcendental, trigonometric and inverse-trigonometric kernels, and the proofs build on both
  v4.37.1 and v4.38.0-rc2 (`f862da5`).

- **N=6 generators and four-squares pilot moved to sphere-packing.** `grid/n6/` (the N=6 certificate generators
  `gen_tabcert.py`, `gen_finecert.py`, `gen_ndfull.py`, their helpers, and the Lean helper scripts) is now
  `n6/realfp/` in [schlafly1/sphere-packing](https://github.com/schlafly1/sphere-packing), and
  `grid/pilot/foursq/` (the four-squares pilot campaign) is now `lean-realfp/foursq/` there. The two test-vector
  files that `RealFPGridN6Tests/ArgMod2Vec.lean` and `Split.lean` read with `include_str` moved to
  `RealFPMathlib/RealFPGridN6Tests/`. `grid/tests/test_gen_pure.py` uses the sphere-packing copy
  (`SPHERE_PACKING_DIR`, default a sibling `../sphere-packing`) and is skipped when it is not found. References in
  docs and comments now point to the new locations. No library code or certificate-format change.

- **Tutorial snippet check repaired.** `scripts/check_tutorial_snippets.py` no longer crashes on an extension
  without an example file of the same name (`Logb`), and the tutorial examples it then reported as missing
  were added to `Tutorial.lean`, `Sinc.lean` and `MultiArgExt.lean` (`43d748a`).

- **Paper.** `paper/realfp.tex` is the working draft for `main`; `paper/realfp-v0.3.1.tex` / `.pdf` is the
  frozen paper for this release. The working draft covers the post-0.3.0 features above.

## [0.3.0] — 2026-12-21

- **GPU slot cap and out-of-memory retry for parallel GPU checks:** both Lean GPU tiers (`rfg_gpu_check_v` for `(check := gpu)` and `rfg_iv_tape_batch_gpu` for `iv-gpu`) go through `c/grid_gpu.c`. A process takes one of `RFG_GPU_SLOTS` `flock` lock-file slots before it creates its CUDA context (default 4; `0` or negative disables the cap) and releases the context and the slot at the end of each GPU check or leaf batch, so at most that many processes hold a live CUDA context at once (`RFG_GPU_KEEP_CTX=1` keeps the context until exit). This avoids `CUDA context creation failed` when a parallel `lake build` runs many GPU checks, including on machines with unified CPU/GPU memory. A CUDA context creation or device allocation that fails with out of memory is retried `RFG_GPU_OOM_RETRIES` times (default 6) with backoff. See `docs/GPU.md`.

- **Wheels for different platforms:** the manual `Wheels` workflow (`.github/workflows/wheels.yml`) builds CPython 3.9–3.13 wheels with `cibuildwheel` on six runners (Linux x86_64 / aarch64, macOS x86_64 / arm64, Windows AMD64 / ARM64), each building only its native architecture, plus the sdist; the wheels are workflow artifacts. The release workflow `.github/workflows/pypi-release.yml` builds the same sdist and wheels from the tag and publishes them when a GitHub Release is published. See `docs/PYPI.md`.

- **Tight division and inverse (IEEE 1788 style):** `Interval64.div` / `inv` and the kernel `KI.div` / `KI.inv` now enclose `x / y` for every `y ≠ 0` even when the divisor contains 0, so a divisor with 0 as one endpoint gives a tight half-line (for example `[1, 2] / [0, 4] = [0.25, +∞]`). `invTotal` keeps the old rule (the whole line when the divisor contains 0) for the evaluators and checkers. C, WASM, Python and `certify.enclosure` follow the same rule. See `docs/PYTHON_INTERVAL64.md` and `docs/WASM.md`.

- **Geometric predicates in Lean, WASM predicates, real-number lifting and trace certificates:** `Interval64/Predicates.lean` defines `orient2dIv`, `orient3dIv`, `incircleIv`, `insphereIv`, `planeSideIv` and kernel versions, and `RealFPMathlib/Predicates.lean` proves that a positive or negative interval result gives the sign of the exact real determinant. The WASM API exports the same predicates (point, interval and batch). Python gained scalar `min` / `max` and `Interval64.of_rational`. `certify.enclosure(..., lift_real=True)` and `certify.trace` (alias `certify.tape`) prove the enclosure for the expression over ℝ, chaining the steps of a recorded computation. See `docs/PYTHON_INTERVAL64.md` and `docs/WASM.md`.

- **Python `Interval64` triangle-triangle and segment-segment geometry, and small interval linear solves:** `triangle_triangle_intersect` / `batch_triangle_triangle_intersect` (3D, 3-state `DISJOINT (-1)`, `INDETERMINATE (0)`, `INTERSECTS (+1)`), `segment_segment_intersect_2d` / `batch_segment_segment_intersect_2d` (2D, 3-state, optional parameter enclosures `t`, `u`), `segment_segment_dist2` / `batch_segment_segment_dist2` (3D, sound non-negative enclosure, parallel- and degenerate-safe), and `solve2x2` / `solve3x3` / `batch_solve2x2` / `batch_solve3x3` (Cramer's rule intersected with a residual-centered refinement; scalar returns `None` for singular or invalid systems, batch writes invalid and counts toward `errstate`). C and pure-Python backends are bit-identical. See `docs/PYTHON_INTERVAL64.md`.

- **Python centered (mean-value) form:** `centered_form(f_mid, grad, x, *, mid=None, direct=None)` (alias `mean_value_form`) and the fused buffer kernel `batch_centered_form(f_mid, g_lo, g_hi, x_lo, x_hi, mid=None, direct=None)` (alias `batch_mean_value_form`) compute `f(m) + sum_k G_k * (X_k - m_k)`, optionally intersected with a direct evaluation, in one C / pure-Python loop. Useful for dependency reduction on widened inputs. See `docs/PYTHON_INTERVAL64.md`.

- **Python `Interval64` trig/arc primitives, exact export helpers, and 3D geometry kernels:**
  * Added outward-rounded `sin`, `cos`, `acos`, `atan2`, and `hypot` (scalar functions, `Interval64.sin/cos/acos`, `IntervalArray` methods, and `batch_sin` / `batch_cos` / `batch_acos` / `batch_atan2` / `batch_hypot` in both C and pure-Python backends). `acos` matches `sqrt` / IEEE-1788 bare decoration (intersects overlapping intervals with `[-1, 1]`; signals invalid only when completely outside `[-1, 1]`), `atan2` is sound across the `(-pi, pi]` branch cut, and `hypot` is overflow/underflow-safe.
  * Added exact export methods `Interval64.to_scaled_int(scale)` and `Interval64.to_rat_bounds()` using exact binary-float rational arithmetic.
  * Added 3D geometry kernels `batch_norm2`, `batch_hypot3`, `batch_det3x3` (alias `batch_triple_product`), `batch_sum` / `IntervalArray.sum()`, `point_segment_dist2` / `batch_point_segment_dist2`, `point_triangle_dist2` / `batch_point_triangle_dist2`, `segment_triangle_intersect` / `batch_segment_triangle_intersect`, and `ray_triangle_intersect` / `batch_ray_triangle_intersect` with 3-state constants `DISJOINT (-1)`, `INDETERMINATE (0)`, `INTERSECTS (+1)`. See `docs/PYTHON_INTERVAL64.md`.

- **Multivariate argmin/argmax localisation:** `realfp` now proves
  `∃ p ∈ B', ∀ r ∈ B, f p ≤ f r` (and `f r ≤ f p` for argmax) when `B'` and `B` are product boxes
  `Set.Icc a₁ b₁ ×ˢ … ×ˢ Set.Icc aₙ bₙ` (any nesting; `fun p : ℝ × ℝ => …` or `fun (x, y) => …`).
  It takes a minimiser of `f` on `B'` (compactness), a rational witness `q ∈ B'` found by branch
  and bound and a level `M ≥ f q`, and proves `M ≤ f` on up to `2n` slabs covering `B \ B'` with
  `interval` (options such as `(precision := 128)` are passed on). Boundary minima (inner box
  touching the outer box, empty slabs) are handled. New lemmas `RealFP.Opt.exists_isMin_in_of` /
  `exists_isMax_in_of`. The one-variable path is unchanged. Examples:
  `RealFPMathlib/Examples/Optimization.lean`.

- **In-process float LP solve and in-process `LP.certificate()`:** `realfp.lp_solve(c, A_ub, b_ub,
  A_eq, b_eq, bounds, sense="min"|"max", solver="auto"|"highs"|"simplex")` (also `realfp.lp.lp_solve`)
  solves one LP in floating point in the current process and returns an `LPSolution` (`status`,
  `value`, `x`, `y_ub`, `y_eq`, `solver`), for search loops that solve many LPs. No `Fraction`
  conversion, text format or subprocess; duals use the Neumaier–Shcherbina sign convention of
  `LP.certificate`. `LP.solve_float()` does the same for an existing `LP`. `LP.certificate()` now
  calls the LP tool in process (same certificates, messages and errors) instead of starting a
  subprocess per call, unless `$REALFP_LP` names an executable or `$REALFP_LP_PYTHON` another
  interpreter. See `docs/LP.md`.

- **Kernel-mode division in `certify` real-number lifting:** `certify.enclosure(..., lift_real=True)` and
  `certify.trace(..., lift_real=True)` now support division in `mode="kernel"` as well as `mode="native"`.
  New bridge lemmas `Interval64.KF.div_toI` (`toI (KI.div a b) = toI a / toI b`) and `div_wf` in
  `Interval64Proofs/KernelInterval.lean` (standard axioms only) rewrite the kernel division to
  `Interval64.div` before `RealFP.mem_toSet_div`, with the same `denominator ≠ 0` side hypothesis.

- **`iv-gpu` handles up to 32 variables (was 16):** the GPU leaf kernel `rfg_leaves`
  (`c/grid_gpu_kernel.cu`, shared by the legacy `gpu` tier and `iv-gpu`) now sizes its per-atom
  centred-form lists and per-thread variable arrays for `RFG_MAXD` = 32 variables, the limit of
  the checkers (`gridMaxD`). `iv-gpu` (`rfg_iv_tape_batch_gpu`, `c/iv_tape_batch.c`) sends leaves
  of problems with up to 32 variables to the GPU (`RFG_IVGPU_MAXD` in `c/grid_gpu.h`); only atoms
  with opcodes the kernel lacks still run on the CPU flat-tape evaluator. The legacy `gpu` tier
  (`rfg_gpu_check_v`) still falls back to the CPU above 16 variables (`RFG_GPU_MAXD` stays 16).
  `RealFPGridN6Tests/WPureBatch.lean` adds 18-, 20- and 32-variable `iv-tape` tests (natural and
  centred leaves) that agree with the pure checker.

- **`iv-tape` and `iv-gpu` for Extended Grid (`xgrid`, format 5W / 5X):** batched walkers
  `RealFPGridX/WPureBatch.lean` (`walkWFBatch`, `checkGridWPureBatchF`, `checkGridWPureTape`,
  `checkGridWPureGpu`) and `RealFPGridX/XPureBatch.lean` (`XPDataB`, `checkGridXPureTape`,
  `checkGridXPureGpu`, cross-tree `leavesOKTape` / `leavesOKGpu`), and campaign range drivers
  `RealFPGridND/CheckBatch.lean` (`XP.ND.Tape.ndRange` / `ndLeafRange`, `XP.ND.Gpu.ndRange` /
  `ndLeafRange`), with soundness in `RealFPGridXSound/WPureBatch.lean` and
  `RealFPGridXSound/XPureBatch.lean`. Leaves are batched across trees and roots (up to 65 536 per
  batch). `c/iv_tape_batch.c` and `c/grid_gpu_kernel.cu` support `sin` / `cos`; GPU leaves from the
  first rejected leaf on are re-checked by the CPU flat-tape evaluator. `iv-gpu` reuses the single axiom
  `RealFP.Grid.VPure.gpu_tape_batch_trusted`; `iv-tape`
  adds none beyond `native_decide`. `sphere-packing/n6/realfp/gen_ndfull.py --iv-tape` / `--iv-gpu` generates the
  campaign modules. See `docs/TRUST_MODELS.md`.

- **Batched leaf evaluation tiers `iv-tape` and `iv-gpu` (opt-in):** `interval_grid (check := iv-tape)`
  and `(check := iv-gpu)`, also via `set_option realfp.grid.check` and `REALFP_GRID_CHECK`.
  Lean's proved batched walker `RealFP.Grid.VPure.walkVFBatch` (`RealFPGridX/VPureBatch.lean`)
  keeps certificate decoding, splitting, monotonicity nodes, second-order leaves and tape
  validation `validV` in Lean, and sends the natural and centred leaves in bounded batches
  (65 536) to a flat-tape evaluator (`RealFPMathlib/c/iv_tape_batch.c`, no tree walker): a
  multithreaded CPU evaluator for `iv-tape`, the CUDA/NVRTC kernel for `iv-gpu`. Soundness
  `proveVPureTapeAuto` (standard axioms; `native_decide` when run) and `proveVPureGpuAuto`
  (adds the axiom `RealFP.Grid.VPure.gpu_tape_batch_trusted`, listed by `#grid_trust_report`).
  `iv-gpu` fails with an error when no CUDA GPU is usable. `grid` (format 4 / 4c) only.
  See `docs/TRUST_MODELS.md`.

- **Python geometry batch kernels, robust predicates, `certify.enclosure`, `IntervalArray`, optional NumPy:**
  * Added C + Python geometry batch kernels (`batch_dot3`, `batch_cross3`, `batch_plane`, `batch_plane_classify`, `batch_triangle_volume`, `batch_triangle_area`, plus `realfp.interval.batch` namespace) with fixed evaluation orders matching `wasm/`.
  * Added `c/iv64_predicates.h` (vendored in `python/src/realfp/_csrc/`) and `realfp.predicates` (`orient2d`, `orient3d`, `incircle`, `insphere`, `plane_side`, interval `*_iv`, and `*_batch` / `*_iv_batch`) using an outward-rounded Interval64 filter and exact fallback for all finite binary64 inputs.
  * Added `realfp.certify.enclosure` for Lean 4 result certificates (`mode="kernel"` via `Interval64.KF.KI` + `decide +kernel`, or `mode="native"` via `Interval64` + `native_decide`).
  * Added `Interval64.sign()`, `Interval64.rad()`, and `IntervalArray`; made `numpy` an optional extra (`realfp[numpy]`) so core interval, batch, predicate, and certify APIs work without NumPy. See `docs/PYTHON_INTERVAL64.md`.

- **LP: `IntLP.ofRows`, row lemmas, sparse certificates:** `IntLP.ofRows n lo hi rs`
  (`RealFPLPITree`) builds an `IntLP` from rows in linear time; `IntLP.sat_ofRows`,
  `IntLP.not_sat_of_checkInf`, `IntLP.false_of_checkInf_ofRows`, `IRow.holds_of_list` and
  `IRow.holds_of_list_eq` (`RealFPMathlib/LP/IntTree.lean`, standard axioms only) prove
  infeasibility for LPs built from rows that hold at a point. `certsOf` reads sparse certificate
  lines `ys idx:hex ...`, and `lp/realfp_lp.py --batch --sparse` writes them. Example:
  `examples/downstream-lp-precompiled/`. See `docs/LP.md`.

- **JavaScript / WebAssembly API (`@realfp/interval`, `wasm/`):** the binary64 interval kernels
  compiled to WebAssembly (`sh wasm/build.sh`, clang `--target=wasm32-wasi`), with an ES module
  and TypeScript declarations: scalar `Interval64` (Lean's semantics, `fromRational`),
  `Float64Array` batch kernels (`add sub mul div sqrt sqr neg`) and fixed-order geometry kernels
  (`dot3`, `cross3`, `plane`, `classify`). WebAssembly has no directed rounding modes, so the
  tiny mul/div slow path of the `rn+err` kernels uses exact software directed rounding
  (`c/iv64_softdir.h`) under `__wasm__`; native builds are unchanged. `node wasm/test.mjs`
  checks the API and bit-for-bit parity with the native build. See `docs/WASM.md`.

- **Subtree-range sharding for monolithic `grid` certificates:** `realfp-grid verify` now accepts
  `--depth K --count-subtrees` and `--depth K --begin B --end E` to verify disjoint half-open
  slices of a single certificate across machines without changing the binary format. New
  `grid/shard_lean.py` slices a monolithic `grid` certificate at frontier depth `K` into
  independent Lean shard modules (`S000.lean`, …) and a `Main.lean` combiner (`--shards S`
  size-balanced or explicit `--ranges`, `--check c|iv|lean` with `Guard.lean` for `lean`,
  exporting `holds` compatible with `interval_grid (use := MODULE.holds)`; `docs/grid-shards.md`).

- Extended Grid (`xgrid`) folded onto the extended format-5 checker (W): format 5 (X) is its
  compatible subset through `WProb.ofX`. New format-5 entry points on that route:
  `xgridDataOfX`, `checkXGridOfX`, `checkXGridOfXT` (C checker `rfg_check_w`), `leafOKXGrid`
  (`RealFPGridX/XGrid.lean`), with soundness `proveXGridOfXSpec`, `proveXGridOfX` and
  `leafOKXGrid_sound` (`RealFPGridXSound/XGrid.lean`). The older format-5 checker (`checkGridX`,
  `checkGridXT` / `rfg_check_x`, `leafOKX`, `proveX`) and all existing format-5 certificates,
  generated modules and drivers are unchanged. No certificate format or bit layout changes.

- Trust-tier names `kernel`, `lean`, `iv`, `c`, `gpu` (docs/PURE_LEAN.md) and grid format names
  **Core Grid** (`grid`: formats 4 / 4c, with the legacy formats 1–3) and **Extended Grid**
  (`xgrid`: format 5 and extended format 5) (docs/CertificateFormats.md §1.0). No certificate
  format, bit layout or version number changes.
- `interval_grid` aliases: `(check := c)` = `(check := cpu)`, `(check := iv)` = `(check := vpure)`,
  also for `set_option realfp.grid.check` and `REALFP_GRID_CHECK`. `(check := iv)` / `(check := vpure)`
  is tier `iv` on the default C interval build and tier `lean` in an `IV64_BACKEND=pure` build.
  `(check := lean)` is the pure-Lean checker plus a check that the compiled interval backend is
  pure Lean (`Interval64.Directed.backendId () = 2`); otherwise it fails instead of running the C
  interval kernels. `cpu`, `gpu`, `auto`, `vpure` unchanged.
- `grid/campaign_lean.py --check c|iv|lean`: `c` = default C checker, `iv` = `--pure`, `lean` =
  `--pure` plus a generated `Guard.lean` (imported by `Problem.lean`) that fails the build unless
  the interval backend is pure Lean. `--pure` stays as an alias of `--check iv`; output without
  these options is unchanged.

- `interval_grid (check := vpure)` / `realfp.grid.check = "vpure"` / `REALFP_GRID_CHECK=vpure`:
  opt-in pure-Lean format-4 / 4c checking directly in `interval_grid` via
  `RealFP.Grid.VPure.checkGridVPure` / `proveVPureAuto` (no C grid checker `rfg_check_v` and no
  `libm` in the trust base; reuses the same cached certificates as `cpu` / `gpu` / `auto`; works
  with `(split := widest)` and `(param := …)`).
- Format-4 / 4c sharding & campaign improvements: `interval_grid (use := MODULE.holds)` now closes
  format-4 / 4c disjunction and single-inequality goals from campaign theorems (`RealFP.Grid.useV`);
  `grid/campaign_lean.py --pure` generates parallel pure-Lean (`VPure.leafOKRP` / `proveCampaignRP`)
  shard modules; `realfp-grid campaign` and `campaign_lean.py` now support problems with parameters
  (`split <ds>`).

- **Docs cleanup: generic format-5 documentation.** New generic format-5 reference,
  docs/CertificateFormats.md §2.9 (problem text, tree grammar, split rules, leaves, table and tabjobs files,
  refinements, roots and chunks v5, extensions). docs/generic-grid.md, stages.md and wleaf.md no longer carry
  draft/branch labels; docs/N6-shards.md → docs/grid-shards.md and docs/N6-fine.md → docs/grid-refinement.md;
  docs/N6Prep.md reframed as high-dimensional grid searches (name kept for existing links). The N=6-specific
  notes docs/N6-draft.md, N6-ndfull.md, N6-ndpilot.md, N6-tabcert.md, N6-tab-certificate.md, notes/tabcheck/
  and grid/pilot/sphtri/ moved to the sphere-packing application (still in git history at 5caf049);
  docs/n6-rebuild.md is now a pointer. docs/PHASE3_XPURE.md retired (its status is in docs/PURE_LEAN.md).
  The two unproved prototype theorems `checkGridWPure_eq` / `checkGridWPure_sound` moved to
  experimental/wpure-prototype/WPureUnproved.lean, so the library has no `sorry`. Stale draft labels removed
  from comments; docs/pypi-release.yml.example removed. No code, API or certificate-format change; version
  stays 0.2.0.

- Python `realfp.Interval64` (on `main`, unreleased; docs/PYTHON_INTERVAL64.md): optional CPython
  extension `realfp._iv64` (portable C11, RN + exact-error kernels from c/iv64_rnerr.h, or AVX-512 with
  `REALFP_AVX512=1`), bit-identical to Lean's Interval64 on a Lean-generated golden file; tight division when
  the divisor touches 0 (`div_whole` keeps Lean's rule); value equality with `same_bits` for bit equality;
  `errstate(invalid=...)` / `get_invalid_policy` / `set_invalid_policy`; buffer-protocol batch functions
  `batch_add` ... `batch_intersect` (numpy optional); `backend()`, `check_rounding()`; ctypes and exact
  pure-Python fallbacks; setup.py + `[tool.cibuildwheel]` config. Existing Python APIs unchanged.
  Verified: `python/tests/test_interval64.py` 149/149 on Linux x86_64 (Python 3.9/3.12/3.13, rn+err and
  AVX-512), Windows x86_64 (cyber1, Python 3.13.5, MSVC) with the ctypes cases skipped, and Linux ARM64
  (gx10, proart WSL); includes 22,934 Lean-generated golden cases. Windows ARM64 and macOS not yet verified.
- Self-test oracle fix: `iv64_soft_add_*` / `iv64_soft_sub_*` (c/interval64.c) treated the sticky bit as extra
  magnitude when subtracting, so the upward result could be below the exact sum (35952 self-test mismatches).
  Now 0; `tests/test_soft_oracle.c` (2M structured random pairs, also run by scripts/run_native_tests.sh) and an
  exact-Fraction check agree. `iv64_dir_interval_*` / `iv64_rn_interval_*` are declared in c/interval64.h.
  `tests/selftest_main.c` now also fails on soft-oracle mismatches.
  Verified after the fix on Linux x86_64 (rn+err and AVX-512): 0 mismatches in 2M structured random pairs,
  and 0 errors in an exact-Fraction check of 1,428,575 dumped results per backend.

- Opt-in pure-Lean format-4 / 4c checker `checkGridVPureF` (RealFPGridX/VPure.lean) with the proved tape
  validator (`validV`, through `WV.tapeValid`) and soundness theorems `proveVPure`, `campaign_soundRP`, `rowsOK_of_checkP`,
  `refRecsOK_of_checkP` (RealFPGridXSound/VPure.lean); pure variants `checkTabRowsP` / `checkRefRecsP`. Smoke tests
  RealFPGridN6Tests/VPure.lean (both interval backends) and VPureVsC.lean. Existing C checkers and certificate
  formats unchanged. See docs/PURE_LEAN.md.
- Opt-in pure-Lean format-5 checker `checkGridXPureF` / `leafOKXP` (RealFPGridX/XPure.lean) with `proveXPure` and pure
  campaign, stage, shard and ND drivers (`RealFP.Grid.XP`, `RealFP.Grid.XP.ND`; RealFPGridXSound/XPure.lean,
  RealFPGridND/CheckPure.lean, RealFPGridNDSound/NDPure.lean); smoke tests RealFPGridN6Tests/XPure.lean, XPureND.lean
  (both interval backends), XPureVsC.lean. Generators: `--pure` / `--backend-guard` in sphere-packing/n6/realfp/gen_tabcert.py,
  gen_finecert.py, gen_ndfull.py (grid/gen_nd.py, n6_nd_config.py); default output unchanged.

- **Breaking: core package renamed** from `interval64` to `realfp_core` (branch `wip-realfp-core`;
  not released). The Lean module and type names (`Interval64`, `Interval128`, `Interval64Proofs`),
  the imports (`import Interval64`), the C files (`c/interval64.c`, `c/interval64.h`), the C kernel
  library `libleaninterval64.so` / `.a` and the executable names (`interval64_tests`,
  `interval64_puretest`, ...) are unchanged. What changes:
  - `lakefile.lean`: `package «interval64»` is now `package «realfp_core»`. A project that requires
    the core directly replaces `require interval64 ...` by `require realfp_core ...` (same path, git
    URL or revision). Projects that only `require realfp_mathlib` (the usual case) need no lakefile
    change.
  - Lake manifest: in `lake-manifest.json`, the entry of the core package changes from
    `"name": "interval64"` to `"name": "realfp_core"`. Run `lake update realfp_mathlib` (or
    `lake update realfp_core` if the core is required directly) to regenerate it, or edit that one
    line. If the core is fetched from git as its own package, its checkout directory
    `.lake/packages/interval64` becomes `.lake/packages/realfp_core`.
  - Shared libraries of the core modules: Lake puts the package name in their file names, with `_`
    written as `__`. `libinterval64_Interval64.so`, `libinterval64_Interval128.so` and
    `libinterval64_Interval64Proofs.so` (the `--plugin` libraries) become
    `librealfp__core_Interval64.so`, `librealfp__core_Interval128.so` and
    `librealfp__core_Interval64Proofs.so`; the per-module libraries `.lake/build/lib/lean/interval64_*.so`
    become `realfp__core_*.so`. `--load-dynlib` names are unchanged (`libleaninterval64.so`).
    Scripts that hard-code the plugin names must use the new names; `lake exe realfp-lean-args`
    prints the right flags. Remove the old build directory (`lake clean`, or delete `.lake/build`)
    so that stale `libinterval64_*` files do not stay next to the new ones.
  - The Python package `realfp` accepts both names: it finds a project that requires `realfp_core`
    or the old `interval64`, and looks for realfp tools in `.lake/packages/realfp_core` and
    `.lake/packages/interval64`.

- **Pure-Lean W grid checker and proved tape validator** (merged from `wip-purecheck` and
  `wip-purecheck-docs`; [docs/PURE_LEAN.md](docs/PURE_LEAN.md), "Tape validator"). `checkGridWPureF`
  (`RealFPGridX/WPureProof.lean`) checks W-format (extended format 5) grid certificates in pure Lean on the
  prebuilt shared-DAG tapes, with no C and no `@[extern]`/`implemented_by`. The tape validator
  `tapeValid` / `builderValid` (`RealFPGridX/WTapeCheck.lean`) checks the prebuilt tapes against an untrusted
  witness (a hash-consed node table and per-variable derivative tables); `RealFPGridX/WTapeGen.lean` generates
  the witness. `proveWPure_valid` (`RealFPGridXSound/WPureValid.lean`) proves that an accepted pure check,
  with validated tapes, implies `WHolds`: no `sorry`, and only the standard axioms `propext`,
  `Classical.choice` and `Quot.sound` (a `native_decide` on the tape and certificate checks adds the usual
  `native_decide` axioms). The earlier prototype `checkGridWPure` and its `checkGridWPure_eq`
  (one `sorry`, not provable as stated because of `partial def`s) are superseded; the theorems
  were moved from `RealFPGridX/WPure.lean` to `experimental/wpure-prototype/WPureUnproved.lean`. Opt-in: the C checkers `checkGridWT` / `checkGridXT`, defaults and certificate formats are
  unchanged. The docs record the trust gap of the C grid checkers and the measured cost of the pure
  specification ([docs/SOUNDNESS.md](docs/SOUNDNESS.md), "Grid checkers").
- **Output formats for doubles: hex, shortest, exact** ([docs/REFERENCE.md](docs/REFERENCE.md),
  "Output formats"). New `Interval64/FloatFormat.lean` beside `decimalOfFloat` (which stays the default;
  existing output is unchanged): `hexOfFloat f (pad := false)` (C99 `%a`, `0x1.4p+0`; `pad` gives Python's
  `float.hex`), `parseHex?`/`parseHexBits?` (both styles, rounds to nearest even when needed),
  `shortestOfFloat` (shortest round-trip decimal, Python `repr` digits), `exactDecimal? f maxDigits` and
  `exactOrElse f maxDigits fallback` (exact value when it has ≤ `maxDigits` digits, default 17; fallback
  17 digits, shortest or hex), `FloatFormat` (`dec17 | shortest | exact | hex`), `formatFloat`,
  `Interval64.toStringWith`, and a reader `parseFloat?` / `ofRatNearestBits` (round to nearest even;
  tested). Proved in `RealFPMathlib/FloatFormat.lean` (standard axioms only): hex read-back is the
  identity on bits for every finite double including `-0` (`parseHexBits?_hexOfBits`,
  `parseHex?_hexOfFloat`, `parseHexBits?_inf`); the shortest decimal is nearer to the double than to any
  other double, ties only for even significands (`shortest_nearest`); the exact form is exact
  (`exactParts_val`, `exactDecimal?_spec`). Minimality of the shortest form and the decimal layout are
  tested, not proved (`Tests/FloatFormatTest.lean`). Python `realfp.fpformat` gives the same strings
  (`python/tests/test_fpformat.py`); `scripts/fpformat_crosscheck.py` compares Lean with Python (0
  mismatches on 36,000 random doubles). Examples in `Examples/FloatFormat.lean`.
- **LP: split trees with extra rows on interval data** ([docs/LP.md](docs/LP.md), "Split trees
  with extra rows"). New tree type `ITree` (`leaf y | split a t l r | splitRows a t rowsL l rowsR r`)
  over `IntLP` data: a `splitRows` node also appends case-specific interval rows (`IRow`) to each
  child. Checker `checkITree` (and `rulesOk`, `itreeFail`, `itreeBounds`) in the new native module
  `RealFPLPITree`; new certificate format `realfp-ilpt-cert 1` (existing formats unchanged). Soundness
  in `RealFPMathlib/LP/IntTree.lean` (standard axioms only): `IntLP.not_exists_of_checkITree_on`
  (with a model predicate `S` and user obligations `ITree.Oblig`, one per `splitRows` side, about
  the true real rows: `IRow.Holds`, `RowsHold`), `not_exists_of_checkITree` (no `S`), `_root`
  (`ObligRoot`), `_rules` (a Boolean row test checked by `native_decide` plus one soundness lemma);
  helpers `IRow.holds_of`, `IRow.holds_ofRat_iff`, `IntLP.holds_irow`, `IntLP.mem_box`,
  `ITree.obligs`. `realfp_lp` (`LP/IntTreeTactic.lean`) proves the tree-in-goal form, or takes a
  `realfp-ilpt-cert 1` certificate on the plain interval goal and leaves the obligations as goals.
  Tool `lp/realfp_ilptree.py` (caller duals or HiGHS/simplex Farkas per leaf, interval re-check,
  records the path taken), `lp/gen_ilptree_bench.py`; Python `realfp.lptree`. Example
  `Examples/LPITree.lean` (one case fact per child, obligations proved, rejections). Face splits that
  change the variables stay separate batch LPs.
- **Plain `lean`: the flags, the error and a warning** ([docs/REFERENCE.md](docs/REFERENCE.md),
  "Which command"; [docs/LP.md](docs/LP.md), "Running batch files"). `lake lean File.lean` is the
  recommended command; plain `lean` / `lake env lean` need all four `--load-dynlib` and three
  `--plugin` flags that `lake lean` passes, not the two the old advice and error message listed.
  Without `librealfp__mathlib_RealFPLPNative.so` the IntLP/batch checkers ran interpreted (3–4×
  slower, twice the heartbeats, so big batches hit "(deterministic) timeout at `whnf`"). New
  `lake exe realfp-lean-args [--json] [--dir D] (File.lean | --import M …)` prints those flags
  (`Interval64/LeanArgs.lean`, `scripts/RealFPLeanArgs.lean`; synthetic batch of 150 leaves: 5.5–5.8 s
  CPU with the flags, 7.0–7.5 s `lake lean`, 28 s with the two old flags). The "native code not
  loaded" error of the `realfp_lp` tactics now names `lake lean` and the exact flags (computed with
  `lake setup-file`), and the tactics warn when `RealFPLPNative` runs interpreted. The float path
  (`Tactic.lean`) also checks for the native code first, so a missing library no longer shows up as
  "the float certificate does not check".
- **Build warnings fixed** in `Interval64` (`LinGpu`), `Interval64Proofs` (`KernelReflect`: deprecated
  `ite_cond_eq_*`) and about 25 `RealFPMathlib` files (deprecated lemmas, unused simp arguments and
  variables, unused tactics, the Lean 4.36 `linter.concreteInstances` on the deliberate `[ExtTbl]`
  binders). No statement or semantics changed; `lake build` of both layers prints no realfp warning, so
  `lake lean` on a user file prints none either.
- **Chunk modules in a downstream Lake project** ([examples/downstream-chunks/](examples/downstream-chunks/README.md),
  [docs/LP.md](docs/LP.md), "Chunks as modules"). One module per chunk theorem plus a combining module
  with `forall_mem_append`, built by `lake build`; `split_chunks.py` writes the modules from `all.lps`
  and `all.certs`. Tested with a local-path `require`. Docs fix: the combining lemma is
  `forall_mem_append hA hB`, not `forall_mem_append.2 ⟨hA, hB⟩`.
- **Python: which path `certify_inf` took** ([docs/LP.md](docs/LP.md), [docs/PYTHON.md](docs/PYTHON.md)).
  `certify_inf(d, y, return_info=True)` returns `(y, bound, CertInfo)` with `path` `"user"`, `"farkas"`
  or `"farkas_fallback"` (the caller's dual did not give a negative bound); `batch_inf(...,
  return_info=True)` returns a list of them and `path_counts` counts the paths; `realfp lp-batch --duals`
  prints the counts. Default return values unchanged. Tests in `python/tests/test_lp_api.py`.

- **LP: lower memory for large batches** ([docs/LP.md](docs/LP.md), "Memory of a batch"). A
  200-LP interval batch (27 MB of data text) now needs 0.22 GB of private memory instead of 0.36 GB,
  and the `lean` process that imports `RealFPMathlib.LP.BatchTactic` maps 0.7 GB less
  (3.3 → 2.55 GB resident, the rest being shared Lean/Mathlib `.olean` pages): the `LP` modules no
  longer import `RealFPMathlib.Conv`/`Ops` and `LP.Tactic` no longer imports `SOS.Tactic` (helpers
  `ratOf?`, `listE`, `parseRat`, `relPath`, `isReal` moved unchanged to
  `RealFPMathlib/TacUtil.lean`; `MILP.Basic` imports `Mathlib.Data.Rat.BigOperators` itself).
  New streaming checks `checkInfAllText`, `infBoundsText`, `IntLP.checkInfAllText`,
  `IntLP.boundsAllText` (one LP parsed at a time; `checkInfAllText_eq` shows they equal the array
  versions; `not_exists_of_checkInfAllText`, `IntLP.not_exists_of_checkInfAllText`); `realfp_lp`
  uses them for `parseMany <literal>` batches. `splitBlocks` is a lazy single pass with the same
  blocks (old code: `experimental/lp-split-old/`). No change to any theorem statement, data or
  certificate format. Tests in `Tests/LPKeplerTest.lean`; benchmark generator
  `lp/gen_batch_bench.py`.
- **Decimal output with a direction** ([docs/REFERENCE.md](docs/REFERENCE.md), "Display"). New in
  `Interval64/Display.lean`: `decimalOfRatDir q sig up` (round toward −∞/+∞ at `sig` significant
  digits, negative values too), `decimalOfFloatDown`/`decimalOfFloatUp`, `X.toStringOutward sig`
  (`[lo↓, hi↑]`, the printed decimal interval encloses `X`; `±inf`/`NaN` print as themselves),
  `X.toStringCommon` and `X.commonDecimal` (one string with the most digits on which `lo` and `hi`,
  each rounded to nearest, agree; ±0 equal; falls back to the outward form; a rounded value, not an
  enclosure). `decimalOfRat` and `toString` output unchanged (its body was split into `decExp`,
  `decMant`, `decFmt`, `decParts`, shared by all the formatters; old body in
  `experimental/display-old/`). Proved in `RealFPMathlib/DecimalOut.lean` (standard axioms only):
  `decVal_down_le`, `decVal_up_ge` (the digit triple before formatting is on the right side of
  `q`, any rational, any `sig`), `toSet_subset_outward`; the string formatting itself is tested
  (`Tests/DecimalOutTest.lean`: exact read-back on fixed, random rational, random double and random
  interval cases). Examples in `Examples/DecimalOut.lean`.
- **LP: fast verified rational → binary64 conversion** ([docs/LP.md](docs/LP.md), "Timings and
  profile"). `civ` (coefficients, right-hand sides, box bounds of `RatLP`, `IntLP`, batches,
  trees, and the SDP/SOS/QP/MILP checkers that use it) first tries a hardware candidate and
  verifies it exactly with integer arithmetic on the decoded bits (`decBits`, `scaledCmp`,
  `climb`): point interval for exact values (integers, dyadics up to 2⁵³), the adjacent float pair
  otherwise, `ofRat` if a check fails. The result equals `Interval64.ofRat` (tested), no change to
  any certificate or data format. `checkInf` on a 1575-row, 4693-nonzero Flyspeck leaf: 51–57 ms →
  7.3 ms; the five-leaf batch `native_decide`: 0.34–0.47 s → 0.134 s; interval (widened) data:
  42 ms → 11.4 ms per leaf, interval batch 0.56 s → 0.24 s. Soundness `mem_civ`, `mem_ivQ`, `decBits_eq`, `bitsToRat?_eq_decBits`,
  `scaledCmp_spec`, `climb_spec` in `RealFPMathlib/LP/Civ.lean` (standard axioms only);
  `ivQ` now lives in `RealFPLPFloat` and uses `civ`. Replaced code: `experimental/lp-civ-old/`.
- **LP: interval data, batches, linear split trees, Python API** ([docs/LP.md](docs/LP.md#interval-data-batches-and-split-trees)).
  *Interval data*: `[lo,hi]` tokens in `realfp-lp-data 1` (existing files unchanged), `IntLP`,
  `IntLP.checkInf`, soundness `IntLP.not_exists_of_checkInf : checkInf D y = true → ∀ a b,
  D.Encl a b → ¬ ∃ x, D.inBox x ∧ D.feasibleWith a b x` (all real data in the enclosure; `eq`
  rows with free-sign multipliers), tool `lp/widen_lp.py`; example `no_x_pi` with `Real.pi`.
  *Batches*: `parseMany`, `certsOf`, `checkInfAll` (one `native_decide`), `not_exists_of_checkInfAll`
  (`_idx`, `IntLP.` versions), `forall_mem_append` for chunks; the tactic names the first failing
  LP. *Split trees*: `LTree`, `checkTree`, `not_exists_of_checkTree`, certificate
  `realfp-lpt-cert 1`, tool `lp/realfp_lptree.py` (`--tree`, `--auto`, `--check`); linear splits
  only. *Bounds*: `realfp_lp (bound := true)` logs the checked bound; `#eval`-able `leBound`,
  `geBound`, `infBound`, `infBounds`, `IntLP.boundHi`, `IntLP.boundsAll`, `treeBounds`.
  *Python*: `read_data`, `read_data_many`, `farkas`, `check_inf`, `clean_dual`, `certify_inf`,
  `batch_inf`, `write_cert(s)`, `read_cert(s)` (in `lp/realfp_lp.py` and `realfp.lp`), CLI
  `realfp_lp.py --batch [--out-dir|--duals]` and `realfp lp-batch`. New formats only; existing
  certificate formats unchanged.
- **Certified optimization** ([docs/Optimization.md](docs/Optimization.md)).
  *Mixed-integer LP*: `RatMILP`, branch-and-bound certificates `realfp-milp-cert 1` whose leaves
  are Neumaier–Shcherbina / Farkas LP certificates (float: `native_decide`; exact: `decide
  +kernel`), soundness `MILP/Basic.lean` (`optVal_eq`, `minVal_mem`, …), tactic `realfp_milp`,
  tool `milp/realfp_milp.py` (HiGHS), `realfp.MILP`, CLI `realfp milp`; examples knapsack, set
  cover, facility, parity. *Convex QP / SOCP*: `RatQP` with second-order cones, certificate
  `realfp-qp-cert 1` from Clarabel (weak duality, exact cone multipliers, interval-Cholesky
  curvature on a support set), soundness `QP/Basic.lean` (`ge_of_checkQP`,
  `infeasible_of_checkInfQP`, `minVal_mem_of_check`), tactic `realfp_qp`, tool `qp/realfp_qp.py`,
  `realfp.QP`, CLI `realfp qp`; examples portfolio, box QP (150 vars, 0.2 s), Fermat–Weber,
  disc. *Nonlinear*: `RealFP.NL.sInf_image_mem_Icc_of` / `sSup_…` / `exists_isMinOn_of`;
  `realfp.enclose_min` / `enclose_max` (one theorem `sInf (f '' box) ∈ Set.Icc lo hi`, inner side
  by `realfp` or an SOS certificate), CLI `realfp enclose`. *Lyapunov*:
  `RealFP.Lyap.hurwitz_of_lyapunov`, `schur_of_stein` (standard axioms), `realfp.lyapunov`
  (scipy `P`, `pos_def` + exact `ℚ` identity, kernel; 10×10 in 70 s), CLI `realfp lyapunov`.
  New certificate formats only; existing formats unchanged.
- **Spherical-triangle crossing atom: soundness fix** (`grid/pilot/sphtri`, `docs/N6Prep.md`
  item 6). The "same hemisphere" term of the edge-crossing atom was sound only for edges ≤ 90°
  and gave false overlap claims for longer edges (N=6: 95.4°). It is replaced by the arc test
  `(X·(p_i + p_i+1))·(X·(q_j + q_j+1))`, `X = (p_i × p_i+1) × (q_j × q_j+1)` (sound for edges
  < 180°); same atom count (17 per pair); `--old-hemi` keeps the old term for comparison. The
  numpy check now covers edge lengths 60°, 90°, 95.4° and 110°. No certificate-format change.
- **`interval_grid`: faster closing of disjuncts.** `denoteSimp` tries `push_cast; with_reducible rfl`
  before `ring_nf` (fallback unchanged). The two-triangle pair example with the arc-test atoms
  took more than 50 min in Lean before and 279 s after (docs/N6Prep.md, item 6).
- **Gram-matrix SOS certificates and lower bounds** ([docs/SOS.md](docs/SOS.md#gram-certificates)).
  `realfp-sos-gram 1`: per block a basis (polynomials) and a rational symmetric Gram matrix,
  mixed freely with the explicit squares of `realfp-sos-cert 1`. `RealFPSOSGram` (precompiled:
  `GramBlock`, `GCert`, `parseGCert?`, `GCert.checkText` / `checkPosText`): exact identity over
  `ℚ`, `Q ≻ 0` by interval Cholesky (`Interval64.Mat.isPD`). Soundness `GramBlock.eval_nonneg`,
  `GCert.nonneg_text`, `GCert.pos_text` (`SOS/Gram.lean`, standard axioms).
  `realfp_sos (float := true)` (tool `--gram`, `native_decide`); a `realfp-sos-gram` certificate
  given by `(cert := …)` is recognised. Tool: `--gram` (Peyrl–Parrilo projection, no `LDLᵀ`),
  `--lower [--digits]` (best `γ` with `p - γ` SOS, rounded down). Python `realfp.SOS` (with
  `.prove()`, `SOS.lower_bound`), `realfp.sos_lower_bound`, `prove_sos(..., gram=True)`; CLI
  `realfp sos --gram`, `--lower`. Examples `Examples/SOSGram.lean` (lower bounds globally and
  on a box, Motzkin, AM–GM, Schur, Cauchy–Schwarz, Hurwitz; a dense `35 × 35` block: 40 ms,
  5.5 kB vs 44 kB / 0.5 s native for the exact certificate), tests `Tests/SOSGramTest.lean`,
  `python/tests/test_sos_gram.py`; `sos/test_tool.sh` runs every problem in both modes.
- **Multi-block SDPs** ([docs/SDP.md](docs/SDP.md#multi-block-sdps)). `RatBSDP` (block sizes,
  entries `(k, p, q, v)`), `parseB` (`blocks` line, `k:p:q:v`; single-block files read as one
  block), `ofSDP`, `maxcutBlocks`; semantics `RatBSDP.Mat` / `feasible` / `objVal`
  (`Σₖ ⟨Mₖ, Xₖ⟩`). The single-block certificate is checked block by block (`Zₖ − λI ≻ 0`):
  `checkBF` (float, `native_decide`) and `checkBQ` (exact, `decide +kernel`) with
  `le_of_checkBF`, `lt_of_checkBFLt`, `ge_of_checkBFGe`, `not_exists_of_checkBFInf` and the `BQ`
  analogues (`SDP/Block.lean`, standard axioms). `realfp_sdp` proves block goals. Tool:
  `blocks` files, sparse slack assembly (`n = 240`: 3 s, was out of memory). Python
  `realfp.BlockSDP`; `realfp sdp` reads block files. Examples `Examples/SDPBlock.lean`
  (20 blocks of 12: 0.53 s vs 13.8 s as one 240 × 240 block), tests `Tests/SDPBlockTest.lean`,
  `python/tests/test_block_sdp.py`.
- **N=6 preparation** (`docs/N6Prep.md`; no certificate-format change). Variable limit 16 → 32
  (`RFG_MAXD`, `gridMaxD`) and disjunct limit 64 → 256 (`RFG_MAXATOMS`, `gridMaxAtoms`) in the C
  checker, the tool and the Lean gates (the GPU check keeps 16 / 64 and falls back to the CPU);
  `interval_grid (kernel := true)`: format-4/4c trees checked by the kernel (`decide +kernel`,
  `RealFP.Grid.checkVK`/`proveVK`, standard axioms only, small trees, no second-order leaves);
  `grid/pilot/sphtri/gen_sphtri.py`: overlap atoms for spherical triangles (vertex inside, centre
  inside, edge crossing), checked end to end on a pair of triangles.
- **LP lp2: infinite bounds, feasibility and unboundedness certificates, optimum enclosures**
  ([docs/LP.md](docs/LP.md#lp2-infinite-bounds-feasibility-unboundedness-enclosures)).
  - `RatLP` gets optional `noLo` / `noHi` flags (default: bounded; old data and certificates are
    unchanged); the text format accepts `-inf` / `inf` and `free j`. The float check enforces the
    Neumaier–Shcherbina sign condition on the reduced costs of one-sided variables (`= 0` for free
    ones): `colOk`, `colsOk`, `zIv`; `le_of_check` & co. keep their statements. Hypothesis-style
    float goals no longer need a finite box for every variable.
  - Exact point certificates (`realfp-lpp-cert 1`): `checkFeas`, `checkFeasGe/Gt`, `checkUnb`,
    `checkUnbBelow` with `exists_of_checkFeas`, `exists_ge_of_checkFeasGe`,
    `exists_gt_of_checkFeasGt`, `unbounded_of_checkUnb`, `not_bdd_of_checkUnb`,
    `unbounded_below_of_checkUnbBelow`, and `RatLP.optVal` with `optVal_mem_of_checks`
    (`opt ∈ [a, b]`). `realfp_lp` handles these goals (`decide +kernel` for small literal data,
    else `native_decide`) and closed `∃ x … : ℝ, P` goals (a rational point checked by `norm_num`).
  - Tool: `--sense feas|opt|encl|unb|unb-min` on LP data, `--sense point` on problem files, infinite
    bounds in the HiGHS and built-in paths (perturbed costs for a rigorous sign), exact-preserving
    interval pre-check. Python: `LP(bounds=(0, None))`, `LPPointCertificate`. Tests
    `Tests/LP2Test.lean`, `lp/tests/test_points.py`, `python/tests/test_lp2.py`.

- **Pilot: four squares as a campaign** (`sphere-packing/lean-realfp/foursq/`): a generator for 59 witness-free
  format-4 atoms, numeric sanity and coverage checks, and the gx10 runs' numbers against four
  squares' 78.7M nodes.
  With the widest split rule (format 4c) the campaign closes in one pass (4,096 chunks, 46.8M
  nodes, 23.2M leaves, 1 h 49 min on 32 threads; the cyclic rule left 740 open leaves after 362M
  nodes) and its generated Lean theorem builds in under 2 minutes. Scripts `run_widest.sh` and
  `campaign_to_lean.sh`, `gen_foursq.py --widest`; the generated Lean files are not committed
  (`.gitignore`: `RealFPMathlib/RealFPGridShowcase/Pilot4c*/`).
- **Linear and semidefinite programming certificates** (`realfp_lp`, `realfp_sdp`;
  [docs/LP.md](docs/LP.md), [docs/SDP.md](docs/SDP.md)). Weak-duality bounds whose multipliers come
  from an untrusted solver and are checked by Lean: a wrong certificate is rejected, never a wrong
  theorem. Exact checks use standard axioms only; the float checks run by `native_decide` (the
  soundness theorems still use standard axioms only; applications add the compiler-trust axiom).
  - *Exact LP* (phase 1): `realfp_lp` proves linear inequalities (`≤ < ≥ > =`, `False`, `¬`, `≠`)
    over `ℝ` from linear hypotheses by weak duality or Farkas, with rational multipliers checked by
    `decide +kernel`. Matrix-form theorems `le_of_dual`, `lt_of_dual`, `le_of_dual_nonneg`,
    `le_of_dual_eq`, `not_feasible_of_farkas`, `isGreatest_of_dual`, `le_of_checkM`.
    `RealFPLPNative` (Mathlib-free, precompiled), `RealFPMathlib/LP/{Basic,Duality,Tactic}.lean`.
    Tool `lp/realfp_lp.py`: exact two-phase simplex on an integer-preserving tableau (standard
    library only), Farkas rays, strict rows, counterexample points.
  - *Float LP* (phase 2): Neumaier–Shcherbina bounds `Σ yᵢ bᵢ + Σ (c − Aᵀy)ⱼ [lⱼ, uⱼ]` from
    binary64 duals in outward-rounded `Interval64` arithmetic, for box-bounded LPs with sparse
    rational data (`RealFP.LP.F.RatLP`, `realfp-lp-data 1`, `include_str`-friendly): upper, strict
    and lower bounds and infeasibility (`le_of_check`, `lt_of_checkLt`, `ge_of_checkGe`,
    `infeasible_of_checkInf`, `not_exists_of_checkInf`). 5000 × 5000 with 5·10⁵ nonzeros checks in
    about 1 s. Tool: float mode of `lp/realfp_lp.py` (HiGHS via scipy, else a built-in
    bounded-variable simplex), `lp/gen_float_bench.py`. `RealFPLPFloat`, `LP/{Float,FloatTactic}.lean`.
  - *Float mode for hypothesis-style goals* (phase 2b): `realfp_lp` checks binary64 certificates on
    ordinary goals (real variables, linear hypotheses) with `(float := true)`, with a float
    certificate, or automatically at hypotheses × variables ≥ 20000; the box comes from
    single-variable hypotheses, with an exact-mode fallback. `le_of_checkLF`, `lt_of_checkLF`,
    `false_of_checkLFInf` (`LP/FloatRows.lean`); `(problem := "file")` writes the float LP;
    generator `lp/gen_float_hyps.py`.
  - *SDP* (phase 3): `realfp_sdp` proves `∀ X : D.Mat, X.PosSemidef → D.feasible X → D.objVal X ≤ v`
    (also `<`, `≥`) and `¬ ∃ X, X.PosSemidef ∧ D.feasible X` for `RealFP.SDP.RatSDP` data
    (`realfp-sdp-data 1`; generators `maxcut`, `theta`) with a Jansson-style term
    `max(0, −λ) · tr-bound` for a slightly indefinite slack. Float checker (`checkF`: interval `Z`,
    `Interval64.Mat.lamMinGt`; `le_of_checkF`, `lt_of_checkFLt`, `ge_of_checkFGe`,
    `not_exists_of_checkFInf`) and exact checker (`checkQ`: rational `y`, `LDLᵀ` congruence,
    `decide +kernel`; `le_of_checkQ`, `lt_of_checkQLt`, `ge_of_checkQGe`, `not_exists_of_checkQInf`).
    `RealFPSDPFloat`, `RealFPMathlib/SDP/{Basic,Tactic}.lean`; tool `sdp/realfp_sdp.py`
    (cvxpy + Clarabel).
  - *Search tools re-check certificates*: `lp/realfp_lp.py --check CERT` (outward-rounded float
    bound, or the exact test) and `sdp/realfp_sdp.py --check CERT` (exact rational `LDLᵀ`).
  - *Friendlier tactic errors*: a missing tool, a Python that cannot start, or a missing module
    now names `REALFP_LP` / `REALFP_LP_PYTHON` / `REALFP_SDP` / `REALFP_SDP_PYTHON` and what to
    install.
  - *Python* ([docs/PYTHON.md](docs/PYTHON.md#linear-and-semidefinite-programs-lp-sdp)):
    `realfp.LP` and `realfp.SDP` (build from lists, numpy, scipy.sparse, dicts; max-cut / theta
    generators), `.certificate()`, `.verify()` (Python re-check: outward-rounded for LPs, exact
    rationals for SDPs), `.lean()` (a complete Lean file), `.prove()`; `realfp.prove_linear` (exact
    LP duality on hypothesis goals); CLI `realfp lp|sdp`; extras `[lp]`, `[sdp]`. The wrappers import
    the `lp/` and `sdp/` scripts (one copy of the code). Tests `python/tests/test_lp_sdp.py`.
  - *Examples and tests*: `Examples/{LP,LP50,LPFloat,LPFloatHyps,SDP}.lean`,
    `Tests/{LP,LPFloat,LPFloatHyps,SDP,LPSDPDocs}Test.lean` (the last compiles the Lean examples of
    the docs), `lp/test_tool.sh`, `lp/tests/test_float.py`, `sdp/test_tool.sh`.
- **Reproducible campaign and certificate files**: chunk files and `realfp-grid prove` certificates
  no longer record wall time in their `#` comments, so re-runs give byte-identical files and SHA-256
  digests (times stay in the journal and on stdout). Older files still validate.
- **Campaign budget in tree nodes** (`campaign init --budget nodes`): the cap counts the depth-first
  tree's nodes, not the boxes used by monotonicity face searches. The default (`boxes`) is
  unchanged.
- **Campaigns: multi-pass certified searches** ([docs/Campaign.md](docs/Campaign.md)), general-purpose
  for any format-4 goal: `realfp-grid campaign init|run|status|check|manifest` splits a format-4 goal
  into chunks named by split paths, runs each with a box budget per pass (open leaves: an explicit
  tag the single-pass checker rejects), re-splits the open leaves `2^M` ways for the next pass, and
  resumes from the files (validated on every start; a single-writer lock; CRC'd journal; invalid
  files moved to `bad/`); `--shard I/N` for several machines; chunk trees are deterministic. Lean:
  `RealFPGridNative/Campaign.lean` (`CTree`, `chainLeaves`, `PTree`, `campaignLeaves`, `leafOK`),
  `RealFPGrid/Pass.lean` (split systems, `CTree.cover`, `chain_sound`, `PassCertified.sound`; real
  boxes in `Fin n → ℝ`), `RealFPGrid/Campaign.lean`
  (`campaign_sound`, `proveCampaign` via `checkV_sound`; standard axioms). `grid/campaign_lean.py`
  generates the Lean files from the campaign's manifest; example `RealFPGridExamples/CampaignDemo.lean`.
  `interval_grid (export := …)` on a format-4 goal also writes `FILE.lean.txt` (`as`, `bs`, `d`).
  Certificate formats 1–4 are unchanged.
  Independent geometric chain check `grid/campaign_chain_check.py`, seed tests `grid/tests/campaign_unit.py`, and a section on what a campaign
  proves and what is trusted.

- **Crash-safe certificate files** ([docs/Campaign.md](docs/Campaign.md)): the `realfp-grid` tool and
  the `interval_grid` tactic write certificates atomically (tmp file, fsync, rename, fsync of the
  directory) and sealed (a `# sha256` trailer line and a `FILE.sha256` sidecar in `sha256sum`
  format); problem files are written atomically. The trailer is a comment, so old certificates
  still load and the formats, checkers and proofs are unchanged; the Lean readers reject a sealed
  file whose digest does not match, and a split or chunk file given as a single certificate.
  New `realfp-grid verify` (integrity, decoding as the checker decodes, optional replay of every
  leaf and monotonicity test, constant memory), `realfp-grid manifest`, `batch --resume` (skip
  lines with a valid certificate) and `batch --journal` (CRC-checked JSON lines). Lean side:
  `RealFPGridNative/Persist.lean` and `RealFPMathlib/c/grid_persist.c` (SHA-256, fsync). Tests:
  `grid/tests/persist_test.sh`.

- **`grid/build.sh`**: find `libcuda` in `/usr/lib/wsl/lib` (WSL), the toolkit `lib64`/`stubs`, and
  the system lib dirs, not only `$CUDADIR/lib64`; link `libcuda.so.1` when there is no `libcuda.so`
  (`-l:libcuda.so.1`); `RFG_CUDA_LIBDIR` overrides the search. The stubs directory is used only at
  link time (no rpath). The CPU-only build is unchanged.

- **Fast mode and trust levels for `interval_grid`** ([docs/Flyspeck.md](docs/Flyspeck.md)):
  - *Fast mode*: `(fast := true)`, `set_option realfp.grid.fast true` or `REALFP_GRID_FAST=1`: format
    4 for every goal, `realfp-grid prove --engine fast` (with a GPU: a short CPU probe, then the GPU
    breadth-first search without monotonicity nodes, then the CPU search; without one: the CPU
    depth-first search), a certificate cache (`.realfp-grid-cache/<key>.cert`,
    `realfp.grid.cacheDir`, `REALFP_GRID_CACHE`) and `(check := auto)`: the GPU check only for
    certificates of at least `realfp.grid.gpuMinHex` = 2·10⁶ hex digits when the tool sees a GPU.
  - *Raising the trust level*: `realfp.grid.check` / `REALFP_GRID_CHECK=cpu|gpu|auto` overrides
    every `(check := …)`, so the same cached certificates are rechecked on the CPU without edits;
    `#grid_trust_report [modules]` (`RealFPGrid/Trust.lean`) lists the theorems that use
    `RealFP.Grid.gpu_check_trusted`; scripts `scripts/grid_trust_report.sh`,
    `scripts/grid_recheck_cpu.sh`.
  - *Project batch*: `REALFP_GRID_COLLECT=1` writes uncached problems to the cache;
    `scripts/grid_project_batch.sh` collects, runs `realfp-grid batch`, and checks.
  - Fixed a crash of the format-4 CPU search when it stopped early (box budget exhausted) with
    tasks not yet started.
  - Examples `RealFPGridExamples/Fast.lean`; worked example
    `experimental/grid-flyspeck-bench/FastFlyspeck{,8293}.lean`.

- **Flyspeck round 2 (`interval_grid` / `realfp-grid`)**:
  - *Tape limit 4096 → 65536* (`RealFP.Grid.maxTapeLen`) in the Lean exporters, the C checker
    (heap register files) and the GPU checker (register files above 4096 in global memory,
    `RFG_GPU_REGS_MB`); second-order (`orders`) tapes of c23055's `e7` (5665 instructions) now export.
  - *Strict goals*: `f < c`, `c < f`, `f > g` and disjunctions with strict disjuncts are proved
    directly (margin `2⁻¹¹⁰⁰`, then `linarith`); no manual `≤ -ε` step.
  - *`realfp-grid batch LIST`*: many problems in one process (one CUDA context); NVRTC compiles are
    cached in memory and on disk (`RFG_JIT_CACHE`), and the per-disjunct GPU engines compile in parallel.
  - *`abs` derivative rule* `|a|' = (a/|a|)·a'` where the enclosure of `a` excludes 0 (else the
    natural enclosure, as before): centred, second-order and monotonicity leaves now work through
    `abs`; also in the ODE derivative; soundness `hasDerivAt_abs_comp`, `domOK_sound`.
  - *Monotonicity nodes in the breadth-first (GPU / `cpu-bfs`) search*, same certificate as the
    depth-first search.
  - *Work sharing in the CPU depth-first search*: idle threads take the right child of a busy
    thread's next split; same certificate (`RFG_NO_SHARE=1` disables it).

- **Opt-in GPU certificate check `interval_grid … (check := gpu)`**
  ([docs/GPU.md](docs/GPU.md#opt-in-gpu-certificate-check-check--gpu-grid)). The format-4
  checker sends natural and centred leaves of disjuncts built from `+ − × ÷ neg pow sqrt abs inv
  atan acos` to a CUDA kernel (NVRTC, no fast math / FTZ / contraction; directed-rounding
  intrinsics; CORE-MATH `cr_atan`/`cr_acos` ported op by op). The proof `RealFP.Grid.proveVGpu`
  uses the separate axiom **`RealFP.Grid.gpu_check_trusted`**, so `#print axioms` shows GPU
  reliance; theorems without the option are unchanged (grid axiom audit
  `RealFPGridExamples/AxiomAudit.lean`). Without a GPU it runs the CPU checker. `RFG_GPU_VERIFY=1`
  compares every leaf with the CPU. Flyspeck 8293089898 on an NVIDIA GB10: 21.4 s vs 120 s on its
  20 CPU cores (359 s on an 8-core x86 box, 748 s before the CPU fixes below).
- **Faster CPU grid check**: task depth adapted to lopsided and small trees, and centred leaves
  evaluate only the registers each level depends on (7175074394 0.73 s → 0.25 s, 8293089898
  748 s → 359 s on 8 cores); same results.

- **`interval_grid`: disjunctions and monotonicity (format-4 grid certificates)**
  ([docs/GPU.md](docs/GPU.md#disjunctions-and-monotonicity-grid)). Goals
  `∀ x ∈ box, P₁ x ∨ … ∨ Pₖ x` are proved directly; each leaf records the disjunct it proves
  (one tape evaluated per leaf), with natural, centred or second-order leaves per disjunct
  (`(orders := "…")`), and monotonicity nodes that reduce a box to its worst face (recursively;
  `(mono := …)`, `(faceCap := n)`). C checker `rfg_check_v` (`c/grid_tape.c`) against the Lean
  spec `checkGridVSpec`; soundness `RealFP.Grid.checkV_sound`, `mono_face` (mean value theorem),
  entry `RealFP.Grid.proveV`; standard axioms only (the check is `native_decide`, as before).
  Built-in search `searchGridV` (cheapest disjunct first, parallel top levels `(par := k)`).
  `realfp-grid` reads `realfp-grid-problem 4` files: CPU depth-first search identical to the
  built-in one but 100–300× faster (thread pool, shared box budget; `--face-cap`, `--no-mono`,
  `--par`), and a breadth-first batch search `--engine gpu` (JIT leaf kernel per disjunct, no
  monotonicity nodes; same certificate as the CPU search without them) or `cpu-bfs`.
  `interval_grid (cert := f)` accepts a `realfp-grid prove` output directly. Flyspeck
  7175074394 (137752 leaves, 4.5 s) and 8293089898 (89.5M leaves, GPU search 194 s, Lean check
  12.5 min) are proved this way; table in docs/GPU.md.
  Flyspeck 2485876245b (`Δ4 > 0 ∨ Δ < 0`, 6 variables): 189014 leaves without monotonicity →
  467 with it → 80 with first-order leaves.

- **Verified ODE enclosures** ([docs/ODE.md](docs/ODE.md)). First-order vector systems
  `x' = f(t, x)`: `Interval64.KF.odeCheck` / `odeCheckC` (+ `ode_cert%`) and the Mathlib theorems
  `RealFP.ode_sound` / `odeC_sound` (every solution `x` with `HasDerivAt x (f t (x t)) t` and
  `x t₀` in the initial box stays in the computed tube on `[t₀, t₁]` and ends in the goal box),
  built from `picard_sound` (a priori boxes, first-exit argument), `nextXi_sound` (Euler and
  Taylor-2 end boxes, `IExpr.tdiff` chain rule) and `taylor2_exists`. Second-order helper
  `ode2Fs` / `ode2_field`. Examples: `x' = x`, harmonic oscillator (kernel), pendulum, Van der Pol
  (native). Boxes only: wrapping limits long or unstable runs.
- **ODE: Lohner-style steps and Taylor order `p`**. `Interval64.KF.lohCheck`
  (+ `loh_cert%`, `lohSearch`) keeps the state as `x = c + A·r` (rational `c`, `A`, exact checked
  `A·A⁻¹ = I`, box `R`), with a Taylor step of any order `p ≥ 1` over iterated Lie derivatives, and
  the Mathlib theorem `RealFP.loh_sound` (same statement as `ode_sound`; built from
  `lohStep_sound`, `loh_mvt_box` (mean value theorem on a box by coordinate telescoping),
  `taylor_exists` (Taylor–Lagrange of any order) and `lie_taylor`; standard axioms only).
  Compiled evaluation of the interval expressions through the C kernels is
  `@[implemented_by evalKFast]` with `RealFP.evalKFast_eq : evalKFast = evalK` (up to ~70× faster
  interval evaluation in the search and `native_decide` checks; the kernel path is unchanged). Examples: `cos 1`/`sin 1` to
  `1e-8` (kernel), pendulum and Van der Pol at `t = 10`, Lorenz at `t = 1` (native). Widths vs
  an mpmath reference: harmonic at `t = 20` `4.6e3 → 4e-8`, Van der Pol at `t = 5` `1.2 → 2.4e-7`,
  pendulum at `t = 10` `2.4e-3 → 1.4e-8` (table in docs/ODE.md).
- **ODE: variable steps, existence and uniqueness**. `lohCheckV` (+ `loh_certV%`,
  adaptive `lohSearchV`, `dyadicSteps`) records a step size per step; `RealFP.lohV_sound` has the
  same statement as `loh_sound`. `lipOK` checks field and Jacobian bounds on the tube;
  `RealFP.lohV_exists_unique` (`RealFPMathlib/ODEExist.lean`) then gives a solution on `[t₀, t₁]`
  for every start in the initial box (Mathlib's `IsPicardLindelof` on a clamped field), its
  uniqueness (`ODE_solution_unique_of_mem_Icc_right`, Lipschitz constant `n·M` from the checked
  Jacobian) and the enclosure. Examples `harmonic_exu` (kernel), `pendulum_exu` (native). Van der
  Pol to `t = 20` and Lorenz to `t = 5` (widths in docs/ODE.md).
- **ODE: high-order steps for polynomial fields, chaotic systems**.
  `lohCheckP` (+ `lohSearchP`, `loh_certP%`) takes Lie derivatives as sparse rational polynomials
  (constants evaluated once, kept in the environment), so orders 12–24 are cheap; polynomial fields
  only. `RealFP.lohP_sound` (same statement as `lohV_sound`) and `lohP_exists_unique`
  (`RealFPMathlib/ODEPoly.lean`, `ODEPolyExist.lean`), standard axioms. Lorenz widths at
  `t = 1 / 5`: `7.9e-6 → 3.8e-11` (23 s → 7 s), `2.4e-6 → 1.3e-9` (361 s → 32 s); under `1e-3`
  up to `t = 19`. Examples: harmonic (kernel), Lorenz to `t = 10` with existence and uniqueness
  (native). Rössler to `t = 50` at `7.6e-10`.
- **Trust story made explicit.** README headline and `docs/SOUNDNESS.md` now say which features
  are kernel-checked and which are `native_decide` only: new per-feature table
  ([docs/SOUNDNESS.md](docs/SOUNDNESS.md#which-features-the-kernel-checks)); the native trust
  list now includes the pthread drivers, the CUDA/NVRTC path and the pure-Lean build;
  `docs/LIMITATIONS.md` states that the `Interval64.Lin` family (solve, eigenvalues, least
  squares, `expm`, sparse, GPU variants) and `interval_grid` have no kernel mode.
- **Python `check_file` hardened** (`python/src/realfp/`): the guard now also refuses
  `#eval`/`run_cmd`/`initialize`, `syntax`/`macro`/`elab`/`notation` and rule commands,
  `implemented_by`/`extern`/`unsafe`, `axiom` declarations, `debug.*` options and imports outside
  an allowlist (`untrusted_source_issues`); `realfp check --replay` / `check_file(...,
  replay=True)` additionally compiles to an `.olean`, replays it with `leanchecker`, and reads
  axioms with a separate trusted collector instead of printed text. Hostile-file tests in
  `python/tests/test_lean.py` (the earlier claim in `docs/PYTHON.md` that the verdict cannot be
  spoofed was wrong and is corrected). Not a sandbox: see `docs/PYTHON.md`.
- **Native tests in CI.** `scripts/run_native_tests.sh` runs the standalone C tests
  (`test_rnerr`, `test_transc`, `test_func`, selftest, `mtlin`, `gpulin` with the GPU fallback)
  for the portable or AVX-512 backend. CI: one `build` matrix job for x86_64 and aarch64
  (the SOS smoke test now runs on both), the native tests, an `avx512` job (native AVX-512 runner
  or Intel SDE, pinned and checksummed) and an optional self-hosted AVX-512 job
  (`AVX512_RUNNER` repository variable). Workflows checked with actionlint.
- **Repository layout.** The six test and demo roots that sat next to `lakefile.lean` moved to
  `tests/lean/` (`git mv`; `srcDir` updated, module names unchanged). README notes why the Lake
  packages are still called `interval64` / `realfp_mathlib`.
- **Project files.** `SECURITY.md`, issue templates (bug, feature, soundness), `CITATION.cff`.
- **Heartbeat budgets.** `set_option maxHeartbeats 0` (141 lines) replaced by finite budgets,
  about 3x the count measured with `#count_heartbeats in`, in `Examples/FiniteSum.lean` (7),
  `Tests/FiniteSumTest.lean` (5), `Tests/IntervalTest.lean` (global option removed; one local
  budget for `d09`), `RealFPMathlibSlow/IntegralTactic.lean` (global option removed; three local
  budgets) and `paper/snippets/PaperSnippets.lean` (1). 126 remain, all in benchmark and stress
  inputs (`paper/bench` 52, `experimental` 74), documented in their READMEs.
- **`sum_bound`, `eventually_bound` and `closeCheckEager` honor the declaration's `maxHeartbeats`.**
  They no longer clear the limit with a programmatic `maxHeartbeats := 0`. Raise
  `set_option maxHeartbeats N in` on a large check if needed (the Lean default is 200000). Each
  `eventually_bound` strategy still has its own `attemptHB` budget; the tactic is also bounded by
  `(timeout := …)`. Existing example and test budgets were enough; no new ones were added.

- **GPU paths for counting, singular values, nonsymmetric eigenvalues and least squares**
  (`Interval64/LinGpu2.lean`): `countsOKGpu`, `eigSeparatedGpu`, `eigBndsGpu`,
  `eigCountInGpu`, `eigMinGtGpu` / `eigMaxLtGpu` / `eigCountPDGpu`, `eigVecCertOKGpu`,
  `svMaxLtGpu`, `svMinGtGpu`, `cond2LeGpu`, `svBoundsGpu`, `nsCheckGpu`, `nsOKGpu`, `rhoLeGpu`,
  `reLeGpu`, `hurwitzCheckGpu`, `schurCheckGpu`, `lsqCheckGpu`, `mnCheckGpu`, `lsqSolveGpu`,
  `mnSolveGpu`, `lsqWithinGpu`, `mnWithinGpu`, `fullColRankCheckGpu`, `sigMinGtGpu`, … New trusted
  kernels `iv64_count_rows_gpu` (the `O(n)` row sums of every counting query, batched over
  queries) and `iv64_gram_gpu` (the interval Gram matrix of `sigMinGt`), plus the untrusted
  `iv64_tight_data_gpu` (data of the `eigBnds` search); each has a single-thread C, a
  multithreaded C and an NVRTC version that are bit-identical to the Lean specification. The
  nonsymmetric and least-squares checks reuse `mulXPGpu` / `linOutGpu` and are equal to the CPU
  checks by `rfl`. Proofs `RealFPMathlib/LinGpu2.lean`: `countsOKGpu_eq`, `gramIGpu_eq`, …,
  `eigBndsGpu_sound`, `svBoundsGpu_sound` (standard axioms). Tests: `gpu2Tests`,
  `tests/gpulin/gpucount_test` (351 cases, 0 mismatches CPU / multithreaded / GPU; clean under
  compute-sanitizer), `lake exe gpucount_bench`. See [docs/LINALG.md](docs/LINALG.md#counting-singular-values-nonsymmetric-and-least-squares-on-the-gpu).
- **Matrix exponential**: `Interval64.Lin.expm?` / `expmCheck` /
  `expmEncl` / `expmWithin` enclose `exp A'` for a point or interval matrix by scaling and
  squaring with a Taylor polynomial and a proved tail bound; new C kernel `iv64_mul_ii`
  (interval × interval product, row-parallel, bit-identical). Soundness `RealFP.Lin.expm_mem`,
  `bounds_of_expmWithin` about Mathlib's `NormedSpace.exp` (standard axioms); examples
  `Examples/LinExpm.lean`; Python `realfp.expm`. Tests: `expmTests` (mulII C vs spec, exact
  cases) and an mpmath comparison on 92 matrices (0 failures). See
  [docs/LINALG.md](docs/LINALG.md#matrix-exponential).
- **Sparse and structured matrices**: `Interval64.ISparse` (CSR interval
  matrices; `band`, `diag`, `ofRows`, `ofIMat`, `ofRatCSR`) with certified `spmv`,
  `spResidual`, triangular solves `lowerSolve` / `upperSolve` (`lowerOK` / `upperOK`), and the
  sparse linear-system check `spLinCheck` / `spSolveCheck` / `spSolveWithin` (`I − R A` and the
  residual from the CSR data). New C kernels `iv64_spmv`, `iv64_sp_lower`, `iv64_sp_upper`,
  `iv64_sp_lin` (bit-identical for all inputs, row-parallel where possible). Soundness in
  `RealFP.Sparse` (`mem_spmv`, `lowerSolve_sound`, `upperSolve_sound`, `spLinCheck_sound`,
  generic `linOf_sound`, `mem_ofRatCSR`; standard axioms); examples `Examples/Sparse.lean`;
  Python `realfp.sparse_solve`. Tests: `sparseTests` (C vs spec on valid and malformed CSR
  data, sparse vs dense, exact rational systems; 0 mismatches). See
  [docs/LINALG.md](docs/LINALG.md#sparse-and-structured-matrices).
- Docs: the README, Python docs and `docs/PYPI.md` now say the Python package is on PyPI
  (`pip install realfp==0.2.0`) and describe how releases are made.

- **ODE: double-double steps and Taylor models**. `lohCheckPD` (+
  `lohSearchPD`, `Interval128/ODEPoly.lean`) checks `lohCheckP` certificates with the Taylor map at
  the centre and the affine Lohner update in `Interval128`; `RealFP.lohPD_sound`,
  `lohPD_exists_unique` (standard axioms). Lorenz from `(15, 15, 36)`: width `7e-15` at `t = 20`
  (was `3.3e-3`), `2e-14` at `t = 30`, `3e-10` at `t = 40`, `6e-4` at `t = 55`; the 80-digit reference is inside every
  box. `tmCheckP` (+ `tmSearch`, `Interval64/Kernel/ODETM.lean`) keeps Taylor models in the initial
  point (`x = T(u) + A·r`, interval-coefficient polynomials); `RealFP.tmP_sound`,
  `tmP_exists_unique`. Lorenz with an initial cube of side `10⁻²` at `t = 2`: width `0.13` (was
  `2.3`), within 1% of the sampled hull. Examples `lorenz_exuD2`, `vdp_exuTM`, `ho_exuTM`
  (native); `RealFPMathlibSlow.ODELong`: `lorenz_exuD20`, `lorenz_exuTM`. Both checkers need
  `native_decide` (`Interval128` / `Interval64` C kernels; docs/SOUNDNESS.md). Script
  `scripts/sample_reference.py` (sampled mpmath trajectories).
- **ODE: splitting wide initial boxes**. Split certificates
  `Interval64.KF.SplitCert` (`leaf`, `split d m l r` = bisect the initial box, `seq tm X a b` = cut
  time), checker `splitCheck` with `lohSplitCheckP`, `lohSplitCheckPD`, `tmSplitCheck`
  (`Interval128/ODESplit.lean`), untrusted searches `lohSplitSearchP`/`PD`, `tmSplitSearch`
  (bisection with leaf width `wmax` and run cap `wcap`), elaborator `loh_splitP%`
  (`Interval128/ODESplitCert.lean`). Mathlib (`RealFPMathlib/ODESplit.lean`, standard axioms):
  `PieceOK`, `PieceOK.cut`, `PieceOK.seq`, `splitCheck_piece`, `PieceOK.exists_unique`,
  `tmSplit_sound`, `lohSplitP_sound`, `lohSplitPD_sound` and the `*_exists_unique` versions.
  Examples `sq_split_exu` (kernel), `vdp_split_exu` (native). Van der Pol box `0.1` now reaches
  `t = 10` (single Taylor model failed at `t = 7.3`), box `0.5` reaches `t = 5` (failed at
  `t = 2.4`) and is `0.79 × 0.42` at `t = 1` (was `0.87 × 0.53`, hull `0.78 × 0.41`); table in
  docs/ODE.md.
- **ODE: Taylor-model domain splits**. `tmCutT` splits the `u`-domain of a
  Taylor model mid-run by the exact substitution `uᵈ = (vᵈ ± 1)/2`; certificates `TmTree` (`done`,
  `step`, `cut`), checkers `tmTreeCheck`, `tmTreeSplitCheck`, search `tmCutSearch`
  (`Interval128/ODETMCut.lean`). Mathlib (`RealFPMathlib/ODETMCut.lean`, standard axioms):
  `evalP_cut`, `tmIn_cut`, `tmTreeGo_sound`, `tmTreeGo_follow`, `tmTree_piece`, `tmTree_sound`,
  `tmTree_exists_unique`, `tmTreeSplit_sound`, `tmTreeSplit_exists_unique`. Example `vdp_cut_exu`
  (native). Benchmarks in docs/ODE.md: small gains at short times; not better than initial-box
  splits on the long runs tested.
- **ODE: faster Taylor-model checker**. `monoIP` power lookup no longer
  recomputes the power (`tabGet`), power tables sized by the largest exponent (`tmTabN`),
  `ipScale` converts once, `Interval64.mul` inlines `accCorner`, and split/cut branches are checked
  in parallel in compiled code (`parAnd`, equal to `&&` by `rfl`). Same results; Van der Pol box
  `0.5` to `t = 5` (16 leaves) 494 + 417 s → 17 + 15 s; Van der Pol `0.1` to `t = 10` and Lorenz
  `10⁻²` to `t = 2` with domain splits now check in under a minute (timed out before).
- **ODE: user guide and worked examples** ([docs/ODE.md](docs/ODE.md#user-guide)). Stating a
  polynomial system, choosing between `lohCheckP`, `lohCheckPD`, `tmCheckP`, the split checkers
  and the Taylor-model tree checkers, the searches and their parameters, kernel versus
  `native_decide`, the soundness and `exists_unique` theorems by name, timings and limitations.
  New `RealFPMathlib/Examples/ODEGuide.lean` (`log_exu` in kernel mode; `duff_exu`, `duff_cut_exu`,
  `duff_split_exu` native), registered in the axiom audit. README section updated.
- **ODE: double-double Taylor models and output boxes below `10⁻¹⁵`**
  (`Interval128/ODETM128.lean`, [docs/ODE.md](docs/ODE.md#double-double-taylor-models-and-goals-odetm128)).
  `tmCheckPD`, `tmTreeCheckD`, `tmTreeSplitCheckD`, `tmSplitCheckD`: the Taylor-model checkers
  with the interval polynomials (`IvPolyD`), the step polynomial `φ(a, T(u)) − T'(u)` and the
  remainder update in `Interval128` (searches `tmSearchD`, `tmCutSearchD`, `tmSplitSearchD`; same
  certificates). `lohCheckPQ`, `lohSplitCheckPQ`: `lohCheckPD` steps whose final state `c + A·R`
  is compared with the goal in double-double, coordinatewise against the binary64 box (`affGoalD`;
  the Taylor-model checkers do the same with `T(u) + A·R`, `tmGoalD`). Theorems (standard axioms
  only): `tmStepD_sound`, `tmGoalD_sound`, `affGoalD_sound`, `tmTreeD_sound` /
  `_exists_unique`, `tmTreeSplitD_*`, `tmPD_*`, `tmSplitD_*`, `lohPQ_sound` / `_exists_unique`,
  `lohSplitPQ_*` (`RealFPMathlib/ODETM128.lean`, `ODETM128Cut.lean`). Lorenz from `(15, 15, 36)`:
  output width `7·10⁻¹⁵ → 2·10⁻²⁶` at `t = 1`; example `lorenz_exuQ1` proves `x(1)` to `10⁻²⁴`
  (`Examples/ODE128.lean`). Wide boxes: same widths as binary64 (truncation and wrapping, not
  rounding, limit them), 2–4× slower. `scripts/lorenz_reference.py` takes `DIGITS=`.

## [0.2.0] — 2026-12-02

Lean `leanprover/lean4:v4.36.0`, Mathlib `v4.36.0` (unchanged). The sections below list every
change since 0.1.1 in detail; the summary:

- **Pure-Lean backend** ([docs/PURE_LEAN.md](docs/PURE_LEAN.md)): realfp builds and runs with no C
  compiler (native Windows without WSL). The C kernels are still used whenever a working C compiler
  is found (`-Kbackend=c` forces them, `IV64_BACKEND=pure` / `-Kbackend=pure` forces pure Lean).
- **Finite sums**: `sum_bound` and `#realfp_sum` ([docs/FINITE_SUMS.md](docs/FINITE_SUMS.md)).
- **Eventual bounds**: `eventually_bound` and `#realfp_eventually` ([docs/EVENTUAL_BOUNDS.md](docs/EVENTUAL_BOUNDS.md)).
- **Python package** (`python/`, [docs/PYTHON.md](docs/PYTHON.md)): untrusted search in Python, proved
  checking in Lean; installed from GitHub (not on PyPI, [docs/PYPI.md](docs/PYPI.md)). Includes the
  roots and 128-bit API (`root`, `root_system`, `no_root`, `precision=128`).
- **Bug fix (Python)**: the expression translator rounded decimal literals through a Python float
  (`1.4142135623730950488` became `1.4142135623730951`); literals are now read exactly.
- **Multithreaded CPU linear-algebra kernels** ([docs/LINALG.md](docs/LINALG.md#multithreaded-cpu-kernels)),
  bit-identical to the single-thread kernels; `IV64_THREADS=1` disables.
- **Verified linear algebra** (solve, eigenvalues and eigenvectors, singular values, least squares,
  nonsymmetric matrices, double-double residuals), **sum-of-squares certificates**, **grid / Taylor
  leaves** and the opt-in **GPU / many-box** paths ([docs/LINALG.md](docs/LINALG.md),
  [docs/SOS.md](docs/SOS.md), [docs/TAYLOR.md](docs/TAYLOR.md), [docs/GPU.md](docs/GPU.md)).
- **Breaking (experimental code only)**: the split format-3 certificate code
  (`Top.toCertQ`, `Job.checkQ`, `TopQ`, `proveTopQ*`, the `LSE6Q2` / `M6Q2` showcases) moved to
  `experimental/grid-split-q2` (library `RealFPGridSplitQ2`, not built by default). Anything that
  imported it from the main libraries must now depend on that library.
- Axioms are unchanged: only `propext`, `Classical.choice` and `Quot.sound` in the library
  (`native_decide` only in Demo/Examples/tests, or explicit `trust := native`).

### Detailed changes since 0.1.1

- **Multithreaded CPU linear-algebra kernels** ([docs/LINALG.md](docs/LINALG.md#multithreaded-cpu-kernels)):
  `linCheck`/`linOut` (binary64 and double-double), `mulXP`/`mulXP128`, `pdMargins` and `detRho`
  run their `O(n³)` row loops on several pthreads (`c/iv64_threads.h`, `c/iv64_matrix_mt.h`; the
  single-thread kernels were split into row-range helpers with the same operations in the same
  order). Results are bit-identical to the single-thread kernels for every thread count; same
  trusted C kernels, only scheduling changed (no Lean change, axioms unchanged). `IV64_THREADS=k`
  sets the thread count (`1` disables; default: physical cores, at most 32), `IV64_MT_MIN_WORK`
  the size threshold (default 2¹⁹ interval multiply-adds), so small problems stay serial. Native
  Windows, the pure-Lean backend and `-DIV64_NO_THREADS` are single-threaded. Speedup is about the
  core count for `n ≥ 200` (6–7× on 8 cores, 13–15× on 20). New `tests/mtlin` differential test
  (1 thread vs 2–13 threads, 0 mismatches) and `lake exe mtlin_bench`.
- **Eventual bounds** ([docs/EVENTUAL_BOUNDS.md](docs/EVENTUAL_BOUNDS.md)): `eventually_bound` proves
  `∀ n : ℕ, N ≤ n → P n`, `∀ x : ℝ, X ≤ x → P x`, `∀ᶠ n in Filter.atTop, P n` and `∃ N, ∀ n ≥ N, P n`
  (`P` a comparison, `Set.Icc` or conjunction), kernel by default or `(trust := native)`.
  Soundness (`RealFPMathlib/Eventual.lean`, standard axioms): derivative certificates on the
  half-line box `[X, +∞]`, monotone tails with an exact endpoint, substitution/log/cut-off glue
  lemmas and induction lemmas (increments, ratios). Untrusted search
  (`RealFPMathlib/EventualTactic.lean`): `poly` (`x = X + z²`, `field_simp`, `positivity`), `plain`,
  `log`, `exp`, `1/t` strategies; `(n : ℝ)` abstraction, `a ^ n = exp (n log a)`, points below a
  later tail by `interval_cases`; a step method for `Finset.range`/`Icc` sums, factorials and powers.
  False claims are refused with a rigorously evaluated counterexample point.
  `#realfp_eventually fun n => P n` reports the least certified `N` and the evidence at `N − 1`.
  Tests `RealFPMathlib/Tests/EventualTest.lean`, examples `RealFPMathlib/Examples/Eventual.lean`.
  Limits: transcendental tails are slow (≈35 ms per interval evaluation in the search), bounds
  tight at infinity (`arctan x ≤ π/2`, `(1 + 1/n)^n ≤ e`, `H_n ≥ log (n+1)`) are not proved.
- **Split format-3 certificates moved to `experimental/grid-split-q2`**: `Top.toCertQ`, `Job.checkQ`,
  `Top.soundQP`/`soundQ`, `TopQ` (from `RealFPGridNative/TM2.lean`), `proveTopQ_le/ge`,
  `proveTopQ2_le/ge` (from `RealFPGrid/TM2Sound.lean`), their tests (from `Q2CheckerTests.lean`) and the
  showcases `LSE6Q2` / `M6Q2` are now in the Lake library `RealFPGridSplitQ2` (not a default target;
  [README](experimental/grid-split-q2/README.md)). Same definitions and proofs. Unchanged: single
  format-3 certificates (`interval_grid (taylor := 2)`, `proveQ_le/ge`), and split flows for formats 1
  and 2. `grid/gen_lean.py` and `grid/showcase.sh` use the new library for version-3 problems.
- **Python: roots and the 128-bit path** ([docs/PYTHON.md](docs/PYTHON.md#roots-exclusion-and-the-128-bit-path-reference)):
  `realfp.root` (one equation, `root_unique` / `root_exists`), `root_system` (square systems,
  Krawczyk), `no_root` (`f ≠ c` on a box), and the untrusted `find_root` / `find_root_system`
  (`mpmath`) that pick a decimal box of width `10**-digits` which Lean then proves; CLI `root`,
  `system`, `exclude` and `--precision 128` on `bound`, `prove`, `minimize`, `integral`. `digits > 12`
  selects the 128-bit path automatically; `minimize` / `maximize` take `precision=128`. Fix:
  the expression translator read decimal literals through a Python `float` (17 digits);
  they are now exact (`1.4142135623730950488` keeps every digit), which matters for 128-bit
  claims. No Lean changes (the tactics are in v0.1.1). Example `examples/python/08_roots_and_128bit.py`.
- **Python package** ([docs/PYTHON.md](docs/PYTHON.md), `python/`, `examples/python/`): a pure-Python
  (numpy; optional scipy/cvxpy/mpmath/sympy) package `realfp` where Python does the search and Lean
  does the checking. `Project` runs `lake lean --json` (arg lists; Linux, macOS, WSL, native Windows
  with the pure backend) and judges the run: `Result.proved` only if Lean exited 0, all declarations
  compiled and the runner-appended `#print axioms` shows only the standard axioms (`native_decide` only
  when native mode is allowed, reported as `trust == "native"`). Emitters: `bound`/`prove`/`minimize`/
  `maximize` (strict expression translator), `finite_sum`, `integral`, `solve` (numpy inverse into
  `linCheck`), `eigenvalues`/`pos_def`, `singular_values`, `least_squares`, `stability`, `prove_sos`
  (cvxpy via `sos/realfp_sos.py`), refuse-only Python pre-checks, `realfp.init(dir)` scaffold
  (Lean v4.36.0, realfp v0.1.1), CLI `python -m realfp check|bound|prove|minimize|sum|integral|eventually|sos|init|doctor`.
  No Lean changes. **Not on PyPI**: install from a checkout or
  `pip install "git+https://github.com/schlafly1/realfp.git#subdirectory=python"`
  ([docs/PYTHON.md](docs/PYTHON.md) Quickstart; [docs/PYPI.md](docs/PYPI.md)).
  `finite_sum` exposes `kind` (`Icc`/`Ico`/`Ioc`/`Ioo`/`range`), `block` and `trust` (CLI: `--kind`, `--block`, `--native`, `--precheck`).
  `eventually` / `least_cutoff` wrap `eventually_bound` / `#realfp_eventually` (`n : ℕ` or `x : ℝ`,
  `cutoff`, `form`, `trust`, `strategy`, `tactic_timeout`); `least_cutoff` is display-only.
  Examples `examples/python/06_finite_sums.py`, `07_eventual_bounds.py`.
- **Python CI and native Windows**: `.github/workflows/python.yml` runs offline tests on Linux and
  Windows, Lean-backed tests (including SOS) on Linux with the same elan/Lake/Mathlib cache keys as
  `ci.yml` (60 min cap; not `workflow_dispatch`-only), and `realfp doctor` after installing elan on
  Windows. A Mathlib `solve` is not part of the Windows job (existing Windows CI only builds the core
  library). Native Windows (Python 3.13, Smart App Control): 56 offline tests pass after reading Lean
  sources as UTF-8; `Project.available()` / `realfp doctor` now require a working `lake --version`
  (exit 2 and skip Lean tests when the elan shim or pinned v4.36.0 toolchain is blocked; v4.35.0
  runs). Use `python -m realfp` / `python -m pytest` / `python -m pip` (venv `Scripts\\*.exe` entry
  points were blocked). A `solve` was not run natively: the pinned 4.36 toolchain is blocked and a
  4.35 rebuild in the checkout was not started. WSL remains the fast path.
- **Finite-sum tactic** ([docs/FINITE_SUMS.md](docs/FINITE_SUMS.md)): `sum_bound` proves bounds
  `∑ i ∈ Finset.range N, f i ≤ c` / `≥` / `<` / `>` / `∈ Set.Icc a b` (also `Icc`, `Ico`, `Ioc`,
  `Ioo` over `ℕ` with numeral bounds; arithmetic and comparisons between several sums and closed
  constants such as `π`), with `decide +kernel` (standard axioms only) or `(trust := native)` for
  large `N` (10⁶ terms of `1/(i+1)` in under a second of evaluation). `#realfp_sum e` prints a
  rigorous enclosure; `realfp` routes sum goals to `sum_bound`; `(block := b)` sets the leaf size
  of the pairwise summation tree. New: `Interval64/Kernel/Sum.lean` (Mathlib-free `SumSpec`
  evaluator, kernel and compiled), `RealFPMathlib/FiniteSum.lean` (soundness: `treeG_rel`,
  `treeG_sum`, `val_mem_encI`, `encK_toI`, `sum_le_K` … `sum_gt_I`, reusing `eval_sound` /
  `evalK_toI`), `FiniteSumTactic.lean`, `Examples/FiniteSum.lean` (harmonic, Basel with tail
  bound, `exp`/`sin`/`arctan`, Leibniz, `∑ 1/i!`), `Tests/FiniteSumTest.lean`, axiom-audit entries.
  The only new trusted code (native mode only) is `SAtom.encIFast`, a compiled index conversion
  tested against its specification. Works in the C and pure-Lean backends.
- **Pure-Lean backend** ([docs/PURE_LEAN.md](docs/PURE_LEAN.md)): the library builds and runs
  with no C compiler and no loadable library, so it works on native Windows with Smart App Control.
  Kernels are attached with `@[iv64_by cImpl pureImpl]` (replacing `@[implemented_by]`; theorems are
  unchanged). The lakefile picks C when a working compiler exists (WSL, Linux, macOS: unchanged, full
  speed) and pure Lean on Windows or without a compiler; `IV64_BACKEND=pure` / `-Kbackend=pure`
  forces it. New: `Interval64/Pure.lean` (directed `+ - × ÷ √` from round-to-nearest plus
  error-free transformations; bit-identical to C, tested on 5 M random cases per operation),
  `Interval64/PureKernels.lean` (untrusted helpers), `Interval64/Backend.lean`, `interval64_puretest`
  and `interval64_purebench`. Speed: scalar ops about half of C, `linCheck` about 90× slower.
  `RealFPMathlib`'s optional grid C checker is skipped when there is no `cc`.
- **Verified least squares, minimum-norm solutions, rank and pseudo-inverse bounds**
  ([docs/LINALG.md](docs/LINALG.md#least-squares-minimum-norm-rank-and-σ_min)). For an `m × n`
  point or interval matrix `A` and right-hand side `b`: enclosures of the least-squares solution
  `x` and residual `r` (`m ≥ n`) and of the minimum-norm solution (`m < n`) of every real
  `A' ∈ A`, `b' ∈ b`, with a proof that every `A'` has full column (row) rank. Rump's augmented
  system `[[αI, A], [Aᵀ, 0]]` is fed to the existing `linCheck` / `linCheck128`, so no new C
  kernel or trusted check is added (Lean proofs over ℝ, standard axioms only).
  - `lsqSolve`, `mnSolve`, `lsqCheck`, `mnCheck`, `lsqWithin`, `mnWithin`, `fullColRankCheck`,
    `fullRowRankCheck`, `sigMinGt` / `sigMinGtT` (`σ_min` lower bound via the Gram matrix),
    double-double variants `lsqSolve128`, `mnSolve128`, `lsqWithin128`, `mnWithin128`.
  - Theorems `lsqCheck_sound`, `mnCheck_sound` (+128), `lsq_ratFit`, `mn_ratFit`,
    `fullColRank_of_check`, `fullRowRank_of_check`, `sigMinGt_sound`, `lsq_norm_bound`
    (`‖A⁺‖₂ ≤ 1/σ_min`), `mn_norm_bound`.
  - Specs `Interval64/LinLsq{,128}.lean`; proofs `RealFPMathlib/{LinLsqAlg,LinLsq,LinLsq128}.lean`;
    examples `Examples/LinLsq{,128}.lean` (line, Vandermonde, Hilbert-like, random, box, minimum norm);
    tests `lsqTests`; benchmark `scripts/LsqBench.lean` (the naive interval normal equations fail
    from `cond ≈ 10⁸`; the verified solver works to `cond ≈ 10¹⁵` in binary64).
  - Limits: full rank required; `sigMinGt` squares the condition number; no GPU wrapper (use
    `linCheckGpu` on `augMat α A`). Existing APIs are unchanged.

- **Nonsymmetric matrices: complex eigenvalue enclosures** ([docs/LINALG.md](docs/LINALG.md#nonsymmetric-matrices-and-complex-eigenvalues)).
  An untrusted C eigensolver (`iv64_approx_eig_ns`: complex Hessenberg + shifted QR) gives an
  approximate eigenvector matrix `X`; the trusted check certifies the real `2n × 2n` embedding of
  `X` invertible with the existing `linCheck`, encloses `X⁻¹ A X` and takes complex Gershgorin
  disks. Every complex eigenvalue of every real matrix in the box lies in their union
  (Lean proof over ℂ, standard axioms only).
  - `nsCheck`, `mkNsCert`, `nsDisks`, and the applications `rhoLe` (`‖λ‖ ≤ s`), `reLe`,
    `hurwitzCheck` (`Re λ < 0`), `schurCheck` (`‖λ‖ < 1`), each with a soundness theorem.
  - Double-double variants `nsCheck128`, `rhoLe128`, `hurwitzCheck128`, `schurCheck128`
    (residual in `Interval128`; 20–30× tighter on Frank-type matrices).
  - Specs `Interval64/LinEigNs{,128}.lean`; proofs `RealFPMathlib/{LinEigNsAlg,LinEigNs,LinEigNs128}.lean`;
    examples `Examples/LinEigNs{,128}.lean`; tests `eigNsTests`; benchmark `scripts/EigNsBench.lean`.
  - Limits: Gershgorin union only (no count per disk), wide results for very sensitive
    spectra, no GPU path. Existing APIs are unchanged.

- **Eigenvalue counting, tight eigenvalue bounds, eigenvectors, singular values**
  ([docs/LINALG.md](docs/LINALG.md)). Verified Sylvester-inertia counting of the eigenvalues
  of every symmetric member of an interval matrix below a rational threshold, from an
  enclosure of `Xᵀ(A − qI)X` (reusing the `iv64_mul_xp` kernel; no new C code).
  - `eigCountIn` (exact counts per interval, clusters), `eigSeparated` (simple spectrum),
    `eigBnds` (tight, Rayleigh-quotient-centred bounds, 2.5–47× narrower than the
    Gershgorin enclosures on random matrices and boxes), `eigMinGt` / `eigMaxLt` /
    `eigCountPD`, `eigVecCheck` (eigenvector within `e` in the 2-norm).
  - Singular values via the Jordan–Wielandt matrix: `svMaxLt` (2-norm), `svMinGt`
    (with invertibility), `cond2Le`, `svBounds`; for point and interval matrices,
    symmetric or not.
  - Lean specs `Interval64/LinCount.lean`; proofs
    `RealFPMathlib/{LinCountAlg,LinCount,LinSVAlg,LinSV}.lean` (standard axioms only);
    examples `Examples/{LinCount,LinSV}.lean`; tests `countTests`; benchmarks
    `scripts/{CountBench,SVBench}.lean`. Existing APIs are unchanged.

- **Double-double residual for linear systems and eigenvalues** ([docs/LINALG.md](docs/LINALG.md)):
  `linCheck128` / `eigCheck128` compute the trusted residual `I − R A` (and `A X`) in
  `Interval128`, with a double-double approximate inverse and a double-double Jacobi
  sweep. The existing binary64 `linCheck` / `eigCheck` paths are unchanged. Hilbert
  invertibility and positive definiteness are certified through `H₂₁` (`H₁₂` is the first
  size the binary64 path cannot handle).
  - Lean specs `Interval64/{LinSolve128,LinEig128}.lean`; C kernels `iv64_lin_check128`,
    `iv64_mul_xp128`, and untrusted `iv64_approx_inv_dd`, `iv64_approx_eig_dd`,
    `iv64_mid_dd`, `iv64_refine_dd`.
  - Soundness `RealFPMathlib/{LinSolve128,LinEig128}.lean`: `linCheck128_sound`,
    `eigCheck128_sound`, `posDef_of_eigIsPD128`, `det_ne_zero_of_solveCheck128`.
    Standard axioms only.
  - Examples `Examples/LinSolve128.lean` (`hilbert12_invertible`) and
    `Examples/LinEig128.lean` (`hilbert12_posDef`).
  - Tests `linTests128` / `eigTests128` in `Interval64Test.lean`; smoke and comparison
    `scripts/DDResSmoke.lean`.

- **Verified eigenvalue enclosures** ([docs/LINALG.md](docs/LINALG.md)): for a real
  symmetric matrix, or every symmetric member of an interval box, an untrusted Jacobi
  eigendecomposition plus a trusted check (interval `A X`, `linCheck` on the almost
  orthogonal `X`, Gershgorin on the enclosure of `X⁻¹ A X`) yields verified intervals
  containing every eigenvalue, a lower bound on `λ_min` and an `eigIsPD` positive-
  definiteness test. Hilbert `H₁₁` is certified positive definite; `H₂₀` and `H₃₀` still
  pass `eigOK`. A random 200 × 200 symmetric matrix is verified in about 1 s, with
  interval widths about `4·10⁻⁸`, versus naive Gershgorin widths of order `10⁵`.
  - Lean spec `Interval64/LinEig.lean` (`eigCheck`, `eigOK`, `eigI`, `eigIsPD`,
    `lamMinGe`, `lamMaxLe`, `eigWithin`, `suggestEigBounds`). Trusted product
    `mulXP` / `iv64_mul_xp` is bit-identical to the Lean spec; approximate
    eigenvectors come from untrusted `iv64_approx_eig`.
  - Soundness in `RealFPMathlib/{LinEigAlg,LinEig}.lean`: `eigCheck_sound`,
    `ev_mem_of_eigCheck`, `lamMin_ge_of_lamMinGe`, `lamMax_le_of_lamMaxLe`,
    `posDef_of_eigIsPD`, `bounds_of_eigWithin`. Standard axioms only.
  - Examples `RealFPMathlib/Examples/LinEig.lean`: `[[2,1],[1,2]]` (eigenvalues 1 and 3),
    Hilbert `H₁₁` positive definite, and a 2 × 2 box of radius `10⁻⁶`.
  - Tests `eigTests` in `Interval64Test.lean` (C vs spec, exact eigenvalues, Hilbert
    1..11 PD, rejected certificates, boxes). Benchmark `scripts/EigBench.lean`.

- **Verified linear algebra** ([docs/LINALG.md](docs/LINALG.md)): certified enclosures of
  `A x = b` (several right-hand sides), inverse bounds and determinant bounds, for point or
  interval matrices. Uses an approximate inverse and a Rump/Krawczyk contraction check.
  - Lean spec `Interval64/LinSolve.lean` and `Interval64/LinDet.lean` (`linCheck`,
    `solveCheck`, `solveWithin`, `suggestBounds`, `detCheck`, `detOK`, `detWithin`). The
    trusted checks run as bit-identical C kernels via `@[implemented_by]`
    (`iv64_lin_check`, `iv64_det_rho`); certificates come from untrusted kernels
    (`iv64_approx_inv`, `iv64_lu_inv`).
  - Soundness in `RealFPMathlib/{LinAlg,LinSolve,LinDetAlg,LinDet}.lean`:
    `linCheck_sound`, `bounds_of_solveWithin`, `vec_bounds_of_solveWithin`,
    `inv_bounds_of_solveWithin`, `det_ne_zero_of_solveCheck`, `det_mem_of_detCheck`,
    `det_bounds_of_detWithin`. Standard axioms only.
  - Examples `RealFPMathlib/Examples/LinSolve.lean`: `H₈ x = 1`, `H₆⁻¹`, `det H₆`, an
    interval 3 × 3 system, and random 50 × 50 and 100 × 100 integer matrices.
  - Tests `linTests` in `Interval64Test.lean`: exact rational solutions, inverses and
    determinants; singular matrices rejected; C kernels match the spec bit for bit.
  - Benchmark `scripts/LinBench.lean`. A random 800 × 800 system is verified in 3.4 s. Naive
    interval Gaussian elimination fails beyond n ≈ 50.

- **Split format-3 certificates** ([docs/TAYLOR.md](docs/TAYLOR.md#split-second-order-grid-certificates-experimental)):
  `grid/gen_lean.py` / `showcase.sh` accept version-3 problems (`Top.toCertQ`, `Job.checkQ`,
  `Top.soundQ`, `TopQ`, `proveTopQ_le/ge`, `proveTopQ2_le/ge`). Showcases `LSE6Q2`
  (4.1·10⁵ leaves, 40 s total) and `M6Q2` (M6 ≥ −1/32, 8.0·10⁷ leaves, 114 s on the Spark);
  test `splitTestQ` / `quadTop_sound` in `Q2CheckerTests.lean`.

- **Second-order Taylor-model leaves for `interval_grid`** ([docs/TAYLOR.md](docs/TAYLOR.md)):
  `interval_grid (taylor := 2)`, `#grid_export_taylor2`. Certificate format 3 (leaves `000`
  natural, `001` centred, `010` second order): `f(p) + ∇f(p)·u + ½uᵀSu`, the interval
  Hessian bounded by Gershgorin's theorem and completed squares. LSE6 at margin 0.0018:
  2.26·10⁶ → 4.1·10⁵ leaves; Nesbitt 2⁻¹⁶: 49960 → 6969; SIN5 1/128: 176691 → 73617.
  - Spec `RealFPGridNative/TM2.lean`, C checker `rfg_check_q2`, built-in search
    `TM2Search.lean`; soundness `RealFPGrid/TM2Sound.lean` (`gersh`, `q2F_sound`,
    `checkQ_sound`, `proveQ_le/ge`; Taylor with remainder via `RealFP.touch_expand_gen`),
    standard axioms only.
  - Tool: problem version 3 in the CPU and CUDA engines.
  - Tests `RealFPGridExamples/Q2CheckerTests.lean`, examples `Taylor2.lean`, showcase
    `RealFPGridShowcase/Taylor2.lean`, `ToolTest` with `RFG_TAYLOR=2`.

- **Centred-form (first-order Taylor model) leaves for `interval_grid`**
  ([docs/TAYLOR.md](docs/TAYLOR.md)): `interval_grid (taylor := true)` and
  `#grid_export_taylor`. Certificate format 2: a leaf is natural (`00`) or the nested
  mean-value form `f(m) + Σ ∂ᵢf(X)(Xᵢ − mᵢ)` (`01`). 10²–10⁵× fewer leaves on small-margin
  problems (LSE6 1/32: 5.8·10⁸ → 2.9·10⁵ leaves; SIN5 1/16: 3.6·10⁸ → 3.3·10⁴), so the
  showcases become single certificates checked in seconds (`RealFPGridShowcase/Taylor.lean`).
  - Spec `RealFPGridNative/TM.lean` (`encF`, `checkGridTSpec`), C checker `rfg_check_tm` in
    `c/grid_tape.c`, built-in search `TMSearch.lean`; soundness `RealFPGrid/TMSound.lean`
    reuses the proved kernel centred form (`RealFP.encK_mem`, `checkM_sound`): no new axioms.
    Enclosure theorem `RealFP.Grid.encF_mem`.
  - Tool: problem/certificate version 2 in the CPU and CUDA engines; `grid/gen_lean.py`
    handles format-2 split certificates.
  - Tests: `RealFPGridExamples/TMCheckerTests.lean` (C vs spec), examples
    `RealFPGridExamples/Taylor.lean`; `grid/tests/ToolTest.lean` (`RFG_TAYLOR=1`),
    `grid/tests/TaylorToolTest.lean`.
  - Fix: `realfp-grid` wrote a wrong FNV key (offset basis missing a digit) in certificate
    headers, so tool-written certificates were never reused as `(cert := …)` cache files.

- **Sum-of-squares certificates** (`realfp_sos`, [docs/SOS.md](docs/SOS.md)): polynomial
  inequalities over `ℝ`, globally or under polynomial hypotheses (boxes, orthants, `Set`
  intervals, equations), with exact rational certificates `q · p = eps + Σ g_K σ_K`
  (Putinar / Schmüdgen products / Artin multiplier `q`). Checked by `decide +kernel` (standard
  axioms only) or, with `(native := true)`, `native_decide`. Bounds that are attained work
  (Motzkin on all of `ℝ²`, Chebyshev, Cauchy–Schwarz); strict goals via `eps > 0`.
  - `RealFPSOSNative` (new Mathlib-free, precompiled library: data and checker over `Rat`),
    `RealFPMathlib/SOS/Basic.lean` (soundness: `RealFP.SOS.Cert.nonneg`, `Cert.pos`),
    `RealFPMathlib/SOS/Tactic.lean` (`realfp_sos`, imported by `import RealFPMathlib`).
  - Untrusted search tool `sos/realfp_sos.py` (Python: cvxpy + Clarabel, python-flint):
    Newton polytope, facial reduction at rational zeros and rationalised Gram kernels, exact
    rounding and `LDLᵀ`; `sos/test_tool.sh`. The tactic calls it when no certificate is given
    and prints the certificate to paste; certificate files are supported.
  - Examples `RealFPMathlib/Examples/SOS.lean` (Motzkin, AM–GM, Schur, Nesbitt exact,
    Cauchy–Schwarz in `ℝ⁴`, Hurwitz's AM–GM for 6 variables, box and strict examples) and tests
    `RealFPMathlib/Tests/SOSTest.lean`, both in the axiom audits.
- **Opt-in GPU / many-box proofs**: [docs/GPU.md](docs/GPU.md). Nothing is added to the default
  build, and the trust of existing proofs is unchanged.
  - New Lean libraries `RealFPGridNative`, `RealFPGrid` and `RealFPGridExamples`, plus
    `RealFPGridShowcase`, which is built by script.
  - `interval_grid` tactic: plain bisection certificates, checked by a multithreaded C
    checker (`c/grid_tape.c`) under one `native_decide`, with a soundness proof over `ℝ`.
  - Options: certificate cache files; `(explore := true)` for the extremum and a point
    where it is attained; `(export := …)`; `(use := thm)`. Also `#grid_export`.
  - Standalone search tool `grid/` (`realfp-grid`): CUDA binary32/binary64 with run-time
    compiled tapes, or multithreaded CPU. Modes `prove`, `split` and `minmax`.
  - `grid/showcase.sh` + `grid/gen_lean.py` for certificates with 10⁸–10¹⁰ boxes: split
    certificates, parallel Lean checks, and a checked glue proof.
  - The experiment it grew from stays in `experimental/gpu/manybox/`.
  - Elementary functions in `interval_grid` / `#grid_export`: `exp`, `log`, `sin`, `cos`,
    `atan`, `sinh`, `cosh`, `tanh`, `tan`, `arcsin`, `arccos`, `logb 2`, `logb 10`, `|·|`,
    `x⁻¹`, `π`, `atan2`. The checker's spec is unchanged (realfp's proved interval
    functions), so no new axioms or proofs; the C checker evaluates `exp` / `log` / `atan`
    with realfp's CORE-MATH kernels and `sin` / `cos` with a fast critical-point test, and
    calls realfp's compiled interval functions for the rest. More C-versus-spec tests;
    examples in `RealFPGridExamples/Elementary.lean`. The search tool's CPU and CUDA engines
    use libm / CUDA functions widened by 4 ulp (binary64) or 6 ulp (binary32), and
    `grid/tests/ToolTest.lean` checks their certificates against the checker.
    Showcases `RealFPGridShowcase/LSE6.lean` (log-sum-exp, 6 variables, 5.8·10⁸ leaves) and
    `SIN5.lean` (Jensen for `sin`, 5 variables, 3.6·10⁸ leaves): about 2–3 minutes each on a
    DGX Spark, timings in docs/GPU.md.
- CI: a new `build-arm64` job (`ubuntu-24.04-arm`) runs the core build, the tests and the
  RealFPMathlib core on aarch64 (RN + error-term backend). Both jobs also build the
  `RealFP.Grid` libraries and run their checker tests, build `realfp-grid` CPU-only and
  smoke-test it, and check the grid examples' axioms. Caches are now keyed per architecture.

## [0.1.1] — 2026-11-25

Lean `leanprover/lean4:v4.36.0`, Mathlib `v4.36.0` (unchanged).

- Beginner guide [docs/GETTING_STARTED.md](docs/GETTING_STARTED.md): Windows 11
  (WSL), Linux and macOS from nothing installed to the examples and a first
  theorem; troubleshooting. A `.devcontainer/` for GitHub Codespaces.
- Build portability: the C compiler is `$CC`, else the first of `cc`, `gcc`,
  `clang` found, with a clear error if there is none (Lean's bundled clang has no
  C library headers). On x86-64 the AVX-512 backend is chosen only if the
  compiler reports AVX-512F for the host, otherwise the portable backend.
  The C runtime compiles with clang (no function pointers to macro intrinsics,
  no nested function), on Windows/mingw (`aligned_alloc` fallback) and on
  macOS (the binary128 self-test oracle is used only where such a type exists).

- New showcase `Examples/TouchingPoints.lean`: `(touch := auto)`, exact rational
  touching points, near touching at an irrational point, and the impossible case of exact
  irrational touching. Kernel-checked; about 17 s.
- `(touch := auto)`: touching points are located by multistart Newton on
  `∇f = 0` (interior, Hessian definite, value near the bound) and snapped to small
  rationals when the gradient vanishes exactly there. The tactic falls back to the
  ordinary search if none are found or the certificate fails.
- Touch leaves are now tangent-plane leaves (`TCert.tan`, `tanOK_sound`): the goal is
  checked on `f(p) + ∇f(p)·(x − p)` over the box, using the general expansion
  `RealFP.touch_expand_gen`. As a result:
  - touching points may be any rationals (`1/3`): `f` and `∇f` are evaluated exactly
    in `ℚ` for `+ − × ÷ ⁻¹ |·| ^n` expressions (`evalQ`, `evalQ_sound`);
  - near touching at irrational points works (`… + 1/10^13 > 0` at `(√2, 1/√3)`, where
    plain bisection fails);
  - strict bounds are accepted (`proveT_lt`, `proveT_gt`).

  Bounds attained exactly at an irrational point remain out of reach of interval
  arithmetic (documented in LIMITATIONS).
- Touching points: `interval (touch := [p₁, …])` / `realfp (touch := …)` prove
  `f ≥ c` / `f ≤ c` when the bound is attained at interior points `pᵢ`
  (`RealFPMathlib/Touch.lean`). Around each point a kernel-checked touch leaf
  checks `f(p)`, an exactly zero gradient, and an interval Hessian whose
  matrix set is positive definite via an exact rational `LDLᵀ` certificate.
  Soundness comes from a coordinate-wise second-order Taylor expansion
  (`RealFP.touch_expand`, `checkT_sound`, `proveT_le/ge`; standard axioms).
  The rest of the box uses the usual search. New examples
  `Examples/{AMGM,Motzkin}.lean` (AM–GM, `log x ≤ x − 1`, `1 + x ≤ eˣ`,
  Motzkin polynomial) and tests `Tests/TouchTest.lean`.
- The exact `LDLᵀ` factoriser of `pos_def` moved to `RealFP.PDQ.ldlInv`
  (`PosDefQ.lean`). `RealFP.PosDefTactic.ldlInv` remains as an alias.
- doc-gen4 setup in `docbuild/` (pinned to Lean/Mathlib `v4.36.0`) for a
  browsable API reference of `Interval64`, `Interval128`, `Interval64Proofs`
  and `RealFPMathlib`. See [docs/README.md](docs/README.md#api-reference-doc-gen4).
- Polished, self-contained examples of famous inequalities and constants
  (`RealFPMathlib/Examples/{Constants,ExpPi,Gaussian,Jordan,LogIneq}.lean`),
  documented in `docs/EXAMPLES.md`. Each is kernel-checked (standard axioms
  only) and elaborates in well under 30 s.
- Additional docstrings on the user-facing Interval64/Interval128 operations,
  directed scalar rounding, dyadic (`DI`) constructors, tactic options, and
  the main `toSet` enclosure theorems.

## [0.1.0] — 2026-11-24

First tagged release. Lean `leanprover/lean4:v4.36.0`, Mathlib `v4.36.0`.
Licensed under Apache-2.0.

### Core library (`interval64`, no Mathlib)

- `Interval64`: binary64 intervals with outward directed rounding. Every
  directed operation has a computable Lean specification (software IEEE 754
  rounding) and a C runtime attached with `@[implemented_by]`:
  AVX-512 embedded rounding on x86-64, or a portable round-to-nearest +
  exact-error-term backend (default on arm64, `-Kbackend=rnerr` /
  `IV64_BACKEND=rnerr` elsewhere). Both backends are bit-identical to the spec.
- Operations: `+ − × ÷`, `√`, `|·|`, integer and real powers, `exp`, `log`,
  `log2`, `log10`, `sin`, `cos`, `tan`, `atan`, `atan2`, `asin`, `acos`,
  `sinh`, `cosh`, `tanh`, `π`, extended (split) division, rational
  conversions. Transcendentals use correctly rounded CORE-MATH kernels at run
  time and a rational Ziv specification in the kernel.
- A kernel fast path: `Nat` mirrors of the scalar and interval operations
  (`KF`, `KI`), proved equal to the specification, so `decide +kernel` checks
  certificates quickly.
- Matrices (positive-definiteness certificates), polynomials, Bernstein range
  enclosures, and 1D/2D Taylor quadrature, each with a kernel path.
- `Interval128`: double-double intervals (about 106-bit endpoints), with the
  same spec + C runtime design, and the 128-bit dyadic intervals
  (`Interval128.Dy`) used by the tactics at `(precision := 128)`.
- `Interval64Proofs`: enclosure theorems for `+ − × ÷ √` on the specification
  (no Mathlib), exactness when the result is representable.

### Mathlib layer (`realfp_mathlib`)

- Theorems over `ℝ` for every operation and for the certificate checkers.
- Tactics, all kernel-checked by default (`trust := kernel`, standard axioms
  only) with an opt-in `trust := native`:
  - `realfp`: one front door that dispatches on the goal shape;
  - `interval`: inequalities and `≠` over boxes (bisection, derivative and
    monotonicity certificates);
  - `root_exists` / `root_unique`: roots in one variable (IVT + monotonicity)
    and square systems (Newton search + Krawczyk);
  - `integral_bound`: bounds on `∫ x in a..b, f x` by adaptive Taylor
    quadrature;
  - `pos_def`: positive definiteness of rational matrices;
  - optimisation: minima and maxima over boxes, `sInf` / `sSup`, witnesses,
    one-variable argmin/argmax, and the `#realfp_min` / `#realfp_max` commands.
- `(precision := 128)` for every tactic: 128-bit dyadic arithmetic (about 38
  digits), with 128-bit `exp`, `log`, `log2`, `log10`, `sin`, `cos`, `sinh`,
  `cosh`, `tanh`, π to about 1e-38, derivative-based search, and a fast
  per-product certificate for integrals.
- Extension registry (`@[realfp_fn]`) for adding functions, with `erf`,
  `Real.arsinh`, `Real.artanh` and `Real.sinc` as examples.
- Error messages that name the backend, the trust mode, the failing box and
  the user's variable names.

### Assurance

- No `sorry`. A build-time axiom audit checks every `RealFP.*` theorem: only
  `propext`, `Classical.choice` and `Quot.sound`, except named demo/example
  theorems that deliberately use `native_decide`.
- Differential tests of the C runtime against the Lean specification, an
  `fesetround` reference and mpmath oracles; kernel/native agreement
  regression tests.
- GitHub Actions CI (portable backend): core build, tests, axiom audits,
  tutorial snippet check; slow examples weekly.

### Documentation

- Short README; `docs/` with a tutorial (every snippet compiled), reference,
  comparisons, limitations, philosophy and soundness notes; CONTRIBUTING.

### API notes for earlier (untagged) users

- `Interval64` and `Interval128` are root-level structures. The old names
  `Interval64.Interval64` and `Interval128.Interval128` remain as aliases, so
  types written the old way still work. Operations that were in namespace
  `Interval128.Interval128` are now in `Interval128` (for example
  `Interval128.add`, `Interval128.ofRat`); dot notation is unchanged.
- The prototype benchmarks, the `native_decide` demo and the GPU prototype
  moved to `experimental/`.

[0.2.0]: https://github.com/schlafly1/realfp/releases/tag/v0.2.0
[0.1.1]: https://github.com/schlafly1/realfp/releases/tag/v0.1.1
[0.1.0]: https://github.com/schlafly1/realfp/releases/tag/v0.1.0
