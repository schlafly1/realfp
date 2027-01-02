# Changelog

All notable changes to realfp are listed here. Versions follow
[Semantic Versioning](https://semver.org/); before 1.0 the API may still change
between minor versions.

## Unreleased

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