# Known limitations

Current as of December 2026. These are known gaps, not bugs in soundness:
every proof that succeeds is checked by Lean, and the axiom audit runs in the default build.

## Trust: native-only large linear algebra and grid tiers
- The tactics are kernel-checked by default, and kernel-checked linear algebra (`RealFP.KLin` in `RealFPMathlib/KLinAlg.lean` for small interval
  matrices, and `RealFP.KLinInt` in `RealFPMathlib/KLinAlgInt.lean` / `KLinAlgIntExpm.lean` for
  scaled-integer solve, inverse, determinant, positive-definiteness, symmetric and complex
  eigenvalues, least squares, `NormedSpace.exp`, and sparse systems up to `n = 32` dense /
  `n = 128` sparse — see [KERNEL_LINALG.md](KERNEL_LINALG.md)), `pos_def`,
  and `Interval64.Mat` (`lamMinGt`, `pdCheck`) are kernel-checked via `decide +kernel`. However,
  the large-matrix `Interval64.Lin` checks (singular values, least squares, nonsymmetric
  eigenvalues, double-double `…128` variants, and large solves/eigenvalues), the matrix
  exponential, sparse CSR systems, all `…Gpu` variants, and non-kernel `interval_grid` tiers can
  only be closed with `native_decide`. Their checks compute on `Float`, which the kernel cannot
  reduce. Such proofs trust the Lean compiler and the C kernels (plus the thread drivers, and the
  GPU stack when a GPU is used). Table:
  [SOUNDNESS.md](SOUNDNESS.md#which-features-the-kernel-checks).
- **Kernel least squares conditioning.** `lsqIntCheck` uses the normal equations, whose condition
  number is `κ(A)²`. The alternative `lsqAugIntCheck` solves the dense augmented system
  `[[I, A], [Aᵀ, 0]] [r; x] = [b; 0]` and certifies an ill-conditioned `5 × 4` problem with
  `κ₂(A) ≈ 4.7·10⁹` that the normal-equations check rejects. It costs more (12.1 s versus 1.1 s
  at `32 × 16`), and it does not help when the smallest singular value of `A` is tiny (for example
  a Läuchli matrix with `ε = 10⁻⁹`), because then the augmented matrix is itself ill-conditioned
  and the `Float` certificate generator fails. See [KERNEL_LINALG.md](KERNEL_LINALG.md).

## Grid trust tiers and kernel-mode grid limits
- Grid certificates can be checked at seven trust tiers, `kernel`, `lean`, `iv`, `iv-tape`, `c`, `iv-gpu` and `gpu`, which differ in
  what is trusted beyond Lean's kernel (nothing; the Lean compiler with pure-Lean kernels; the Lean compiler
  with the C interval kernels; those plus the C grid checker; those plus the GPU stack and the axiom
  `RealFP.Grid.gpu_check_trusted`; `iv-tape` adds a C flat-tape leaf evaluator but no C tree walker, and
  `iv-gpu` adds the GPU stack and the axiom `RealFP.Grid.VPure.gpu_tape_batch_trusted`). `#print axioms` cannot tell `lean`, `iv`, `iv-tape` and `c` apart. See
  [TRUST_MODELS.md](TRUST_MODELS.md).
- The `kernel` tier for grids, `interval_grid (kernel := true)`, uses `RealFP.Grid.checkVK`
  (`RealFPGrid/Kernel.lean`). It covers Core Grid (`grid`) only: second-order leaves are rejected, and it is
  meant for small trees, because the decoded tree is put into the proof term and the kernel evaluates every
  interval operation (a few hundred centred leaves already take minutes and several GB; about 1,000 nodes ran
  out of memory at 15 GB, see [N6Prep.md](N6Prep.md)). It does not cover Extended Grid (`xgrid`) or campaign
  chunk files, whose leaves are checked with `native_decide` (`c`, `iv` or `lean`).
- The `gpu` tier checks `grid` certificates only (at most 16 variables and 64 atoms per GPU check).
- The `iv-tape` and `iv-gpu` tiers check both `grid` and `xgrid` certificates, with batches of at most
  65 536 leaves. The `iv-gpu` kernel handles up to 32 variables, the limit of the checkers
  (`gridMaxD`); only leaves of atoms with opcodes the kernel lacks run on the CPU flat-tape
  evaluator. When no usable CUDA GPU is available at run time, `iv-gpu` falls back to the CPU flat-tape evaluator (`rfg_iv_tape_batch_cpu`) with a one-time notice to stderr. The `xgrid` checkers are called directly or
  through generated campaign modules; `interval_grid (check := iv-tape)` / `(check := iv-gpu)` select
  the `grid` walker. See [TRUST_MODELS.md](TRUST_MODELS.md#xgrid-batched-walkers-for-iv-tape-and-iv-gpu).

## Extension registry (`Registry.lean`)
- Multi-argument registered functions (`ExtSound2`, `ExtSound3`, `ExtSoundN`) require ext-free partial-derivative templates; unary functions can chain to another registered unary derivative via `ExtSoundDep`.
- There is no C fast path for registered functions; they are evaluated through the Lean spec.
- `integral_bound` uses order ≤ 4 by default for registered functions.
- There is no 2D quadrature for registered functions.

## Specific functions
- **sinc:** smooth through 2nd derivative across 0 (`sincD1` → `sincD2` via `ExtSoundDep`, so
  centred forms, touching bounds at 0, optimisation, and `integral_bound` across 0 all work).
  3rd+ derivatives at 0 fall back to the away-from-0 template, so `integral_bound` across 0
  uses order-2 Taylor quadrature.
- **artanh:** boxes must lie strictly inside (−1, 1); boxes touching ±1 are rejected.
- **erf:** defined via its integral (Mathlib has no erf); enclosures are about 1e-9 wide.
- **Gamma and log-Gamma:** the kernel interval evaluator returns `KI.whole` for intervals containing a pole (zero or a negative integer), and for NaN or infinite input endpoints; proofs over such intervals fail. Negative intervals are supported only when strictly inside `(−m, −m+1)` for `1 ≤ m ≤ 170`. Point evaluation of negative arguments below −172 returns an unbounded enclosure.
- **Gamma range:** `log Γ` (`RealFP.lgamma`) supports only positive arguments. For `x ≥ 172`, the binary64 enclosure of `Γ(x)` is `[MaxFinite, +∞]`; use `RealFP.lgamma` for large arguments.
- **Gamma derivatives:** no derivative is registered for `Real.Gamma` or `RealFP.lgamma`, so derivative-based tactics (including `integral_bound`, centred forms and Taylor models) do not automatically handle them.
- **Gamma bindings:** Python proof expressions accept `gamma` and `lgamma`. The separate Python `realfp.Interval64` API and the JavaScript `@realfp/interval` package do not expose Gamma.
- **Zeta:** only real arguments greater than 1 are supported. If an interval contains 1 or any value below 1, or has a NaN or infinite endpoint, the interval evaluator returns `KI.whole`; proofs that need a bounded enclosure fail. Complex arguments and real arguments below 1 (via the functional equation) are not implemented. The tactic recognizes `RealFP.zeta`; rewrite `riemannZeta` using `RealFP.ZetaProof.ofReal_zeta` first.
- **Zeta precision:** for `s ≥ 64`, the enclosure is the coarse bound near `[1, 1 + 2⁻⁶⁰]` (rounded outward to a slightly wider binary64 interval in C). Binary64 tactic proofs are limited to binary64 precision.
- **Bessel range:** `J₀` and `J₁` use the power series only on `[−32, 32]`. For finite points or intervals outside this range, the result is `[−1, 1]`; no asymptotic expansion is used. NaN or infinite interval endpoints give `KI.whole`. On wide intervals the midpoint Lipschitz bound can be loose.
- **Bessel orders:** only `RealFP.besselJ0` and `RealFP.besselJ1` are registered for the tactics and have proved enclosures. `RealFP.besselJ n` is defined for every `n : ℕ`, but higher orders are not registered. Bessel functions of the second kind and non-integer orders are not supported.
- **Zeta and Bessel derivatives:** no derivatives are registered for `RealFP.zeta`, `RealFP.besselJ0` or `RealFP.besselJ1`, so derivative-based tactics (including `integral_bound`, centred forms and Taylor models) do not automatically handle them.
- **Zeta and Bessel bindings:** Python proof expressions accept `zeta`, `besselJ0`, `besselJ1`, `j0` and `j1`. The separate Python `realfp.Interval64` API and the JavaScript `@realfp/interval` package do not expose these functions.

## Complex bounds (`realfp_complex`, and `interval` / `realfp` on `ℂ` goals)
- Boxes are rectangles; a disk hypothesis (`‖z - z₀‖ ≤ r`, `Complex.normSq …`) is handled by
  starting from the circumscribing square and pruning subboxes strictly outside the disk during
  bisection, so tight disk bounds can need more splits than a rectangular hypothesis.
- Disk centers and radii must be rational (a `Complex.normSq` disk uses a rational squared radius).
- `(touch := _)` and real-only options (`order`, `maxBoxes`, `precision`) are not supported for
  `ℂ` goals.
- `Complex.arg`, `z ^ (1 / 2 : ℂ)`, and `Complex.log` are sound on boxes touching or straddling
  `(-∞, 0)` (with `clogS` returning `KCBox.whole` on boxes containing `0`, and `csqrt` sound
  everywhere including `0`). `Complex.arctan`, `RealFP.carcsin`, `RealFP.carccos`, `RealFP.carsinh`,
  `RealFP.carcosh`, `RealFP.cartanh` still require boxes disjoint from their branch cuts.
- **Complex zero counting (`complex_zero_count`):** automated root counting targets complex-rational
  polynomials (`polyOfCoeffs cs`) on open disks and open rectangles with rational parameters, and
  requires no roots on the boundary. `HasWind` and `HasWind.rouche` apply to general continuous
  loops, but a general analytic-function argument principle is not yet formalized.
- **Contour integrals:** `circleIntegral_re_eq`/`im_eq` and `rectIntegral_re_eq`/`im_eq` reduce
  contour integrals to 1D `intervalIntegral`s for `integral_bound`; simplifying the complex
  integrand's real/imaginary part to a real expression is currently done before calling `integral_bound`.

## Kernel cost
- In kernel mode each `log` costs about 0.1 s and each `sin`/`cos` about 0.5 s, so tight bounds
  can hit heartbeat limits. Five tight examples (two sinc roots, a tight sinc minimum, two tight
  artanh bounds) use `trust := native`; looser versions of each are kernel-checked.
- Example files for the new functions take 37–104 s each to build.

## Touching points (`(touch := [p₁, …])`, `(touch := auto)`)
- A bound attained *exactly* at an irrational point (`(x² − 2)² ≥ 0` at `√2`) cannot be
  proved: interval enclosures of `f(p)` straddle the bound. Near touching (min − bound
  ≳ 10⁻¹³·scale) works, and exact touching works at rational points.
- Exact (non-dyadic) evaluation at a rational point needs an expression built from
  `+ − × ÷ ⁻¹ |·| ^n`. With `sqrt`, `exp`, `log` and so on, the point must be dyadic (or the
  gradient small) for an exact touch to pass.
- The Hessian must be definite at the point (positive for `≥`, negative for `≤`).
  Degenerate touching points such as `(x − 1)⁴ ≥ 0` at `1` are rejected, and `auto` skips
  them.
- `auto` only finds interior nondegenerate critical points within a small margin of the
  bound, from a fixed grid of Newton starts (at most 6 variables). Minima on the boundary,
  or in a basin no start reaches, are left to the ordinary search.
- The certificate makes every symmetric matrix in the interval Hessian positive definite,
  which is stronger than definiteness at each point. Strong cross-coupling can force small
  touch boxes. Centre and radii are rounded to multiples of `2⁻²⁴`, so very flat minima
  (Hessian ≲ `1e-6`) fail.
- Precision 64 only (`(precision := 128)` is an error); not for `≠`, roots or
  optimisation goals.
- Many points or large domains make many ordinary boxes. The full Motzkin square with all
  four points needs about 70 s and a raised `maxHeartbeats`.

## Precision 128 (`(precision := 128)`)
- **Functions.** All built-in elementary functions (`exp`, `log`, `logb 2`, `logb 10`, `sin`,
  `cos`, `tan`, `sinh`, `cosh`, `tanh`, `arctan`, `atan2`, `arcsin`, `arccos`) are
  evaluated natively at 128 bits. Only `matan` and registered extension functions fall back to
  Interval64 precision (about `1e-16` relative), and the failure message lists them. `tan`
  returns `[-∞, ∞]` when the interval `cos` enclosure contains `0` (near or across poles
  `π/2 + kπ`, or on wide intervals); `atan2` returns `[-π, π]` on boxes straddling the
  negative real axis branch cut.
- **`sin`/`cos` accuracy.** It degrades for large arguments: about `3e-31` relative near
  `x ≈ 10³`, because the double-angle steps amplify the error. An interval `sin`/`cos` is
  centre `±` radius, so wide intervals are coarse.
- **Certificates.** Bounds use multivariate centred-form certificates `MCertQ`
  (bisection, monotonicity up to `order`, nested multivariate centred forms `ECertQ`, and
  `DCert` leaves). The Taylor and Bernstein certificates of precision 64 do not exist at 128.
  Registered functions are never differentiated at 128, and `≠` is plain bisection.
- **Kernel cost.**
  - Arithmetic: about 10–30 ms per box.
  - Elementary functions: about 0.1–0.7 s per point evaluation, with two per interval for
    `exp`/`log`/hyperbolic.
  - A tight bound at an interior maximum of `sin x + cos x` (`1e-16` margin: 30 splits and
    36 monotonicity steps) takes 36–55 s in the kernel and about 0.9 s with
    `(trust := native)`.
- **Krawczyk.** The preconditioner `Y` is a binary64 inverse, so Jacobians with condition
  number near `10¹⁶` fail. `∃!` needs contraction on the whole given box.
- **Optimisation.** Argmin/argmax localisation works in one variable and for product boxes
  `Set.Icc ×ˢ … ×ˢ Set.Icc` in several variables (up to `2n` outer slabs are proved by
  `interval`; 3D examples need `maxHeartbeats` raised). It needs the product form
  `∃ p ∈ B', ∀ r ∈ B, …`, not the curried `∃ x ∈ I, ∃ y ∈ J, ∀ x' ∈ I', ∀ y' ∈ J', …`.
  In one variable the box width is limited to about `10⁻¹⁶` by the quadratic value gap (at 128
  bits); the 128-bit stationary-point refinement of the witness is one-variable only. `#realfp_min` / `#realfp_max` at 128 are
  untrusted reports.
- **Integrals (`integral_bound`, `integral2_bound`, `improper_integral_bound`).**
  - `integral_bound` is one variable only; 2D rectangles use `integral2_bound` (see
    [INTEGRALS_2D_IMPROPER.md](INTEGRALS_2D_IMPROPER.md), currently limited to rectangular domains,
    `mtmEval` operations, and moderate precision in kernel mode) and improper integrals use
    `improper_integral_bound` with an explicit tail/head bound.
  - Supported by the fixed-point Taylor-model backend (`I128TMF`, used at `precision := 128` and
    automatically at default precision when symbolic-derivative quadrature fails or needs many
    transcendental cells): `+ - * / ^n`, rationals, `π`, `sqrt`, `exp`, `log`, `logb 2`,
    `logb 10`, `sin`, `cos`, `tan`, `arctan`, `arcsin`, `arccos`, `sinh`, `cosh`, `tanh`.
    Other functions (registered functions) use the precision-64 symbolic-derivative backend
    (`KQuadShare`) and fail at `precision := 128`. (`arcsin`/`arccos` need `|x| < 1` on each
    cell and compose `sqrt`, `inv`, and `atan`, so passing an explicit `(order := 16)` or
    `(order := 20)` avoids slow default order search.)
  - `1/·`, `log`, and `sqrt` need the argument away from 0 on each cell.
  - At most 64 cells by default, and orders 8–30.
  - Kernel time is about 0.15 s per Taylor-model product, so it grows with cells × order.
    Integrands that need many cells are slow in the kernel: a certificate of 640 products
    (order 16, 32 cells) takes about 2 min.
- **`pos_def`.** It is exact (`ℚ`), so its cost is the size of the rationals. Matching the
  matrix entries (`ext; fin_cases; simp`) dominates beyond about 10×10.

## Linear programming certificates (`realfp_lp`)

Phase 1 is exact and kernel-checked: linear arithmetic over `ℝ` only, dense rational data, and a
plain exact simplex in the search tool, so it suits LPs up to a few hundred rows and variables
(a 200 × 100 LP takes about 30 s to search and check).

Phase 2 (large LPs, binary64 duals, Neumaier–Shcherbina bounds, [LP.md](LP.md#phase-2-large-lps-with-floating-point-duals))
scales to thousands of rows and variables (5000 × 5000 with 5·10⁵ nonzeros checks in about 1 s)
but needs `native_decide` (compiler trust). Since lp2 variables may be one-sided or free; the
reduced cost of a one-sided variable then needs a rigorous sign, and of a free variable an
enclosure that is exactly `0` (only when the interval products are exact: otherwise split the
variable or bound it). On hypothesis-style goals (phase 2b) bounds come from single-variable
hypotheses only (not derived; when the sign condition fails the tactic falls back to exact
mode), strict hypotheses count as `≤`,
`=` goals are exact only, and the statement itself (hundreds of named variables) dominates the
elaboration time (≈ 26 s at 1200 hypotheses × 400 variables). Its built-in float
simplex is dense (fine to a few hundred rows; use HiGHS via scipy beyond). Optimality is stated
as an enclosure `optVal ∈ [a, b]` (exact feasible point + float dual), not as an exact optimum.
Point and ray certificates (lp2) are exact rationals; for large problems the tool rounds a HiGHS
point or ray, which can fail with equality rows lacking a short rational solution, and without
scipy they are limited to the exact simplex (≈ (rows + variables)² ≤ 60000). `∃ x : ℝ` goals
are handled for closed goals only (no outer variables or hypotheses).

Phase 3 (SDP bounds, `realfp_sdp`, [SDP.md](SDP.md#limitations)): real symmetric single-block
`X`; a slightly indefinite slack needs an exact trace bound `Σ μᵢAᵢ = I`; bounds only (no primal
certificate); exact certificates for `n ≲ 10`, float (`native_decide`) beyond, dense in `n`.

## Sum-of-squares certificates (`realfp_sos`)
- **Polynomials only.** Small and medium problems are solved in pure Lean (`RealFPSOSSolve`, with
  sign-flip, `S₂`, and `S₃` symmetry reduction); the external Python tool `sos/` (Clarabel) is
  only needed as a fallback for larger SDPs (checking never needs Python). The default search is
  small (degree + 2, multipliers up to `(1 + |x|²)²`); homogeneous non-SOS forms need
  dehomogenising; only rational certificates. Kernel checking is fine up to ~20 basis monomials
  per block; beyond, use `(native := true)` or Gram certificates `(float := true)`. Hybrid SOS +
  interval bisection works for polynomial goals on a box (`realfp_hybrid`,
  `interval (touch := sos)`, `realfp (touch := sos)`, and `(touch := auto)` fallback;
  `Examples/HybridSOS.lean`); combining local SOS with Taylor remainders for transcendental
  functions is not yet implemented. Details: [SOS.md](SOS.md#limitations).

## Optimization tactics
- First-order bounds only, over boxes only; argmin/argmax localisation works for intervals and
  for product boxes in several variables (product form `∃ p ∈ B', ∀ r ∈ B, …`).

## Roots
- `∃!` for systems needs Krawczyk to contract on the chosen box.

## Backends, platforms and Python
- The pure-Lean backend (no C compiler, native Windows) is slower than C and its directed rounding is
  tested rather than proved against hardware ([PURE_LEAN.md](PURE_LEAN.md)). The current pinned toolchain is Lean `v4.37.1`; native Windows execution has not been tested locally by the maintainers (Windows Smart App Control blocked the earlier `v4.36.0` binaries on the test machine), though the pure backend is tested under WSL2 and on GitHub's `windows-latest`.
- The multithreaded CPU linear-algebra kernels are POSIX C builds only; native Windows and the
  pure-Lean backend are single-threaded, as are the untrusted searches ([LINALG.md](LINALG.md#multithreaded-cpu-kernels)).
- The Python package on PyPI contains only the Python side and has only released versions
  ([PYPI.md](PYPI.md)); it needs Lean/elan, and
  `interval_grid` and Taylor-model integration are not wrapped yet ([PYTHON.md](PYTHON.md)).

## Verified linear algebra
- Linear systems and determinants need `cond(A)·2⁻⁵³·n < 1` roughly; Hilbert works up to
  `n = 11` and fails at `n = 12`. For small matrices, `RealFP.KLin` (`RealFPMathlib/KLinAlg.lean`, `Examples/KLinAlg.lean`) provides a `decide +kernel` path for solve, inverse, determinant, and symmetric eigenvalues; larger systems and the other `Interval64.Lin` checks use `native_decide`. Least-squares and
  minimum-norm solutions of rectangular systems exist (full rank required), as does an opt-in
  CUDA path for the trusted matrix products and the counting rows / Gram matrix (`linCheckGpu`,
  `eigCheckGpu`, `countsOKGpu`, `svBoundsGpu`, `nsCheckGpu`, `lsqSolveGpu`, `sigMinGtGpu`, …; the
  untrusted Jacobi solver, approximate inverse and `chooseAlpha` stay on one CPU core, so end-to-end
  gains are smaller than the kernel gains; measured on one GB10 only, [LINALG.md](LINALG.md#counting-singular-values-nonsymmetric-and-least-squares-on-the-gpu)). Details: [LINALG.md](LINALG.md#limitations).
- Eigenvalue enclosures are for *real* eigenvalues, and the positive-definiteness and
  “all `n` eigenvalues” results assume a real symmetric matrix (or every symmetric
  member of a box). Complex eigenvalues of nonsymmetric matrices are enclosed by
  Gershgorin disks of a similar matrix (`nsCheck`, `rhoLe`, `hurwitzCheck`, `schurCheck`), with no
  per-disk eigenvalue count; wide for very sensitive (non-normal) spectra. There is no
  nonsymmetric eigenvector enclosure and no counting theorem when the Gershgorin disks overlap. Residual error in the
  binary64 eigenvectors limits the smallest Hilbert eigenvalues: `H₁₁` is certified
  positive definite, `H₁₂` and larger get a slightly negative lower bound on `λ_min`.

## ODE enclosures
- `odeCheck`: boxes only, order 1 or 2 on a fixed grid; wrapping makes rotations and
  unstable flows lose width quickly (harmonic oscillator over one period: width `8e-3` with 1000
  steps; Van der Pol beyond `t ≈ 4.5` fails). `lohCheck` / `lohCheckV` (Lohner/QR step, any Taylor
  order; `lohCheckV` with per-step sizes from an adaptive search) remove this for the tested systems
  (harmonic to `t = 100`, pendulum to `t = 10`, Van der Pol to `t = 20`, Lorenz to `t = 5`) but use
  an interval Jacobian on the hull box: no Taylor models, symbolic Lie derivatives grow fast with
  the order. `lohCheckP` (polynomial fields only) reaches order 12–24 with polynomial Lie
  derivatives: Lorenz to `t = 19` under width `1e-3` (`3.8e-11` at `t = 1`); beyond that the width
  grows with the flow's sensitivity from a floor of about `1e-11` set by double rounding. Kernel mode (`decide +kernel`) is slow
  for `sin`/`exp` right-hand sides; use `native_decide`, which trusts the C interval kernels (the
  fast `evalKO` is proved equal to `evalK`). Existence and uniqueness (`lohV_exists_unique`) need a
  nonempty tube and the Jacobian check `lipOK`; they are stated for `lohCheckV`, `lohCheckP`,
  `lohCheckPD` and `tmCheckP`. `lohCheckPD` (double-double step, same certificates) lowers the
  Lorenz floor to the binary64 output rounding (`7e-15` at `t = 20`, `2e-14` at `t = 30`,
  `3e-10` at `t = 40`, `6e-4` at `t = 55`), at about 2× the cost per step; the boxes stay binary64. `tmCheckP` (Taylor
  models in the initial point, degree `M`) is near the sampled hull for wide initial boxes
  (Lorenz `10⁻³`/`10⁻²`, Van der Pol `0.1`/`0.5`) but is 25–45× slower per step than `lohCheckP`, and its
  remainder still wraps, so wide boxes on long runs still fail. Both need `native_decide` (C
  kernels, see [SOUNDNESS.md](SOUNDNESS.md)).
- Splitting (`splitCheck`: `lohSplitCheckP`, `lohSplitCheckPD`, `tmSplitCheck`) covers a wide
  initial box by a tree of sub-boxes, so wide boxes reach further (Van der Pol `0.1` to `t = 10`,
  `0.5` to `t = 5` with Taylor-model leaves), but the cost is the number of leaves times the leaf
  cost, and the number of leaves grows like `(width / leaf width)ⁿ`. Lohner (`lohCheckP`) leaves are
  cheap but each leaf box must be small, so Lorenz boxes need hundreds of leaves; with a 20-minute
  limit splitting did not beat a single Taylor model on Lorenz (`10⁻²` at `t = 2`, `10⁻³` at
  `t = 4`, already within 1–5% of the sampled hull). Time re-splitting (`seq`, search `smode = 1`)
  is proved sound but re-boxing at the cut drops the Lohner frame/Taylor model, so the pieces
  regrow at once and the leaf count explodes; use `smode = 0`. The search is sequential (the bench
  driver runs the top halves in parallel); the checker is sequential. Only `lohSplitCheckP` has a
  kernel path (`loh_splitP%`). Taylor-model domain splits (`tmTreeCheck`) keep the model at a
  cut, but the accumulated remainder `R` is carried into both halves unchanged; in the tests they
  helped only slightly at short times and did not beat initial-box splits (Van der Pol `0.5`,
  `t = 5`: 1.46 × 1.73 against 1.36 × 1.31 with 16 pieces each); late cuts do not prevent a blow-up.
  Native only (`Interval64` C kernels, as `tmCheckP`).
  Details: [ODE.md](ODE.md#limitations).

## Tooling and API
- Plain `lean` / `lake env lean` load no compiled realfp code; without all the flags that `lake lean`
  passes the tactics give a clear error (`#eval` gives Lean's own), or run LP/SOS/grid checkers
  interpreted (slow; they warn). Use `lake lean File.lean`, or
  `lake env lean $(lake -q exe realfp-lean-args File.lean) File.lean` ([REFERENCE.md](REFERENCE.md)).
- The double-double type `Interval128` is not used by the tactics; the 128-bit tactics use the
  dyadic `Interval128.Dy` path instead.
- `X.width` is a `Float` (an upper bound, rounded up, used by the search heuristics); the exact
  width is `X.widthRat : Option ℚ`.
- CI on GitHub Actions builds the portable RN+err C backend (runners may lack AVX-512);
  the default local x86_64 build is still AVX-512. The slow Examples and the full axiom
  audit run weekly (or manually), not on every push.
- The showcase projects (em8-realfp, four-body-realfp) are private, not publicly available. Both build unchanged against
  v0.1.0 (em8 `main` and `kernel-only`, four-body `main`); they require realfp by a local path
  next to this repository, not by a pinned git revision.
