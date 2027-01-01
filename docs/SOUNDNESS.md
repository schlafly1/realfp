# How realfp stays sound

A theorem proved with realfp's tactics should be exactly as trustworthy as any
other Lean + Mathlib theorem, unless the proof uses the native tier. This page
explains how that is arranged and what each tier trusts.

## Two trust tiers

| tier | how the certificate is checked | what you trust |
|---|---|---|
| **kernel** (default) | Lean's kernel (`decide +kernel` or an equivalent `eagerReduce` term) | Lean's kernel; the theorem depends only on `propext`, `Classical.choice` and `Quot.sound` |
| **native** | `native_decide`, which runs compiled code | additionally the Lean compiler and the compiled code, including realfp's C/native code where the check uses it; GPU grid checks add an explicit GPU axiom |

Use the kernel tier unless you need more speed. Native mode is faster and is
needed for big grids, large-matrix linear algebra and GPU checking. Most tactics
default to kernel checking, and you opt in with `(trust := native)`.
`interval_grid` is an exception: it defaults to the native `c` model, and
`interval_grid (kernel := true)` selects kernel checking for small trees.
`realfp_sdp` can also fall back to native checking; see
[Which features the kernel checks](#which-features-the-kernel-checks).
`#print axioms myTheorem` shows which axioms a theorem depends on.

### Grid trust models and certificate formats

Grid proofs offer more detailed choices within the two tiers. The short names
below are the ones used by the tactics and tools; details and legacy aliases are in
[TRUST_MODELS.md](TRUST_MODELS.md).

| name | tier | what checks the certificate | how to select |
|---|---|---|---|
| `kernel` | **kernel** | Lean kernel on `checkVK` (or plain `interval` certificates); trusts nothing beyond the kernel | `interval_grid (kernel := true)`; plain `interval` |
| `lean` | **native** | pure-Lean grid checker and pure-Lean interval kernels; trusts the Lean compiler and compiled Lean code, no C or GPU | `interval_grid (check := lean)`, requires a pure-Lean build (`IV64_BACKEND=pure`) |
| `iv` | **native** | pure-Lean grid checker with C `Interval64` kernels | `interval_grid (check := iv)` |
| `iv-tape` | **native** | Lean batched walker; natural and centred leaves evaluated in batches by the C flat-tape evaluator | `interval_grid (check := iv-tape)`; `xgrid` checkers |
| `c` | **native** | C grid checker with C `Interval64` kernels | default of `interval_grid`; `interval_grid (check := c)` |
| `iv-gpu` | **native** | Lean batched walker; leaf batches evaluated by a CUDA kernel; adds the axiom `RealFP.Grid.VPure.gpu_tape_batch_trusted` | `interval_grid (check := iv-gpu)`; `xgrid` checkers |
| `gpu` | **native** | CUDA GPU checker; adds the axiom `RealFP.Grid.gpu_check_trusted` | `interval_grid (check := gpu)`, or `(check := auto)` for large certificates when a GPU is usable |

The certificate format is separate from the trust model:

| format | describes | tier |
|---|---|---|
| `grid` | **Core Grid**: formats 4 and 4c (formats 1–3 are simpler single-inequality cases), with disjunctions, monotonicity nodes, parameters and campaigns | **kernel** for small trees with `interval_grid (kernel := true)`; otherwise **native** (`lean`, `iv`, `iv-tape`, `c`, `iv-gpu`, `gpu`) |
| `xgrid` | **Extended Grid**: format 5, adding pair tables, refinements, weighted leaves and explicit cuts | **native** only (`c`, `iv-tape`, `iv-gpu`, and the pure-Lean checkers behind `iv` / `lean`) |

See [CertificateFormats.md](CertificateFormats.md) for the exact layouts.

## The design: spec in Lean, speed in C, checking in the kernel

Every directed-rounding operation (`addDown`, `mulUp`, `sqrtDown`, the
transcendental bounds, …) is a **plain Lean definition**: a computable software
implementation of IEEE 754 binary64 rounding toward −∞ or +∞
(`Interval64/Spec.lean`, built on Lean's `Float.Model`). The C kernels in `c/`
are attached to these definitions with `@[implemented_by]`, so **compiled code**
(`#eval`, the certificate search inside the tactics, `native_decide`) runs the C
version, while the **kernel** only ever sees the Lean definition.

The tactics split each proof in two:

1. **Search (untrusted).** Compiled code, using the fast C kernels, looks for a
   certificate: a bisection tree, derivative signs, a Krawczyk box, a
   quadrature partition, an `LDLᵀ` factor, and so on. A bug here can only make
   the tactic fail; it cannot produce a false theorem.
2. **Check (trusted).** A Boolean checker, proved sound in Lean/Mathlib, is run
   on the certificate. By default the check is `decide +kernel` (or an
   equivalent `eagerReduce` term), so the Lean kernel evaluates it.

To make kernel checking fast, the kernel uses `Nat`-level mirrors of the
operations (`KF` for scalars, `KI` for intervals, `Interval128.Dy` for 128-bit
dyadic intervals). These are **proved equal** to the specification
(`Interval64Proofs/KernelEq.lean`, `KernelFloat.lean`, `KernelInterval.lean`,
and `RealFPMathlib/I128*.lean`), so speed costs nothing in trust.

Small-matrix linear solve, inverse, determinant, and symmetric eigenvalues have
a kernel-checked path (`RealFP.KLin` in `RealFPMathlib/KLinAlg.lean`), and
small Core Grid trees have `interval_grid (kernel := true)`. Other features
have **no** kernel mode: large-matrix `Interval64.Lin` (singular values, least
squares, nonsymmetric eigenvalues, double-double `…128` variants, the matrix
exponential, sparse CSR systems, and their GPU variants) and the native
`interval_grid` / `xgrid` tiers are closed with `native_decide` only. The
[table below](#which-features-the-kernel-checks) lists every feature.

## Which features the kernel checks

"Kernel" means the check is closed by `decide +kernel` (or an `eagerReduce`
term) and the theorem depends only on `propext`, `Classical.choice`,
`Quot.sound`. "Native" means `native_decide`, whose extra trust is listed in
[Native mode](#native-mode-trust--native-opt-in). The middle column is taken from
the code (`RealFPMathlib/Trust.lean`, each tactic's closing step) and from
`#print axioms` on the shipped examples.

| feature | kernel check? | native mode | what a native proof additionally trusts |
|---|---|---|---|
| `realfp`, `interval` (binary64 bounds, signs, `≠`), `#realfp_min`/`#realfp_max` and minimisation | **yes, default** (`KF`/`KI` kernel mirrors, proved equal to the spec) | opt in: `(trust := native)` / `realfp.native` | compiler + the compiled check (¹) |
| `(precision := 128)` versions of the above | **yes, default** (`Interval128.Dy` dyadic mirror) | opt in | compiler + the compiled check (¹) |
| `root_exists`, `root_unique` (Krawczyk, 64 and 128 bit) | **yes, default** | opt in | compiler + the compiled check (¹) |
| `integral_bound` (quadrature, Taylor models) | **yes, default** (`eagerReduce`) | opt in | compiler + the compiled check (¹) |
| `sum_bound`, `eventually_bound` | **yes, default** | opt in | compiler + the compiled check (¹) |
| `pos_def` (exact rational `LDLᵀ` congruence) and the `Interval64.Mat` checks such as `lamMinGt`, `pdCheck` | **yes, default** (`KM` kernel mirror; e.g. `lamMinGt_hilbI3 : … := by decide +kernel`) | opt in | compiler + the compiled check (¹) |
| `realfp_sos` (exact check over `ℚ`) | **yes, default** | opt in: `(native := true)` | compiler (`RealFPSOSNative`, precompiled Lean; no C kernel) |
| `realfp_lp`, `le_of_checkM` (exact LP check over `ℚ`, [LP.md](LP.md)) | **yes, only mode** | not offered in phase 1 | — |
| `realfp_lp` / `realfp_lpf` on `RatLP` goals, `RealFP.LP.F.check` (float duals, Neumaier–Shcherbina bound in `Interval64`, [LP.md](LP.md#phase-2-large-lps-with-floating-point-duals)) | **no**: the check computes on `Float`/`FloatArray` | **required** (`native_decide`); the soundness theorems `le_of_check`, `lt_of_checkLt`, `ge_of_checkGe`, `infeasible_of_checkInf` (with infinite bounds since lp2: the sign condition `colsOk` is part of `check`) use standard axioms only, as do `exists_of_checkFeas`, `unbounded_of_checkUnb`, `not_bdd_of_checkUnb`, `optVal_mem_of_checks` | compiler (`RealFPLPFloat`, precompiled Lean) + the interval C kernels |
| `realfp_sdp` exact checker (`checkQ`, rational `y` + `LDLᵀ` congruence, [SDP.md](SDP.md)) | **yes, default** (falls back to `native_decide` when the kernel cannot unfold the data, e.g. `parse` of a string) | fallback only | — |
| `realfp_sdp` float checker (`checkF`: interval `Z`, `lamMinGt`, [SDP.md](SDP.md)) | **no** (`Float`/`FloatArray`) | **required** (`native_decide`); `le_of_checkF`, `lt_of_checkFLt`, `ge_of_checkFGe`, `not_exists_of_checkFInf` use standard axioms only | compiler (`RealFPSDPFloat`) + the interval C kernels |
| `realfp_lp` float mode on hypothesis goals (`checkLF`, [LP.md](LP.md#phase-2b-float-mode-for-hypothesis-style-goals)) | **no** (as above) | **required** (`native_decide`); `le_of_checkLF`, `lt_of_checkLF`, `false_of_checkLFInf` use standard axioms only | compiler (`RealFPLPFloat`) + the interval C kernels |
| `realfp_lp` point certificates on `RatLP` (lp2: `checkFeas`, `checkFeasGe`/`Gt`, `checkUnb`, `checkUnbBelow`; exact rationals, [LP.md](LP.md#lp2-infinite-bounds-feasibility-unboundedness-enclosures)) | **yes** when the data is a structure literal of moderate size (`decide +kernel`, e.g. `u3_unb`) | used for `parse`d or large data, and always for the enclosure `optVal_mem_of_checks` (it contains a float `check`) | compiler (`RealFPLPFloat`) for the exact rational code; plus the interval C kernels for the enclosure's dual part |
| `realfp_lp` on closed `∃ x : ℝ, …` goals (lp2) | **yes, only mode** (the tactic supplies a rational point, `norm_num` proves the instance) | — | — |
| `RealFP.KLin` (`RealFPMathlib/KLinAlg.lean`): small-matrix interval solve, inverse, determinant, symmetric eigenvalues | **yes, default** (`KI`/`KF` kernel mirrors, `decide +kernel`) | opt in | compiler + the compiled check (¹) |
| `RealFP.KLinInt` (`RealFPMathlib/KLinAlgInt.lean`, `KLinAlgIntExpm.lean`): scaled-integer solve, inverse, determinant, `PosDef`, symmetric & complex eigenvalues, least squares, `NormedSpace.exp`, sparse (`n ≤ 32` dense, `n ≤ 128` sparse) | **yes, default** (scaled-`Int` list kernels, `decide +kernel`) | opt in | compiler + the compiled check (¹) |
| `Interval64.Lin`: large-matrix `linCheck`/`solveCheck`, inverse, `detRho`, `eigCheck`/`eigIsPD`, counting, eigenvectors, singular values, `cond2`, least squares / minimum norm / rank, nonsymmetric (`nsCheck`, Hurwitz, Schur), double-double (`…128`) variants | **no**: the checks compute on `Float`/`FloatArray`, which the kernel cannot reduce (tried: `decide +kernel` on `eigIsPD (ratMat 2 a2)` gets stuck at `Float.toModel`) | **required** (`by native_decide`) | compiler + matrix C kernels (`c/iv64_matrix.{h,c}`) + the pthread drivers (`c/iv64_matrix_mt.h`, `c/iv64_threads.h`) when `n` is large; pure build: the Lean code compiled by the Lean compiler |
| matrix exponential (`expmCheck`, `expmWithin`) | **no** | **required** | as `Interval64.Lin` (`iv64_mul_ii`, row-multithreaded) |
| sparse CSR (`spLinCheck`, `spSolveCheck`, `spSolveWithin`) | **no** | **required** | as `Interval64.Lin` (`iv64_spmv`, `iv64_sp_lower/upper`, `iv64_sp_lin`) |
| ODE enclosures (`odeCheckC` + `ode_cert%`, `odeCheck`; Lohner/Taylor-`p` `lohCheck` + `loh_cert%`, variable steps `lohCheckV` + `loh_certV%`; polynomial fields, high order `lohCheckP` + `loh_certP%`; existence/uniqueness `lohV_exists_unique`, `lohP_exists_unique` with `lipOK`; [ODE.md](ODE.md)) | **yes** for `odeCheckC`, `lohCheck` with a `loh_cert%` certificate, `lohCheckV` with a `loh_certV%` certificate, `lohCheckP` with a `loh_certP%` certificate and `lipOK` (`decide +kernel`; practical for polynomial right-hand sides, tens to a few hundred steps; `sin`/`exp` fields are too slow in the kernel) | `odeCheck` and `lohCheck` with `lohSearch` inside the term (`native_decide`) for long runs and transcendental fields | compiler + the compiled check (¹). `lohSearch`/`lohCheck`/`lohSearchV`/`lohCheckV`/`lohSearchP`/`lohCheckP`/`lipOK` evaluate through `evalKO`, `@[implemented_by evalKFast]`: the hardware `Interval64` operations (C kernels), so `native_decide` here additionally trusts the C kernels; `RealFP.evalKFast_eq` proves `evalKFast = evalK` (bit for bit), so the dispatch itself is not assumed. `odeCheck`/`odeCheckC` use `evalK` only (Nat-level mirror, no C kernels) Double-double steps `lohCheckPD` (+ `lohSearchPD`) and Taylor models `tmCheckP` (+ `tmSearch`) have **no** kernel mode (they compute on `Float`): under `native_decide`, `lohCheckPD` additionally trusts the `Interval128` C kernels `i128_add`, `i128_sub`, `i128_mul`, `i128_div`, `i128_sqrt` (`c/interval128.c`, standing for `Interval128.addSpec` … `sqrtSpec` through `@[iv64_by]`) and the compiled `Float` operations in the Lean parts of `Interval128` (`ofRat` via `Float.ofRatDown`/`ofRatUp`, `ofInterval64`, the conversion back to `Interval64`); `tmCheckP` additionally trusts the `Interval64` C kernels for `+` and `·` on the interval polynomial coefficients. Both also run `evalKO` (above) and the `KF`/`KI` Nat-level code. The soundness theorems (`lohPD_sound`, `tmP_sound` and the `…_exists_unique` forms) are about the Lean specifications and use standard axioms only. Pure build: the same Lean code compiled, no C. Split certificates (`splitCheck`: `lohSplitCheckP`, `lohSplitCheckPD`, `tmSplitCheck`; search `splitSearch`, elaborator `loh_splitP%`) add only exact rational logic (box cuts, `t₀ ≤ tm ≤ t₁`) around the leaf checkers: `lohSplitCheckP` with a `loh_splitP%` certificate is kernel-checkable (`decide +kernel`, e.g. `sq_split_exu`), and under `native_decide` each split checker trusts exactly what its leaf checker trusts (above). Theorems `tmSplit_sound`, `lohSplitP_sound`, `lohSplitPD_sound` and the `…_exists_unique` forms use standard axioms only. Taylor-model domain splits (`tmTreeCheck`, `tmTreeSplitCheck`; search `tmCutSearch`) add exact rational polynomial substitution (`tmCutT`) to `tmCheckP` steps and trust what `tmCheckP` trusts; `tmTree_sound`, `tmTree_exists_unique`, `tmTreeSplit_sound`, `tmTreeSplit_exists_unique` use standard axioms only. Compiled split and cut checks run their two halves in parallel through `parAnd` (`Task.spawn`), which is `&&` by `rfl` (`parAnd_eq`); under `native_decide` this adds trust in the Lean task runtime only. Double-double Taylor models (`tmCheckPD`, `tmTreeCheckD`, `tmTreeSplitCheckD`, `tmSplitCheckD`) and double-double goals (`lohCheckPQ`, `lohSplitCheckPQ`; `Interval128/ODETM128.lean`) have no kernel mode; under `native_decide` they trust what `lohCheckPD` trusts (the `Interval128` C kernels and `Float` conversions, plus `evalKO` and the `Interval64` kernels for the binary64 parts), and the goal comparison is exact rational arithmetic on the double-double endpoints (`gGe`, `gLe`). `tmPD_sound`, `tmTreeD_sound`, `tmTreeSplitD_sound`, `tmSplitD_sound`, `lohPQ_sound`, `lohSplitPQ_sound` and their `…_exists_unique` forms use standard axioms only |
| GPU variants (`…Gpu`: `linCheckGpu`, `eigIsPDGpu`, `countsOKGpu`, `svMinGtGpu`, `nsCheckGpu`, `sigMinGtGpu`, …) | **no** | **required** | when a GPU is used: the CUDA kernels (same source as the C kernels, compiled by NVRTC at run time), NVRTC, the CUDA driver and the GPU; otherwise the multithreaded C kernels (pure build: Lean code). Each `…Gpu` check is proved equal to its CPU check (`…Gpu_eq`), so the statement is the same |
| `interval_grid` (`RealFPGrid`, opt in) | only with `(kernel := true)`, for small Core Grid trees | **default**; the only mode for everything else | compiler + the C checker `RealFPMathlib/c/grid_tape.c` + scalar C kernels. The GPU search tool `realfp-grid` is never trusted ([GPU.md](GPU.md#trust-what-a-proof-depends-on)) |

The grid trust models are mapped to the two tiers in
[Grid trust models and certificate formats](#grid-trust-models-and-certificate-formats) and explained in detail in [TRUST_MODELS.md](TRUST_MODELS.md).
For `xgrid`, the `iv-tape` soundness theorems (`proveWPureTape_valid`, `proveXPureTape`,
`proveCampaignXTape`) use only the standard axioms (plus `native_decide` when run), and the
`iv-gpu` ones (`proveWPureGpu_valid`, `proveXPureGpu`, `proveCampaignXGpu`) add only the shared
axiom `RealFP.Grid.VPure.gpu_tape_batch_trusted`
([TRUST_MODELS.md](TRUST_MODELS.md#xgrid-batched-walkers-for-iv-tape-and-iv-gpu)).

(¹) What runs under `native_decide` depends on the tactic. `interval` / `realfp`
and `pos_def` run the compiled `Nat`-level kernel mirror (Lean code only, no C).
`sum_bound`, `integral_bound` and the other native checks on `Interval64` /
`Interval128` values run the binary64 / double-double kernels: the C kernels in a
C build, the pure-Lean kernels in the pure build.

In every row the Boolean checker itself is a Lean definition proved sound over
`ℝ` with standard axioms only; the rows differ only in how `check = true` is
established.

## Kernel mode (the default for the tactics)

`realfp`, `interval`, `root_exists`, `root_unique`, `integral_bound`,
`sum_bound`, `eventually_bound`, `pos_def`, `realfp_sos`, `realfp_lp` and the optimisation
tactics default to kernel checking. The resulting theorem depends only on
Lean's three standard axioms:

```
propext, Classical.choice, Quot.sound
```

**What you trust:** the Lean kernel (including its GMP-accelerated `Nat`
arithmetic, which every Lean user already trusts), and that Mathlib's
definitions (`Real.exp`, `∫`, `Matrix.PosDef`, …) mean what you think they
mean. You do **not** trust the C code, the C compiler, the Lean compiler, the
CPU's floating-point unit, or realfp's search code.

## Native mode (`trust := native`, opt in)

`realfp (trust := native)` (or `set_option realfp.native true`) closes the
same Boolean check with `native_decide` instead. The check then runs as compiled
code, which can be much faster on large certificates. `#print axioms` shows the
extra axiom that `native_decide` generates (`…._native.native_decide.ax_…` in
Lean 4.37.1). The proof then additionally trusts:

- **The Lean compiler** and the **C compiler** (gcc, with
  `-frounding-math -ffp-contract=off -fno-math-errno`) that build the checker.
- **`@[implemented_by]` correctness:** that each C kernel returns exactly
  what its Lean specification returns. Lean does not check this. realfp
  tests it (below), but it is not proved.
- **The C runtime's environment:** correctly rounded hardware `+ − × ÷ √` and
  `fma`; for the portable backend, round-to-nearest as the thread's default mode
  and no flush-to-zero (the Linux defaults; Lean never changes them).
- **CORE-MATH** (`c/coremath/`, unmodified upstream code): that its functions
  are correctly rounded in the current rounding mode. realfp's transcendental
  bounds run them with the rounding mode set toward −∞ or +∞
  (`c/iv64_transc.c`).
- **The multithreaded drivers** (`c/iv64_matrix_mt.h`, `c/iv64_threads.h`,
  POSIX threads): for large matrices the trusted matrix kernels run the same
  row-range code on several threads. The trust is that the drivers split the
  rows correctly and join all threads before the result is read, and that the
  thread library works. Native Windows, the pure build and `-DIV64_NO_THREADS`
  have no threads.
- **The GPU path, when it is used** (`c/iv64_gpu.c`, `c/iv64_gpu_kernels.cuh`;
  `…Gpu` functions only): the CUDA kernels, NVRTC (which compiles them at run
  time), the CUDA driver and the GPU hardware. Their results are tested to be
  bit-identical to the C kernels. Without a usable GPU, or with
  `REALFP_NO_GPU=1`, the `…Gpu` functions run the multithreaded C kernels and
  nothing GPU-related is trusted.
- **In the pure-Lean build** (`IV64_BACKEND=pure`, the default on native
  Windows): there is no C code. `native_decide` then trusts the Lean compiler
  and the pure-Lean kernels (`Interval64/Pure.lean`, attached with
  `@[iv64_by]`): the scalar `+ − × ÷ √` use error-free transformations and are
  **tested**, not proved, against the specification; vector and matrix kernels
  run the Lean specification itself ([PURE_LEAN.md](PURE_LEAN.md)).
- **The grid checkers, when a proof uses `checkGridWT` / `checkGridXT`** (`interval_grid`, `xgrid` certificates):
  `c/grid_w.c`, `c/grid_x.c`, `c/grid_tape.c`, which must return what the Lean specifications
  `checkGridW` / `checkGridX` return (not proved; see "Grid checkers" below).
- That the shared library Lake loads is the one built from these sources.

For the tactics, native mode is an opt-in for very large certificates (for
example the four-body showcase); every tactic default is kernel-checked. For large-matrix `Interval64.Lin`, the matrix exponential, sparse systems, the
GPU variants, and the native `interval_grid` / `xgrid` tiers, native mode is
the only mode (small-matrix `RealFP.KLin` and `interval_grid (kernel := true)`
are kernel-checked; see the table above). The core
library's own theorems (the soundness proofs) are all kernel-checked.

## Grid checkers (`RealFP.Grid`, Extended Grid `xgrid`)

The grid checkers are the largest piece of hand-written C that a proof can trust. `checkGridWT` and
`checkGridXT` are `@[implemented_by]` the `@[extern "rfg_check_w"]` / `@[extern "rfg_check_x"]` checkers
(`c/grid_w.c`, `c/grid_x.c`, `c/grid_tape.c`), run on prebuilt tape data. The theorems are about the pure Lean
specifications `checkGridW` / `checkGridX` (`checkGridWT_eq`, `checkGridXT_eq` are `rfl`); the kernel only
sees the `native_decide` axiom "this evaluated to `true`". So a `native_decide` proof through these
checkers trusts the Lean compiler **and** that the C code returns what the specification returns (not proved;
tested by comparing C and specification on smaller problems, `RealFPGridXTests`). The soundness theorem
(a passing check implies the mathematical statement) is kernel-checked for the specification.

* The pure backend (`IV64_BACKEND=pure`) skips this C checker rather than replacing it: grid checks are
  unavailable there.
* Running the specification instead is not practical. Measured in the C-kernel build: on a 300-digit prefix
  of the `xgrid` (extended, wleaf) certificate of the N=6 application, used as an example, C took 155 ms and the specification had not finished after 9 minutes; one
  campaign leaf took about 0.6 s in C and about 129 s in the specification. The full wleaf certificate takes
  about 29 min in C. The specification recomputes derivative, Hessian and side-condition tapes at every leaf.
  Numbers and details: [PURE_LEAN.md](PURE_LEAN.md), "Grid checkers: not covered by the pure backend".
* Possible future work, as of 2026-12-14 not started: a Lean port of the tape-running checker for pure builds, or an
  independent second checker of the certificates. Later, on 2026-12-15, a pure-Lean W checker
  `checkGridWPureF` was added, with a proved tape validator; its soundness theorem `proveWPure_valid` has no
  `sorry` and uses only the standard three axioms. It is opt-in: the `native_decide` checks through
  `checkGridWT` / `checkGridXT` still run the C code. See [PURE_LEAN.md](PURE_LEAN.md), "Tape validator".

## The axiom audit

Every build checks axioms mechanically:

- **Mathlib layer.** `RealFPMathlib/AxiomAudit.lean` is part of the default
  `lake build`. It walks **every** `RealFP.*` theorem and fails the build if one
  depends on anything other than `propext`, `Classical.choice` and
  `Quot.sound`. `sorryAx` is never allowed. Only theorems under `RealFP.Demo.*`, `RealFP.Examples.*`,
  `RealFP.NativeSoundnessTest.*`, and the two explicit native-mode tests
  `RealFP.SOSSolveTests.pure_gram_pd` and `RealFP.ComplexTacticTests.native_exp`
  may also use `native_decide`, and the report counts them. `RealFPMathlib/AxiomAuditCore.lean` is the same check without the slow
  example files; CI runs it on every push.
- **Core library.** `scripts/check_axioms.sh` runs every `#print axioms` in
  `Interval64Axioms.lean`, checks the count, and fails on `sorryAx` or any
  non-standard axiom other than generated `native_decide` axioms. In the core,
  only the two demo theorems in `Interval64/NativeDecide.lean` use
  `native_decide`; everything else, including the kernel-mirror equalities,
  uses the standard axioms only.

To check a theorem of your own, use `#print axioms myTheorem`.

## Testing what is not proved

The C runtime is a trust assumption only in native mode, but it is tested
heavily because the search depends on it for completeness and because native
mode depends on it for soundness:

- `lake exe interval64_tests` and `lake exe interval128_tests` compare the C
  kernels with the Lean specification **bit for bit** on random, special
  (signed zeros, subnormals, overflow, NaN, infinities) and hard cases, and
  check enclosures against exact rationals.
- `tests/test_rnerr.c` compares the portable backend with AVX-512 and with an
  `fesetround` reference; `scripts/test_arm64_qemu.sh` runs it for aarch64
  under qemu.
- `tests/test_transc.c` and `tests/test_func.c` check the transcendental bounds
  against high-precision mpmath oracles (`tests/*_oracle.txt`, generated by
  `scripts/gen_*_oracle.py`).
- `tests/mtlin` compares every multithreaded driver with the single-thread
  kernel bit for bit; `tests/gpulin/gpucount_test` compares the GPU entry
  points (or, without a GPU, their CPU fallback) with the CPU kernels;
  `tests/gpulin/gpulin_bench test` compares the GPU linear-solve kernels (needs
  a GPU).
- `scripts/run_native_tests.sh` runs all of the standalone C tests above for
  one backend (`BACKEND=avx512` or `portable`); CI runs it.
- `RealFPMathlib/Tests/KernelNativeAgree.lean` is a regression test that the
  kernel and compiled evaluations of a checker agree, and that a bound just past
  the true enclosure is rejected in both modes.

## Continuous integration

GitHub Actions (`.github/workflows/ci.yml`) runs on every push and pull request
to `main`, on x86_64 and aarch64 runners: it builds the core library and proofs,
runs both test executables, runs `scripts/check_axioms.sh`, builds
`RealFPMathlib.AxiomAuditCore` (which elaborates the whole library, Demo and
Tests), runs the standalone C tests (`scripts/run_native_tests.sh`), the grid and
SOS tool smoke tests, and checks that every tutorial snippet compiles.
`.github/workflows/examples.yml` builds all examples and the full axiom audit
weekly and on demand. GitHub's runners may lack AVX-512, so the main jobs build
the portable backend. The AVX-512 backend has its own job: it runs the
standalone C tests with `BACKEND=avx512`, natively when the runner's CPU has
AVX-512 and otherwise under Intel SDE (an instruction-set emulator). The
multithreaded-driver test (`tests/mtlin`) is a separate step there: required on
real AVX-512 hardware, informational under SDE (it stalled under SDE on GitHub's
4-vCPU runner, so a failure there does not fail the job; the portable backend runs
the same test natively on both architectures). Only when
the runner has AVX-512 natively does that job also run `interval64_tests` and
`interval128_tests` with the AVX-512 backend (building the library runs C kernels
at elaboration time, so it is not done under the emulator). A further job runs
everything natively on a self-hosted runner labelled `avx512`; it is skipped
unless the repository variable `AVX512_RUNNER` is `true`.

## What realfp does not protect against

- A theorem statement that does not say what you meant. Read the statement.
- Bugs in the Lean kernel or in Mathlib's definitions (shared by all Lean
  users).
- In native mode only: the items listed under *Native mode* above.

If you find a theorem that realfp proves but that is false, please report it
privately as a soundness bug; see [SECURITY.md](../SECURITY.md).
