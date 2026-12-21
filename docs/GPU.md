# GPU-assisted many-box proofs (`RealFP.Grid`, `interval_grid`, `realfp-grid`)

**Opt-in.** Nothing here is part of realfp's default `lake build`, and users without a GPU
or CUDA are unaffected. The Lean side builds on any machine. The search tool (`grid/`)
builds with or without CUDA; without CUDA it runs on all CPU cores.

**Flyspeck users:** start with [Flyspeck.md](Flyspeck.md): fast mode
(`set_option realfp.grid.fast true`), batch mode, the trust report and rerunning at a higher trust
level. This page is the reference.

Contents: [What it is](#what-it-is) · [When to use it](#when-to-use-it) ·
[Trust](#trust-what-a-proof-depends-on) · [Install](#install) (including
[CUDA on Windows 11 + WSL](#installing-and-testing-cuda-on-windows-11-wsl)) ·
[Workflow](#workflow) · [Showcases and timings](#showcases-and-timings) ·
[Limitations](#limitations)

## What it is

Some inequalities are true but tight on large parts of the box, so they need millions or
billions of small boxes. Interval arithmetic proves the claim on each box, and no
cleverness, such as derivatives, brings the count down much. Typical cases:

* the minimum is attained, or nearly attained, on curves or surfaces;
* there are several variables;
* the margin is small.

The same few operations run on every box, which is the kind of work a GPU is good at.

`RealFP.Grid` splits the work into a **search** and a **check**:

1. **Search (untrusted).** `realfp-grid`, a standalone program (CUDA fp32/fp64, or
   multithreaded CPU), bisects the box and writes a *certificate*: one bit per node of the
   bisection tree, 1 = split, 0 = leaf.
2. **Check (trusted).** In Lean, a C checker (`RealFPMathlib/c/grid_tape.c`, multithreaded)
   walks the same tree. It recomputes every box and its binary64 outward-rounded enclosure
   itself, and confirms each leaf. It runs under one `native_decide`.

   A soundness theorem (`RealFP.Grid.prove_le`/`prove_ge`, in `RealFPGrid/Sound.lean`) turns
   a `true` result into `∀ x ∈ box, f x ≤ c` over `ℝ`. A wrong or forged certificate can only
   make the check return `false`. The exact certificate formats (bit layout, problem file,
   header, cache key) are specified in [CertificateFormats.md](CertificateFormats.md).

Three Lean libraries, all outside the default build:

| library | contents |
|---|---|
| `RealFPGridNative` | expression compiler, tape builder (with common-subexpression elimination), the checker's Lean spec and its `@[extern]` C implementation, built-in search; Mathlib-free, precompiled |
| `RealFPGrid` | soundness over `ℝ` and the `interval_grid` tactic, `#grid_export` |
| `RealFPGridExamples` | quick-start theorems and the checker's C-versus-spec tests |

A fourth library, `RealFPGridShowcase`, holds the big showcases. Only `grid/showcase.sh`
builds it, because its proofs are generated (see [Showcases](#showcases-and-timings)).

## When to use it

For small-margin bounds (extremum inside the box, equality on a manifold) try
`(taylor := true)` first: [TAYLOR.md](TAYLOR.md).


Start with realfp's `interval` / `realfp`. Switch to `interval_grid` when all of the
following hold:

| question | `interval` / `realfp` | `interval_grid` |
|---|---|---|
| **Operations** | everything realfp supports, including registered extension functions | `+ − * /`, negation, `√`, powers, and realfp's built-in elementary functions (`exp`, `log`, `sin`, `cos`, `atan`, …; see [Elementary functions](#elementary-functions)) |
| **Trust** | `kernel` (default, standard axioms only) or `native` | always `native_decide` (+ the C checker) |
| **Boxes needed** | up to about 10⁴ to 10⁵. It ran at 20–60 boxes/s on the 6–8-variable showcases, faster in low dimension; each box also tries derivative tests, which often cut the count by orders of magnitude | 10⁵ to 10¹⁰ plain bisection boxes |
| **Dimension** | 1–3 comfortably; more if the margin is wide | 2–32 variables (GPU check: 16); it pays off most in 4–8 dimensions |
| **Margin** | comfortable or moderate | tight: the count grows like δ^-k as the margin δ shrinks |

Rules of thumb:

* **Try `interval` first.** If it fails within its default budget, run
  `interval_grid (explore := true)`. It reports how close the bound is (an enclosure of the
  minimum or maximum, and a point where it is attained). If the margin is small and the
  dimension is 4 or more, `interval_grid` is likely the right tool.
* **Low dimension, wide margin:** use `interval`. A few hundred boxes suffice, and `interval`
  can stay kernel-only.
* **Elementary functions:** both handle them. Functions registered through realfp's
  extension registry (`ext`) are `interval`-only.
* **Kernel-only proofs:** these cannot use `interval_grid`. The kernel checks about 15
  boxes per second, so a GPU certificate with millions of leaves is out of reach. For the
  kernel, use `interval`'s derivative certificates. The GPU can still help you explore.
* **The tool is optional.** Without `realfp-grid`, `interval_grid` uses its built-in
  single-threaded search. It managed about 1.6·10⁵ boxes/s on the x86 dev box (Nesbitt:
  282,013 boxes in 1.75 s), which is fine up to about 10⁷ boxes. With the tool on all CPU cores
  you get 10⁸–10¹⁰ boxes. A GPU makes the search another 5–12× faster (measured below).

## Trust: what a proof depends on

`#print axioms` on an `interval_grid` theorem shows `propext`, `Classical.choice`,
`Quot.sound`, and one `…native_decide.ax_…` axiom per check. No `sorry`.

* **The GPU is never trusted by default.** Nor is the CPU search, the certificate file, or the
  generated Lean files for big certificates. They are all hints. Everything is re-verified
  by the checker or by Lean. (The opt-in `(check := gpu)` below is the exception, and so is fast
  mode's `(check := auto)` on certificates of at least 2·10⁶ hex digits when a GPU is present
  ([Flyspeck.md](Flyspeck.md#3-fast-mode)); both are visible in `#print axioms` and in
  `#grid_trust_report`.)
* **Trusted under `native_decide`:**
  * the Lean compiler;
  * the C checker `c/grid_tape.c` (about 390 lines), which `@[implemented_by]` links to its
    Lean specification `checkGridSpec` without a proof;
  * realfp's existing binary64 interval kernels, which the checker calls.

  The checker is tested against the spec in `RealFPGridExamples/CheckerTests.lean`: mutation
  tests, plus 3000 random expressions, on x86-64 (AVX-512 backend) and aarch64 (RN + error
  term backend).
* **Not affected:** realfp's core, its default build, and the trust of every other realfp
  proof are unchanged. A file that does not import `RealFPGrid` cannot depend on the checker.

### The linear-algebra GPU path is different

realfp also has an opt-in GPU path for the verified linear solver and eigenvalue checks
(`linCheckGpu`, `eigIsPDGpu`, `eigIsPD128Gpu`, …; [LINALG.md](LINALG.md#gpu-opt-in)). It does not
use `realfp-grid`. Its CUDA kernels compute the *trusted* interval matrix products, bit-identical
to the C kernels, and are attached to the Lean specifications with `@[implemented_by]`, so a
`native_decide` proof that runs them trusts the GPU kernel, NVRTC and the CUDA driver (as the CPU
path trusts the C kernel). Set `REALFP_NO_GPU=1`, or use the CPU names, to keep the GPU out of a
proof; the CPU check then gives the same answer.

### Opt-in GPU certificate check: `(check := gpu)` (`grid`)

For very large `grid` (Core Grid) certificates the CPU check dominates (Flyspeck 8293089898: 89.5M leaves,
6 minutes on 8 x86 cores, 2 minutes on 20 Arm cores). `interval_grid … (check := gpu)` checks the certificate on the GPU instead:
the C checker walks the certificate as usual, but sends the natural and centred leaves of every
disjunct whose expression uses only `+ − × ÷ neg pow sqrt abs inv atan acos` to a CUDA kernel in
batches (other disjuncts, e.g. those with `matan`, second-order leaves and monotonicity nodes stay on the CPU). A single
inequality with `(check := gpu)` is proved as a one-disjunct `grid` goal.

**The widest split rule** (`(split := widest)`, `docs/CertificateFormats.md` §2.6a) is checked on the GPU
too: with `(check := gpu)`, and with `(check := auto)` / fast mode when the certificate is big.
The split variable of each node is chosen on the host by the same `split_var` (`sr = 1`, the
widest variable) as in the CPU checker; the kernel only evaluates leaves, so it is unchanged. The
proof is `RealFP.Grid.proveVGpuR as bs d sr hex` (rotation rule: `proveVGpu`, unchanged).
Measured 2026-12-09 on cyber1 (Windows 11 + WSL, RTX 5090, 32 threads; Lean 4.36.0, `lake lean`)
on `OXLZLEZ_6346351218_4_45` with the widest rule (827,774 hex digits, 827,720 centred leaves,
1.7M boxes): the tactic's check took 3.2 s on the CPU and 0.8 s on the GPU (1.6 s on the first
run, including the NVRTC compile; all 827,720 leaves on the GPU in 32–33 batches, 0 redone on the
CPU). The 8-core box without a GPU: 8.9 s. Four corrupted copies (one hex digit changed at 25%,
50%, 75% and 99.9% of the certificate, sha256 trailer recomputed) were rejected by both checkers
with the same `native_decide` error. `RFG_GPU_VERIFY=1` on `GpuCheckerTests.lean` (`grid`, rotation and widest
rules, with mutants): 0 mismatches.

**Trust model.** This mode *does* trust the GPU, and says so:

* **Which axiom shows it.** The proof is `RealFP.Grid.proveVGpu` (widest rule: `proveVGpuR`),
  which uses the axiom **`RealFP.Grid.gpu_check_trusted`**
  (`RealFPMathlib/RealFPGridNative/Gpu.lean`): for the split rule `sr` (0 the rotation, 1 the
  widest variable; `gpuCheckV` returns `false` for `sr > 1`),
  `gpuCheckV as d l0 hex act env sr = true → checkGridVSpec as d l0 hex act env sr = true`. Every theorem
  proved with `(check := gpu)` lists it in `#print axioms` (next to the `native_decide` axiom that
  records running `gpuCheckV`). Theorems proved without the option never use it: the axiom audit
  shows it only on the opt-in examples.
* **What is trusted** (in addition to everything the CPU check trusts):
  * the CUDA kernel `RealFPMathlib/c/grid_gpu_kernel.cu`: a port of the C checker's leaf code
    (`eval_reg`, `leaf_nat_val`, `leaf_cen_val`, `goal_ok`) with each directed operation written as
    the CUDA intrinsic of the same IEEE rounding (`__dadd_rd` for `addDown`, …), and CORE-MATH's
    `cr_atan` / `cr_acos` ported operation by operation with every operation in the directed mode
    (exactly what the CPU computes when it runs them under `fesetround`); tables pasted from
    `c/coremath/` by `c/gen_gpu_kernel.py`;
  * the host code `RealFPMathlib/c/grid_gpu.c` (dlopen of libcuda / libnvrtc, uploads, launch) and
    the batching in `c/grid_tape.c` (`gb_push`, `gb_flush`);
  * NVRTC (run with `-fmad=false -ftz=false -prec-div=true -prec-sqrt=true`, no fast math), the
    CUDA driver and the GPU hardware (closed source, like the CPU's microcode).
* **Why the axiom is consistent.** `gpuCheckTapeV` is an `opaque` external function: the kernel
  knows nothing about its value, so no proof can unfold it. Interpreting it as any function
  returning `false` makes the axiom vacuous; it says something exactly when the GPU really returns
  `true`, and it is *true* when the GPU computes what the C code computes.
* **Another GPU tier.** `(check := iv-gpu)` also runs the CUDA kernel, but only to evaluate batches
  of natural and centred leaves for Lean's proved batched walker `walkVFBatch`, which keeps decoding,
  splitting and monotonicity in Lean. It trusts the GPU stack through the separate axiom
  `RealFP.Grid.VPure.gpu_tape_batch_trusted`, which `#grid_trust_report` also counts as GPU; unlike
  `(check := gpu)`, it fails with an error when no CUDA GPU is usable. See
  [TRUST_MODELS.md](TRUST_MODELS.md#iv-gpu).
  `iv-gpu` also checks Extended Grid (`xgrid`, format 5W / 5X) certificates, with Lean's batched
  walkers `walkWFBatch` / `leavesOKBatch` (`RealFPGridX/WPureBatch.lean`,
  `RealFPGridX/XPureBatch.lean`) and the campaign drivers `XP.ND.Gpu.ndRange` /
  `XP.ND.Gpu.ndLeafRange` (`RealFPGridND/CheckBatch.lean`), which batch leaves across trees and
  roots (at most 65 536 per batch). The kernel (`c/grid_gpu_kernel.cu`) supports `sin` / `cos`
  with 4-ULP outward widening; GPU leaves from the first rejected leaf on are re-evaluated by the
  CPU flat-tape evaluator, so a leaf that the GPU `sin` / `cos` rejects but the CPU accepts still
  passes. The kernel handles up to 32 variables, the limit of the checkers (`gridMaxD`); leaves of
  atoms with opcodes the kernel lacks run on the CPU flat-tape evaluator, but a usable CUDA GPU is
  still required (without one the check returns `false`). The legacy `gpu` tier keeps its own
  limit of 16 variables. `xgrid` `iv-gpu` uses the same axiom
  `RealFP.Grid.VPure.gpu_tape_batch_trusted`. See
  [TRUST_MODELS.md](TRUST_MODELS.md#xgrid-batched-walkers-for-iv-tape-and-iv-gpu).
* **How to recheck on the CPU.** Remove `(check := gpu)` and rebuild, or, without edits, elaborate
  the file with `REALFP_GRID_CHECK=c` (legacy spelling `cpu`; `scripts/grid_recheck_cpu.sh`; for the built `.olean`
  files the `leanOptions` entry `weak.realfp.grid.check = "c"`): the same certificate (from
  `(cert := …)` or the cache) is then checked by the CPU checker under `native_decide` alone, and
  the axiom disappears from `#print axioms`. `#grid_trust_report` / `scripts/grid_trust_report.sh`
  list the theorems of a file or project that use the axiom
  ([Flyspeck.md](Flyspeck.md#6-raising-the-trust-level-afterwards)). Without a usable GPU (no driver, no NVRTC, `RFG_NO_GPU=1` or `REALFP_NO_GPU=1`)
  `(check := gpu)` still works but runs the CPU checker inside `gpuCheckV` (one note on stderr);
  the theorem then still shows the axiom, because the proof term is the same.
* **Self-check.** `RFG_GPU_VERIFY=1` evaluates every GPU batch on the CPU too and compares the
  enclosures bit for bit (and fails the check on any difference); `RFG_PROFILE=1` prints the leaf
  counts and GPU time. The kernel's `atan`, `acos`, directed `+ − × ÷ sqrt fma` and `midF` are also
  compared with the CPU on 4·10⁶ inputs each (including CORE-MATH's hard cases), with no difference.
* **Parallel builds and GPU memory.** Both GPU tiers (`(check := gpu)` and `(check := iv-gpu)`)
  use the CUDA host code `c/grid_gpu.c`. When many Lean processes run GPU checks at once (for
  example a parallel `lake build`), each process that creates a CUDA context uses GPU memory for
  it, and on machines with unified CPU/GPU memory too many simultaneous contexts can fail with
  `CUDA context creation failed` (kernel log: out of memory). `RFG_GPU_SLOTS` (default 4; `0` or a
  negative value disables the cap; values above 256 count as 256) limits how many processes may
  hold a live CUDA context at the same time. A process takes one of the slots before it creates
  its context, waiting (polling every 15 ms, trying the slots in an order that starts at its
  process id) while all slots are held. The slots are lock files
  `realfp-gpu-slot-<uid>-<k>.lock` locked with `flock` in `RFG_GPU_LOCK_DIR`, or `$TMPDIR`, or
  `/tmp` (mode 0600); the operating system releases a slot if its holder exits or is killed.
  At the end of a GPU check (`rfg_gpu_check_v`) or leaf batch (`rfg_iv_tape_batch_gpu`), the
  process frees its GPU buffers, releases the CUDA context and then its slot, so a Lean process
  that goes on compiling holds neither GPU memory nor a slot. `RFG_GPU_KEEP_CTX=1` keeps the
  context, the cached GPU job and the slot until the process exits (the old behaviour, faster
  when one process runs many GPU checks in a row). If a CUDA context creation or device
  allocation fails with out-of-memory (CUDA error 2), it is retried `RFG_GPU_OOM_RETRIES` times
  (default 6; `0` disables retries) after about 100, 200, 400, 800, 1600, then 2000 ms, plus a
  small per-process jitter; if it still fails, the message on stderr gives the CUDA error code
  and the slot count. `RFG_GPU_VERBOSE=1` logs each retry.

Measured on gx10-2ea8 (NVIDIA GB10, 20 Arm cores; CUDA 13), the whole C check (`rfg_check_v` vs
`rfg_gpu_check_v`, called on the same certificate objects; the Lean overhead is under 2 s):

| Problem (leaves) | decode | CPU, before | CPU, after | GPU | GPU vs CPU after |
|---|---|---|---|---|---|
| 8293089898 (89.5M, d = 6, atan + acos) | 0.45 s | 271.6 s | 120.0 s | **21.4 s** (191 batches) | 5.6× |
| 7175074394 (137718, d = 4) | 0.001 s | 0.39 s | 0.10 s | 0.26 s | 0.4× |
| 6789182745, order 1 (16498) | < 0.001 s | 0.015 s | 0.010 s | 0.24 s | 0.04× |
| 6789182745, order 0 (2.67M) | 0.011 s | 0.73 s | 0.74 s | 0.34 s | 2.2× |

"Before" is the checker before the task-depth and pruning changes (`RFG_FIXEDCUT=1 RFG_NOPRUNE=1`
reproduce it); "decode" is the single-threaded bit walk, the rest is leaf evaluation. A GPU run
pays about 0.2 s once per process (driver start, NVRTC compile of the kernel), so it only pays
off for large certificates. For comparison, the Lean check on the 8-core x86 box (AVX-512, no
GPU): 8293089898 747.6 s before, 359–366 s after (decode 1.5 s); 7175074394 0.73 s → 0.25 s;
6789182745 order 1 62 ms → 25 ms, order 0 about 1.1 s either way (natural leaves only, so the
pruning does not apply). The GPU result agreed with the CPU on every certificate, and
`RFG_GPU_VERIFY=1` found no bit difference on any of the 92.3M leaves; corrupted certificates
(flipped digits, truncation, a tightened bound) were rejected by both.

End to end from Lean on gx10-2ea8 (Lean 4.36.0 aarch64, Mathlib cache, `lake lean` on a file with the
theorem; "check" is the time the tactic reports for the `native_decide` step, CPU = 20 Arm cores;
`RFG_PROFILE=1` shows `rfg_gpu_check_v: … leaves on the GPU in n batches … 0 redone on the CPU`, and
`#print axioms` of every `(check := gpu)` theorem lists `RealFP.Grid.gpu_check_trusted`):

| Certificate | Lean check, CPU | Lean check, GPU |
|---|---|---|
| 8293089898 (89.5M leaves) | 136.5 s | **22.9 s** (34.6 s on the first run, cold certificate in the page cache) |
| 7175074394 (138k) | 0.11 s | 0.91 s (includes the one-off NVRTC compile) |
| 6789182745, order 0 (2.67M) | 0.85 s | 0.47 s |
| 6789182745, order 1 (16.5k; second check of the file) | 1.38 s | 1.04 s |

Small certificates are dominated by Lean-side set-up and the GPU start-up, not by the leaves. A
corrupted certificate (one flipped hex digit, 7175074394 and 8293089898) is rejected in Lean with
the same `native_decide evaluated that the proposition … is false` error on the CPU and on the GPU.

#### The GPU check as a second replay of a campaign

A campaign's Lean proof (`proveCampaign` / `proveCampaignR`, `docs/Campaign.md`) checks every
closed leaf with `leafOK` / `leafOKR`, which calls the **CPU** C checker `checkGridV` (`native_decide`);
the chain of the passes is replayed by the kernel (`rfl`). Nothing in that proof uses the GPU.
There are three ways to re-examine a finished campaign, and they differ in what they trust:

| Replay | What runs | Trusted for a theorem |
|---|---|---|
| Lean build of the generated modules (`campaign_lean.py`) | Lean kernel (chain, `rfl`) + CPU C checker (`native_decide`) | Lean's standard axioms, the compiler, the C checker |
| `realfp-grid campaign check DIR --replay` (tool) | the tool's own CPU arithmetic (`grid/src`), re-running every leaf and monotonicity test | nothing (no Lean statement); an independent C++ implementation |
| GPU check of the job sub-certificates | the CUDA kernel on the natural and centred leaves, the CPU for the rest | GPU hardware, NVRTC, driver, host glue (the axiom `gpu_check_trusted`, with the split rule `sr`) |

* **The GPU check is a second implementation of the leaf arithmetic**, written in CUDA with
  directed-rounding intrinsics, compiled by NVRTC and run on other hardware. So agreement with
  the CPU checker is evidence against a bug in either implementation, and it is quick on large
  certificates (see the table above). It is **not** an independent proof: inside Lean it is
  only connected to the specification by the axiom `gpu_check_trusted`, and a theorem that used it
  would list that axiom. It is best seen as a fast cross-check, next to the tool's CPU replay.
* **Not built.** There is no command that runs the GPU check over the job sub-certificates of a
  campaign. A cheap version would, for each job `(l0, hex)` of the generated group files, call the
  GPU checker `gpuCheckV as d l0 hex none env sr` from a small Lean `#eval`, or add a
  `--gpu` option to `realfp-grid verify` for chunk files; either compares accept/reject with the
  CPU. It would need the GPU runtime (`rfg_gpu_check_v`), so it is left as an option.

## Elementary functions

`interval_grid` and `#grid_export` accept `Real.exp`, `Real.log`, `Real.sin`, `Real.cos`,
`Real.arctan`, and also `Real.sinh`, `Real.cosh`, `Real.tanh`, `Real.tan`, `Real.arcsin`,
`Real.arccos`, `Real.logb 2`, `Real.logb 10`, `|·|`, `x⁻¹`, `Real.pi`, `atan2` (`Complex.arg`) and
Flyspeck's `matan` (`RealFP.matan`, tape `fn 13`, see docs/Flyspeck.md):
the expressions realfp's `interval` reifies, except registered extension functions. Examples:
`RealFPGridExamples/Elementary.lean`.

```lean
theorem sin_add_le (x y : ℝ) (hx : -3 ≤ x) (hx' : x ≤ 3) (hy : -3 ≤ y) (hy' : y ≤ 3) :
    Real.sin x * Real.cos y + Real.cos x * Real.sin y ≤ 1 + 1 / 64 := by
  interval_grid (cert := "certs/sin_add_le.cert")
```

**Soundness.** Nothing new is proved or assumed about the functions. The checker's
specification `checkGridSpec` evaluates every node with realfp's own interval functions
(`evalI`: `Interval64.exp`, `KF.logI`, `Interval64.sin`, …), whose enclosure theorems over `ℝ`
are realfp's existing ones (CORE-MATH kernels with directed rounding, verified range
reduction for `sin` / `cos` / `tan` with exact rational multiples of π); `RealFPGrid.Sound` lifts
them to the certificate unchanged. Only the C implementation of the checker is new trusted code:

| function | C checker (`c/grid_tape.c`) |
|---|---|
| `exp`, `atan` | `[down lo, up hi]` with realfp's `iv64_dir_*` kernels, as `Interval64.exp` / `atan` |
| `log` | as `KF.logI` (the whole line unless `lo > 0`) and `Interval64.log`, same kernels |
| `sin`, `cos` | a fast double-precision test that no critical point lies in the box, decided only with a margin (2⁻²⁰ of a period, `|x| ≤ 2²⁰`) larger than its rounding error; otherwise it calls the compiled Lean `Interval64.sin` / `cos` |
| the others, `atan2`, `matan` | calls realfp's compiled interval functions (`Tape.unaryFns`) from C |

The C-versus-spec tests (`RealFPGridExamples/CheckerTests.lean`) compare the two bit for bit on
3000 random expressions with every function, 20000 intervals near multiples of π/2 (up to
2·10⁶, beyond the fast test's range) and special intervals (zeros, infinities, NaN, huge), and
a threaded mutation test.

**Search tool.** The CPU and GPU engines do not reproduce the checker's functions bit for bit:
they call the libm / CUDA function (round to nearest) and widen the result by 4 ulp (binary64)
or 6 ulp (binary32), more than CUDA's documented maximum errors (≤ 2 ulp in double, ≤ 4 ulp in
float, CUDA Math API) and glibc's for these functions on x86-64 / aarch64. Even if a library
were less accurate, the result would only be a rejected certificate, never a wrong theorem. Critical points of `sin` / `cos` and poles of `tan` are excluded only
with a margin; otherwise the engines take `[−1, 1]` or the whole line. So their enclosures
contain the checker's and their certificates pass it; `grid/tests/ToolTest.lean` checks that
on random problems. Certificates from `cpu` and `gpu64` are therefore no longer guaranteed to
be identical, nor minimal, for problems with these functions (they still are for polynomial
ones).

## Install

The Lean side needs no extra software:

```
cd RealFPMathlib
lake build RealFPGrid RealFPGridExamples     # also runs the checker tests
```

The search tool needs a C++17 compiler; CUDA is optional:

```
grid/build.sh                  # → grid/build/realfp-grid ("CPU only" if nvcc is not found)
grid/build/realfp-grid info    # engines and GPU
```

* **With CUDA:** `nvcc` must be on `PATH` (or in `$CUDA/bin`, default `/usr/local/cuda`, or
  `$CUDA_HOME`). Tested with CUDA 13.0 on an NVIDIA GB10 (DGX Spark, compute capability 12.1).
  It needs the CUDA runtime, NVRTC and the driver API. `grid/build.sh` links `-lcudart -lnvrtc`
  from the toolkit's `lib64` (or `lib`) and finds `libcuda` in `/usr/lib/wsl/lib` (WSL; often
  only `libcuda.so.1`), the toolkit `lib64`/`stubs`, and the system lib dirs; set
  `RFG_CUDA_LIBDIR` to override. The stubs directory is used only at link time (it is not put
  on the rpath). The tape is compiled at run time into straight-line GPU code; set
  `RFG_NOJIT=1` to use the interpreter instead. Compiled tapes are cached (PTX in
  `$RFG_JIT_CACHE`, default `~/.cache/realfp-grid`; `RFG_JIT_CACHE=off` disables it), so a
  tape is compiled only once. `realfp-grid batch LIST` proves many problem files in one
  process (one CUDA context, each distinct tape compiled once). No system-wide changes are
  made.
* **Fast mode:** `realfp-grid prove --engine fast` (used by `set_option realfp.grid.fast true`):
  with a GPU, a 2·10⁶-box CPU depth-first probe, then the GPU breadth-first search without
  monotonicity nodes, then the CPU search if that fails; without a GPU, the CPU depth-first search
  (`RFG_FAST_PROBE`, `RFG_FAST_NO_GPU`). See [Flyspeck.md](Flyspeck.md).
* **Finding the tool:** `interval_grid` looks for `$REALFP_GRID`, then `realfp-grid` on
  `PATH`, then `grid/build/realfp-grid` in the realfp checkout.
* **Platforms tested:** Linux x86-64 (CPU only), and Linux aarch64 (CPU and CUDA). The
  checker requires a little-endian host. macOS and native Windows were not tested; WSL is
  supported for the CPU build, and for the CUDA build when the Windows NVIDIA driver exposes
  `/usr/lib/wsl/lib/libcuda.so*`.

### Installing and testing CUDA on Windows 11 (WSL)

The steps above assume that `nvcc` is already installed. This section installs the CUDA toolkit
inside WSL and checks that `realfp-grid` really uses the GPU. You need it only for the GPU
engines; realfp and the CPU engines of `realfp-grid` work without CUDA.

**1. Windows: the driver.** The Windows NVIDIA driver already gives WSL access to the GPU.
**Never install a Linux NVIDIA driver inside WSL**; it can break GPU access there. In
PowerShell, update WSL and check that it sees the GPU:

```powershell
wsl --update
wsl -- nvidia-smi
```

The second command should list your NVIDIA GPU. If it does not, update the Windows NVIDIA
driver first.

**2. WSL Ubuntu: compilers and tools.** In the Ubuntu terminal:

```bash
sudo apt update
sudo apt install -y build-essential cmake git curl wget pkg-config
```

`grid/build.sh` itself needs only a C++17 compiler (`build-essential`); the other packages are
for downloading and for other builds.

**3. The CUDA toolkit**, from NVIDIA's WSL-Ubuntu repository. This repository installs the
toolkit only, not a driver:

```bash
wget https://developer.download.nvidia.com/compute/cuda/repos/wsl-ubuntu/x86_64/cuda-keyring_1.1-1_all.deb
sudo dpkg -i cuda-keyring_1.1-1_all.deb
sudo apt update
sudo apt install -y cuda-toolkit-12-9
```

The number is the CUDA version (12.9 on our WSL machine with an RTX 5090; the DGX Spark tests
used CUDA 13.0). Another recent version works too; change `12-9` in the package name. *Alternative, without `sudo`:* put a CUDA
toolkit in a folder of your own (for example under your home directory) and point the build at
it with `CUDA=/path/to/cuda` (step 5). `grid/build.sh` looks for
`nvcc` on `PATH` first, then in `$CUDA/bin`, where `CUDA` defaults to `$CUDA_HOME`, then
`/usr/local/cuda`.

**4. Paths.** Add to `~/.bashrc`, then open a new terminal (or run `source ~/.bashrc`):

```bash
export PATH=/usr/local/cuda/bin:$PATH
```

The `libcuda` gotcha: on WSL the CUDA driver library is in `/usr/lib/wsl/lib`, which linkers do
not search by default, and it may be only `libcuda.so.1`, which `-lcuda` does not find.
**`grid/build.sh` handles both by itself**: it searches `/usr/lib/wsl/lib` (then the toolkit
`lib64`/`lib` and their `stubs`, then the system library directories), links `-l:libcuda.so.1`
when there is no `libcuda.so`, and records the directory in the executable's rpath, so no
`LIBRARY_PATH` / `LD_LIBRARY_PATH` setting is needed for `realfp-grid`. (`RFG_CUDA_LIBDIR`
overrides the search.) The Lean side's opt-in GPU check loads `libcuda.so.1` and `libnvrtc` at
run time with `dlopen`; for a toolkit outside `/usr/local/cuda`, `REALFP_NVRTC` can name the
`libnvrtc` library.

**5. Test.**

```bash
nvcc --version        # the toolkit, e.g. "release 12.9"
nvidia-smi            # the GPU and the driver
cd grid
CUDA=/usr/local/cuda ./build.sh
```

The build's last line must be `built grid/build/realfp-grid (CPU + CUDA)`. If it says
`(CPU only)`, `nvcc` was not found (see Troubleshooting below). Then:

```bash
build/realfp-grid info
```

With a usable GPU the output lists the GPU engines and the card, for example

```
realfp-grid 1
engines: cpu-fp64, gpu-fp32, gpu-fp64
gpu: NVIDIA GeForce RTX 5090 (… SMs, cc 12.0)
```

A CPU-only build prints `gpu: not built with CUDA (build.sh without nvcc)` instead.

For a real GPU search, use a problem file of version 1–3 (first line `realfp-grid-problem 1`,
`2` or `3`), such as the committed Nesbitt example:

```bash
build/realfp-grid prove tests/data/nesbitt.problem -o /tmp/nesbitt.cert --engine gpu
```

The `OK:` line names the engine: `engine gpu-fp32` (or `gpu-fp64` with `--engine gpu64`) means
the GPU ran the search. If there is no usable GPU, this command stops with
`realfp-grid: no usable GPU (engine gpu)` and exit code 4. **`grid` problem files are not a
good test**: for them `--engine gpu` silently uses the breadth-first search on CPU threads when
there is no GPU (`engine cpu-fp64 (format 4, breadth-first, N threads)`). The tool's
certificate is untrusted; Lean re-checks it.

*Optional, the toolkit alone:* a minimal CUDA program,

```bash
printf '#include <cstdio>\n__global__ void hi() { printf("hello from the GPU\\n"); }\nint main() { hi<<<1, 1>>>(); return cudaDeviceSynchronize(); }\n' > /tmp/hi.cu
nvcc -o /tmp/hi /tmp/hi.cu && /tmp/hi      # hello from the GPU
```

**GPU architecture.** You do not need to choose one. `grid/build.sh` compiles with
`-arch="$ARCH"`, and `ARCH` defaults to `native` (the GPU in the machine); the tapes that the
tool and the Lean GPU check compile at run time with NVRTC target the device's own compute
capability. Set `ARCH` only to override, e.g. `ARCH=sm_89` (RTX 4080 SUPER) or `ARCH=sm_120`
(RTX 5090).

**Troubleshooting**

* **A link error about `-lcuda`** (`cannot find -lcuda`, or `grid/build.sh: found nvcc but not
  libcuda.so or libcuda.so.1`). The build did not see `/usr/lib/wsl/lib`. Update realfp, or
  rebuild with `RFG_CUDA_LIBDIR=/usr/lib/wsl/lib`.
* **The build says `(CPU only)`**, or `realfp-grid info` says `not built with CUDA`. `nvcc` was
  not on `PATH` and not in `$CUDA/bin` when `build.sh` ran. Check `nvcc --version`, fix `PATH`
  (step 4) or pass `CUDA=/path/to/cuda`, and rebuild. `NOGPU=1 ./build.sh` leaves the GPU out on
  purpose.
* **Forgotten WSL password** (`passwd: Authentication token manipulation error` when you try to
  change it as your own user). Reset it from a root shell, which does not ask for the old
  password. In PowerShell: `wsl -d Ubuntu -u root` (use your distribution's name from
  `wsl -l -v`), then in that shell `passwd <user>` (`ls /home` lists the user names) and
  `exit`. If it still fails, `mount -o remount,rw /` fixes a read-only root file system.

## Workflow

### 1. Explore: how much margin is there?

```lean
import RealFPGrid

example : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, x * y - x ^ 2 ≤ 1 / 4 + 1 / 1000 := by
  interval_grid (explore := true)
```

This proves nothing and always fails. Its error message gives a rigorous enclosure of the
maximum (or minimum), a point where it is (nearly) attained, and the time taken. For a
quick, wide look on a GPU, add `(tool := gpu32)`.

The command-line tool does the same thing with a time limit:

```
realfp-grid minmax P.problem [--max] [--depth N] [--time S]
```

Get the problem file from `interval_grid (export := "P.problem")` or from
`#grid_export "P.problem" : statement`.

When a proof fails, the message shows the box where it got stuck and the enclosure there.
If the bound is false at that box's midpoint, the message says so: that is a
**counterexample**, checked rigorously.

### 2. Prove

```lean
theorem nesbitt (a b c : ℝ) (ha : 1 ≤ a) (ha' : a ≤ 3) (hb : 1 ≤ b) (hb' : b ≤ 3) (hc : 1 ≤ c)
    (hc' : c ≤ 3) : 3 / 2 - 1 / 64 ≤ a / (b + c) + b / (c + a) + c / (a + b) := by
  interval_grid (cert := "certs/nesbitt.cert")
```

* **The search:** the tool runs if found (GPU if there is one, else all CPU cores).
  Otherwise the built-in search runs.
* **The cache:** `(cert := "file")` saves the certificate next to the Lean file, keyed by a
  hash of the problem. Later builds and other users skip the search, and the tool is not
  needed to re-check. Commit the file.
* **Options:**
  * `(tool := auto | none | cpu | gpu | gpu32 | gpu64)`;
  * `(depth := n)` (default 30 per variable);
  * `(maxBoxes := n)`.
* **Splitting is automatic.** The checker splits large certificates across threads
  (`RFG_THREADS`, default: all cores).

Examples: `RealFPMathlib/RealFPGridExamples/QuickStart.lean`.

### Disjunctions and monotonicity (`grid`)

```lean
example : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
    1 / 4 ≤ x ^ 2 + y ^ 2 ∨ x ^ 2 + y ^ 2 ≤ 1 / 2 := by
  interval_grid
```

* **Goals.** A disjunction `P₁ ∨ … ∨ Pₖ` (right-nested; each `Pᵢ` is `f ≤ c`, `c ≤ f` or
  `f ≤ g`, `≥` too) is proved directly, also inside a conjunction. A single inequality uses
  `grid` with `(mono := true)`.
* **Method.** Every leaf of the certificate records **which disjunct** it proves (a few bits),
  so the checker evaluates one tape per leaf, never all `k`. One disjunct per leaf is always
  enough: a leaf that would need two is bisected further. Different regions may use different
  disjuncts (the trace reports the leaves per disjunct). The search tries disjuncts **cheapest
  first** (shortest tape). Leaves are natural, centred (`ord ≥ 1`) or second-order
  (`ord ≥ 2`), chosen **per disjunct** with `(orders := "2 0 1")` (default: `taylor`, or 1).
* **Monotonicity nodes** (`(mono := false)` turns them off; on by default in `grid`). If
  `∂f/∂xᵢ` has a sign on the box (interval enclosure), the goal reduces to the face
  `xᵢ = loᵢ` or `hiᵢ` where `f` is worst; the face is proved by its own subtree (one variable
  fewer; it can recurse, and the face may be a domain boundary). Soundness: the mean value
  theorem along `xᵢ` (`RealFP.Grid.mono_face`). The search gives each face attempt at most
  `(faceCap := n)` boxes (default 128) and abandons it as soon as the disjunct fails at a box
  centre; then it bisects instead.
* **Search.** `realfp-grid` (`grid/src/disj.cpp`) reads `realfp-grid-problem 4` files and
  runs the same depth-first search as the built-in one (identical trees): the first 50000 boxes
  sequentially (small certificates for easy goals), then the top `--par K` levels (default 6)
  as `2ᴷ` subtrees on a thread pool sharing one box budget, with work sharing: when a thread is
  idle, a busy thread gives away the right child of its next split (outside face searches) and
  the pieces are joined in preorder, so the certificate is the same as without sharing
  (`RFG_NO_SHARE=1` turns it off). It is 100–300× faster than the
  built-in search (6789182745: 0.77 s vs 108 s). `(tool := auto)` (default) and
  `(tool := cpu)` use it when it is found; otherwise, or with `(tool := none)`, the built-in
  search runs (`(par := k)`, default 5, each subtree with `maxBoxes / 2ᵏ`).
  `interval_grid (export := "f")` writes the problem file; `realfp-grid prove f -o CERT
  [--no-mono] [--face-cap N] [--par K]`, then `(cert := "CERT")`.
* **GPU (`(tool := gpu)`, `--engine gpu`).** Breadth-first: per level and disjunct (cheapest
  first) one JIT kernel batch evaluates the leaf tests of every open box (`leaf_batch`, fp64);
  then, on CPU threads, the boxes without a leaf get the depth-first search's monotonicity test
  and face search (`try_mono`; `--no-mono` skips it). Its certificate is bit-identical to the
  CPU depth-first search (with or without `--no-mono`; checked on 5 problems without, and on
  Flyspeck c19197 with monotonicity nodes).
  `--engine cpu-bfs` is the same breadth-first search on CPU threads. On the GB10 the leaf
  batches are 2.4–3.3× faster than 20 CPU threads, but the JIT (about 0.2–4 s) and host-side
  bookkeeping dominate, and the CPU search with monotonicity nodes needs far fewer boxes, so
  the CPU depth-first search is the default (table below).
* **Proof.** `RealFP.Grid.proveV` (`RealFPGrid/DisjSound.lean`): from
  `checkGridV as d 0 hex none ((boxes bs).map toIC) = true` (one `native_decide`, the C checker
  `rfg_check_v`) to `AnyHolds as xs`; `checkV_sound` is the induction (leaves: `encF_eq`,
  `q2F_sound`; monotonicity: `mono_face`). Standard axioms only, apart from the
  `native_decide` axiom of the call.
* **Not done:** the Flyspeck-style "skip the interior if a neighbour covers the face" rule
  (needs a global acyclicity argument); only local face reduction is implemented. The GPU
  search has no monotonicity nodes.

### 3. Very large certificates (10⁸ boxes and more)

A certificate with billions of bits is too big to put in one Lean term, and too slow to
check in one process. `grid/showcase.sh` does the following:

1. It splits the certificate at depth `K` into a small top tree plus up to 2ᴷ
   sub-certificates (`realfp-grid prove --split K`).
2. `grid/gen_lean.py` writes one Lean module per group of sub-certificates, plus a glue
   module. Each group is proved by its own `native_decide`.
3. `lake build` checks the groups in parallel, one per core.
4. The glue proves that the top tree's leaves are exactly the groups' boxes (by `rfl` and a
   checked lemma). That gives `bound : ∀ xs, InBoxes xs bs → e.denote xs ≤ c`.
5. The final theorem states the inequality in ordinary notation and closes it with
   `interval_grid (use := …bound)`. That step checks that `bound` is about the same
   expression, box and constant.

```
grid/showcase.sh r8 R8 16 8 gpu64    # problem, split depth K, group depth K1, engine
```

The generated files are not trusted and are not committed (`.gitignore`); rerun the script
to rebuild them.

## Showcases and timings

All timings below were measured on 2026-11-27 on an NVIDIA DGX Spark:

* **GPU:** GB10 (48 SMs, CUDA 13.0).
* **CPU:** 10 Cortex-X925 + 10 Cortex-A725 cores (20 threads), aarch64. realfp's RN +
  error-term backend.

The tool's own reported times are shown, with the process wall time in parentheses. "Nodes"
counts the certificate's bits (splits plus leaves).

Another user's long job was running on the machine at the same time, so the CPU numbers are,
if anything, pessimistic.

### Search: `realfp-grid prove`

* **R8:** `Σᵢ T₄(xᵢ)T₄(xᵢ₊₁) ≥ c` on `[−1, 1]⁸` (a ring of 8 Chebyshev terms; the true
  minimum is −8, attained at irrational points).
* **M6:** Reznick's AM–GM form `x₆¹² + P·Σxᵢ² − 6x₆²P ≥ c` on `[−1, 1]⁶`, with
  `P = x₁²⋯x₅²` (the minimum is 0, attained).

| problem | nodes | GPU fp32 | GPU fp64 | CPU 20 threads | CPU 1 thread |
|---|---|---|---|---|---|
| R8, c = −12 | 3.9·10⁸ | 3.3 s (4.9) | 5.5 s (7.0) | 40.6 s | 290 s |
| R8, c = −10 | 2.0·10⁹ | 21.9 s (23.2) | 33.9 s (35.1) | 173 s | — |
| R8, c = −9 | 1.07·10¹⁰ | 112 s (116) | 176 s (180) | 914 s | — |
| M6, c = −1/2 | 3.2·10⁸ | 2.5 s (3.7) | 3.4 s (4.6) | 16.7 s | 115 s |
| M6, c = −3/8 | 1.5·10⁹ | 6.8 s (7.8) | 11.2 s (12.2) | 83.2 s | — |
| M6, c = −1/4 | 1.3·10¹⁰ | 90.0 s (93.6) | 129 s (133) | 817 s | — |

* **Speedups:** against all 20 CPU threads, GPU fp32 is 7–12× faster and GPU fp64 is 5–7×
  faster. Against one thread, the GPU is 46–87× faster.
* **Identical certificates:** `cpu` and `gpu64` produce bit-identical certificates in every
  row. `gpu32` matches them on R8. On M6 its wider enclosures give certificates about 0.002%
  larger. Use `gpu64` or `cpu` certificates for proofs: a `gpu32` certificate is not
  guaranteed to pass the binary64 checker.
* **Memory:** the c = −9 and c = −1/4 runs need about 42 GB of host memory.

### Proof: certificate to Lean theorem (`grid/showcase.sh … 16 8 gpu64`)

| step | R8 ≥ −9 (5.3·10⁹ leaves) | M6 ≥ −1/4 (6.5·10⁹ leaves) |
|---|---|---|
| problem files (`#grid_export`) | 11.4 s | 2.5 s |
| search, GPU fp64, with the split into sub-certificates | 207 s | 180 s |
| generate the Lean files | 4.1 s | 7.3 s |
| check 256 group modules in parallel (C checker, `native_decide`) | 379 s | 257 s |
| glue (`TopC.sound`) and final theorem | 9.0 s | 16.5 s |
| **total** | **611 s (10.2 min)** | **464 s (7.7 min)** |

The theorems are `RealFPGridShowcase/R8.lean` (`r8_ge`) and `RealFPGridShowcase/M6.lean`
(`m6_ge`). The generated files take 2.7 GB and 3.1 GB, and are not committed.

### Without the GPU

* **CPU tool:** the same searches on all 20 CPU threads take 914 s (R8 ≥ −9) and 817 s
  (M6 ≥ −1/4), with the same certificates. With the same Lean checking time, that gives
  about 22 and 18 minutes end to end (the sum of the measured steps).

  Most of the payoff over `interval` comes from plain bisection plus the multithreaded C
  checker; the GPU makes the search another 5–12× faster. On one CPU thread the searches
  would take hours (R8 at c = −12 alone takes 290 s).
* **realfp's `interval`:** `interval (trust := native)` was run on the easiest rows, R8 at
  c = −12 and M6 at c = −1/2. With a budget of 3000 boxes, it stopped after 145 s and 48 s,
  including imports.

  Those wall times include imports and elaboration, so the rates are about 20 boxes/s on R8
  and 60 boxes/s on M6 (each box also tries derivative certificates). Both runs reported
  that they could not certify. With a budget of 200,000 boxes, R8 had not finished after
  18 minutes on the Spark (stopped), nor within a 30-minute timeout on the x86 dev box.

  The plain bisection certificates have 1.9·10⁸ (R8) and 1.6·10⁸ (M6) leaves. At those
  rates, `interval` would need months for them. Its derivative tests might cut the count,
  but they do not help much here, because the minimum is attained in the interior on large
  sets. This is an extrapolation, not a measurement.
* **The kernel:** it checks about 15 boxes/s, so kernel-only proofs of these bounds are out
  of reach.

So with the GPU, R8 ≥ −9 and M6 ≥ −1/4 become Lean theorems in about 10 and 8 minutes. The
easier constants take seconds to search. With realfp's `interval`, the same bounds would
take months or more.

### Elementary functions (measured 2026-11-29, same machine)

* **LSE6:** `log (Σ exp xᵢ) − (Σ xᵢ)/6 ≥ 1.79 − δ` on `[−2, 2]⁶` (log-sum-exp versus the
  mean; the minimum `log 6 ≈ 1.7918` is attained on the whole diagonal).
* **SIN5:** `Σ sin xᵢ − 5 sin ((Σ xᵢ)/5) ≤ δ` on `[0, 3]⁵` (Jensen for the concave `sin`;
  the maximum 0 is attained on the whole diagonal).

Search, `realfp-grid prove` (tool time, process wall time in parentheses):

| problem | nodes | GPU fp32 | GPU fp64 | CPU 20 threads |
|---|---|---|---|---|
| LSE6, δ = 1/16 | 1.07·10⁸ | 2.2 s (3.1) | 2.5 s (3.7) | 5.4 s |
| LSE6, δ = 1/32 | 1.16·10⁹ | 6.4 s (7.5) | 9.1 s (10.1) | 61.8 s |
| LSE6, δ = 1/64 | 1.13·10¹⁰ | 113 s (117) | 143 s (147) | 599 s |
| SIN5, δ = 1/8 | 5.5·10⁷ | 1.5 s (2.3) | 1.8 s (3.1) | 4.3 s |
| SIN5, δ = 1/16 | 7.2·10⁸ | 3.9 s (4.8) | 7.4 s (8.2) | 58.0 s |
| SIN5, δ = 1/32 | 8.7·10⁹ | 89.5 s (93.1) | 136 s (139) | 709 s |

* **Speedups:** against 20 CPU threads, GPU fp32 is 5–15× faster and GPU fp64 4–8× (on the
  10⁹–10¹⁰ rows), the same range as for the polynomial showcases.
* **Certificates:** although the engines' elementary functions are not the checker's
  (padded libm / CUDA results), `gpu64` and `cpu` gave bit-identical certificates in every
  row. `gpu32` certificates were up to 0.04% larger (identical for LSE6, δ = 1/16).

Proofs, `grid/showcase.sh NAME MOD 16 8 gpu64` (theorems `lse6_ge` in
`RealFPGridShowcase/LSE6.lean`, δ = 1/32, and `sin5_le` in `RealFPGridShowcase/SIN5.lean`,
δ = 1/16):

| step | LSE6 (5.8·10⁸ leaves) | SIN5 (3.6·10⁸ leaves) |
|---|---|---|
| problem files (`#grid_export`) | 20.4 s | 2.7 s |
| search, GPU fp64, with the split | 13.7 s | 10.4 s |
| generate the Lean files | 1.4 s | 0.6 s |
| check 256 group modules in parallel | 80.5 s | 161.2 s |
| glue and final theorem | 9.4 s | 8.8 s |
| **total** | **125.4 s** | **183.7 s** |

Each theorem depends on `propext`, `Classical.choice`, `Quot.sound` and 256 `native_decide`
axioms (`scripts/check_axioms.sh`); no `sorry`. The generated files (524 MB and 258 MB) are
not committed. The C checker handles about 7·10⁶ LSE6 leaves/s and 2·10⁶ SIN5 leaves/s on the
Spark's 20 cores. On the x86 dev box (8 threads) `interval_grid` checked 2.8·10⁶ leaves of a
5-variable LSE problem in 0.18 s and 5.1·10⁶ leaves of a 4-variable SIN problem in 0.32 s.

### Exploration: `realfp-grid minmax` (time-limited)

| problem | engine, limit | result |
|---|---|---|
| R8 | gpu32, 10 s | min ≤ −7.9126 (a point), 8·10⁷ boxes |
| R8 | gpu32, 60 s (finished at depth 80, 34 s) | min ≤ −7.99983 at (≈0, ±0.708, …), 2.5·10⁸ boxes |
| R8 | cpu 20 threads, 60 s (depth 80, 59 s) | min ≤ −7.99983, the same boxes |
| M6 | gpu32, 60 s (depth 80, 25 s) | min ∈ [−0.782, 0], attained at 0 |

* **What `minmax` is good at:** it quickly finds where the extremum is, and a rigorous
  value at a point. That value is a proof that no bound beyond it can hold.
* **What it is not good at:** in 8 dimensions its rigorous lower bound stays weak (−19.3 for
  R8), because the frontier it can keep is limited.
* **Finding the best provable constant:** bisect on `c` with `realfp-grid prove --engine
  gpu32`, which takes seconds per try (table above). For R8, c = −12, −10 and −9 succeed;
  the true minimum is −8.

### `grid` on Flyspeck inequalities (measured 2026-12-05; first table: built-in search, box with 8 CPU cores)

Sources: `text_formalization/nonlinear/main_estimate_ineq.hl` and `…/ineq.hl` of
[flyspeck/flyspeck](https://github.com/flyspeck/flyspeck) (master), definitions from
`text_formalization/general/sphere.hl`. `dih` is Flyspeck's `dihatn_x` (equal to `dih_x` when
`Δ > 0`); fixed edges are substituted; strict `<` is proved with the margin shown. "Leaves" are
certificate leaves; "boxes" are boxes evaluated by the search (`grid`: including failed face
attempts). Built-in search unless "tool" (`realfp-grid`, CPU, 8 threads).

| inequality | vars | method | leaves (per disjunct) | boxes | search | check |
|---|---|---|---|---|---|---|
| 4887115291 `1.75 < dih` (as `1.751 ≤`) | 3 | `grid`, plain | 2876 | 5751 | 0.99 s | 19 ms |
| | | `grid`, centred (`taylor := 1`) | 341 | 681 | 1.4 s | 22 ms |
| | | `grid`, second order (`taylor := 2`) | 325 | 649 | 12.1 s | 68 ms |
| | | `grid`, mono, order 0 | 128 (81 mono nodes) | 336 | 0.16 s | 24 ms |
| | | `grid`, mono, order 1 | 124 | 315 | 0.41 s | 25 ms |
| | | `grid`, mono, order 2 | 122 | 310 | 4.0 s | 72 ms |
| 6789182745 `dih < 1.109` (as `≤ 1.1085`) | 5 | `grid`, plain, tool | 2674225 | 5348449 | 1.05 s | 1053 ms |
| | | `grid`, centred, tool | 16498 | 32995 | 0.29 s | 70 ms |
| | | `grid`, mono, order 0 (sequential) | 82771 | 243430 | 155 s | 94 ms |
| | | `grid`, mono, order 1 (sequential) | 14978 | 30817 | 108 s | 79 ms |
| 2485876245b `Δ4 > 0 ∨ Δ < 0` (margin 1/100) | 6 | plain / centred / second-order `grid` | not expressible | | | |
| | | `grid`, no mono, orders 0 0 | 189014 (179719, 9295) | 378027 | 8.5 s | 46 ms |
| | | `grid`, mono, orders 0 0 | 467 (437, 30) | 14640 | 0.95 s | 23 ms |
| | | `grid`, mono, orders 1 1 | 80 (73, 7) | 5052 | 0.63 s | 24 ms |

* Monotonicity cuts leaves 4–30× where the extremum sits on a face or corner (4887115291,
  6789182745), and the disjunctive 2485876245b needs both disjuncts, in different regions,
  with a lopsided split as expected.
* The built-in search is much slower per box than the tool (6789182745: 108 s vs 0.3 s for a
  similar number of boxes; the 6789182745 `grid` rows above predate the tool and the parallel
  top levels). The next table uses `realfp-grid` (CPU: this box, 8 cores; GPU: DGX Spark GB10 and
  its 20 ARM cores, measured 2026-12-05).

#### `grid` with `realfp-grid`, all certificates checked by the Lean checker

Best configuration per inequality. "CPU" = depth-first search (`prove`; 8 cores unless noted);
"GPU" = `--engine gpu` (breadth-first, no monotonicity nodes; wall time including the JIT, with
the time in the leaf kernels in brackets); "cpu-bfs" = the same breadth-first search on the
GB10's 20 cores. Check = `native_decide` of `checkGridV` in Lean (one run, this box).

| inequality (vars) | config | leaves | boxes | CPU search | GPU search | check |
|---|---|---|---|---|---|---|
| 4887115291 (3) | order 0, mono (CPU) / no mono (GPU) | 128 / 2876 | 336 / 5751 | 0.001 s | 4.0 s (0.01 s) | 25 ms / 19 ms |
| 6789182745 (5) | order 1, no mono | 16498 | 32995 | 0.7 s (0.37 s on 20 cores; cpu-bfs 0.09 s) | 0.26 s (0.03 s) | 62 ms |
| | order 1, mono | 14978 | 30817 | 0.78 s | – | 69 ms |
| | order 0, no mono | 2674225 | 5348449 | 3.8 s (2.3 s on 20 cores) | 7.5 s (0.9 s) | 1.06 s |
| 2485876245b (6) | orders 1 1, no mono | 483 | 965 | 0.015 s | 0.25 s (0.02 s) | 30 ms |
| | orders 1 1, mono | 80 | 5052 | 0.02 s | – | 22 ms |
| | orders 0 0, no mono | 189014 | 428029 / 378027 (bfs) | 0.19 s | 4.9 s (0.08 s) | 45 ms |
| 7175074394 (4) | orders 1 1, no mono | 137752 | 325504 / 275435 (bfs) | 4.5 s | 7.6 s (0.3 s) | 0.74 s |
| | orders 1 1, mono | 134486 | 17139766 | 76 s | – | 0.68 s |
| | orders 0 0, no mono | 13298276 | 26646551 | 24 s | – | 2.3 s |
| 8293089898 (6) | orders 1 1, no mono | 89526883 | 179053765 | > 900 s (20 cores, depth first; timed out) | 194 s (154 s); cpu-bfs 671 s | 748 s (447.6 Mbit) |
| | orders 1 1, mono | – | not found in 4·10⁸ boxes | 256 s (20 cores) | – | – |

* 7175074394 (`Δ > 20 ∨ 4x₁Δ < 0.110186·Δ4²`, margins 1/1000) is provable after all: the earlier
  "no certificate" came from the built-in search's per-subtree budget; the tool shares one box
  budget over all subtrees.
* 8293089898 (`4x₁Δ < 0.833·Δ4² ∨ taum > −0.026`, margins 1/1000 and 1/10000, y₁..y₄,y₆ ∈
  [2, 2.52], y₅ ∈ [3.01, 3.9]; `dihatn` for `dih`) is proved with first-order leaves
  (`(orders := "1 1")`), with zeroth order (`"0 1"`) not within 2·10⁸ boxes. The certificate
  has 447.6 Mbit (112 MB hex); the Lean check takes 12.5 min (system memory about 5.4 GB), with the
  standard axioms plus the `native_decide` one (`#print axioms`). The statement is
  `experimental/grid-flyspeck-bench/FSB4.lean` with `(tool := cpu) (orders := "1 1")
  (mono := false)`; the certificate was produced by the GPU engine and passed with `(cert := f)`.
* Monotonicity nodes help where the worst point is on a face (4887115291, 6789182745 order 0,
  2485876245b order 0 0) but can be a net loss when the failed face attempts dominate: for
  7175074394 and 8293089898 they cost 17M and more than 4·10⁸ boxes. With first-order leaves
  the plain bisection is better there, and it is what the GPU engine does.
* The GPU engine pays off only on large searches: its leaf kernels are 4.3× faster than 20 ARM
  cores on 8293089898 (154 s vs 656 s) and 3× on 6789182745, but below about 10⁶ boxes the JIT
  (0.2–4 s) and host-side bookkeeping dominate and the CPU is faster.
* The depth-first CPU search scales poorly on lopsided trees (7175074394: 4.5 s on 8 cores vs
  5.9 s on one; 8293089898 does not finish in 900 s on 20 cores where the breadth-first search
  takes 671 s). A work-stealing split would fix this; not done.
* Not proved here: TSKAJXY-WKGUESB (needs `gamma4fgcy`, whose `lmfun` is piecewise; not
  encoded); c16608, c19197, c23055 are not IDs in the public Flyspeck sources.

## Limitations

* **Operations:** `+ − * /`, negation, `√`, natural powers and realfp's built-in elementary
  functions. Registered extension functions (`ext`) are not supported; use `interval`.
* **Elementary functions in the checker:** `sin` / `cos` outside `|x| ≤ 2²⁰`, or near a critical
  point, and `sinh`, `cosh`, `tanh`, `tan`, `asin`, `acos`, `log2`, `log10`, `atan2`, `matan` go through
  compiled Lean code (correct but slower than the C paths for `exp`, `log`, `atan`).
* **Goals:** `≤` and `≥` (and `f ≤ g`) over boxes with rational endpoints, conjunctions
  of these, and disjunctions of inequalities (`grid`). Strict `<` / `>` goals and disjuncts are
  proved as `f ≤ c - δ` with `δ = 2⁻¹¹⁰⁰` (below one ulp, so the leaf test is exactly `hi < c`),
  then closed by `linarith` (`RealFPGridExamples/Strict.lean`).
* **`grid`:** `realfp-grid` searches it on the CPU (depth first) or on the GPU (breadth
  first: leaf tests on the GPU, monotonicity nodes and their face searches on CPU threads; the
  same certificate as the depth-first search, `--no-mono` to skip them). `atan2` and `matan` have no derivative rule, so their disjuncts get natural leaves
  and no monotonicity nodes (write `π/2 + arctan(·)` where valid).
* **Method:** bisection (round-robin over variables; `grid` skips degenerate variables),
  plus monotonicity nodes in `grid`. Leaves use the natural interval
  extension, or, with `(taylor := true)`, also the first-order centred form
  ([TAYLOR.md](TAYLOR.md)); second-order leaves with `(taylor := 2)`.
* **Size limits:** at most 32 variables (the opt-in GPU check and the static GPU engine of formats
  1–3: 16; larger problems run on the CPU), at most 256 disjuncts (GPU check: 64). The tape may have at most 65536 instructions
  (`RealFP.Grid.maxTapeLen`; the same limit in the C checker and in the tool), enough for
  second-order (Hessian) tapes of large expressions (Flyspeck TEWNSCJ: 5665). The opt-in GPU check
  keeps register files of tapes over 4096 instructions in global memory, at most
  `RFG_GPU_REGS_MB` (default 2048) MiB, which caps the number of GPU threads for such tapes; the
  tool's GPU search compiles every tape with NVRTC (minutes for several thousand instructions).
  For certificates of about 10⁸ bits and more, use
  `grid/showcase.sh`: it keeps every Lean term small and checks in parallel.
* **Trust:** always `native_decide`; there is no kernel-only mode.
* **Platforms:** little-endian hosts only. Tested on Linux x86-64 and aarch64 (and CUDA on
  aarch64 GB10); macOS, Windows and other GPUs are untested.
* **Memory:** the tool keeps the frontier of each level on the device. When it overflows,
  it finishes the level's holes in chunks, so the memory stays bounded and no work is
  repeated. Certificates with 10¹⁰ bits still need tens of GB of host memory.
  The tool does not limit its host memory by itself (`--max-boxes` counts evaluations): a
  search that outgrows RAM is killed by the operating system without a message. This
  happened for `Σ sin xᵢ − 4 sin(mean) ≤ 1/64` on `[0, 3]⁴` after 69 s at 86 GB on the
  Spark (use a wider margin, or watch the memory).
* **CI:** CI (`.github/workflows/ci.yml`) runs on x86-64 (`build`) and on aarch64
  (`build-arm64`, `ubuntu-24.04-arm`), both with the portable RN + error-term backend. Each
  job:
  * builds `RealFPGridNative`, `RealFPGrid` and `RealFPGridExamples`, which includes the
    checker's C-versus-spec tests;
  * builds the tool CPU-only (the runners have no GPU) and checks that it reproduces the
    committed Nesbitt certificate;
  * runs `interval_grid (tool := cpu)` through the tool;
  * checks the examples' axioms.

  The CUDA engine and `RealFPGridShowcase` are not built in CI; they were tested on a DGX
  Spark.
