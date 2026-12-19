# Proving Flyspeck-style inequalities fast with realfp

The nonlinear inequalities of the Flyspeck project took thousands of CPU hours to verify. realfp's
`interval_grid` proves the same kind of statement in Lean, with many-box certificates found by an
external search tool (CUDA or multithreaded CPU) and checked by a verified-by-specification C
checker under `native_decide`. This guide shows how to get the **fastest run** first, read **what
the run trusted**, and then **rerun parts at a higher trust level**.

In short:

```lean
import RealFPGrid
set_option realfp.grid.fast true      -- every interval_grid below: fastest search and check

theorem my_ineq : ∀ y1 ∈ Set.Icc (2:ℝ) (252/100), … , f y1 … < 0 ∨ g y1 … < 0 := by
  interval_grid
```

```bash
lake build MyFlyspeck                                   # fast run (GPU search + GPU check where it pays)
../realfp/scripts/grid_trust_report.sh MyFlyspeck       # which theorems trusted the GPU?
../realfp/scripts/grid_recheck_cpu.sh MyFlyspeck/Big.lean   # recheck on the CPU: the GPU axiom is gone
```

Contents: [Install](#1-install) · [Stating inequalities](#2-stating-inequalities) ·
[Fast mode](#3-fast-mode) · [Batch mode](#4-many-files-batch-mode) ·
[Trust levels](#5-trust-levels-axioms-and-the-trust-report) ·
[Raising the trust level](#6-raising-the-trust-level-afterwards) ·
[When the GPU pays](#7-when-the-gpu-pays-benchmarks) · [Worked example](#8-worked-example-flyspeck-8293089898) ·
[Tuning](#9-tuning) · [Troubleshooting](#10-troubleshooting) ·
[Memory (Windows 11 + WSL)](#11-memory-windows-11--wsl). Background and the full option list:
[GPU.md](GPU.md).

## 1. Install

You need the realfp Lean library (Lean `v4.36.0`, Mathlib `v4.36.0`; see the
[README](../README.md#install)) and, for speed, the search tool `realfp-grid`.

**Lean side** (in your Mathlib project's `lakefile.lean`):

```lean
require realfp_mathlib from git "https://github.com/schlafly1/realfp" @ "main" / "RealFPMathlib"
```

then `lake update && lake exe cache get && lake build`. Files that use the tactic
`import RealFPGrid`. Run them with `lake build` or `lake lean File.lean` (not plain `lean` /
`lake env lean`, which do not load realfp's C kernels).

**Search tool** (in a clone of realfp; a C++17 compiler is required, CUDA is optional):

```bash
git clone https://github.com/schlafly1/realfp && cd realfp
grid/build.sh                  # -> grid/build/realfp-grid  ("CPU + CUDA" or "CPU only")
grid/build/realfp-grid info    # engines: cpu-fp64[, gpu-fp32, gpu-fp64]; gpu: <name> or why not
export REALFP_GRID=$PWD/grid/build/realfp-grid   # or put it on PATH
```

`interval_grid` finds the tool through `$REALFP_GRID`, then `PATH`, then
`grid/build/realfp-grid` in the realfp checkout that Lake uses.

* **NVIDIA GPU (Linux x86-64 or aarch64, including WSL).** Install the CUDA toolkit (tested:
  CUDA 13.0) so that `nvcc` is on `PATH` before running `grid/build.sh`. The tool and the Lean
  GPU checker load `libcuda` and `libnvrtc` at run time (no build-time CUDA dependency for Lean);
  kernels are compiled with NVRTC on first use and cached on disk (`~/.cache/realfp-grid`,
  `RFG_JIT_CACHE`). `grid/build.sh` finds the driver library `libcuda` in `/usr/lib/wsl/lib` on
  WSL (sometimes only `libcuda.so.1`), in the toolkit `lib64`/`stubs`, and in the system lib
  dirs; set `RFG_CUDA_LIBDIR` if it is somewhere else.
  **WSL2:** the GPU search and the GPU check work (tested on an RTX 5090 and on an RTX Spark N1X
  laptop under Windows on ARM). The device memory is what `nvidia-smi` *inside WSL* shows (8 GB
  on the N1X laptop, even though Windows calls the memory unified), not the machine's RAM, so
  the breadth-first search has much less room than on a DGX Spark. Since this branch a search
  that does not fit no longer stops: the leaf batches are cut to the free device memory, and if
  the GPU still fails, fast mode continues with the CPU depth-first search (§10).
* **DGX Spark / GB10 (aarch64, unified memory).** This is the tested GPU machine (NVIDIA GB10,
  compute capability 12.1, 20 Arm cores, CUDA 13.0). Use the aarch64 Lean toolchain from elan and
  the Mathlib cache as usual; `export PATH=/usr/local/cuda/bin:$PATH` before `grid/build.sh`. Big
  breadth-first searches (10⁸ boxes) use tens of GB of the unified memory; that is fine on the
  128 GB Spark (native Linux; under WSL see the note above).
* **CPU only** (no NVIDIA GPU, macOS untested). `grid/build.sh` builds the CPU engines when
  `nvcc` is missing ("CPU only"), including on WSL without CUDA. Everything below works
  unchanged: fast mode uses the multithreaded CPU search and the CPU check, and no theorem uses
  the GPU axiom. `REALFP_NO_GPU=1`, or `set_option realfp.grid.noGpu true` in a file (Lake does
  not rebuild when only an environment variable changes), forces this on a GPU machine: no GPU
  search and no GPU check. (`RFG_FAST_NO_GPU=1` alone only turns off the GPU *search* of
  `--engine fast`; `NOGPU=1` when building the tool leaves the GPU out of the tool entirely.)

Without the tool at all, `interval_grid` falls back to its built-in single-threaded search, which
is fine for small goals but far too slow for Flyspeck cases (fast mode prints a note).

## 2. Stating inequalities

`interval_grid` proves, over ℝ, goals of the form

* `f ≤ g`, `f < g`, `f ≥ g`, `f > g` (also with rational constants on either side);
* **disjunctions** `P₁ ∨ P₂ ∨ … ∨ Pₖ` of such inequalities (the usual Flyspeck shape
  `f₁ < 0 ∨ f₂ < 0`): each box of the certificate only needs one disjunct;
* **conjunctions** of the above (proved one by one);

with every variable bounded by rational numerals, either as binders
`∀ y1 ∈ Set.Icc (2:ℝ) (252/100), …` or as hypotheses `(h1 : 2 ≤ y1) (h1' : y1 ≤ 252/100)`.
Strict inequalities are proved natively (internally as `f ≤ c − 2⁻¹¹⁰⁰`, which the checker tests as
`hi < c`, so no margin is lost); no manual `≤ −ε` step is needed.

Functions: `+ − × ÷`, natural powers, `√`, `|·|`, `exp`, `log`, `sin`, `cos`, `tan`, `arctan`,
`arcsin`, `arccos`, `sinh`, `cosh`, `tanh`, Flyspeck's `matan` (`RealFP.matan`, below),
`Real.pi`, rational constants. Definitions such as
Flyspeck's `delta_x` or `dih_x` must be unfolded before the tactic (`simp only [dX, d4X, …]`):

```lean
noncomputable def dX (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  x1*x4*(-x1+x2+x3-x4+x5+x6) + x2*x5*(x1-x2+x3+x4-x5+x6) + x3*x6*(x1+x2-x3+x4+x5-x6)
    - x2*x3*x4 - x1*x3*x5 - x1*x2*x6 - x4*x5*x6

theorem fs_2485876245b : ∀ y1 ∈ Set.Icc (2:ℝ) (252/100), …, ∀ y6 ∈ Set.Icc (2:ℝ) (301/100),
    1/100 < d4X (y1^2) … ∨ dX (y1^2) (y2^2) (y3^2) (y4^2) (y5^2) (y6^2) < -1/100 := by
  intro y1 h1 y2 h2 y3 h3 y4 h4 y5 h5 y6 h6; simp only [dX, d4X]; interval_grid
```

Flyspeck states some inequalities with `dih_x`, which involves `acs`; realfp proves the
`dihatn_x = π/2 + arctan(−Δ₄ / √(4x₁Δ))` form (equal where `Δ > 0`, Flyspeck's `dih_x_dihatn_x`).
**`matan`.** Flyspeck's `matan x = arctan(√x)/√x` (`x > 0`), `1` (`x = 0`),
`artanh(√−x)/√−x` (`−1 < x < 0`) is the primitive `RealFP.matan` (`RealFPMathlib/Matan.lean`,
`IExpr.matan`, grid tape `fn 13`). Convention for `x ≤ −1` (where Flyspeck's `matan` is not
meaningful): `RealFP.matan x = artanh(√−x)/√−x` with Mathlib's junk values (`matan (−1) = 0`), and
its enclosure is the whole line whenever the box reaches `x ≤ −1`, so nothing is proved there.
Proved: the series `∑ (−x)ⁿ/(2n+1)` for `|x| < 1` with remainder `|x|ᴺ/((2N+1)(1−|x|))`, the
integral form `∫₀¹ dt/(1+xt²)` (`x ≥ 0`), `matan` antitone on `(−1, ∞)` and `≥ 0`. The enclosure
`matanI [a, c] = [matan c ↓, matan a ↑]` (lower end `0` if `c = +∞`) evaluates each end with the
18-term series `± (8/259)x¹⁸` for `|x| ≤ 1/8`, `arctan √x / √x` for `x > 1/8`, and
`log((1+s)/(1−s))/(2s)`, `s = √−x`, for `−1 < x < −1/8` (typically 3–8 ulps wide; about 130 ulps at
`x = −0.999`, since `1 − s` cancels). `matan` has **no derivative rule**: centred-form,
second-order, Taylor-model and monotonicity leaves fall back to natural enclosures for disjuncts
that contain it (as for `atan2`), so it needs more boxes than `arctan`. The grid checker always
runs `matan` records on the **CPU** (the C checker calls the compiled `matanI`; the GPU check
(`(check := gpu)`) handles only `fn` 4/12, so other records go to the CPU checker). The
untrusted `realfp-grid` search evaluates `matan` on the CPU and in the GPU search kernels
(`grid/src/ops.hpp`, `iv_matan`, padded relatively so that it contains the checker's enclosure).
Examples: `RealFPGridExamples/Matan.lean`, `RealFPMathlib/Tests/MatanTest.lean`.

Strict Flyspeck bounds that are tight need a small margin (`< c − 1/1000`), exactly as in the
original verification. Use `(explore := true)` (outside fast mode or with `(fast := false)`) to see
how much margin there is.

**Sharp inequalities** (equality is attained at a point of the domain, e.g. Flyspeck's
`OMKYNLT 3336871894`, `TSKAJXY-RIBCYXU sharp`): interval arithmetic cannot prove `f ≤ c` on any
box that contains the equality point, so the search splits around it until it hits its depth or
box limit and fails (after the whole budget). Split the domain instead: a small box around the
equality point, proved by hand (as Flyspeck does in `sharp.hl`: a local argument, e.g. the
gradient or a Taylor bound with the right sign), and the rest of the domain by `interval_grid`
(as a few boxes, or a disjunction `x ∉ small box ∨ f ≤ c` written as bounds). Relaxing the bound
(`≤ c + 1/1000`) shows quickly that the rest is easy.

### Named constants (`(param := x)`)

A real known only through an enclosure, such as Flyspeck's `hminus` (a root, ≈ 1.2317544220903,
known to 13 digits), should not be a search variable: the `grid` (Core Grid) search splits the variables in rotation,
so a 7th variable of width 10⁻¹³ still costs one level in seven (each one doubles the tree). Mark it
a **parameter**: its interval is used whole in every evaluation (natural and centred enclosures)
and never split. (The natural enclosure uses the whole interval; a centred or second-order leaf
centres a parameter at its midpoint like any other variable:
[CertificateFormats.md §2.6](CertificateFormats.md#26-format-4-disjunctions-monotonicity-nodes-parameters-decv-checkv).)

```lean
-- hminus as a bound variable with its enclosure:
theorem t : ∀ hm ∈ Set.Icc (12317544220903/10^13 : ℝ) (12317544220904/10^13),
    ∀ x1 ∈ Set.Icc (4:ℝ) (6.3504), …, f hm x1 … < 0 ∨ g x1 … < 0 := by
  intro hm hhm x1 hx1 …
  interval_grid (param := hm)

-- hminus as a named constant with a proved enclosure lemma:
--   noncomputable def hminus : ℝ := …
--   theorem hminus_mem : hminus ∈ Set.Icc (12317544220903/10^13 : ℝ) (12317544220904/10^13)
example … : … := by
  intro …
  have := hminus_mem
  interval_grid (param := hminus)   -- generalizes `hminus`, its bounds become the parameter's
```

`(param := x)` can be repeated, works in and out of fast mode, and always uses `grid`. The
proof is the ordinary `RealFP.Grid.proveV` (no new axiom): the certificate's `d` is the number
of search variables, the parameters come last in the box list, and the checker never splits
beyond `d`. The problem file for `realfp-grid` gets a line `split d`. Campaigns (`docs/Campaign.md`)
do not support parameters yet. Bounds must be rational numerals; a bound that is a closed
expression (`√8`, `2π/5`) still has to be rounded outward by hand (with a short extra step from
the larger box to the statement).

## 3. Fast mode

One switch selects the fastest settings for everything:

| Where | How |
|---|---|
| one goal | `interval_grid (fast := true)` |
| a file or section | `set_option realfp.grid.fast true` |
| a whole Lake package | `leanOptions := #[⟨`weak.realfp.grid.fast, true⟩]` in the `lean_lib` / `package` |
| one build, no edits | `REALFP_GRID_FAST=1 lake build` (environment variables override the options) |

In fast mode every `interval_grid`:

1. **uses `grid`** (disjunctions, first-order "centred" leaves, monotonicity nodes), also for
   single inequalities;
2. **searches with `realfp-grid prove --engine fast`**: with a usable GPU, a short CPU depth-first
   probe (2·10⁶ boxes, ≈0.5 s on 20 cores; it keeps small certificates for easy goals), then the
   GPU breadth-first search *without* monotonicity nodes (the fastest engine on big problems,
   10–20× faster than the CPU), then, if that fails, the full CPU search; without a GPU, the
   multithreaded CPU depth-first search with monotonicity nodes and work sharing;
3. **caches the certificate** in `.realfp-grid-cache/<key>.cert` (relative to the working
   directory, the package root under Lake), keyed by the problem, so the next build does no search
   at all; compiled GPU kernels are cached too (`~/.cache/realfp-grid`);
4. **checks with `(check := auto)`**: the GPU checker for certificates of at least
   `realfp.grid.gpuMinHex` = 2,000,000 hex digits (where the CPU check takes more than a few seconds)
   when `realfp-grid info` reports a GPU; the CPU checker otherwise. Only the GPU-checked theorems
   use the axiom `RealFP.Grid.gpu_check_trusted` (§5).

Tactic options still apply and override fast mode's choices: `(orders := "2 0")`, `(mono := false)`,
`(check := c)`, `(cert := "file")` (its own certificate file instead of the cache), `(tool := cpu)`
(the plain CPU search) and the rest of [GPU.md](GPU.md#workflow).

Turn on `set_option trace.interval true` to see, per goal, the engine, the boxes, the certificate
size and the check time and mode, e.g.

```
[interval] interval_grid: 6 variable(s), 2 disjunct(s), format-4 certificate 358107532 bits
  (realfp-grid: OK: engine gpu-fp64 (format 4, breadth-first); fast, …), check 22870 ms (gpu)
```

## 4. Many files: batch mode

`realfp-grid batch` proves many problem files in one process: one CUDA context, each distinct
tape compiled once. `scripts/grid_project_batch.sh` uses it for a whole project:

```bash
cd MyProject
REALFP_GRID=~/realfp/grid/build/realfp-grid \
  ~/realfp/scripts/grid_project_batch.sh -j 4 MyFlyspeck/*.lean
```

1. **collect:** each file is elaborated with `REALFP_GRID_COLLECT=1`; every goal without a cached
   certificate writes its problem file to the cache (`<key>.problem`) and stops (those goals fail
   in this pass, by design);
2. **search:** `realfp-grid batch` on all collected problems (`--engine fast`; other options after
   `--`), writing `<key>.cert` into the cache; steps 1–2 repeat until nothing new is collected;
3. **check:** each file is elaborated again, now entirely from the cache.

Afterwards `lake build` uses the same cache (`.realfp-grid-cache`, or `REALFP_GRID_CACHE`).
Certificate files are plain text (`# realfp-grid certificate v4`, `# problem fnv <key>`, one hex
line, and a `# sha256` trailer with a `.sha256` sidecar); they are hints only, so a stale or
corrupted file can never produce a wrong theorem (it is rejected and searched again, or fails the
check). They are written atomically, so a killed run leaves no torn files, and
`realfp-grid batch --resume` skips problems already proved ([Campaign.md](Campaign.md)); a single goal too big for one run can be split into a resumable multi-pass campaign (`realfp-grid campaign`, same page). You can keep the cache under version control
or share it between machines: a CPU-only machine can check certificates found on a GPU machine.

The manual workflow (`#grid_export` / `(export := "file")`, `realfp-grid prove`, `(cert := "file")`)
is in [GPU.md](GPU.md#workflow).

## 5. Trust levels: axioms and the trust report

`#print axioms my_ineq` shows what a theorem depends on. For `interval_grid` proofs there are
three levels:

| Axioms shown | Meaning | Produced by |
|---|---|---|
| `propext`, `Classical.choice`, `Quot.sound` | **standard**: the Lean kernel checked everything | ordinary Mathlib proofs (and goals closed without a certificate) |
| … plus `Lean.ofReduceBool` (or a `…native_decide.ax_…` axiom) | **native_decide**: the compiled realfp checker (C, linked to its Lean specification by `@[implemented_by]`) and the Lean compiler are trusted | every `interval_grid` proof with the CPU check |
| … plus `RealFP.Grid.gpu_check_trusted` | **GPU**: additionally the CUDA kernel, NVRTC, the driver and the GPU hardware are trusted | `(check := gpu)`, or fast mode's `(check := auto)` on a big certificate with a GPU |

The search (CPU or GPU), the certificate files and the cache are never trusted: every certificate
is checked. The GPU axiom says only "if the GPU check accepts, the certificate specification
holds"; it is consistent (the GPU function is `opaque`) and true when the GPU computes what the C
code computes. Details: [GPU.md, trust](GPU.md#trust-what-a-proof-depends-on).

For a whole project, do not run `#print axioms` by hand. Use the trust report:

```lean
#grid_trust_report                       -- the theorems of the current file
#grid_trust_report MyFlyspeck            -- every module under MyFlyspeck (after lake build)
```

```bash
scripts/grid_trust_report.sh MyFlyspeck            # same, from the shell, in the project directory
```

```
grid trust report (modules [MyFlyspeck]): 212 theorems; 0 standard axioms only; 209 native_decide
(no GPU); 3 use the GPU axiom RealFP.Grid.gpu_check_trusted:
  MyFlyspeck.Big.fs_8293089898
  …
```

Theorems with `sorry` or other axioms are listed separately.

## 6. Raising the trust level afterwards

The fast run tells you which theorems trusted the GPU. To remove the GPU from them, recheck their
certificates on the CPU. The search is not repeated: the same cached certificates are used, and
the proof files are not edited.

* **Check now, no build artefacts:**

  ```bash
  scripts/grid_recheck_cpu.sh MyFlyspeck/Big.lean MyFlyspeck/Other.lean
  ```

  It elaborates each file with `REALFP_GRID_CHECK=c` (legacy spelling `cpu`). This overrides every `(check := …)`, also
  an explicit `(check := gpu)`, with the CPU check. The script prints each file's trust report and
  time; the GPU axiom no longer appears. Equivalent by hand:
  `REALFP_GRID_CHECK=c lake lean MyFlyspeck/Big.lean`.
* **Make the built `.olean` files CPU-checked:** add
  `leanOptions := #[⟨`weak.realfp.grid.check, .ofString "c"⟩]` to the `lean_lib` (or
  `package`), then run `lake build`. The changed option makes Lake rebuild the affected modules, and
  `scripts/grid_trust_report.sh` then lists no GPU theorems. Remove the line to return to fast
  mode. In one file you can also write `set_option realfp.grid.check "c"`.
* **Only some theorems:** put `(check := c)` on those goals, or recheck only their files. The
  CPU check of a very big certificate takes minutes (8293089898: about 2 min on 20 Arm cores, 6 min
  on 8 x86 cores), so recheck when the result matters, not in every edit-compile cycle.

The reverse also works: `REALFP_GRID_CHECK=gpu` forces the GPU check everywhere, and
`REALFP_GRID_CHECK=auto` applies fast mode's size rule to every `grid` goal.

## 7. When the GPU pays: benchmarks

Measured on a DGX Spark (gx10: NVIDIA GB10, 20 Arm cores, CUDA 13.0, Lean 4.36.0 aarch64) and on an
8-core x86-64 box without a GPU.

**Search** (`grid`; boxes evaluated; the CPU is the depth-first search with monotonicity nodes and
work sharing):

| Problem | CPU (20 cores) | GPU breadth-first, no monotonicity | fast mode picks |
|---|---|---|---|
| two 6-variable cases (Flyspeck-like disjunctions), 18–21M boxes | 4.7 s, 9.0 s | **0.5 s, 1.0 s** (0.5–0.8M boxes) | GPU |
| 6789182745 (5 variables) | 0.48 s (31k boxes) | – | the CPU probe (it finishes) |
| 7175074394 (4 variables) | 5.2 s (17M boxes) | 5.2 s cold (2.3M boxes; 0.3 s of leaf kernels, the rest kernel compilation) | GPU (the probe does not finish) |
| 8293089898 (6 variables) | > 900 s, timed out | **267 s** (181M boxes; 194 s in an earlier run) | GPU |
| a 6-variable case, 119M boxes | timed out at 1150 s | **≈ 222 s** | GPU |

The GPU search costs 0.2–4 s of kernel compilation per tape on first use (then cached on disk). It
beats 20 CPU cores from about 10⁶ boxes up; below that the CPU probe usually finishes first.
Second-order leaves (`(orders := "2")`) make very long tapes; NVRTC can take many minutes or run out
of memory on them (5665 instructions: killed after 926 s), so fast mode uses order 1 unless you ask
otherwise.

**Check** (Lean `native_decide` step):

| Certificate (hex digits) | CPU check | GPU check |
|---|---|---|
| 380k–500k | 0.06–0.5 s | 0.4–1.1 s |
| 2.67M (6789182745 order 0) | 0.85 s | 0.47 s |
| 89M (a 6-variable case) | 234 s | **38 s** |
| 112M (8293089898) | 137 s (20 Arm cores); 360 s (8 x86 cores) | **23 s** |

The CPU check costs about 1–2.6 µs per hex digit. The GPU check has a fixed cost of about 0.4–1 s
(driver start, kernel compile, set-up), so it pays above roughly 10⁶ hex digits. The default
threshold of 2·10⁶ hex digits (`realfp.grid.gpuMinHex`) keeps all checks under a few seconds on the
CPU, and the GPU axiom out of every theorem whose CPU check is cheap anyway.

**End to end** (gx10, `lake lean` on the worked-example files of §8, wall time including Lean
start-up of about 5 s; measured 2026-12-06):

| Run | `FastFlyspeck.lean` (3 theorems) | `FastFlyspeck8293.lean` |
|---|---|---|
| default mode (no fast mode, cold) | 10.8 s | **not finished in 900 s** (CPU depth-first search with monotonicity nodes) |
| fast mode, cold cache | 13.9 s | **312 s**: GPU search 269 s (181M boxes), GPU check 33.7 s |
| fast mode, warm cache (no search) | 6.8 s | **31 s**: GPU check 23.0 s (certificate from the cache) |
| `grid_recheck_cpu.sh` (CPU check, warm cache) | 9.3 s | **148 s** (the GPU axiom is gone) |
| GPU axiom in the trust report | none (certificates < 2M hex: CPU check) | `fs_8293089898` in the fast run, none after the recheck |

For the small file, fast mode's GPU search does not pay. 6789182745 finishes in the CPU probe
(0.5 s). For 7175074394 the GPU search takes 5.2 s, mostly kernel compilation on first use, while
the default CPU search takes 5.2 s too. For the big case, only the GPU makes it practical.

## 8. Worked example: Flyspeck 8293089898

The files are in the realfp repository, `experimental/grid-flyspeck-bench/`:

* `FastFlyspeck.lean`: 6789182745, 2485876245b, 7175074394 (small, seconds);
* `FastFlyspeck8293.lean`: 8293089898, `4 x₁ Δ < 0.833 Δ₄² ∨ τₘ > −0.026` with
  y₁..y₄, y₆ ∈ [2, 2.52], y₅ ∈ [3.01, 3.9]. It uses Flyspeck's `taum` with `dihatn` for `dih`, and
  margins 1/1000 and 1/10000. It is a big case: about 9·10⁷ leaves and a 112 MB certificate.

```lean
set_option realfp.grid.fast true
set_option trace.interval true

theorem fs_8293089898 : ∀ y1 ∈ Set.Icc (2:ℝ) (252/100), ∀ y2 ∈ Set.Icc (2:ℝ) (252/100),
    ∀ y3 ∈ Set.Icc (2:ℝ) (252/100), ∀ y4 ∈ Set.Icc (2:ℝ) (252/100),
    ∀ y5 ∈ Set.Icc (301/100:ℝ) (39/10), ∀ y6 ∈ Set.Icc (2:ℝ) (252/100),
    4 * (y1^2 * dX (y1^2) (y2^2) (y3^2) (y4^2) (y5^2) (y6^2)) <
        833/1000 * d4X (y1^2) (y2^2) (y3^2) (y4^2) (y5^2) (y6^2) ^ 2 - 1/1000 ∨
      -26/1000 + 1/10000 < taum y1 y2 y3 y4 y5 y6 := by
  intro y1 h1 y2 h2 y3 h3 y4 h4 y5 h5 y6 h6; simp only [taum, dihY, ly, const1, dihX, dX, d4X]
  interval_grid

#grid_trust_report
```

Steps, on a machine with the CUDA build of `realfp-grid`:

```bash
cd realfp/RealFPMathlib
lake build RealFPGrid
# 1. fast run: GPU search, GPU check (the certificate has 112M hex digits > 2M)
lake lean ../experimental/grid-flyspeck-bench/FastFlyspeck8293.lean
#    -> trust report: 1 use the GPU axiom RealFP.Grid.gpu_check_trusted: fs_8293089898
# 2. the same file again: no search (certificate from .realfp-grid-cache), GPU check only
# 3. raise the trust level: CPU check of the same certificate, no edits
../scripts/grid_recheck_cpu.sh ../experimental/grid-flyspeck-bench/FastFlyspeck8293.lean
#    -> trust report: 0 use the GPU axiom; fs_8293089898 is native_decide only
```

Measured on gx10 (run of 2026-12-06): step 1 took 312 s (GPU search 269 s, GPU check 33.7 s),
step 2 took 31 s (GPU check 23.0 s), step 3 took 148 s (CPU check on 20 Arm cores). The trust report
printed `1 use the GPU axiom RealFP.Grid.gpu_check_trusted: fs_8293089898` after step 1 and
`0 use the GPU axiom` after step 3.

The same two files through the project batch script (`scripts/grid_project_batch.sh -j 2`, fresh cache):
collect 2 rounds, `realfp-grid batch` of 4 problems 233 s in one process (one CUDA context),
check of both files 39 s, 306 s in total.

Without a GPU, step 1 runs the CPU search instead. On 20 cores it does not finish in 15 minutes for
this case, so use a GPU machine for the search and copy `.realfp-grid-cache/` to the CPU machine,
which then only checks (about 6 min on 8 x86 cores, CPU check, no GPU axiom). The small file
`FastFlyspeck.lean` runs anywhere in under a minute.

## 9. Tuning

| Setting | Default | Effect |
|---|---|---|
| `realfp.grid.fast` / `REALFP_GRID_FAST=1` | off | fast mode (§3) |
| `realfp.grid.check` / `REALFP_GRID_CHECK` | as written | `cpu` (`c`), `gpu`, `auto`, `vpure` (`iv`), `iv-tape`, `iv-gpu` or `lean`, overriding every `(check := …)` |
| `realfp.grid.gpuMinHex` | 2000000 | `(check := auto)`: smallest certificate (hex digits) checked on the GPU |
| `realfp.grid.cacheDir` / `REALFP_GRID_CACHE` | `.realfp-grid-cache` in fast mode | certificate cache directory (relative to the working directory) |
| `RFG_FAST_PROBE` | 2000000 | boxes of the CPU probe before the GPU search; `0`: GPU straight away |
| `RFG_FAST_NO_GPU=1` | – | `--engine fast` without the GPU search |
| `REALFP_NO_GPU=1` / `realfp.grid.noGpu` | – | no GPU anywhere: search on CPU threads (fast: `--engine fast` with `RFG_FAST_NO_GPU=1`), CPU check under `(check := auto)` |
| `RFG_GPU_MEM_CAP` | – | MiB of device memory the `grid` leaf batches may use (testing a small GPU on a big one) |
| `(param := x)` | – | `x` is a parameter: evaluated as its whole interval, never split (§2) |
| `RFG_JIT_CACHE` | `~/.cache/realfp-grid` | compiled-kernel cache (`off` disables) |
| `(maxBoxes := n)`, `(depth := n)` | 10⁹, 30 per variable | search limits |
| `(orders := "1 0")` | `1` per disjunct | leaf order per disjunct (0 natural, 1 centred, 2 second order) |
| `(mono := false)` | on (CPU) | monotonicity nodes (the GPU search never uses them) |
| `(tool := cpu)` / `(tool := gpu)` | `auto` (fast: `--engine fast`) | force one engine |
| `(cert := "file")` | cache | a fixed certificate file next to the Lean file |

`RFG_PROFILE=1` prints search and check profiles (leaf batches, GPU time); `RFG_GPU_VERIFY=1`
recomputes every GPU check batch on the CPU and compares bit for bit (slow; for testing the GPU).

## 10. Troubleshooting

* **"realfp-grid was not found … using the slow built-in search"**: set `REALFP_GRID` or put the
  tool on `PATH` (§1).
* **`realfp-grid info` says "not built with CUDA"**: `nvcc` was not on `PATH` when you ran
  `grid/build.sh`; fix `PATH` and rebuild. "no CUDA driver": the machine has no usable NVIDIA
  driver; everything runs on the CPU. A link error for `-lcuda` on WSL usually means the
  build did not see `/usr/lib/wsl/lib` (or only `libcuda.so.1` is present): update realfp, or
  set `RFG_CUDA_LIBDIR=/usr/lib/wsl/lib` and rebuild.
* **Theorems use the GPU axiom unexpectedly**: an explicit `(check := gpu)` in the file, or fast mode
  with a certificate of ≥ 2M hex digits. Recheck with `scripts/grid_recheck_cpu.sh` (§6).
* **"no format-4 certificate within depth … / … boxes"** or **"realfp-grid found no certificate (no
  certificate within the depth / box budget)"**: the inequality may be false, too tight, or sharp
  (§2), or simply needs more boxes. Run `(explore := true)` with `(fast := false)` to see the
  extremum; add a margin, raise `(maxBoxes := …)`, try `(orders := "2 …")` on smooth disjuncts,
  or split the domain. After the tool has searched, `interval_grid` stops with the tool's own
  output (it no longer runs the 10⁷-box built-in search, which cannot succeed where 10⁹ boxes
  failed); the built-in search runs only if the tool cannot read the problem (exit 2).
* **Exit codes of `realfp-grid prove`**: 0 certificate; 1 no certificate within the budget; 2 the
  problem or certificate file; 3 a GPU failure (CUDA error, or a GPU breadth-first search that
  does not fit) — not a property of the inequality; 4 no usable GPU for an explicit GPU engine.
  On 3 or 4 `interval_grid` (with `(tool := auto)`) searches again with `--engine cpu`.
* **The search runs out of memory** (breadth-first search on 10⁸+ boxes). On the GPU the leaf
  batches are processed in chunks sized from the free device memory (one buffer shared by all
  disjuncts), so the device memory no longer grows with the problem; the frontier itself lives in
  host memory. If the GPU still fails, or the next level would not fit in host memory
  (`MemAvailable`), `--engine fast` prints why and continues with the CPU depth-first search
  (little memory); the certificate comment is the same as for any depth-first result. With
  `RFG_FAST_NO_GPU=1` / `REALFP_NO_GPU=1` the depth-first search runs straight away. A search
  that needs more than the default 10⁹ boxes also needs `(maxBoxes := …)`, and the CPU does about
  3–5·10⁶ boxes/s on 20 cores; for 10¹⁰ boxes and more use a campaign (`docs/Campaign.md`).
* **NVRTC takes minutes or is killed**: very long tapes (second order on big expressions). Use order
  1, or `(tool := cpu)` for that goal.
* **`lake build` does not pick up `REALFP_GRID_CHECK=c`**: Lake does not rebuild for environment
  variables. Use `scripts/grid_recheck_cpu.sh`, or the `leanOptions` line of §6.
* **"… was made for another problem; searching again"**: the statement or its bounds changed; the
  stale certificate is ignored and replaced.
* **Out of memory on WSL** (the build is killed, or "Killed"): see §11.
* **The cache ends up in an unexpected directory**: relative cache paths are relative to the working
  directory of the Lean process (the package root under `lake build`; the current directory under
  `lake lean`). Set an absolute `REALFP_GRID_CACHE` to share one cache.

## 11. Memory (Windows 11 + WSL)

There are two separate limits under WSL. The first is the **system RAM** of the WSL 2 virtual
machine, which Lean, Lake and `realfp-grid` (for its host-side data) share. The second is the
**GPU memory** that CUDA sees, which bounds the GPU search and the GPU check. On a Windows 11
on ARM laptop with the NVIDIA RTX Spark N1X, the GPU search failed with "CUDA error out of
memory" while WSL had 57 GB of system RAM. `nvidia-smi` inside WSL reported 8192 MiB of GPU
memory there. WSL's RAM setting does not change that GPU figure ([GPU memory under
WSL](#gpu-memory-under-wsl) below).

For system RAM: neither Lean nor Lake sets a memory limit of its own. In Lean `v4.36.0` the
default of `-M` / `--memory` is 0, which means no limit. (A nonzero `-M N` makes Lean abort once
it uses more than about `N` MB, with "excessive memory consumption detected".) What limits WSL
is how much RAM Windows gives the WSL 2 virtual machine. You set it in
`%UserProfile%\.wslconfig`.

**Check what WSL has** (in the WSL shell):

```bash
free -g                          # total = RAM of the WSL VM (+ swap on the Swap line)
grep -E 'MemTotal|SwapTotal' /proc/meminfo
ulimit -v                        # per-process limit; normally "unlimited"
cat /sys/fs/cgroup/memory.max    # container/cgroup limit; normally "max"
sudo dmesg -T | grep -i -E 'killed process|out of memory'   # was a lean / realfp-grid process OOM-killed?
```

Compare this with the RAM installed in Windows (PowerShell: `(Get-CimInstance Win32_ComputerSystem).TotalPhysicalMemory / 1GB`).
If WSL shows about half of it, WSL is using its default. If it shows much less on a large
machine, look for a `.wslconfig` that sets `memory=`. An 8 GB figure from `nvidia-smi` is GPU
memory, not WSL RAM ([GPU memory under WSL](#gpu-memory-under-wsl)).

**Give WSL more memory.** Create or edit `C:\Users\<you>\.wslconfig` (PowerShell:
`notepad $env:USERPROFILE\.wslconfig`; save it without a `.txt` extension). For a machine with
128 GB, for example:

```ini
[wsl2]
memory=112GB     # RAM for the WSL VM; leave some for Windows
swap=16GB        # disk-backed overflow; slow, but avoids an abrupt kill
```

Then, in PowerShell, run `wsl --shutdown` and open Ubuntu again. The change applies only after
the WSL VM has stopped. `wsl --shutdown` stops **every** WSL distribution, including running
jobs and `docker-desktop`, so do it when nothing is running. Check the result with `free -g`.

What Microsoft documents ([Advanced settings configuration in WSL](https://learn.microsoft.com/en-us/windows/wsl/wsl-config)):

| `.wslconfig` key | Default |
|---|---|
| `[wsl2] memory` | 50% of total memory on Windows |
| `[wsl2] swap` | 25% of the memory size, rounded up to the nearest GB |
| `[wsl2] processors` | all logical processors on Windows |
| `[experimental] autoMemoryReclaim` | `dropCache`: returns cached (unused) memory to Windows; it does not raise the limit |

An older WSL default was "50% of host memory or 8 GB, whichever is less" ([WSL release notes,
Build 20175](https://learn.microsoft.com/en-us/windows/wsl/release-notes)). The current
reference says 50%, with no 8 GB cap.

Example (checked 2026-12-09): a Windows 11 machine with WSL 3.0.5 and 61.7 GB of RAM, with no
`.wslconfig`, shows 30 GB of RAM + 8 GB of swap inside WSL, and `ulimit -v` is unlimited. That
fits the 50% default.

**Limit parallelism if memory runs short.** `lake build` compiles independent modules at the
same time, one `lean` process each, and by default it uses as many as there are logical
processors. Each process has its own memory, so the peak is roughly (modules at once) × (memory
per module). Lake has no `-j` flag; the environment variable `LEAN_NUM_THREADS` sets the
number:

```bash
LEAN_NUM_THREADS=4 lake build MyFlyspeck          # fewer lean processes at once
LEAN_NUM_THREADS=2 RFG_THREADS=8 lake build Big   # also cap the C checker's threads (default: all cores, max 64)
```

Inside one `lean` process, realfp's C checker uses `RFG_THREADS` threads (default: all online
CPUs, at most 64). Threads share the memory of their process, so the number of `lean` processes
at once matters most. If memory is short, lower `LEAN_NUM_THREADS` first. This applies to a
case split into several piece modules, such as c23055 (three modules; its Lean check took
2.7 h and is described as memory-heavy).

**Keep single checks smaller with realfp:**

* **Certificate cache.** In fast mode (§3) the search result is cached in `.realfp-grid-cache`, so
  later builds only check. The search tool can use a lot of host memory on big breadth-first
  searches (tens of GB for 10¹⁰-bit certificates; [GPU.md](GPU.md), limitations). Run one search
  at a time.
* **Campaigns** ([Campaign.md](Campaign.md)) split one big goal into chunks. `campaign_lean.py`
  writes one group file per run of chunks, and Lake checks the group files in parallel.
  `--group-jobs N` (default 2000 job leaves per group) sets the group size. On the four-squares
  pilot, the Lean build of the whole campaign (11 group files, 59 MB of generated Lean) took
  1 min 46 s with a peak of 5.7 GB.
* Watch the memory of a single build: run it in the background and sample
  `grep VmHWM /proc/<pid>/status`, or use `/usr/bin/time -v` (peak resident set size).

### GPU memory under WSL

**Two kinds of memory.** On an RTX Spark N1X (Windows 11 on ARM), the CPU and the GPU share one
physical memory pool. Windows splits it into a **dedicated** part for the GPU and the rest for
Windows; the GPU can also spill into the Windows part ("shared GPU memory"). You change the
split with the GPU memory allocation slider in the NVIDIA App (System → Advanced), then restart
([NVIDIA: RTX Spark memory settings](https://nvidia.custhelp.com/app/answers/detail/a_id/5930/)).
NVIDIA's [Windows on Arm porting guide](https://docs.nvidia.com/rtx-spark/rtx-spark-porting-guide/latest/uma/umacuda.html)
describes the same two segments: `cudaMalloc` lands in the dedicated segment first and spills
into the shared segment when that is full. NVML (`nvidia-smi`) reports only the dedicated
carve-out, while `cudaMemGetInfo` reports the dedicated plus shared budget.

The WSL 2 virtual machine takes its RAM from the Windows part. So raising `[wsl2] memory` in
`.wslconfig` gives Lean more RAM, but it does not enlarge the dedicated GPU part, and a larger
dedicated GPU part leaves less for Windows and WSL.

**Check both:**

```bash
free -g                                   # system RAM of the WSL VM
nvidia-smi                                # GPU memory (on WSL: /usr/lib/wsl/lib/nvidia-smi)
nvidia-smi --query-gpu=name,memory.total,memory.used --format=csv
realfp-grid info                          # GPU name, SMs, compute capability (no memory figure)
```

**What realfp does when the GPU runs out of memory.** `realfp-grid` allocates its GPU buffers
with `cudaMalloc`. After the fixes for the Flyspeck report (merged into main), the `grid` leaf
batches use one buffer shared by all disjuncts. It is sized to about a quarter of the free device memory
(`cudaMemGetInfo`) and is never grown: a larger batch is processed in chunks. A CUDA error in
this path is no longer fatal. The GPU search reports a GPU failure (exit 3), and `--engine fast`
continues with the CPU depth-first search (§10). The breadth-first frontier lives in host
memory, so a level that would not fit in host RAM also stops the GPU search with exit 3.
`RFG_GPU_MEM_CAP=<MiB>` lowers the device memory that the leaf-batch buffer may use. It is a
test hook for imitating a small GPU on a big one; it cannot raise the limit.

In the report's own reruns with `RFG_FAST_NO_GPU=1`, two of the out-of-memory records still did
not close within the default 10⁹ boxes on the CPU. Avoiding the crash is not the same as
finishing the search.

**Smaller searches:**

* **Widest split rule:** `interval_grid (split := widest)` (problem line `splitrule widest`). On
  Flyspeck records it needed 2.5× fewer tree nodes than rotation on average, and up to 5× on
  anisotropic boxes ([CertificateFormats §2.6a](CertificateFormats.md)). On the four-squares
  pilot, a widest campaign closed all 4096 chunks in the first pass (23.2M leaves). The rotate
  campaign left 740 chunks open after 175.8M leaves (the two runs were on different machines).
  Widest certificates are checked on the CPU, or on the GPU with `(check := gpu)` / `auto`.
* **Campaigns** ([Campaign.md](Campaign.md)) cut one big goal into chunks with their own box
  budgets. The chunks can be resumed and are checked one by one in Lean. Campaigns also accept
  the widest rule.

**Can the GPU get more memory under WSL?**

* **Raise the dedicated GPU part** with the NVIDIA App slider (NVIDIA documents this for
  Windows), then restart. Reviews of N1X machines mention the same split in the BIOS or in
  MyASUS. One review ([XDA](https://www.xda-developers.com/things-nobody-tells-you-before-buying-an-rtx-spark-laptop/))
  reports that WSL 2 showed the GPU memory set in the NVIDIA App at both 16 GB and 48 GB. We have
  not tested this on the N1X laptop of the Flyspeck report (it was offline). Leave enough for
  Windows and the WSL VM: NVIDIA suggests at least 16 GB for Windows and basic apps.
* **Shared GPU memory:** on native Windows, `cudaMalloc` can spill into the shared segment. We
  found no NVIDIA statement on whether CUDA *under WSL* can allocate past the dedicated part on
  an N1X. Treat this as unknown until it is measured (`cudaMemGetInfo` inside WSL against
  `nvidia-smi`).
* **CUDA managed memory** does not help. NVIDIA's [CUDA on WSL guide](https://docs.nvidia.com/cuda/wsl-user-guide/index.html)
  says full managed-memory support is not available on WSL, and the CUDA programming guide says oversubscription of GPU
  memory is not allowed on Windows and WSL. realfp uses `cudaMalloc` anyway.
* **Native Linux** on the N1X: a DGX Spark (GB10, native Linux) lets the GPU use the unified
  memory of the machine. We found no NVIDIA documentation on how much GPU memory native Linux
  sees on an N1X laptop.
