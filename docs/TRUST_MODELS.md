# Trust models: `kernel`, `lean`, `iv`, `iv-tape`, `c`, `iv-gpu`, `gpu`

realfp's grid proofs can be checked at seven **trust tiers**. The tier decides *what code runs
while the certificate is checked* and therefore *what the proof trusts beyond Lean's kernel*.
The theorem statement never depends on the tier: the same certificate is checked, and the same
statement is proved, at every tier that supports it. A lower tier trusts less and is usually
slower, so you pick the point on the speed-versus-trust scale that you want.

Beginners need only distinguish two tiers: **kernel** (the default; checked by Lean's kernel,
standard axioms only) and **native** (`native_decide`: trusts the Lean compiler and realfp's
compiled C/native code, or only compiled Lean code in tier `lean`).
[SOUNDNESS.md](SOUNDNESS.md#grid-trust-models-and-certificate-formats) maps every name on this
page to one of the two.

This page is the main guide to the tiers. The pure-Lean backend itself is described in
[PURE_LEAN.md](PURE_LEAN.md), the per-feature trust table in [SOUNDNESS.md](SOUNDNESS.md), and
the certificate formats and their checkers in [CertificateFormats.md](CertificateFormats.md).

## 1. Why the tiers exist

A realfp grid proof has three parts:

1. **Search (never trusted).** The `realfp-grid` tool, the built-in Lean search, or a campaign
   driver looks for a certificate. At **no** tier is the generator or solver trusted: a wrong
   certificate can only make the checker return `false`.
2. **Check (the tier decides how).** A Boolean checker runs on the certificate and must return
   `true`. The checker can be the Lean kernel itself (`decide +kernel`), a pure-Lean checker
   compiled by Lean (`native_decide`), a C grid checker called from Lean (`native_decide`), or
   the CUDA GPU checker (`native_decide` plus an axiom).
3. **Soundness (always proved).** Lean theorems such as `checkV_sound` or `checkVK_sound` prove
   that "checker returns `true`" implies the goal. These theorems use only the three standard
   axioms, whatever the tier.

Two separate pieces of code can run during the check:

* the **grid checker**, which walks the certificate tree: the C grid checkers
  (`rfg_check`, `rfg_check_tm`, `rfg_check_q2`, `rfg_check_v`, `rfg_check_x`,
  `rfg_check_w`), the pure-Lean grid checkers (`checkGridVPureF`, `checkGridWPureF`,
  `checkGridXPureF`), the kernel checker `checkVK`, or the GPU checker `gpuCheckV`;
* the **interval arithmetic** that the checker calls: the `Interval64` scalar kernels, which are
  either C kernels or the pure-Lean kernels of the pure-Lean backend. Which of the two is
  compiled in is fixed when the core package is built, and
  `Interval64.Directed.backendId ()` reports it: `0` AVX-512 C, `1` portable C
  (round-to-nearest plus error term), `2` pure Lean.

The tiers differ in which of these two pieces is C code, and in whether the check runs in the
kernel or as compiled code.

## 2. Summary

| tier | what checks the certificate | interval arithmetic | trusted beyond Lean's kernel | `#print axioms` | C / GPU code runs? | `backendId ()` | how to select | relative speed |
|---|---|---|---|---|---|---|---|---|
| `kernel` | Lean kernel (`decide +kernel`) on `checkVK` or the plain `interval` certificates | Lean kernel (`Nat` mirrors of the specification) | nothing | `propext`, `Classical.choice`, `Quot.sound` only | no | any (the kernel ignores compiled code) | `interval_grid (kernel := true)` (`grid`); plain `interval` | slowest; small trees only |
| `lean` | pure-Lean grid checker under `native_decide` | pure-Lean kernels | Lean compiler and the compiled Lean code | standard axioms + one `….native_decide.ax_…` per check | no C, no GPU | `2` (enforced) | `interval_grid (check := lean)`, `campaign_lean.py --check lean`, in an `IV64_BACKEND=pure` build | slow |
| `iv` | pure-Lean grid checker under `native_decide` | C `Interval64` kernels | Lean compiler, compiled code, C interval kernels | same as `lean` | C interval kernels only | `0` or `1` (normally) | `interval_grid (check := iv)`, `campaign_lean.py --check iv`, default build | faster than `lean`, much slower than `c` |
| `iv-tape` | Lean batched walker `walkVFBatch` (`grid`) or `walkWFBatch` (`xgrid`) (decoding, splitting, monotonicity and second-order leaves in Lean); natural and centred leaves evaluated in batches by the C flat-tape evaluator `c/iv_tape_batch.c`; under `native_decide` | C `Interval64` kernels | same as `iv`, plus the flat-tape batch evaluator (no C tree walker) | same as `lean` | C flat-tape evaluator, pthreads and C interval kernels | `0` or `1` | `grid`: `interval_grid (check := iv-tape)`, `REALFP_GRID_CHECK=iv-tape`; `xgrid`: `checkGridWPureTape` / `checkGridXPureTape`, generated campaign modules | about `c` |
| `c` | C grid checker under `native_decide` | C `Interval64` kernels | Lean compiler, compiled code, C grid checker, C interval kernels | same as `lean` | C grid checker and C interval kernels | `0` or `1` | default; `interval_grid (check := c)`, `campaign_lean.py --check c` | fast (the default) |
| `iv-gpu` | Lean batched walker `walkVFBatch` (`grid`) or `walkWFBatch` (`xgrid`); natural and centred leaves evaluated in batches by the CUDA kernel (NVRTC) through `c/iv_tape_batch.c`; under `native_decide` | GPU arithmetic; C kernels for the rest | same as `iv-tape`, plus the CUDA kernel, NVRTC, the driver and the GPU, through the axiom `RealFP.Grid.VPure.gpu_tape_batch_trusted` | `native_decide` axiom(s) + `RealFP.Grid.VPure.gpu_tape_batch_trusted` | GPU flat-tape kernel (fails without a usable GPU) | `0` or `1` | `grid`: `interval_grid (check := iv-gpu)`, `REALFP_GRID_CHECK=iv-gpu`; `xgrid`: `checkGridWPureGpu` / `checkGridXPureGpu`, generated campaign modules | fastest for large `grid` certificates |
| `gpu` | CUDA GPU checker `gpuCheckV` (`grid` only) | GPU arithmetic; C kernels for the rest | everything `c` trusts, plus the CUDA kernel, NVRTC, the driver and the GPU | `native_decide` axiom(s) + `RealFP.Grid.gpu_check_trusted` | GPU (falls back to the CPU check without a GPU, same axioms) | `0` or `1` | `interval_grid (check := gpu)`, or `(check := auto)` for large certificates | fastest for large `grid` certificates |

**Important:** `#print axioms` cannot tell `lean`, `iv`, `iv-tape` and `c` apart. All four close the
check with `native_decide`, and the axiom `native_decide` records says that compiled code ran,
not *which* compiled code. To know the tier, look at how the proof was built (the `(check := …)`
option, the generated modules) and at `Interval64.Directed.backendId ()` of the build
([section 5](#5-checking-which-tier-a-proof-used)).

## 3. The tiers in detail

### `kernel`

The Lean kernel evaluates the checker itself, with `decide +kernel`. Nothing compiled is
trusted, so `#print axioms` lists at most `propext`, `Classical.choice` and `Quot.sound`
(checked by `#guard_msgs` in `RealFPGridExamples/KernelGrid.lean`).

* Plain `interval` certificates (`Cert` / `MCert`) are kernel-checked by default.
* For grid certificates, `interval_grid (kernel := true)` checks a `grid` certificate with
  `RealFP.Grid.checkVK` (`RealFPGrid/Kernel.lean`). The tactic decodes the certificate
  natively (untrusted decoding) and puts the decoded tree into the proof term, so the term grows
  with the tree. It is meant for small trees; second-order leaves are not supported.

### `lean`

The pure-Lean grid checker runs under `native_decide`, and the `Interval64` kernels it calls
are the pure-Lean kernels. No C code runs at all. The proof trusts the Lean compiler and the
compiled Lean code that `native_decide` runs (the pure-Lean kernels are tested against the C
kernels and the specification, not proved).

Needs a core built with the pure-Lean backend (`IV64_BACKEND=pure`, or a machine without a C
compiler, where it is the default). `(check := lean)` and `campaign_lean.py --check lean`
verify this (`backendId () = 2`) and fail otherwise.

### `iv`

The same pure-Lean grid checker as `lean`, but the `Interval64` kernels are the C kernels of
the default build (`backendId ()` = `0` or `1`). The C **grid** checker is not in the trust
base; the C **interval** kernels are. "iv" stands for the interval FFI: the foreign (C) interval
kernels.

### `iv-tape`

Opt-in. Lean's batched walker `RealFP.Grid.VPure.walkVFBatch`
(`RealFPGridX/VPureBatch.lean`) does everything the pure-Lean checker `checkGridVPureF` does
except evaluating the natural and centred leaves one by one: it decodes the certificate bits,
splits boxes, checks monotonicity nodes and second-order (`q2`) leaves, and uses the same proved
tape validator `validV`. The natural and centred leaves are collected into bounded batches (at
most 65 536 leaves, so memory stays bounded on large certificates) and each batch is handed to
the flat-tape evaluator `rfg_iv_tape_batch_cpu` (`RealFPMathlib/c/iv_tape_batch.c`). That C code
evaluates the validated atom tapes on the leaf boxes, in parallel with pthreads
(`RFG_THREADS`, default: online CPUs, at most 64), using the C `Interval64` kernels. It has
**no** certificate decoding, tree walking, splitting or monotonicity logic.

The soundness theorems `walkVFBatch_sound`, `checkGridVPureBatchF_sound` and
`proveVPureTape` / `proveVPureTapeAuto` (`RealFPGridXSound/VPureBatch.lean`) reduce an accepted
batched check to `checkGridVPureF` and `checkV`, with only the three standard axioms. So
`iv-tape` trusts what `iv` trusts, plus the flat-tape evaluator (about 800 lines of C, shared
with `iv-gpu`) instead of Lean's own leaf evaluation. Like `iv`, it keeps the C tree walker
(`rfg_check_v`) out of the trust base. `#print axioms` is the same as for `lean`, `iv` and `c`.

`iv-tape` checks `grid` (format 4 / 4c) certificates, the ones `iv` checks, and Extended Grid
(`xgrid`, format 5W / 5X) certificates; see [`xgrid`: batched walkers for `iv-tape` and
`iv-gpu`](#xgrid-batched-walkers-for-iv-tape-and-iv-gpu) below.

### `iv-gpu`

Opt-in. The same Lean batched walker as `iv-tape`, but each batch of natural and centred leaves
is evaluated by the CUDA kernel, compiled at run time by NVRTC, through
`rfg_iv_tape_batch_gpu` (`c/iv_tape_batch.c`, reusing the GPU runtime of `c/grid_gpu.c` and the
leaf kernel of `c/grid_gpu_kernel.cu`). The kernel evaluates the same flat tapes, one GPU thread
per leaf. Leaves whose atom uses an opcode the kernel does not implement are evaluated by the
CPU flat-tape evaluator.

The GPU result enters the proof only through the axiom
`RealFP.Grid.VPure.gpu_tape_batch_trusted`: if the GPU batch evaluator accepts a batch, every
leaf of the batch passes the Lean specification `evalLeafBatchSpec`. Every `iv-gpu` theorem
therefore lists that axiom in `#print axioms`, and `#grid_trust_report` lists these theorems as
GPU theorems. `iv-gpu` trusts the Lean compiler, the Lean walker, the C interval kernels, the
flat-tape host code, the CUDA kernel, NVRTC, the driver and the GPU. Without a usable CUDA GPU
the check prints an error and returns `false`, so the proof fails rather than silently using
another tier. Recheck with `REALFP_GRID_CHECK=iv-tape`, `iv` or `c` to remove the axiom.

Like `gpu`, `iv-gpu` trusts the GPU stack; unlike `gpu`, the certificate walk stays in Lean.

`iv-gpu` also checks `xgrid` certificates, with the same shared GPU axiom; see the next
subsection.

### `xgrid`: batched walkers for `iv-tape` and `iv-gpu`

Extended Grid (`xgrid`, format 5W / 5X) has the same two batched tiers. As for `grid`, Lean's
batched walker does all the certificate work: it decodes the certificate bits, splits boxes, and
checks the table, fine, family, cut, monotonicity, weighted-combination and second-order leaves.
Only the natural and centred leaves (on plain atoms, inside monotonicity subtrees and on the
components of conjunctive atoms) are collected into bounded batches and handed to the flat-tape
evaluator in `c/iv_tape_batch.c`: the multithreaded CPU evaluator `rfg_iv_tape_batch_cpu` for
`iv-tape`, or the CUDA/NVRTC kernel `rfg_iv_tape_batch_gpu` for `iv-gpu`.

| file | contents |
|---|---|
| `RealFPGridX/WPureBatch.lean` | batched format-5W walker `walkWFBatch` (inside monotonicity nodes: `walkWVFBatch`); checker `checkGridWPureBatchF` parameterized by the batch evaluator; `packWData`; `checkGridWPureTape` (`iv-tape`) and `checkGridWPureGpu` (`iv-gpu`); Mathlib-free soundness `walkWFBatch_sound`, `checkGridWPureBatchF_sound`, `checkGridWPureTape_sound`, `checkGridWPureGpu_sound`, reducing an accepted batched check to `checkGridWPureF` |
| `RealFPGridX/XPureBatch.lean` | `XPDataB P Ts` (`XPData P Ts` plus the prepacked tapes, built once by `XPDataB.build`); single-tree format-5X checks `checkGridXPureTape` / `checkGridXPureGpu`; cross-tree checks `leavesOKBatch`, `leavesOKTape`, `leavesOKGpu` of a list of `(box, CLeaf)` pairs; soundness `checkGridXPureTape_sound`, `checkGridXPureGpu_sound`, `leavesOKBatch_sound`, `leavesOKTape_sound`, `leavesOKGpu_sound`, reducing to `checkGridXPureF` / `leafOKXP` |
| `RealFPGridND/CheckBatch.lean` | campaign range drivers in `RealFP.Grid.XP.ND`: `collectRangeLeaves`; `Tape.ndRange` / `Tape.ndLeafRange` (`iv-tape`) and `Gpu.ndRange` / `Gpu.ndLeafRange` (`iv-gpu`), with Mathlib-free soundness `Tape.ndRange_sound`, `Tape.ndLeafRange_sound`, `Gpu.ndRange_sound`, `Gpu.ndLeafRange_sound`, reducing to `XP.ND.ndRange` / `XP.ND.ndLeafRange` |
| `RealFPGridXSound/WPureBatch.lean` | Mathlib soundness `proveWPureTape_valid` (`iv-tape`) and `proveWPureGpu_valid` (`iv-gpu`) for format 5W, through `proveWPure_valid` |
| `RealFPGridXSound/XPureBatch.lean` | Mathlib soundness `proveXPureTape` / `proveXPureGpu` (single tree) and `proveCampaignXTape` / `proveCampaignXGpu` (cross-tree campaign leaves) for format 5X |

* **Cross-tree and cross-root batching.** A single tree may have few natural or centred leaves.
  `leavesOKBatch` therefore threads one `Array LeafTask` through all the trees of a leaf list, and
  `collectRangeLeaves` gathers the closed leaves of all roots in a root range (`ndRange`) into one
  list, so small trees and roots still fill large batches. A batch holds at most `batchCap` =
  65 536 leaves (`RealFPGridX/VPureBatch.lean`), which keeps memory bounded.
* **`sin` / `cos`.** Both `c/iv_tape_batch.c` and the GPU kernel `c/grid_gpu_kernel.cu` evaluate
  `sin` and `cos`. The CPU evaluator uses the directed C kernels `iv64_dir_sin_*` / `iv64_dir_cos_*`
  when a fast test shows that the interval avoids the extrema, and otherwise calls Lean's own
  `sin` / `cos`. The GPU kernel uses CUDA's `sin` / `cos`, widened outward by 4 ULPs, and returns
  the trivial bound `±1` on an endpoint it cannot decide. The GPU batch is sorted by atom, and the
  kernel reports the first failing leaf; every GPU leaf from that index on is then re-evaluated by
  the CPU flat-tape evaluator, so a leaf that the 4-ULP GPU `sin` / `cos` rejects but that passes
  on the CPU is still accepted. For `iv-tape`, if the parallel CPU pass fails, the whole batch is
  re-checked single-threaded with the Lean fallback available.
* **Dimension.** Under `iv-gpu` the GPU kernel handles up to 32 variables, the limit of the
  checkers (`gridMaxD`; `RFG_MAXD` in `c/grid_gpu_kernel.cu`, `RFG_IVGPU_MAXD` in `c/grid_gpu.h`),
  so every problem the checkers accept can have its batched leaves evaluated on the GPU, except
  leaves of atoms with opcodes the kernel lacks (`exp`, `log`, `atan2`, ...), which run on the CPU
  flat-tape evaluator. Without a usable CUDA GPU (or with `REALFP_NO_GPU=1`), `rfg_iv_tape_batch_gpu` falls back to
  the CPU flat-tape evaluator `rfg_iv_tape_batch_cpu` so native-mode evaluations stay consistent
  with `evalLeafBatchSpec` across GPU and CPU-only builds. The legacy `gpu` tier still uses the CPU above 16
  variables (`RFG_GPU_MAXD` = 16).
* **Axioms.** `iv-gpu` for `xgrid` uses the same single GPU axiom as `iv-gpu` for `grid`,
  `RealFP.Grid.VPure.gpu_tape_batch_trusted`; no new axiom is added. `iv-tape` adds no axiom
  beyond `native_decide`.
* **Generators.** `grid/gen_nd.py` accepts a config key `batch_ndq` and then writes check modules
  that run `XP.ND.Tape.*` or `XP.ND.Gpu.*` under `native_decide` and turn the result into the
  `XP.ND.*` statement with the `*_sound` lemmas. `sphere-packing/n6/realfp/gen_ndfull.py --iv-tape` /
  `--iv-gpu` (or `--mode iv-tape|iv-gpu`) uses this to write the campaign modules
  `RealFPGridN6NDGenTape` / `RealFPGridN6NDGenGpu` (gitignored), checked by the libraries
  `RealFPGridN6NDFullTape` / `RealFPGridN6NDFullGpu`.
* **Selection.** The `interval_grid` options `(check := iv-tape)` / `(check := iv-gpu)` and
  `REALFP_GRID_CHECK` select the `grid` walker `walkVFBatch`. For `xgrid`, call the checkers or
  drivers above, or build the generated campaign modules.

### Speed versus trust

From least to most trusted, roughly: `kernel` < `lean` < `iv` < `iv-tape` < `c` < `iv-gpu`,
`gpu`. Speed usually goes the other way. In measurements on large `grid` certificates,
`iv-tape` used about the same CPU time as `c`, and `iv-gpu` was faster than `c` on the largest
certificates (where the leaf evaluations dominate) and about as fast on small ones (where
loading and decoding dominate). Which trade-off to use is left to the user.

### `c`

The default. The C grid checker (`rfg_check_v` for `grid`, `rfg_check_w` for
`xgrid`, and so on) runs under `native_decide` and calls the C interval kernels. The
proof trusts the Lean compiler, the C grid checker and the C interval kernels. This is the
fastest CPU tier.

### `gpu`

`interval_grid (check := gpu)` proves a `grid` goal with `RealFP.Grid.proveVGpu`
(widest split rule: `proveVGpuR`), which checks the certificate with the CUDA checker `gpuCheckV`.
The GPU result is connected to the specification only by the axiom
`RealFP.Grid.gpu_check_trusted`, so every such theorem lists that axiom in `#print axioms`,
and `#grid_trust_report` lists these theorems. Without a usable GPU the check runs on the CPU
with the same proof term and the same axioms. `REALFP_GRID_CHECK=c` rechecks the same cached
certificates on the CPU without editing files. See [GPU.md](GPU.md).

### Common confusions

* **`kernel` vs `lean`.** Both run no C code. `kernel` evaluates the checker in the Lean
  *kernel* (`decide +kernel`), so nothing compiled is trusted. `lean` runs the compiled
  pure-Lean checker under `native_decide`, so the Lean compiler and its output are trusted.
  `lean` is much faster than `kernel` and handles large certificates; `kernel` gives the
  smallest trust base.
* **`lean` vs `iv`.** Both run the same pure-Lean grid checker, and neither runs a C grid
  checker such as `rfg_check_v` or `rfg_check_w`. They differ only in the interval kernels:
  pure Lean (`backendId () = 2`) for `lean`, C (`0` or `1`) for `iv`. Because the checker
  code is the same, `(check := iv)` in a pure build would in fact run pure kernels. The name
  `lean` therefore adds a check: `(check := lean)` and `REALFP_GRID_CHECK=lean` fail with an
  error if `backendId () ≠ 2`, and `campaign_lean.py --check lean` generates a `Guard.lean`
  that fails the build unless `backendId () = 2`. So `lean` never silently runs C kernels.
  `(check := iv)` does not check the backend.
* **`iv` vs `c`.** Both use the C interval kernels under `native_decide`. `iv` walks the
  certificate with the pure-Lean grid checker; `c` walks it with the C grid checker
  (`rfg_check_v`, `rfg_check_w`, …). `iv` removes the hand-written C grid checker (and
  `libm`) from the trust base, at a large cost in speed.
* **`c` vs `gpu`.** `c` checks on the CPU with `native_decide` and the C checker. `gpu`
  checks `grid` certificates with the CUDA checker and adds the explicit axiom
  `RealFP.Grid.gpu_check_trusted`, which is visible in `#print axioms`.
* **The generator is never trusted.** At every tier only the checker matters. A buggy search
  tool, a corrupted cache or a hand-edited certificate can only make a check fail.

## 4. Selecting a tier

### `interval_grid`

| tier | tactic option |
|---|---|
| `kernel` | `interval_grid (kernel := true)` |
| `lean` | `interval_grid (check := lean)` (requires `backendId () = 2`) |
| `iv` | `interval_grid (check := iv)` (legacy `(check := vpure)`) |
| `iv-tape` | `interval_grid (check := iv-tape)` |
| `c` | default; `interval_grid (check := c)` (legacy `(check := cpu)`) |
| `iv-gpu` | `interval_grid (check := iv-gpu)` |
| `gpu` | `interval_grid (check := gpu)`; `(check := auto)` uses `gpu` for certificates of at least `realfp.grid.gpuMinHex` hex digits when a GPU is usable, else `c` |

The pure-Lean checker of the tactic (`(check := iv)` / `(check := lean)`) is the `grid`
checker `RealFP.Grid.VPure.proveVPureAuto`; these options select `grid`. The certificate is
the same as for `c`, so cached certificates are reused.

Overrides for a whole file or build, without editing the tactic calls (they replace every
`(check := …)`; the environment variable takes precedence over the option):

```lean
set_option realfp.grid.check "iv"
```

```sh
REALFP_GRID_CHECK=lean lake build MyModule     # accepted: cpu, c, gpu, auto, vpure, iv, iv-tape, iv-gpu, lean
```

The option can also be set for a whole package with
`leanOptions := #[⟨`weak.realfp.grid.check, .ofString "iv"⟩]` on the `lean_lib` (or
package) in `lakefile.lean`.

### Campaigns: `grid/campaign_lean.py`

```sh
python3 grid/campaign_lean.py CAMPAIGN_DIR OUTDIR MODULE --check c      # default, tier c
python3 grid/campaign_lean.py CAMPAIGN_DIR OUTDIR MODULE --check iv     # pure-Lean checker
python3 grid/campaign_lean.py CAMPAIGN_DIR OUTDIR MODULE --check lean   # + Guard.lean
```

* `--check iv` is the same as the legacy `--pure`: the generated modules check each group
  with `RealFP.Grid.VPure.leafOKRP` / `proveCampaignRP`.
* `--check lean` is `--check iv` plus a generated `OUTDIR/Guard.lean` (imported by
  `Problem.lean`) that fails the build unless `Interval64.Directed.backendId () = 2`.
* `--pure` and `--check c` together are rejected.
* `campaign_lean.py` has no `kernel`, `iv-tape`, `iv-gpu` or `gpu` mode.

Other generators of pure-checker modules accept `--pure`, and `--backend-guard` together with
`--pure` adds the same `backendId () = 2` guard; see [PURE_LEAN.md](PURE_LEAN.md).

### The interval backend

```sh
IV64_BACKEND=pure lake build        # pure-Lean kernels (backendId () = 2)
lake build -Kbackend=pure           # same, when the core is the Lake root
```

* The backend is chosen when the core package is built. When the core is a dependency, set
  `IV64_BACKEND` in the environment: Lake does not pass `-K` options to required packages.
* Switching `IV64_BACKEND` rebuilds the core and its dependents. Use a separate checkout for
  the pure build, or run `lake clean` in the core package before switching. If a build fails
  with link errors after switching, run `lake clean` once.
* In a pure build, `native_decide` that calls a C grid checker fails, so tier `c` modules and
  pure-checker modules should not be mixed in one pure build.

## 5. Checking which tier a proof used

1. `#print axioms thm` (or `#grid_trust_report` for a file or module list):
   * only `propext`, `Classical.choice`, `Quot.sound`: tier `kernel`;
   * plus `….native_decide.ax_…`: tier `lean`, `iv`, `iv-tape` or `c` (not distinguishable here);
   * plus `RealFP.Grid.gpu_check_trusted`: tier `gpu`;
   * plus `RealFP.Grid.VPure.gpu_tape_batch_trusted`: tier `iv-gpu`.
2. `#eval Interval64.Directed.backendId ()` in the build that checked the proof: `2` means
   pure-Lean kernels, `0` or `1` means C kernels.
   `iv-tape` and `iv-gpu` are recognized by the `(check := …)` option or `REALFP_GRID_CHECK`
   used for the build (`iv-gpu` also by its axiom).
3. The checker: a proof written with `(check := iv)` / `(check := lean)`, or generated with
   `--check iv` / `--check lean` / `--pure`, uses the pure-Lean grid checker; otherwise the
   C grid checker (or the GPU checker for `gpu`).

So `native_decide` + pure-Lean checker + `backendId () = 2` is `lean`; `native_decide` +
pure-Lean checker + `backendId ()` `0`/`1` is `iv`; `native_decide` + C checker is `c`.

## 6. Legacy names and aliases

| legacy name | where | canonical tier |
|---|---|---|
| `cpu` (`(check := cpu)`, `REALFP_GRID_CHECK=cpu`) | `interval_grid` | `c` |
| `vpure` (`(check := vpure)`, `realfp.grid.check`, `REALFP_GRID_CHECK`) | `interval_grid` | `iv` in a C build, `lean` in an `IV64_BACKEND=pure` build (no backend check) |
| `--pure` | `grid/campaign_lean.py` and other generators | `iv` in a C build, `lean` in a pure build (`--backend-guard` makes it `lean`) |
| `auto` (`(check := auto)`) | `interval_grid` | `gpu` for large certificates with a usable GPU, otherwise `c` |
| choice (2) / (3) / (4) | older notes in [PURE_LEAN.md](PURE_LEAN.md) | (2) = `lean`, (3) = `iv`, (4) = `c` |

`vpure` is an internal name: `V`, `W` and `X` are the internal letters of the grid
certificate formats, and `VPure` meant "the pure-Lean checker for format V" (legacy Format 4 / 4c, now `grid`; legacy Format 5W / 5X is now `xgrid`).

## 7. See also

* [SOUNDNESS.md](SOUNDNESS.md): what kernel and native mode trust, per feature.
* [PURE_LEAN.md](PURE_LEAN.md): the pure-Lean backend, the pure-Lean grid checkers, measured cost.
* [CertificateFormats.md](CertificateFormats.md): formats, checkers, and what each check trusts.
* [GPU.md](GPU.md): the GPU search and the opt-in GPU certificate check.
* [Campaign.md](Campaign.md): campaigns and `grid/campaign_lean.py`.
