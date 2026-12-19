# Taylor-model leaves (order 1 and 2) for `interval_grid`

These leaves belong to Core Grid (`grid`). This page uses the legacy wire-format numbers where it
describes bit layouts: "format 1" is plain `grid` bisection (natural leaves only), "format 2" adds
centred-form leaves and "format 3" second-order leaves ([CertificateFormats.md §1.0](CertificateFormats.md#10-names-core-grid-grid-and-extended-grid-xgrid)).

`interval_grid (taylor := true)` proves the same goals as plain `interval_grid`
([GPU.md](GPU.md)), but a leaf of the bisection certificate may enclose `f` by the
**nested mean-value form** instead of the natural interval extension:

```
f(X) ⊆ f(X₁..X_{d−1}, m₀) + ∂₀f(X)·(X₀ − m₀)        (centre variable 0, then recurse)
     ⊆ f(m) + Σᵢ ∂ᵢf(X[0..i−1 := m])·(Xᵢ − mᵢ)
```

with `mᵢ` the binary64 midpoint of `Xᵢ`. This is a first-order Taylor model whose remainder is
absorbed into the interval gradient. Its overestimation shrinks like `width²` instead of
`width`, so near a minimum or maximum the number of leaves drops from `≈ (1/δ)^(d/2)·…` to
something close to the number of boxes needed to *see* the extremum. For inequalities with a
small margin δ (Jensen-type bounds, equality on a whole manifold) this is 10²–10⁵× fewer
leaves.

```lean
import RealFPGrid

theorem lse3_ge : ∀ x ∈ Set.Icc (-2 : ℝ) 2, ∀ y ∈ Set.Icc (-2 : ℝ) 2, ∀ z ∈ Set.Icc (-2 : ℝ) 2,
    (109 / 100 - 1 / 64 : ℝ) ≤ Real.log (Real.exp x + Real.exp y + Real.exp z) - (x + y + z) / 3 := by
  interval_grid (taylor := true)            -- 3243 boxes; plain bisection: 326905
```

Everything else is as in [GPU.md](GPU.md): `(tool := …)`, `(cert := "file")`,
`#grid_export_taylor "p.problem" : stmt` (centred-form `grid` problem file for `realfp-grid`),
`grid/showcase.sh` / `grid/gen_lean.py` for split certificates (centred-form and second-order `grid` problems are detected from the
problem file). Without the tool the built-in Lean search (`searchGridT`) is used.

## Design: untrusted search, checked leaves

* **Certificate (format 2)** (all formats: [CertificateFormats.md](CertificateFormats.md)). Preorder bits as in format 1, but a leaf takes two bits:
  `1` = split (variable `level mod d` at the binary64 midpoint), `00` = natural leaf,
  `01` = centred leaf. The centring is not in the certificate: every variable with
  `lo < hi` is centred at its midpoint, outermost variable first (`cenOf`). The search tool
  decides per leaf which form proves the bound (it tries the natural form first).
* **Search tool** (`realfp-grid`, untrusted): problem file version 2 (written by the tactic
  or `#grid_export_taylor`) carries one tape that computes `f`, `∂₀f, …, ∂_{d−1}f`
  (symbolic derivatives `IExpr.deriv`, compiled together so common subexpressions are
  shared) and the registers of the domain side conditions (`log`/`sqrt` arguments positive,
  divisors non-zero). CPU and CUDA engines (binary64 and binary32, JIT-compiled tapes) both
  emit centred-form certificates; `gpu64` and `cpu` give identical certificates.
* **Checker** (`c/grid_tape.c`, `rfg_check_tm`, trusted under `native_decide` exactly like
  the plain-bisection `grid` checker): `@[implemented_by]` of the Lean specification `checkGridTSpec`
  (`RealFPGridNative/TM.lean`), which evaluates everything with realfp's binary64 interval
  kernels. Same multithreaded walk as plain `grid` bisection.
* **Proof** (`RealFPGrid/TMSound.lean`, no new axioms): the specification on a `Float` box is
  shown to equal realfp's existing kernel centred form `KF.encK` (`encF_eq`), and a passing
  check becomes `KF.checkM` (`checkT3_sound`). Their soundness over `ℝ` was already proved
  (`RealFP.encK_mem`, `RealFP.checkM_sound`: Mathlib's mean value theorem with `HasDerivAt`
  for every `IExpr` node). If a side condition fails, the leaf falls back to the natural
  enclosure, so the spec is total.

## Second-order leaves: `(taylor := 2)`

`interval_grid (taylor := 2)` (second-order `grid` certificate, `#grid_export_taylor2`) additionally
allows a **second-order leaf**. With `p` the centre of the box (binary64 midpoint of every
non-degenerate side) and `u = x − p`,

```
f(x) = f(p) + Σₖ gₖ uₖ + ½ uᵀ S u,      gₖ = ∂ₖf(p),  Sₖⱼ ∈ ∂ₖ∂ⱼf(X)  (interval Hessian on the box)
s·uᵀSu ≥ Σₖ aₖ uₖ²,                    aₖ = s·Sₖₖ − Σ_{j≠k} |Sₖⱼ|       (Gershgorin; s = ±1)
s·(f(x) − f(p)) ≥ Σₖ tₖ,  tₖ = −gₖ²/(2aₖ) if aₖ > 0 (completed square), else s·gₖuₖ + ½aₖuₖ²
```

The leaf checks the goal on the enclosure of `f(p) + s·Σₖ tₖ`. Cost: one tape evaluation on
the box (`f`, gradient, the `d(d+1)/2` distinct Hessian entries and all side conditions, compiled
into one tape with shared subexpressions) and one at the centre, plus `O(d²)` interval
operations; no matrix factorisation. Where the Hessian is diagonally dominant and positive
(isolated, well-conditioned minima) the error is `O(width³)` instead of `O(width²)`.

* **Certificate (format 3):** `1` split, leaves `000` natural, `001` centred (format 2),
  `010` second order (`011` is invalid and rejected). The tool tries natural, centred, then
  second order.
* **Spec** `RealFPGridNative/TM2.lean` (`q2F`, `checkQ`, `checkGridQSpec`); every interval is
  computed with `evalFE` on compiled `IExpr`s (`rowA`, `termE`, `bE`), so the C checker
  (`rfg_check_q2`, `leaf_q2_ok` in `c/grid_tape.c`) mirrors it operation for operation.
* **Proof** `RealFPGrid/TM2Sound.lean`, standard axioms only:
  * `gersh`: `Σₖ (Sₖₖ − Σ_{j≠k}|Sₖⱼ|) uₖ² ≤ uᵀSu` for symmetric `S`;
  * `term_le`: completing the square;
  * `q2F_sound`: an accepted leaf proves the goal on its box. The expansion
    `2(f(x) − f(p)) = 2∇f(p)·u + uᵀSu` with symmetric `S` inside the Hessian enclosures is
    `RealFP.touch_expand_gen` (Taylor with remainder coordinate by coordinate, from Mathlib's
    mean value theorems), needing the side conditions of `f` and every `∂ₖf` on the box;
  * `checkQ_sound`, `proveQ_le` / `proveQ_ge` (entry points of the tactic).
* **Tool:** problem version 3 (`outs` = `f`, gradient, row-major Hessian; `econds`;
  `q2consts`), CPU and CUDA/NVRTC engines (`q2_enc` in `grid/src/ops.hpp`); `cpu` and `gpu64`
  give identical certificates.
* **Tests:** `RealFPGridExamples/Q2CheckerTests.lean` (C vs spec: mutations of five
  certificates, 2000 random expressions × 5 certificates incl. all-second-order trees, every
  build), `RealFPGridExamples/Taylor2.lean`, `grid/tests/ToolTest.lean` with `RFG_TAYLOR=2`
  (328 problems, 200 certificates, 0 rejected), `grid/tests/TaylorToolTest.lean` (second-order
  threaded checker vs spec, 21.7 k hex digits, 40 mutants, 0 disagreements).
* **Showcase** `RealFPGridShowcase/Taylor2.lean`: LSE6 with margin 0.0018, SIN5 1/128,
  Nesbitt 2⁻²⁰; `lake build RealFPGridShowcase.Taylor2` takes 7.6 s on the box (CPU search
  included).

## Lean API

* `RealFP.Grid.encF e k env` (`RealFPGridNative/TM.lean`): the nested centred-form enclosure
  of `e` on a `Float` box for a centring `k : CenF` (`cenOf env`: all midpoints).
* `RealFP.Grid.encF_mem` (`RealFPGrid/TMSound.lean`): **enclosure theorem**: for every
  `xs` in the box, `e.denote xs ∈ (encF e k (env.map toIC)).toSet`.
* `checkGridTSpec`, `checkT3`, `decodeGridT`, `TCert`; `proveT_le/ge` (one certificate),
  `proveTopT_le/ge` and `proveTopT2_le/ge` (split certificates).
* Second-order leaves (`RealFPGridNative/TM2.lean`, `RealFPGrid/TM2Sound.lean`): `checkGridQSpec`,
  `checkQ`, `decodeGridQ`, `QCert`; `proveQ_le/ge` (one certificate). Split certificates are
  **experimental** and live in `experimental/grid-split-q2` (library `RealFPGridSplitQ2`):
  `Top.toCertQ`, `Job.checkQ`, `Top.soundQ` (sub-checks), `TopQ` / `TopQ.sound` (glue),
  `proveTopQ_le/ge` and `proveTopQ2_le/ge`.
* Higher-degree, univariate Taylor models with explicit remainders (polynomial part, `exp`,
  `sin`, `log` compositions, used for `integral_bound (precision := 128)`) already exist in
  `RealFPMathlib/I128TM.lean` (`TM`, `TMok`, `ok_add`, `ok_mul`, …).

## Benchmarks

Measured 2026-11-30 on the DGX Spark (GB10, CUDA 13; 20 CPU threads), `realfp-grid prove`,
tool-reported search time (the GPU times include about 0.9 s of CUDA start-up and JIT).
"Plain" is plain `grid` bisection (natural leaves only), "Taylor" is `grid` with centred-form leaves. Plain runs that needed more
than 56 GB of host memory were stopped (each run was in a 56 GB memory cgroup; without it
SIN5 at 1/64 was killed by the kernel's OOM killer at 78 GB).

Leaves of the certificate; times are tool-reported search times, GPU fp64 / CPU 20 threads.
Order 2 measured the same day with the same setup (one GPU process at a time, 56 GB cgroup).

| problem | plain leaves (GPU) | order 1 leaves (GPU / CPU) | order 2 leaves (GPU / CPU) |
|---|---|---|---|
| Nesbitt `[1,3]³`, margin 1/64 | 1.4·10⁵ (0.92 s) | 739 (0.92 s / 0.004 s) | 236 (0.84 s / 0.003 s) |
| Nesbitt, 1/1024 | 4.3·10⁷ (1.30 s) | 5077 (0.92 / 0.024 s) | 1063 (0.96 / 0.012 s) |
| Nesbitt, 2⁻¹⁶ | — (> 600 s) | 49960 (0.84 / 0.058 s) | 6969 (0.94 / 0.060 s) |
| SIN5 `[0,3]⁵`, ≤ 1/16 | 3.6·10⁸ (7.6 s) | 32838 (1.37 / 0.12 s) | 9925 (1.49 / 0.20 s) |
| SIN5, ≤ 1/32 | 4.3·10⁹ (140 s) | 61952 (1.39 / 0.18 s) | 19759 (1.54 / 0.22 s) |
| SIN5, ≤ 1/64 | — (> 78 GB) | 105984 (1.51 / 0.24 s) | 44040 (1.51 / 0.23 s) |
| SIN5, ≤ 1/128 | — (> 56 GB) | 176691 (1.39 / 0.35 s) | 73617 (1.51 / 0.31 s) |
| LSE6 `[−2,2]⁶`, ≥ 1.79 − 1/32 | 5.8·10⁸ (9.5 s) | 290265 (1.65 / 0.21 s) | 135261 (1.79 / 0.21 s) |
| LSE6, ≥ 1.79 − 1/64 | — (> 56 GB) | 481097 (1.81 / 0.35 s) | 186314 (1.80 / 0.26 s) |
| LSE6, ≥ 1.79 − 1/128 | — (> 56 GB) | 763869 (1.88 / 0.53 s) | 230335 (1.82 / 0.33 s) |
| LSE6, ≥ 1.79 (margin 0.0018) | — (> 56 GB) | 2.26·10⁶ (1.82 / 1.45 s) | 4.11·10⁵ (1.68 / 0.52 s) |
| M6 `[−1,1]⁶`, ≥ −1/4 | 6.5·10⁹ (132 s) | 2.88·10⁶ (2.14 / 2.7 s) | 1.64·10⁶ (2.30 / 2.37 s) |
| M6, ≥ −1/8 | — (> 56 GB) | 1.44·10⁷ (4.4 / 12.9 s) | 6.92·10⁶ (3.79 / 9.27 s) |
| M6, ≥ −1/16 | — (> 56 GB) | 6.2·10⁷ (13.0 / 58.6 s) | 2.55·10⁷ (9.71 / 33.6 s) |
| M6, ≥ −1/32 | — | 2.35·10⁸ (43.7 s / —) | 7.99·10⁷ (26.6 / 112 s) |
| M6, ≥ −1/64 | — | 7.43·10⁸ (136 s / —) | 2.18·10⁸ (69.6 / 318 s) |
| R8 `[−1,1]⁸`, ≥ −9 | 5.3·10⁹ (161 s) | 9.4·10⁸ (308 s / > 600 s) | 6.40·10⁸ (293 s / > 600 s) |
| R8, ≥ −8.5 | — (> 56 GB) | 1.41·10⁹ (450 s) | 8.81·10⁸ (387 s) |
| R8, ≥ −8.25 | — | not run | 1.12·10⁹ (486 s) |
| R8, ≥ −8.1 | — | not run | — (> 600 s) |

* **Same certificates:** `cpu` and `gpu64` give identical centred-form certificates; `gpu32`
  differs slightly (e.g. LSE6 1/32: 290288 instead of 290265 leaves), as for plain `grid` bisection.
* **R8 (order 2):** only 1.5× fewer leaves than order 1 (−9: 6.4·10⁸ vs 9.4·10⁸, 293 s vs
  308 s on the GPU); the interval Hessian of the degree-16 products is too wide on the boxes
  where the bound is tight, so only 22–25% of the leaves are second order.
* **R8 is the exception.** The gradient of a product of degree-4 Chebyshev polynomials is
  badly over-estimated on wide boxes, so only 42% of the leaves are centred, and each box
  costs `d + 1 = 9` tape evaluations: 5.7× fewer leaves but 1.9× slower. Use plain
  bisection for such problems (or try both with `(explore := true)` first).
* **Lean side** (box, x86-64, single `native_decide`): checking the Taylor certificates takes
  0.3 s (LSE6 1/32), 1.3 s (SIN5 1/16) and 4.4 s (M6 −1/4).
  `lake build RealFPGridShowcase.Taylor` (four theorems: LSE6, SIN5, M6, Nesbitt 2⁻¹⁶,
  including the CPU search on 8 threads) takes 19 s; the plain showcases need the split
  workflow with 256 parallel modules and take 2–10 minutes each on the Spark
  ([GPU.md](GPU.md#showcases-and-timings)).
* **Built-in Lean search** (no tool, `RealFPGridExamples/Taylor.lean`): Nesbitt 1/64
  13099 → 1477 boxes, power means 54761 → 219, LSE3 1/64 326905 → 3243.

## Split second-order `grid` certificates (experimental)

Moved to [`experimental/grid-split-q2`](../experimental/grid-split-q2/README.md) (library
`RealFPGridSplitQ2`, not a default target; same definitions and proofs, see the README there for
why). `grid/showcase.sh` / `grid/gen_lean.py` accept version-3 problems (`#grid_export_taylor2`)
exactly as for plain and centred-form `grid` problems: the tool cuts the certificate at depth `K` into sub-checks
(`Job.checkQ`, one `native_decide` per group module, glued in the module by `Top.soundQ`),
and `Main.lean` glues the groups with `TopQ` and `proveTopQ2_le/ge`. The version of the
split certificate must match the problem file.

| problem | leaves | search | sub-checks ([4]) | glue ([5]) | theorem ([6]) | single certificate |
|---|---|---|---|---|---|---|
| LSE6 ≥ 1.79 on `[−2, 2]⁶` (`LSE6Q2`, `K=12`, 64 groups, box CPU) | 4.1·10⁵ | 1.7 s | 16.2 s | 4.3 s | 4.3 s | check 0.27 s, file 5.2 s |
| M6 ≥ −1/32 (`M6Q2`, `K=16`, 256 groups, Spark GPU) | 8.0·10⁷ | 34.9 s | 63.7 s | 4.7 s | 4.6 s | check 32.6 s, file 37.3 s, 3.9 GB |

Splitting does not make these faster: the single-certificate C check is already threaded,
and the split flow adds one Lean process per group. Its use is memory and size: each group
module holds 1/256 of the certificate, and the theorem file only glues. A single check's
memory grows with the certificate (3.9 GB peak at 8·10⁷ leaves), so the split flow is the
route for certificates too large for one process. `experimental/grid-split-q2/RealFPGridSplitQ2/LSE6Q2.lean`,
`M6Q2.lean`; test `splitTestQ` / `quadTop_sound` in `.../RealFPGridSplitQ2/SplitTests.lean`.

## Trust and axioms

`#print axioms` of a `(taylor := true)` theorem: `propext`, `Classical.choice`, `Quot.sound`
and one `…native_decide.ax_…` per check. No `sorry`. Trusted: the Lean compiler, the C
checker (now also `leaf_cen_ok`, the iterative mirror of `encF`) and realfp's interval
kernels, as for plain `grid` bisection. Tests: `RealFPGridExamples/TMCheckerTests.lean` (C versus spec:
mutations and 3000 random expressions and boxes, every build), `grid/tests/ToolTest.lean`
with `RFG_TAYLOR=1` (tool certificates on random elementary problems; 249 problems, 0
rejected) and `grid/tests/TaylorToolTest.lean` (end to end, and the threaded C path against
the spec on a 37 kB certificate and 39 mutants).

## Limitations

* **Order 2 is Gershgorin-limited.** The Hessian bound is cheap but weak when the Hessian is
  not diagonally dominant (expanded Rosenbrock, built-in search, margin 10⁻⁶: 13943 → 10167
  boxes only) or singular at the minimum (LSE on the diagonal, M6 on its zero set): there the
  gain is 2–5× rather than the 5–7× of Nesbitt/LSE6 at margin 0.0018, and the leaf count
  still grows polynomially in `1/δ`. No scaled Gershgorin, LDLᵀ/eigenvalue bounds or
  degree > 2 multivariate models.
* **Split second-order certificates are for memory, not speed** (see the table above); on the Spark a
  single check of an 8·10⁷-leaf certificate is twice as fast as the split flow.
* **Cost per box.** A centred leaf evaluates `d + 1` tapes (`f` and the gradient); for
  high-degree polynomials on wide boxes the gradient enclosure is poor and centring rarely
  helps (R8: see the table), so `(taylor := true)` can be slower than plain.
* **Fixed centring.** Midpoints, all variables, fixed order; no per-leaf choice of centre.
* **Cost per second-order leaf.** The tape includes the symbolic Hessian (`d²` outputs; R8:
  212 instead of 131 instructions), so a second-order attempt costs about two order-1
  attempts; it is only tried after the natural and centred forms fail.
* **Domain conditions.** Functions without a derivative rule in realfp's kernel (`abs`,
  `atan2`, `ext`) make every centred leaf fall back to natural.
* Everything else (32 variables, tape sizes, `native_decide`) as in [GPU.md](GPU.md#limitations).
