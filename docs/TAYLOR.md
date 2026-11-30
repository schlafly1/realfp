# Centred-form (first-order Taylor model) leaves for `interval_grid`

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
`#grid_export_taylor "p.problem" : stmt` (format-2 problem file for `realfp-grid`),
`grid/showcase.sh` / `grid/gen_lean.py` for split certificates (format 2 is detected from the
problem file). Without the tool the built-in Lean search (`searchGridT`) is used.

## Design: untrusted search, checked leaves

* **Certificate (format 2).** Preorder bits as in format 1, but a leaf takes two bits:
  `1` = split (variable `level mod d` at the binary64 midpoint), `00` = natural leaf,
  `01` = centred leaf. The centring is not in the certificate: every variable with
  `lo < hi` is centred at its midpoint, outermost variable first (`cenOf`). The search tool
  decides per leaf which form proves the bound (it tries the natural form first).
* **Search tool** (`realfp-grid`, untrusted): problem file version 2 (written by the tactic
  or `#grid_export_taylor`) carries one tape that computes `f`, `∂₀f, …, ∂_{d−1}f`
  (symbolic derivatives `IExpr.deriv`, compiled together so common subexpressions are
  shared) and the registers of the domain side conditions (`log`/`sqrt` arguments positive,
  divisors non-zero). CPU and CUDA engines (binary64 and binary32, JIT-compiled tapes) both
  emit format 2; `gpu64` and `cpu` give identical certificates.
* **Checker** (`c/grid_tape.c`, `rfg_check_tm`, trusted under `native_decide` exactly like
  the format-1 checker): `@[implemented_by]` of the Lean specification `checkGridTSpec`
  (`RealFPGridNative/TM.lean`), which evaluates everything with realfp's binary64 interval
  kernels. Same multithreaded walk as format 1.
* **Proof** (`RealFPGrid/TMSound.lean`, no new axioms): the specification on a `Float` box is
  shown to equal realfp's existing kernel centred form `KF.encK` (`encF_eq`), and a passing
  check becomes `KF.checkM` (`checkT3_sound`). Their soundness over `ℝ` was already proved
  (`RealFP.encK_mem`, `RealFP.checkM_sound`: Mathlib's mean value theorem with `HasDerivAt`
  for every `IExpr` node). If a side condition fails, the leaf falls back to the natural
  enclosure, so the spec is total.

## Lean API

* `RealFP.Grid.encF e k env` (`RealFPGridNative/TM.lean`): the nested centred-form enclosure
  of `e` on a `Float` box for a centring `k : CenF` (`cenOf env`: all midpoints).
* `RealFP.Grid.encF_mem` (`RealFPGrid/TMSound.lean`): **enclosure theorem**: for every
  `xs` in the box, `e.denote xs ∈ (encF e k (env.map toIC)).toSet`.
* `checkGridTSpec`, `checkT3`, `decodeGridT`, `TCert`; `proveT_le/ge` (one certificate),
  `proveTopT_le/ge` and `proveTopT2_le/ge` (split certificates).
* Higher-degree, univariate Taylor models with explicit remainders (polynomial part, `exp`,
  `sin`, `log` compositions, used for `integral_bound (precision := 128)`) already exist in
  `RealFPMathlib/I128TM.lean` (`TM`, `TMok`, `ok_add`, `ok_mul`, …).

## Benchmarks

Measured 2026-11-30 on the DGX Spark (GB10, CUDA 13; 20 CPU threads), `realfp-grid prove`,
tool-reported search time (the GPU times include about 0.9 s of CUDA start-up and JIT).
"Plain" is format 1 (natural leaves only), "Taylor" is format 2. Plain runs that needed more
than 56 GB of host memory were stopped (each run was in a 56 GB memory cgroup; without it
SIN5 at 1/64 was killed by the kernel's OOM killer at 78 GB).

| problem | plain leaves | plain GPU fp64 | Taylor leaves (centred) | Taylor GPU fp64 | Taylor CPU 20 thr |
|---|---|---|---|---|---|
| Nesbitt `[1,3]³`, margin 1/64 | 1.4·10⁵ | 0.92 s | 739 (739) | 0.92 s | 0.004 s |
| Nesbitt, 1/1024 | 4.3·10⁷ | 1.30 s | 5077 (5075) | 0.92 s | 0.024 s |
| Nesbitt, 2⁻¹⁶ | — (> 600 s) | — | 49960 (49958) | 0.84 s | 0.058 s |
| SIN5 `[0,3]⁵`, ≤ 1/16 | 3.6·10⁸ | 7.6 s | 32838 (27396) | 1.37 s | 0.12 s |
| SIN5, ≤ 1/32 | 4.3·10⁹ | 140 s | 61952 (54158) | 1.39 s | 0.18 s |
| SIN5, ≤ 1/64 | — (> 78 GB) | — | 105984 (96026) | 1.51 s | 0.24 s |
| SIN5, ≤ 1/128 | — (> 56 GB) | — | 176691 (164077) | 1.39 s | 0.35 s |
| LSE6 `[−2,2]⁶`, ≥ 1.79 − 1/32 | 5.8·10⁸ | 9.5 s | 290265 (272408) | 1.65 s | 0.21 s |
| LSE6, ≥ 1.79 − 1/64 | — (> 56 GB) | — | 481097 (462922) | 1.81 s | 0.35 s |
| LSE6, ≥ 1.79 − 1/128 | — (> 56 GB) | — | 763869 (746037) | 1.88 s | 0.53 s |
| LSE6, ≥ 1.79 (margin 0.0018) | — (> 56 GB) | — | 2.26·10⁶ (2.25·10⁶) | 1.82 s | 1.45 s |
| M6 `[−1,1]⁶`, ≥ −1/4 | 6.5·10⁹ | 132 s | 2.88·10⁶ (2.58·10⁶) | 2.14 s | 2.7 s |
| M6, ≥ −1/8 | — (> 56 GB) | — | 1.44·10⁷ (1.37·10⁷) | 4.4 s | 12.9 s |
| M6, ≥ −1/16 | — (> 56 GB) | — | 6.2·10⁷ (6.0·10⁷) | 13.0 s | 58.6 s |
| R8 `[−1,1]⁸`, ≥ −9 | 5.3·10⁹ | 161 s | 9.4·10⁸ (3.9·10⁸) | 308 s | > 600 s |

* **Same certificates:** `cpu` and `gpu64` give identical format-2 certificates; `gpu32`
  differs slightly (e.g. LSE6 1/32: 290288 instead of 290265 leaves), as for format 1.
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

## Trust and axioms

`#print axioms` of a `(taylor := true)` theorem: `propext`, `Classical.choice`, `Quot.sound`
and one `…native_decide.ax_…` per check. No `sorry`. Trusted: the Lean compiler, the C
checker (now also `leaf_cen_ok`, the iterative mirror of `encF`) and realfp's interval
kernels, as for format 1. Tests: `RealFPGridExamples/TMCheckerTests.lean` (C versus spec:
mutations and 3000 random expressions and boxes, every build), `grid/tests/ToolTest.lean`
with `RFG_TAYLOR=1` (tool certificates on random elementary problems; 249 problems, 0
rejected) and `grid/tests/TaylorToolTest.lean` (end to end, and the threaded C path against
the spec on a 37 kB certificate and 39 mutants).

## Limitations

* **First order only.** No second-order (Hessian) or degree-k multivariate Taylor models;
  for very flat minima with tiny margins the leaf count still grows like `(1/δ)^(d/2)`.
* **Cost per box.** A centred leaf evaluates `d + 1` tapes (`f` and the gradient); for
  high-degree polynomials on wide boxes the gradient enclosure is poor and centring rarely
  helps (R8: see the table), so `(taylor := true)` can be slower than plain.
* **Fixed centring.** Midpoints, all variables, fixed order; no per-leaf choice of centre.
* **Domain conditions.** Functions without a derivative rule in realfp's kernel (`abs`,
  `atan2`, `ext`) make every centred leaf fall back to natural.
* Everything else (16 variables, tape sizes, `native_decide`) as in [GPU.md](GPU.md#limitations).
