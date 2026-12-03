# RealFPGridShowcase

These are big `interval_grid` proofs, built only by `grid/showcase.sh`; they are not part of
any default build. The timings and the background are in
[docs/GPU.md](../../docs/GPU.md#showcases-and-timings).

| file | theorem | how to build | measured on DGX Spark |
|---|---|---|---|
| `R8.lean` | `r8_ge`: `Σᵢ T₄(xᵢ)T₄(xᵢ₊₁) ≥ −9` on `[−1, 1]⁸`, 5.3·10⁹ leaves | `grid/showcase.sh r8 R8 16 8 gpu64` | 611 s total |
| `M6.lean` | `m6_ge`: Reznick's AM–GM form `≥ −1/4` on `[−1, 1]⁶`, 6.5·10⁹ leaves | `grid/showcase.sh m6 M6 16 8 gpu64` | 464 s total |
| `LSE6.lean` | `lse6_ge`: `log Σ exp xᵢ − mean ≥ 1.79 − 1/32` on `[−2, 2]⁶`, 5.8·10⁸ leaves | `grid/showcase.sh lse6 LSE6 16 8 gpu64` | 125 s total |
| `SIN5.lean` | `sin5_le`: `Σ sin xᵢ − 5 sin(mean) ≤ 1/16` on `[0, 3]⁵`, 3.6·10⁸ leaves | `grid/showcase.sh sin5 SIN5 16 8 gpu64` | 184 s total |
| `Taylor.lean` | `lse6_ge_tm`, `sin5_le_tm`, `m6_ge_tm`, `nesbitt_tm` (margin 2⁻¹⁶) with centred-form leaves ([docs/TAYLOR.md](../../docs/TAYLOR.md)) | `lake build RealFPGridShowcase.Taylor` (needs `realfp-grid`) | see docs/TAYLOR.md |
| [`experimental/grid-split-q2/…/LSE6Q2.lean`](../../experimental/grid-split-q2/README.md) | `lse6_ge_q2_split`: LSE6 `≥ 1.79` (margin 0.0018), split format-3 (second-order) certificate, 4.1·10⁵ leaves | `grid/showcase.sh lse6_d0_q2 LSE6Q2 12 6 cpu` | 40 s total (x86 box, CPU) |
| [`experimental/grid-split-q2/…/M6Q2.lean`](../../experimental/grid-split-q2/README.md) | `m6_ge_q2_split`: M6 `≥ −1/32`, split format-3 certificate, 8.0·10⁷ leaves | `grid/showcase.sh m6_d32_q2 M6Q2 16 8 gpu64` | 114 s total |
| `Nesbitt.lean` | `nesbitt_split`: the split workflow on a small problem | `grid/showcase.sh nesbitt Nesbitt 9 3` | 13.6 s (x86 box, CPU) |

* **Problem files:** `Export.lean` writes them (`#grid_export`) into `problems/`.
* **Generated files:** they go to `Gen/` (git-ignored, 2.7–3.1 GB for R8 and M6, 0.26–0.52 GB for SIN5 and LSE6). They are
  untrusted, because Lean checks everything.
* **Axioms:** `#print axioms r8_ge` (and `m6_ge`, `lse6_ge`, `sin5_le`) lists `propext`, `Classical.choice`,
  `Quot.sound` and 256 `…native_decide.ax_…` axioms, one per group module. No `sorry`.
