# `iv-gpu` Speedup & Precision Experiments (Dec 20, 2026)

Copyright (c) 2026 Roger Schlafly.

Summary of two standalone benchmark experiments on `iv-gpu` run on `aegis` (Win11 + WSL2 Ubuntu x86_64, Intel i9-14900F 32 threads, 31 GiB RAM, NVIDIA RTX 4080 SUPER `sm_89`, CUDA 12.9, Lean 4.36.0) using four real Kepler certificates (37.6M leaves total):

- `p_7175074394` — 4D, 133,758 leaves (polynomial)
- `p_OXLZLEZ_6346351218_4_28` — 6D, 156,145 leaves (6 `atan` + 1 `acos`)
- `p_ZTGIJCF4_0_1_0_0_1821661595_split_1_4` — 6D, 1,479,007 leaves (`atan` + `acos`)
- `p_8248508703` — 6D, 35,843,424 leaves (3 `atan` + 1 `acos`)

None of these changes were merged into the library; raw prototype files and logs remain in `~/grok/fp32-bench-keep` and `~/grok/ivgpu-opt` on `aegis`.

---

## 1. FP32 Fast-Path + FP64 Fallback (Standalone CUDA Kernel)

`iv-gpu` uses 64-bit (`double`) directed-rounding CUDA intrinsics and double-double CORE-MATH `atan`/`acos`. To test whether an FP32 fast-path with FP64 fallback for inconclusive leaves would speed up GPU leaf evaluation, we built a standalone CUDA harness using `atanf`/`acosf` widened by 4 FP32 ULPs and per-batch FP64 fallback:

| Certificate | Leaves | FP32 Pass | FP64 Only | FP32 Only | FP32 + Fallback | Speedup |
|---|---:|---:|---:|---:|---:|---:|
| `p_7175074394` | 133,758 | 99.86% (181 fallback) | 1.91 ms | 0.67 ms | 1.42 ms | **1.34×** |
| `p_OXLZLEZ_6346351218_4_28` | 156,145 | 95.90% (6,407 fallback) | 38.40 ms | 10.61 ms | 40.57 ms | **0.95×** |
| `p_ZTGIJCF4_0_1_0_0_1821661595_split_1_4` | 1,479,007 | 98.82% (17,489 fallback) | 357.69 ms | 82.84 ms | 344.04 ms | **1.04×** |
| `p_8248508703` | 35,843,424 | 99.91% (31,702 fallback) | 4,455.2 ms | 1,527.9 ms | 5,411.9 ms | **0.82×** |

Soundness checks found 0 false positives, 0 fallback failures, and 0 enclosure containment violations.

**Takeaways:**
- FP32 alone was only 2.9×–4.3× faster (not 32×) because the kernel is local-memory bound by the per-thread register array `iv regs[MAXN]` (up to ~34 KB/thread).
- Per-batch FP64 fallback erased the FP32 gain.
- Profiling the real Lean `iv-gpu` checker showed GPU time is only 3%–25% of total check time (on `p_8248508703`: ~29.5 s GPU out of ~120 s check / ~125 s wall; Lean's single-threaded tree walk takes ~90 s), and the GPU downclocks from 2,790 MHz to ~285–840 MHz during CPU gaps.

---

## 2. Three End-to-End `iv-gpu` Speedup Prototypes

We then prototyped and benchmarked three end-to-end changes inside Lean's `iv-gpu` checker (`RealFPGridX/VPureBatch.lean`, `RealFPGridXSound/VPureBatch.lean`, `iv_tape_batch.c`, `grid_gpu_kernel.cu/.h`):

- **Opt A (larger / async GPU batches):** batch caps `262k` and `524k` vs. default `65k`, plus async GPU dispatch (`walkVFBatchAsync`) to overlap GPU batch execution with Lean's tree walk.
- **Opt B (tape register reuse):** liveness-based slot reuse to shrink per-thread `regs[]` local memory (`1410 → 183` slots on `p_OXLZLEZ…4_28`, `737 → 104` on `p_8248508703`).
- **Opt C (parallel Lean tree walk):** splitting top tree levels with `Task.spawn` (`Par3`, `Par6`, `Par10`) with a sorry-free soundness proof (`checkGridVPureParF_sound`).

Check times in seconds (wall time in parentheses; `ZTGIJ…1_4` = `p_ZTGIJCF4_0_1_0_0_1821661595_split_1_4`):

| Variant | `p_8248508703` | `ZTGIJ…1_4` | `p_OXLZLEZ…4_28` | `p_7175074394` |
|---|---|---|---|---|
| `iv-gpu` baseline | 127.5 (133.0) | 4.58 (11.80) | 1.61 (8.28) | 1.68 (10.16) |
| `iv-tape` baseline | 273.6 (279.1) | 19.8 (27.1) | 1.68 (8.39) | 0.63 (4.54) |
| Rebuilt baseline (`B0`, reuse off) | 118.5 / 120.6 / 119.3; later 91.9 | 4.39 / 4.38 / 4.44; later 3.93 | 1.60 (8.09) | 1.62 (5.52) |
| **Opt B**, register reuse on | 141.4 / 142.2 / 142.2 | 4.43 / 4.32 / 4.45 | 0.72 (7.26) | 1.52 (5.38) |
| **Opt A**, batch `262k` | 187.2 (193.8) | 8.03 (20.3) | — | — |
| **Opt A**, batch `524k` | 127.3 (134.7) | 4.41 (11.40) | — | — |
| Sync reference (`65k`) | 118.3; later 90.9 | 4.46; 4.06 | 0.83 (7.47) | 0.77 (4.70) |
| **Opt A**, async GPU dispatch (`65k`) | 92.4 / 91.5; later 120.8 / 119.5 / 91.6 | 3.98 / 3.95; 4.50 / 4.47 | 0.66 (7.21); 0.82 | 0.52 (4.43); 0.76 |
| **Opt C**, `Par3` | 115.0 (120.4) | 4.45 (11.42) | — | — |
| **Opt C**, `Par6` | 118.5 (123.8) | 4.74 (11.70) | 1.07 (7.65) | 0.82 (4.73) |
| **Opt C**, `Par10` | 127.3 (132.7); CPU eval 127.1 | 8.40 (15.36) | — | — |
| Combined A+B+C | not measured | not measured | — | — |

**Axioms:** All 54 successful `iv-gpu` runs verified with 0 `sorry` and only `[propext, Classical.choice, Quot.sound, RealFP.Grid.VPure.gpu_tape_batch_trusted]` plus each certificate's `native_decide` axiom.

**Findings:**
- **Bimodal timing noise:** `p_8248508703` ran in two distinct speed bands (~91 s vs. ~119–127 s) on identical code, so sub-25% single-run differences on that certificate are not reliable.
- **Opt B (register reuse):** Helped `p_OXLZLEZ…4_28` (`1.60 s → 0.72 s`), but regressed `p_8248508703` (`~119 s → ~142 s`, GPU time `~30.5 s → ~52.8 s`).
- **Opt A (larger / async batches):** `262k` was slower, `524k` was flat vs. `65k`, and async GPU dispatch matched the sync reference within each speed band.
- **Opt C (parallel tree walk):** No speedup at depths 3 or 6, and slower at depth 10 because each parallel subtree flushed its own smaller GPU batch (`547 → 1289` batches on `p_8248508703`, `23 → 1024` on `ZTGIJ…1_4`), spawning requires a serial left-subtree bit-scan (`endPosS`) to locate the right child, and `Task.spawn` ran single-threaded even in standalone compiled tests at default, max, and dedicated priorities.
- **Conclusion:** None of the three prototypes is worth merging into production `realfp` as-is.
