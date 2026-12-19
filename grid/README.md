# realfp-grid: the search tool for `interval_grid`

This is an untrusted, standalone program. It finds bisection certificates for
`RealFP.Grid` and explores minima and maxima. Its output is only a hint; Lean re-checks
everything. See [docs/GPU.md](../docs/GPU.md) for when to use it, the trust base, and the
workflow.

```
grid/build.sh                    # CUDA if nvcc is on PATH, else CPU only → grid/build/realfp-grid
                                 # libcuda: /usr/lib/wsl/lib, toolkit lib64/stubs, RFG_CUDA_LIBDIR
realfp-grid info
realfp-grid prove PROBLEM -o CERT [--engine auto|cpu|gpu|gpu32|gpu64] [--depth N]
                  [--max-boxes N] [--cap N] [--threads N] [--split K] [-v]
realfp-grid split PROBLEM CERT K -o SPLITCERT
realfp-grid minmax PROBLEM [--max] [--engine E] [--depth N] [--cap N] [--tol X] [--time S]
realfp-grid batch LIST [--resume] [--journal FILE] [prove options]   # LIST lines: PROBLEM CERT [prove options]
realfp-grid verify FILE... [--problem PROBLEM] [--replay] [--sealed]   # docs/Campaign.md
realfp-grid verify CERT --problem P --depth K --count-subtrees   # count depth-K frontier subtrees
realfp-grid verify CERT --problem P --depth K --begin B --end E --replay  # verify slice [B, E)
python3 grid/shard_lean.py P CERT OUTDIR MODULE --depth K --shards S --check c|iv|lean
realfp-grid campaign init|run|status|check|manifest DIR ...           # multi-pass, docs/Campaign.md
realfp-grid manifest -o MANIFEST FILE...
grid/showcase.sh NAME MODULE K [K1] [ENGINE]   # big certificates → Lean theorem (docs/GPU.md)
```

* **Certificate files** are sealed: written atomically, with a `# sha256` trailer line and a
  `FILE.sha256` sidecar ([docs/Campaign.md](../docs/Campaign.md)); `verify` checks them, decodes
  the tree as the checker does, and can replay every leaf test (`tests/persist_test.sh`).
* **Problem files:** written by `interval_grid (export := "P.problem")` or by
  `#grid_export "P.problem" : statement`. The format is text: dimension, box (binary64
  bits), goal and constant, constants, and the tape. It is documented in
  `src/problem.cpp`.
* **Engines:**
  * `cpu`: binary64, all cores, the same arithmetic as the checker.
  * `gpu64`: CUDA binary64 with directed rounding (`__dadd_rd`, …).
  * `gpu32`: CUDA binary32, outward-rounded. It is faster, but its enclosures are wider, so
    a certificate may have more boxes. The certificate still has to pass the binary64
    checker.

  On the GPU, the tape is compiled with NVRTC into straight-line code. `RFG_NOJIT=1` uses
  the interpreter instead. The PTX is cached in `$RFG_JIT_CACHE` (default
  `$XDG_CACHE_HOME/realfp-grid` or `~/.cache/realfp-grid`; `off` disables it), keyed by the
  source, the GPU architecture and the NVRTC version. `grid` (Core Grid) problems compile their
  disjuncts' tapes in parallel.
* **Batch mode:** `realfp-grid batch LIST` runs `prove` on every line of LIST
  (`PROBLEM CERT [options]`; options after LIST apply to all lines) in one process: the
  CUDA context and the compiled tapes are shared, so the per-run start-up cost (about 1 s
  on a GB10) is paid once. It prints one result per problem and a summary; exit code 0 if
  all were proved.
* **Elementary functions** (tape op 9 `fn k`, 10 `abs`, 11 `inv`, 12 `atan2`): libm (`cpu`)
  or CUDA (`gpu64`, `gpu32`) results rounded to nearest, widened by 4 ulp (binary64) or 6 ulp
  (binary32); critical points of `sin` / `cos` and poles of `tan` are excluded only with a
  margin. These enclosures contain the checker's (which uses CORE-MATH with directed
  rounding), so certificates pass it, but they can be a little larger than necessary.
  `tests/ToolTest.lean` checks tool certificates against the checker on random problems
  (`cd RealFPMathlib && RFG_ENGINE=gpu64 lake lean ../grid/tests/ToolTest.lean`).
* **Identical certificates:** every engine walks the same tree as the checker (midpoint
  `lo·0.5 + hi·0.5` in binary64, split variable `level mod d`). For polynomial / rational /
  `√` problems, `cpu` and `gpu64` give bit-identical certificates, and so does `gpu32` on R8.
* **Memory:** a level that does not fit in the frontier capacity (`--cap`, chosen from the
  GPU memory by default) is finished in chunks of its remaining boxes, without redoing work.
* **Measured (DGX Spark GB10):** R8 ≥ −9 (1.07·10¹⁰ nodes) takes 112 s on gpu32, 176 s on
  gpu64, and 914 s on 20 CPU threads. M6 ≥ −1/4 (1.3·10¹⁰ nodes) takes 90 s, 129 s, and
  817 s. The full tables, and the times for the Lean proofs, are in
  [docs/GPU.md](../docs/GPU.md#showcases-and-timings).
* **Sources:**
  * `src/ops.hpp`: the interval operations and tape evaluation (templated over policies);
  * `src/cpu.cpp`, `src/gpu.cu`, `src/gpu_pol.hpp`: the engines;
  * `src/main.cpp`: the drivers;
  * `gen_lean.py`: the Lean generator for split certificates.
