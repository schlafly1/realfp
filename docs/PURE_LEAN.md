# The pure-Lean backend (no C compiler, no loadable library)

realfp normally gets its speed from small C kernels (AVX-512 embedded rounding, or round-to-nearest
plus an exact error term). The **pure-Lean backend** computes the same functions in Lean alone, so the
library builds and its `native_decide` examples run on a machine with **no C compiler** and where the
operating system refuses to load freshly built native libraries (native Windows with Smart App
Control). Nothing about the theorems changes; only the code that runs under `native_decide`, `#eval`
and in executables.

## Which backend you get

The lakefile chooses when it is evaluated; you normally do nothing.

| Situation | Backend |
|---|---|
| Linux, macOS, **WSL**, with a working `cc`/`gcc`/`clang` | C (AVX-512 if the CPU has it, else portable). **Unchanged, full speed.** |
| Native Windows | **pure Lean** (default) |
| No working C compiler anywhere (`cc`, `gcc`, `clang`, `$CC` all fail) | **pure Lean** (automatic) |

Override: `IV64_BACKEND=pure lake build` or `lake build -Kbackend=pure` forces pure Lean;
`-Kbackend=c`, `rnerr` or `avx512` (or the same values in `IV64_BACKEND`) force a C backend (on
native Windows that requires a MinGW C compiler such as llvm-mingw, and Smart App Control may then
block loading the library). `Interval64.Directed.backendId ()` reports the compiled backend:
`0` AVX-512, `1` RN + error term, `2` pure Lean. When `RealFPMathlib` is the Lake root, set
`IV64_BACKEND` in the environment (Lake does not forward `-K` to dependencies). If a build fails with link errors after switching
backend, run `lake clean` in the core package once.

What the pure build does differently:

* `precompileModules` is off (it builds a dynamic library per module, which Smart App Control
  blocks) and `-Dweak.iv64.pure=true` is passed to Lean.
* The `extern_lib` is an archive of empty stubs (one per `@[extern "iv64_…"]` symbol, generated from
  the sources and compiled by the toolchain's own `clang`), because lld on Windows reports the
  never-executed references of unused kernels as undefined symbols.
* No `cc` is run for the core. (`RealFPMathlib`'s optional `RealFPGrid` C checker is skipped
  without `cc`; `RealFPGrid`/`interval_grid` are therefore unavailable.)

## How it works

Every kernel is attached with `@[iv64_by cImpl pureImpl]` (an `implemented_by` that picks `cImpl` in a
C build and `pureImpl` — or just the Lean specification body, if none is given — in the pure build).
The logical definitions are untouched, so **every theorem is identical in both modes**.

* **Scalar directed operations** (`Interval64/Pure.lean`): `+ - × ÷ √` with round-to-nearest `Float`
  operations, an error-free transformation (Knuth TwoSum, Dekker/Veltkamp TwoProduct, the residual
  for `÷` and `√`) and a one-ulp step on the bit pattern. Outside the exponent range where the
  transformation is exact (and for overflow) they fall back to the bit-level specification.
  Result: bit-identical to the C kernels and to the specification.
* **Vector and matrix kernels** run the Lean specification (`Interval64.Spec` on `Float` bits, the
  `Interval64` operations above), so they are correct by construction but slower than C.
* **Untrusted helpers** that only produce certificates (approximate inverses, eigenvalue solvers,
  double-double refinement) are Lean ports in `Interval64/PureKernels.lean`.
* GPU entry points report "no GPU"; `lin128Gpu`-style paths are unavailable.

Trust is the same as for the C kernels: `native_decide` trusts the compiled code. The pure kernels are
tested against the C kernels and the specification (below), not proved. A proof would need the
TwoSum/Dekker correctness theorems over the `Float` model.

## Correctness checks

* `lake exe interval64_puretest [count]`: `+ - × ÷ √` (down and up), random operands over all
  exponents, 900 special pairs (±0, ∞, NaN, subnormals, near-max), and six exponent ranges, against
  the specification and (in C builds) against the C kernel. Latest run: 5 000 000 random cases per
  operation, plus the special and exponent-range cases: **0 mismatches** against the C kernel and the
  specification.
* The full `interval64_tests` (C backend: passes). The same suite in the pure build compares the pure
  kernels with the specification.
* `Interval64Axioms.lean` prints identical output in both modes: only `propext`, `Classical.choice`,
  `Quot.sound` (plus the usual `…native_decide.ax…` for `native_decide` theorems), no `sorryAx`.

## Speed

Measured on the Linux test machine (x86-64 with AVX-512), compiled executables:

| | scalar directed ops | `linCheck` n = 50 / 100 / 200 (random integer matrix) |
|---|---|---|
| C (AVX-512) | about 70 M ops/s (loop-bound) | 0.4 / 3.1 / 23 ms |
| pure Lean (compiled) | about 30–40 M ops/s | 34 / 271 / 2 140 ms (about 90× slower) |
| specification only (before this backend) | 0.1–0.5 M ops/s | — |

Interpreted, with no library loaded (what `native_decide` and `#eval` do in the pure build):
scalar ops 0.4–1 M ops/s; a full `solveCheck` with `native_decide` on a random 50 × 50 matrix takes
about 5 s and 100 × 100 about 40 s (C: about 1.5 s for the whole file). The 128-bit Hilbert-12
example (`RealFPMathlib/Examples/LinSolve128.lean`) elaborates in a few seconds.

The 90× in linear algebra is mostly structural: the C kernel does 8 interval lanes per instruction
with hardware directed rounding, the pure kernel needs about 10 floating-point operations per rounded
operation. Fusing the two products of a corner or the add/sub error terms would gain about 1.5–2×
and add trusted code; it has not been done. Heavy certificate searches (`#realfp_min`, large
`interval_grid`-style searches, `n ≥ 200` linear systems) can take minutes to hours in the pure
build; prefer WSL or Linux for those.

## Grid checkers: not covered by the pure backend

The grid certificate checkers (`RealFP.Grid`, [GPU.md](GPU.md), [wleaf.md](wleaf.md)) are separate from the
interval kernels above, and `IV64_BACKEND=pure` / `-Kbackend=pure` does **not** replace them.

* **What runs today.** `checkGridWT` (`RealFPGridX/W.lean`, extended format 5) and `checkGridXT`
  (`RealFPGridX/X.lean`, format 5) are attached with `@[implemented_by checkGridWTImpl]` /
  `@[implemented_by checkGridXTImpl]`, which call hand-written C through `@[extern "rfg_check_w"]` and
  `@[extern "rfg_check_x"]` (`c/grid_w.c`, `c/grid_x.c`, `c/grid_tape.c`). The pure-Lean specifications are
  `checkGridW` and `checkGridX`, and `checkGridWT_eq` / `checkGridXT_eq` are `rfl`: the theorems are about
  the specifications, and `native_decide` on the `…T` functions runs the C code.
* **In a pure build the grid checker is skipped, not replaced.** Without a C compiler the grid package's
  `extern_lib` archives are empty, and `RealFPGridNative` / `interval_grid` are unavailable (see the list
  in "How it works"). There is no pure-Lean grid checker and no switch that selects one.
* **Running the specification instead is not practical.** `native_decide` on `checkGridW` / `checkGridX`
  is correct but far too slow for real certificates (below). The N=6 proof (`lean-n6`), whose
  `cert_ok` and 772 campaign checks use these checkers, therefore trusts `c/grid_w.c`,
  `c/grid_x.c`, `c/grid_tape.c` and the C library in addition to the Lean compiler
  ([SOUNDNESS.md](SOUNDNESS.md), "Grid checkers").

### Measured cost of the specification (2026-12-14, C-kernel build)

Measured on the box that built the N=6 proof (8 vCPU Intel Xeon VM with AVX-512, 15 GB RAM; one thread; realfp
`main` 5f32239 with the default C backend, so `sin`/`cos`/`acos` were CORE-MATH, not the pure-Lean
software versions). Both columns were compiled code (`precompileModules`) run from `#eval`, on the same
data. These are single measurements, not benchmarks; they were taken to decide whether a pure-Lean grid
check is feasible, and the pure backend itself was **not** built or timed (it can only be slower).

*wleaf certificate (`N6.LocalW.cert_ok`, 78 304 247 hex digits, C check about 29 min).* Prefixes of the tree
were checked, so the answer is `false` at the cut and the time is that of the leaves before it plus
decoding:

| prefix (hex digits) | C `checkGridWT` |
|---|---|
| 300 | 155 ms |
| 3 000 | 1.2 s |
| 30 000 | 11.5 s |
| 300 000 | 47 s |
| 3 000 000 | 92 s |

On the 300-digit prefix the specification (`checkW`; the tree decodes in 11 ms) had still not finished after
more than 9 minutes and was killed: at least 3 500 times slower. Per leaf, first vin atom (one component,
396 side conditions), specification: natural leaf 14 ms; centred leaf 1.8 s (the second-order leaf, with the
Hessian, is slower still and was not timed separately). The full tree has millions of leaves, so a
specification run would take years of CPU time (a rough extrapolation from these numbers).

*Campaign leaf (format 5, N=6 problem).* One closed leaf of root 0 of chunk `S028.C0` (`leafOKX`): C
(`checkGridXT`) 0.55–0.69 s (this includes per-call setup); specification (`checkGridX`) 128–130 s in two runs,
about 200 times slower or more. Scaled to the 772 campaign `native_decide` checks (the whole campaign build took about 69 min with C) that is
hundreds of CPU-days.

### Why the specification is slow

`checkGridW` and `checkGridX` are written for clarity, not speed. At every leaf they rebuild what the C path is
given once, as prebuilt data (`WData` / `XData`: shared-graph tapes, side conditions, derivative and Hessian
tapes): they recompute `domConds`, `deriv` and `hessQ` and compile the expressions as trees. For the nested
`min` / `abs` expressions of the N=6 atoms the trees are huge although the shared graphs are small (building
the tapes for one block took minutes before the wleaf-only dedup and shared-graph builder of wip-wleaf).
`native_decide` makes no difference: it compiles the same function, so every leaf repeats this work.

### Possible future work (not planned)

Neither has been started.

* **A Lean port of the checker.** A Lean function that runs the prebuilt tapes (the part of `c/grid_tape.c`,
  `c/grid_x.c`, `c/grid_w.c` that evaluates them, about 2.7k lines of C), attached with an `iv64_by`-style
  `implemented_by` only in pure builds, with differential tests against the C checker. It would remove the
  hand-written C and libm from the trust base, but it would be unproved Lean code compiled by Lean (the same
  status as the pure kernels above), and it needs the pure backend's software `sin`/`cos`/`acos`. A guess,
  not a measurement: 5–20 times slower than C, hours for the wleaf certificate.
* **An independent second checker** of the certificates (for example a separate implementation or
  language) to cross-check the C checker's verdict. This does not shrink the Lean trust base.

## Native Windows: what was tested

On one Windows 11 machine with Smart App Control **enforced**, using the Lean **v4.35.0** toolchain
(the core builds and runs with it; `Interval64Proofs.KernelEq`/`PackFinite` need a lemma that only
exists in v4.36):

* `lake build interval64_puretest` (default backend on Windows = pure, no C compiler on the path)
  built and linked; the executable ran with **0 mismatches**.
* `lake env lean` on a file with `native_decide` linear-algebra checks (8 × 8 Hilbert, random
  50 × 50) succeeded in about 13 s, with no DLL loaded.
* Observed on the same machine: the v4.36.0 `lake.exe`/`lean.exe` were blocked by Smart App Control
  (error 4551, "Application Control policy has blocked this file") while the v4.35.0 and v4.14.0
  binaries ran. We believe this is the cloud-reputation check on a very new release; it may clear
  with time. A second, identically built test executable was blocked while the first ran, so
  locally built executables are also hit or miss. If Lake itself is blocked, use WSL.
* Not tested: the pinned v4.36.0 toolchain on native Windows, the full Mathlib layer on native
  Windows (it was tested in the pure, no-`cc` mode on Linux).
