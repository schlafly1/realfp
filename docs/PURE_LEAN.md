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

* **What runs today.** `checkGridWT` (`RealFPGridX/W.lean`, `xgrid` with its extensions) and `checkGridXT`
  (`RealFPGridX/X.lean`, basic `xgrid`) are attached with `@[implemented_by checkGridWTImpl]` /
  `@[implemented_by checkGridXTImpl]`, which call hand-written C through `@[extern "rfg_check_w"]` and
  `@[extern "rfg_check_x"]` (`c/grid_w.c`, `c/grid_x.c`, `c/grid_tape.c`). The pure-Lean specifications are
  `checkGridW` and `checkGridX`, and `checkGridWT_eq` / `checkGridXT_eq` are `rfl`: the theorems are about
  the specifications, and `native_decide` on the `…T` functions runs the C code.
* **In a pure build the grid checker is skipped, not replaced.** Without a C compiler the grid package's
  `extern_lib` archives are empty, and `RealFPGridNative` / `interval_grid` are unavailable (see the list
  in "How it works"). The pure backend has no switch that selects a pure-Lean grid checker.
  (A separate, opt-in pure-Lean checker for the W format, `checkGridWPureF`, was written later;
  see "Prototype: a pure-Lean checker for the W grid format" below. It is not wired into the
  `checkGridWT` / `checkGridXT` path.)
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

*Campaign leaf (basic `xgrid`, N=6 problem).* One closed leaf of root 0 of chunk `S028.C0` (`leafOKX`): C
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

### Possible future work (as of 2026-12-14)

At the time of writing, neither had been started. Later on 2026-12-15 the first item was done in a
different form: `checkGridWPureF` is a pure-Lean checker that runs the prebuilt tapes for the W format,
and with the tape validator its soundness is proved in Lean (`proveWPure_valid`, no `sorry`). It is
opt-in and not attached to `checkGridWT`. See "Tape validator" below.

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

## Prototype: a pure-Lean checker for the W grid format (merged from wip-purecheck)

**Status when written: prototype, soundness theorem stated and not proved (one `sorry`). Nothing in the library or
in lean-n6 depends on it; no default, format or existing module was changed. The later subsections give the
finished result: `checkGridWPureF` with the proved `proveWPure_valid`.**

`RealFPGridX/WPure.lean` defines `checkGridWPure`, with the signature of `checkGridWT` and no C and no
`@[extern]`/`implemented_by`. It is the specification (`checkGridW`) with two changes: the interval
evaluations of an atom's value, gradient, Hessian and side conditions run on the prebuilt shared-graph
tapes of `WData` (the data the C checker `rfg_check_w` is given), and decoding and checking are one
streaming walk (`walkW`), so the certificate is never held as a tree. Table, fine and family leaves and
the weighted-leaf expressions reuse the specification's own functions.

```
theorem checkGridWPure_eq (D : WData P Ts) l0 hex env :
    checkGridWPure D l0 hex env = checkGridW P Ts l0 hex env := by sorry   -- UNPROVED
theorem checkGridWPure_sound ... (h : checkGridWPure D l0 hex env = true) : checkGridW P Ts l0 hex env = true
```

(`_sound` is derived from `_eq`, so the module has exactly one `sorry`.) A proved `_sound` would let
a certificate be accepted with a Lean-evaluated checker that has no C in the trusted base other than the
interval kernels, instead of trusting `rfg_check_w`.

### Differential tests (C `checkGridWT` vs specification vs pure)

* `RealFPGridN6Tests/WPure.lean` (`native_decide`, part of the build): the existing W test problems
  (basic `xgrid` with tables, `auto`, conj, weighted leaf, x-cut, parameters, mono, family/fine/table leaves),
  733 + 733 + 733 + 675 + 628 + 628 + 181 + 109 candidate trees, about 4 400 in all, with 1 to 206
  accepted per problem. **C, specification and pure agree on every case** (0 mismatches).
* lean-n6 certificate `local25w.hex` (scratch harness, not committed): 80 complete subtrees of the first
  4 M hex digits (300 to 3 000 bits each, 131 898 bits, from tree depth 3 to 9; plain splits and cuts), all
  accepted by both, plus 3 random one-bit flips of each (240 cases; 12 still accepted, 228 rejected):
  **320 cases, 320 agree with the C checker** (all of C's accepts and rejects). The full 78 MB certificate
  was not run in the pure path.

### Speed (x86-64 AVX-512 test machine)

| | time on the same subtree (1 286 bits) | on 80 subtrees (131 898 bits) |
|---|---|---|
| C checker `rfg_check_w` | 0.18 s | 16.7 s |
| `checkGridWPure`, compiled (normal C-kernel build) | 3.8 s | 389 s, **23x** the C time (per subtree 12x to 32x, median 23x) |
| `checkGridWPure`, pure backend (`IV64_BACKEND=pure`, interpreted, no precompile) | 42.9 s | about 230x the C time (1 286 / 1 308 / 582 bits: 233x / 242x / 148x) |

`WData.build` takes 7 to 9 s either way. The first measurement of a subtree at depth 3 (19 634 bits) was 1.93 s for C and
58 s for pure, which is 30x. Extrapolation to the whole certificate (C: about 29 min): **about 11 h**
(range 6 to 15 h) with the pure checker in the C-kernel build; **about 3 to 5 days** (roughly 150 to 240 times
the C time) in the pure backend (not run). The cost per bit varies a lot along the certificate (these subtrees are near the
root, where leaves are heavy), so the extrapolation is rough. The specification route itself
(`checkGridW`) is far slower still (see "Measured cost of the specification" above).

### Proof plan for `checkGridWPure_eq`

Reduce to `D.tp = wData P Ts` (`D.tpEq`) and the guard (`D.ok`, `P.valid`, length), so `checkGridWPure` is
`(walkW … 0).1` or the fallback (trivial). Then:

1. **Tape evaluation = tree evaluation** (hard, about half the work). `evalTo` run up to register `r` gives
   `evalFE env (compile e)` for the expression the register was built from: this is the correctness of the shared-graph
   tape builder (`WD.tapeQD`, `tapeTD`) with hash-consing and of `evalTo`'s one step per opcode (`evalFE`'s division
   is `a * inv b`; `.other e` is `evalI`). The same for `deriv` and `hessQ` computed on the DAG instead of the tree: they must
   be equal to the tree versions. The tests `dag_tapes` check this on instances; a proof needs an induction over the
   builder with a register-to-expression invariant. Difficulty: high.
2. **Side conditions** (medium). The tape's deduplicated condition list is a sub-list of `domConds e` with the same members
   (stated in W.lean as a comment, not a theorem), so `condsOKR` equals `condsOK` when each condition is evaluated to the
   same interval (lemma 1) and `all` is insensitive to duplicates and order.
3. **Leaf rules** (medium, mechanical). `encP`, `q2P`, `monoP`, `compOKP`, `conjP`, `autoP`, `wSlackP`, `wFinEnvP`, `wCoreP`,
   `wleafP` are the spec's `encF`, `q2F`, `monoOK`, `compOK`, `conjOK`, `autoOKW`, `wleafOK`, `wCore` … with register reads
   in place of `evalFE (compile …)`: one equation each, by unfolding and lemma 1/2, plus the conversion facts
   `toIC zeroK = zeroI` and `toFlC (m.toBits.toNat) = m` (small, on the `Float` model).
4. **Fused walk = decode then check** (medium to hard because of partiality). `walkW`/`walkWV` and `decW`/`decWV` are
   `partial def`s, so there is no induction principle: first give both a fuel (or well-founded) version, show the
   fuel versions agree with the `partial` ones on the inputs that terminate, then prove by induction on fuel that
   `walkW … pos = (checkW-node (decW … pos).1, (decW … pos).2)`, branch by branch (the `&&` short-circuit matches because
   `checkW` is the preorder `&&` of the leaves and the position returned is the same). Non-terminating (malformed)
   inputs need the same `false` on both sides, or a bound. Difficulty: medium; long but routine.
5. Table, fine and family leaves are shared code, so nothing to prove for them.

Total: lemma 1 is the real work; 2 to 4 are routine but long. A realistic estimate is a few thousand lines.

### Proof status (2026-12-15, merged from wip-purecheck)

> **Update (later on 2026-12-15):** `BuilderOK` is now discharged at run time by a proved tape validator, and the
> soundness theorem `proveWPure_valid` has no `sorry`. See "Tape validator" below.

**Result: soundness of the pure checker is proved except for one named obligation, the correctness of the
prebuilt tapes (`BuilderOK`). `checkGridWPure_eq` / `checkGridWPure_sound` as stated are NOT provable and are unchanged
(still unproved; the one `sorry` then in `WPure.lean`); the sorry-free replacement is `proveWPure_builder`.**

* **Why `_eq` cannot be proved.** `checkGridW` decodes with `decW`, and `decW`/`decWV`/`walkW`/`walkWV` are `partial def`s:
  opaque constants with no equation lemmas. Nothing relates `walkW` to `decW`, so `checkGridWPure D … = checkGridW …` has no
  proof (without an axiom). The route taken instead needs no `decW`: `checkW_sound` holds for **every** `WCert` tree, so it
  suffices that an accepted pure run *yields* a tree that `checkW` accepts.
* `RealFPGridX/WPureProof.lean` (sorry-free): fuel versions `decWF`/`walkWF` (structural recursion, fuel = 4 × bytes + 2, enough
  because every node reads at least one bit), `walkWF_spec` (the fused walk's verdict is `checkW` of the decoded tree, and its
  position is the decoder's when it accepts), `checkGridWPureF` (the checker that is proved; same guards and fall-back as
  `checkGridWPure`, splits with the specification's shapes), `checkGridWPureF_true`, and `LeafFaith` (the pure leaf rules equal the
  specification's). `mkCtxF` is `mkCtx` with the component index in closed form (`firstIdxF`).
* `RealFPGridX/WPureTape.lean` (sorry-free): `TapeOK`/`TapeOK2`/`TapeFull` state what a tape must satisfy (registers named by
  `outs` hold `evalFE` of `compile e`, `compile (e.deriv i)`, `compile (hessQ …)`; the side-condition list passes iff `domConds`
  does). From them it proves `encP`, `monoP`, `q2P`, `compOKP`, `guardP`, `conjP`, `autoP`, `wSlackP`, `wFinEnvP`, `wCoreP`, `wleafP`
  equal the specification's rules, the closed-form tape indices of conjunctive components, and `leafFaith_of_builder`.
* `RealFPGridXSound/WPure.lean`: `proveWPure_builder (D) (hB : BuilderOK D) … (h : checkGridWPureF D l0 hex env = true) : WHolds P Ts xs`
  (axioms: propext, Classical.choice, Quot.sound only).
* `RealFPGridN6Tests/WPureF.lean`: `checkGridWPureF` agrees with C and the specification on all the W test cases (same 4 400 cases);
  `ZScratch` cert subtrees: see the report.
* **What is left: `BuilderOK D`.** For every atom (slot or conjunction component) of `P.cAtoms`, the tape decoded from `D` satisfies
  `TapeFull`. This is the correctness of `WD.tapeQD`/`tapeTD` (hash-consed DAG: `diffD`, `dsimpD`, `regD`, `condsD`, string-keyed
  `HashMap`s) and of the `u32` serialisation. **These builder functions are `partial def`s as well, so `BuilderOK` cannot be proved
  about them as they are**; it needs either structurally recursive re-definitions of the builder (new code, with the invariants
  "node id → expression" for `diff`/`dsimp` memos and "register → expression" for `tapeAux`, string-key injectivity for `DN.key`,
  an `outs`/`conds` layout lemma and the `u32` round trip) with a proof that their output equals the executed builder's, or
  validating each tape at run time by a checker that is itself proved. Estimate: 2 000 to 4 000 lines.


### Tape validator: the pure checker is sound with no `sorry` (2026-12-15, merged from wip-purecheck)

**The documented pure checker is `checkGridWPureF` (RealFPGridX/WPureProof.lean).** Its soundness theorem is
`proveWPure_valid` (RealFPGridXSound/WPureValid.lean). It has **no `sorry`**, and `#print axioms` lists only
`propext`, `Classical.choice` and `Quot.sound`:

```
theorem proveWPure_valid (D : WData P Ts) (ws : Array WV.TWit) (hV : WV.builderValid D ws = true)
    (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T) (bs : List (ℚ × ℚ)) (l0 : Nat)
    (hex : String) (h : checkGridWPureF D l0 hex ((boxes bs).map toIC) = true)
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : WHolds P Ts xs
```

Both `Bool` hypotheses are discharged by `native_decide` on the actual data. That adds the usual
`…native_decide.ax…` axioms; see `pw2_holds` in RealFPGridN6Tests/WPureValidE2E.lean. `checkGridWPure` and its
`checkGridWPure_eq` (one `sorry`) are **superseded**. The definition `checkGridWPure` stays in
RealFPGridX/WPure.lean; the two unproved theorems were moved to
`experimental/wpure-prototype/WPureUnproved.lean`, so the library itself has no `sorry`. Nothing depends on them.

**Trust story.**

* `WData.build` (the shared-DAG tape builder `WD.tapeQD`/`tapeTD`, `partial def`s) stays unproved and is
  untrusted.
* Each tape it produced is checked by `WV.tapeValid` (RealFPGridX/WTapeCheck.lean). That is a pure, total Lean function,
  and `tapeValid_ok` proves that acceptance implies `TapeOK` (and `TapeOK2` for `ord ≥ 2`).
* `builderValid D ws` runs it on every atom of `ctxOf D`, and `builderOK_of_valid` turns `true` into
  `BuilderOK D`. `proveWPure_builder` then gives `WHolds`.
* The witnesses `ws` come from `WV.genWits` (RealFPGridX/WTapeGen.lean). That is an untrusted generator: a bad
  witness can only make the validator answer `false`.
* The trusted base is therefore: Lean's kernel, the compiler and `native_decide`, and the `Float` interval kernels
  (as for every `native_decide` use in realfp). The C checker is not in it.

**How the validator works.** It is certificate checking, linear in the witness, and it never unfolds the DAG into trees. The
witness has five parts:

* A hash-consed **node table** `G` (`VN`: one `IExpr` constructor per node, children by smaller id). It is
  well formed if children come before parents. `den G i` is the tree of node `i`, and is used only in proofs.
* A `dsimp` table `S` and one **derivative table per variable** `Ds[i]`. Each entry is checked locally
  against its children's entries by the rules of `IExpr.dsimp` and `IExpr.diff` (`mkAdd`, `mkMul`, … decided from
  the children's constructors). New nodes are looked up in a `HashMap` index, and every hit is re-checked against
  `G`. By strong induction on node ids, `D_den` proves that the node in `Ds[i][x]` is `(den x).deriv i`. Hessian
  entries are `Ds[min][Ds[max][root]]` (`hessQ`).
* The **node of each register** `rg`. Each register's opcode and operands must match its node's constructor and its
  operand registers' nodes, which come earlier. A constant's float bits must be those of `ofRat q` / `pi`, compared by
  `toBits`; `fl_eq` proves `Float` equality from bits. `evalTo` is shown to be a `List.foldl`
  (`evalTo_eq`), and `regs_val` gives every checked register the value `evalI env (den (rg k))`.
* The **root**: `matchE` compares the atom's own `e` with the root node. This is one pass over `e`; derivatives
  are never expanded. The outputs (value, gradient, Hessian) must be registers whose nodes are the root, `Ds[i][root]`
  and the Hessian nodes.
* The **side conditions**:
  * Marks for the nodes below the roots, as `domConds` descends (not below `atan2`/`matan`). Marks must be
    closed under children, and each marked node needs a marked parent or must be a root, so the marked set is exactly the
    set of descendants.
  * Each node's own condition (`ownC`: the `nz`/`pos`/`never` that `domConds` adds at that node).
  * A tape index for each marked node's condition, and a marked node for each tape condition.
  * `conds_eq` then proves `condsOKR` equals `(domConds …).all condF`. This holds even though the builder
    deduplicates and reorders, because `all` only needs the same set of tests.

**Tests and timings.** Run with `IV64_BACKEND` unset (C kernels), on the bot's Linux box.

* **W test problems.** RealFPGridN6Tests/WTapeValid.lean (`native_decide`, part of the build):
  * `builderValid D (genWits D)` is `true` for all 8 problems (DW, DW0, DWA, DC, DW2, DWW, DX, DP).
  * Corrupted tapes are rejected: 69 variants on DW, DC, DW2, DX and DP (opcode of the value register, a constant's low bit, the value output, a
    condition's kind or register, `ne`), each with the original witness and with a fresh witness for the corrupted tape.
  * The end-to-end `pw2_holds` (WPureValidE2E.lean) checks.
  * Each takes milliseconds.
* **lean-n6 N=6 wleaf problem** (`N6.LocalW.PL`, scratch harness, read-only copy of the lean-n6 data):
  * All **371** atom tapes are accepted. The witnesses have 1 466 494 nodes and 1 466 224 registers in all; the largest
    atom has 7 194 nodes.
  * Under `#eval`: `ctxOf` takes 7.0 s, `genWits` 3.6 s and `builderValid` 2.1 s.
  * `theorem … : builderValid DL (genWits DL) = true := by native_decide` takes **12.8 s** (build plus generation plus
    validation).
  * All **1 923** corrupted variants are rejected (49 s with both witnesses).
* **X/campaign tapes** (basic `xgrid`, the tree builder `tapeVOf`): same tape format. `tapeValid` with `genWit` accepts
  every tape of the X test problems `P` (2), `P2` (2) and `P6` (17). This was only checked, not wired into a theorem.

**Applying it to a new problem.** For `P : WProb`, `Ts`, a certificate `hex` and rational boxes `bs`:

```
def D : WData P Ts := WData.build P Ts
theorem tapes_ok : WV.builderValid D (WV.genWits D) = true := by native_decide
theorem cert_ok : checkGridWPureF D 0 hex ((boxes bs).map toIC) = true := by native_decide
theorem holds (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : WHolds P Ts xs :=
  proveWPure_valid D (WV.genWits D) tapes_ok hT hR bs 0 hex cert_ok xs hxs
```

* `hT`/`hR` are the table certificates, as for `proveWSpec`; for `Ts = []` they are `by simp`.
* If `tapes_ok` fails, find the failing atom with `WV.tapeValid P.d T a.e (Nat.ble 2 a.ord) (WV.genWit …)` per atom
  (RealFPGridN6Tests/WTapeValid.lean shows how to list the tapes).
* Atoms containing `ext` have no tape (the builder rejects them), so they cannot occur.
* `cert_ok` is the expensive part (see "Speed" above). The full 78 MB N6 certificate has not been run in the pure path.

## Pure-Lean `grid` (Core Grid) checker (`checkGridVPureF`, 2026-12-16, merged from wip-purecheck-vx)

An opt-in pure checker for `grid` (`checkGridV` / `checkGridVT`), built like `checkGridWPureF` and reusing its
tape machinery unchanged (`WPure.AT`, `evalTo`, `encP` / `q2P` / `monoP`, `TapeFull`, the validator `WV.tapeValid`):

* RealFPGridX/VPure.lean: `buildATs` (untrusted W builder), `genWitsV` (untrusted), `validV` (validator),
  `decVF` / `walkVF` (fuel decoder and fused walk), `walkVF_spec` (walk = `checkV` of the decoded tree),
  `checkGridVPureF`, `checkGridVPureF_sound` (`∃ t, checkV as act t env = true`), `leafOKRP`.
* RealFPGridX/VPureTab.lean: `checkTabRowsP`, `checkRefRecsP`.
* RealFPGridXSound/VPure.lean: `proveVPure`, `leafOKRP_sound`, `campaign_soundRP`, `proveCampaignRP`,
  `cellOK_of_jobP`, `rowsOK_of_checkP` (`TabCert`), `refCell_of_jobP`, `refRecsOK_of_checkP` (`RefCert`).
  No sorry; `#print axioms`: `propext`, `Classical.choice`, `Quot.sound`.
* RealFPGridN6Tests/VPure.lean (builds under both backends; data copies in VPureData.lean) and VPureVsC.lean
  (C build only: data equality, C timings, cell-by-cell agreement on tampered certificates).

Smoke timings on the box (x86-64, AVX-512), N=6 pair-table data (15 atoms, 3 variables, `grid` with the widest split rule):

| | C grid checker | pure checker, C interval kernels (tier `iv`) | pure checker, `IV64_BACKEND=pure` (tier `lean`) |
| --- | --- | --- | --- |
| 10 × 200 cells (after warm-up) | 151 ms | 6.7 s (≈ 44×) | 154 s (≈ 1000×) |
| `native_decide`, 200 cells | 0.44 s | 0.84 s | 15.9 s |
| `native_decide`, table rows 0–1 / 60–61 | 0.52 s / – | 1.6 s / 2.7 s | 31.4 s / 61.6 s |

Under `IV64_BACKEND=pure` a module whose `native_decide` runs a C grid checker fails (the C grid library then lacks the
C interval kernels it calls), so the pure-backend smoke test imports none. Phase 3 (`xgrid`, campaigns,
generators): see "Pure-Lean `xgrid` checker" below.

## Pure-Lean `xgrid` (Extended Grid) checker (`checkGridXPureF`, 2026-12-16, merged from wip-purecheck-vx, Phase 3a/3b)

The `xgrid` grid check (`checkGridXT`, tab / fine / fam / auto / cut / mono nodes) without the hand-written C grid
checker. An `xgrid` problem `P` runs as the W problem `WProb.ofX P` through the proved W fuel walk
`checkGridWPureF`; nothing new is trusted.

Extended Grid (`xgrid`) is the checker with the extensions (legacy "extended format 5", W), and the basic `xgrid` form (legacy "format 5") is its compatible subset through
`WProb.ofX` (docs/CertificateFormats.md §1.0). The C route has the same shape: `checkXGridOfXT`
(`RealFPGridX/XGrid.lean`) checks a basic `xgrid` certificate with `checkGridWT` (C `rfg_check_w`) on the data of
`WProb.ofX P`, and `proveXGridOfX` (`RealFPGridXSound/XGrid.lean`) concludes `XHolds P` through `proveW` and
`wholds_ofX`. The older basic-`xgrid` C checker `checkGridXT` (`rfg_check_x`) is kept unchanged for existing
certificates and generated modules.

* `RealFPGridX/XPure.lean` (precompiled): `XPData P Ts` (W data of `WProb.ofX P`, the generated tape witnesses and the
  tape validator's verdict `WV.builderValid`, evaluated once per process), `checkGridXPureF`, `leafOKXP`, `validX`.
* `RealFPGridXSound/XPure.lean`: `checkGridXPureF_holds` / `proveXPure` / `leafOKXP_sound` (validator verdict →
  `BuilderOK` → leaf faithfulness → `checkGridWPureF_true` → `checkW_sound` → `wholds_ofX`), and copies, in
  namespace `RealFP.Grid.XP`, of the campaign / stage / shard drivers and theorems (`campaign_soundX`,
  `proveCampaignX`, `campaign_soundXD`, `campaignOpen_soundXD`, `xStage`, `proveTwoStagesX`, `rootChainOK`,
  `stageOK`, `shardStageOK`, `rootChainOK_sound`, `stage_sound`, `stageOK_iff`, `shard_sound`, `shardStage`,
  `shard_then_sound`) with `XPData` / `leafOKXP`.
* `RealFPGridND/CheckPure.lean` (precompiled), `RealFPGridNDSound/NDPure.lean`: the D-dependent ND drivers
  (`rootChainOKN`, `ndRange`, `ndChunkLeavesOK`, `ndChunksLeavesOK`, `ndLeafRange`) and theorems (`nd_sound`,
  `nd_sound_opens`, `nd_sound_closed`, `nd_sound_sub`, `ndRange_trans`, `ndLeafRange_trans`, `ndRange_of_leaves`,
  `rootChainOKN_eq`) in `RealFP.Grid.XP.ND`; the D-free ones (`ndRoots`, `ndOpens*`, `ndLinkOK`, `ndCampaign`) are
  shared with `RealFP.Grid.ND`. The C-checker files are unchanged.

All library theorems (37 in `RealFP.Grid.XP.*`) use only `[propext, Classical.choice, Quot.sound]`; no `sorry`.

Tests (no test imports a module that runs a C grid checker): `RealFPGridN6Tests/XPure.lean` (data:
`RealFPGridN6Tests/XPureData/`, definition-only copies written by `sphere-packing/n6/realfp/gen_xpure_data.py`): tab (tiny and
120 × 120), fam, plain, split rule 2 and cyclic, cuts (table, mono subtree, chunk top), auto (and an invalid auto
problem rejected), mono, campaigns through `leafOKXP`, one-bit mutations agreeing with the specification, end-to-end
corollaries with the tiny table certified by the pure table check. `RealFPGridN6Tests/XPureND.lean`: a three-root
ND stage built in Lean in chunk format v5 (multi-pass chain, open box, rejected bad record). `XPureVsC.lean` (C build
only): the copies are the originals; pure = C verdict on every mutation (1,700+ strings). No fine (refined-table) leaf
test data exists locally; the fine leaf is the spec's `fineOK` in the W walk (as tab).

Build times of the test modules (`lake build`, incl. ~3 s import; x86-64 AVX-512 box):

| module | `iv`: C intervals | `lean`: `IV64_BACKEND=pure` |
|---|---|---|
| `RealFPGridN6Tests.XPure` (13 native_decide) | 6.5 s | 17 s |
| `RealFPGridN6Tests.XPureND` | 3.2 s | 3.7 s |

N=6 data (`iv`): the pair table's tape validator 1.0 s; 2 rows of the table (`checkTabRowsP`) 9.5 s; 2 fine
records 1.1 s; the N=6 `validX Db` 1.7 s; one bulk root (B028 root 0) by `XP.ND.ndRange` **127 s** against **2.6 s**
for the C `ndRange` (module build times). Later measurements show that this single small root understates the cost of
the whole campaign: see "Measured cost on N=6 data" below.

### Generators (`--pure`, Phase 3b)

`sphere-packing/n6/realfp/gen_tabcert.py --pure`, `sphere-packing/n6/realfp/gen_finecert.py --pure`, `sphere-packing/n6/realfp/gen_ndfull.py --pure` write
`RealFPGridN6TabGenPure`, `RealFPGridN6FineGenPure`, `RealFPGridN6NDGenPure` (gitignored; lean_libs in the lakefile).
Tables: `Witness.lean` (tapes `A` and the one validator native_decide `A_valid`), `checkTabRowsP` / `checkRefRecsP`
rows, `Assemble` via `rowsOK_of_checkP` / `refRecsOK_of_checkP` (theorem `cert`, same statement as the C modules).
ND: `XPData` in `Common` / `CommonFine` over the pure table literals, `XP.ND.ndRange` / `XP.ND.ndLeafRange` checks,
`XP.ND.nd_sound_*` certs, generic `Link` / `Final` (`ndCampaign`). `--backend-guard` (with `--pure`) adds
`Guard.lean` (an `#eval` that fails unless `backendId () = 2`), imported by `Witness` / `Common`, so a `lean`
build cannot silently run with C kernels. Without `--pure` the output is byte-identical to before (checked on the
real N=6 inputs, default and `--generic-imports`). Unit tests: `grid/tests/test_gen_pure.py` (pytest).

## Trust tiers: `kernel`, `lean`, `iv`, `iv-tape`, `c`, `iv-gpu`, `gpu`

Every realfp grid proof is checked at one of seven **trust tiers**. The tier says what the proof
trusts beyond Lean's kernel; a lower tier trusts less and is usually slower. The tier names are
the recommended names in the documentation and the aliases accepted by `interval_grid` and
`grid/campaign_lean.py`.

The main guide to the tiers is [TRUST_MODELS.md](TRUST_MODELS.md); this section keeps the
summary next to the pure-Lean backend.

| tier | name | what checks the certificate | interval arithmetic that runs | trusted beyond Lean's kernel | how to get it |
|---|---|---|---|---|---|
| 1 | `kernel` | Lean kernel (`decide +kernel`) | Lean kernel (specification) | nothing (only `propext`, `Classical.choice`, `Quot.sound`) | plain `interval` certificates (`Cert` / `MCert`); `interval_grid (kernel := true)` for `grid` trees (small trees, no second-order leaves) |
| 2 | `lean` | pure-Lean grid checker (`checkGridVPureF`, `checkGridWPureF`, `checkGridXPureF`) under `native_decide` | pure-Lean kernels | the Lean compiler and compiled code (`native_decide`); no C | pure-checker modules, built with `IV64_BACKEND=pure`; `interval_grid (check := lean)`, `campaign_lean.py --check lean` (both verify the backend) |
| 3 | `iv` | pure-Lean grid checker under `native_decide` | C `Interval64` kernels | `native_decide` and the C interval kernels | default build, pure-checker modules; `interval_grid (check := iv)` (legacy `(check := vpure)`), `campaign_lean.py --check iv` (legacy `--pure`) |
| 4 | `c` | C grid checkers (`rfg_check`, `rfg_check_tm`, `rfg_check_q2`, `rfg_check_v`, `rfg_check_x`, `rfg_check_w`) under `native_decide` | C `Interval64` kernels | `native_decide`, the C grid checker and the C interval kernels | default; `interval_grid (check := c)` (legacy `(check := cpu)`), `campaign_lean.py --check c` |
| 5 | `gpu` | CUDA GPU checker (`gpuCheckV`, `grid` only) | GPU arithmetic, C kernels | additionally the axiom `RealFP.Grid.gpu_check_trusted` | `interval_grid (check := gpu)`, or `(check := auto)` for large certificates |
| – | `iv-tape` | Lean batched walker `walkVFBatch` (`grid`) or `walkWFBatch` (`xgrid`); natural / centred leaves by the C flat-tape evaluator `c/iv_tape_batch.c` | C `Interval64` kernels | as `iv`, plus the flat-tape evaluator (no C tree walker) | `interval_grid (check := iv-tape)`, `REALFP_GRID_CHECK=iv-tape` |
| – | `iv-gpu` | Lean batched walker `walkVFBatch` (`grid`) or `walkWFBatch` (`xgrid`); natural / centred leaves by the CUDA flat-tape kernel | GPU arithmetic, C kernels | as `iv-tape`, plus the GPU stack and the axiom `RealFP.Grid.VPure.gpu_tape_batch_trusted` | `interval_grid (check := iv-gpu)`, `REALFP_GRID_CHECK=iv-gpu` |

**`iv-tape` / `iv-gpu` for `xgrid`.** The batched tiers also check Extended Grid (`xgrid`, format
5W / 5X). `RealFPGridX/WPureBatch.lean` has the batched format-5W walker `walkWFBatch` and the checkers
`checkGridWPureTape` / `checkGridWPureGpu`; `RealFPGridX/XPureBatch.lean` has `XPDataB`, the format-5X
checks `checkGridXPureTape` / `checkGridXPureGpu` and the cross-tree leaf-list checks `leavesOKTape` /
`leavesOKGpu`; `RealFPGridND/CheckBatch.lean` has the campaign range drivers `XP.ND.Tape.ndRange` /
`ndLeafRange` and `XP.ND.Gpu.ndRange` / `ndLeafRange`. Mathlib soundness: `proveWPureTape_valid` /
`proveWPureGpu_valid` (`RealFPGridXSound/WPureBatch.lean`) and `proveXPureTape` / `proveXPureGpu` /
`proveCampaignXTape` / `proveCampaignXGpu` (`RealFPGridXSound/XPureBatch.lean`). `sphere-packing/n6/realfp/gen_ndfull.py
--iv-tape` / `--iv-gpu` generates campaign modules for these drivers. Leaves are batched across trees and
roots, at most 65 536 per batch; `sin` / `cos` are supported, with a CPU re-check of GPU-rejected leaves;
the GPU kernel handles up to 32 variables, the limit of the checkers
(`gridMaxD`), and `iv-gpu` still requires a usable GPU. `iv-gpu` uses the shared axiom
`RealFP.Grid.VPure.gpu_tape_batch_trusted`. Details:
[TRUST_MODELS.md](TRUST_MODELS.md#xgrid-batched-walkers-for-iv-tape-and-iv-gpu).

**Legacy names.** Earlier notes numbered the tiers as "choices": choice (2) = `lean`, choice (3) =
`iv`, choice (4) = `c` (choice (1) was the kernel). `vpure` is an internal name: `V`, `W` and
`X` are the internal letters of the grid certificate formats (`V` = format 4 / 4c, `W` = extended
format 5, `X` = format 5), so `VPure` meant "the pure-Lean checker for format V". `--pure` and
`vpure` select the pure-Lean *checker* only; which interval kernels run is decided by the build
(`IV64_BACKEND`), so on the default C build they give tier `iv`, and in an `IV64_BACKEND=pure`
build tier `lean`.

**Aliases in `interval_grid`.** `(check := c)` = `(check := cpu)`; `(check := iv)` =
`(check := vpure)`; the same for `set_option realfp.grid.check "…"` and `REALFP_GRID_CHECK`.
`(check := lean)` is `iv` plus a check of the compiled interval backend
(`Interval64.Directed.backendId ()`, which reports `2` for pure Lean and `0` / `1` for the C
kernels): if the core was built with the C kernels, the tactic fails with a message instead of
running the C kernels under the name `lean`. The backend is fixed when the core package is
built, so `lean` needs a checkout built with `IV64_BACKEND=pure`. `cpu`, `gpu`, `auto` and
`vpure` keep their meaning.

**`grid/campaign_lean.py --check c|iv|lean`.** `c` is the default C checker, `iv` is the same as
`--pure`, and `lean` is `--pure` plus a generated `Guard.lean` (imported by `Problem.lean`)
that fails the build unless `backendId () = 2`. `--pure` stays as an alias of `--check iv`.

## Pure-Lean grid checkers on `main`: overview, tiers `lean` / `iv` / `c`, and measured cost (2026-12-16)

The sections above record how the pure-Lean grid checkers were developed. This section summarizes what is on
`main` now (merged from `wip-purecheck` and `wip-purecheck-vx`), how to choose and build a checker, and the
measured cost; the N=6 application is the example benchmark.

### The three checker tiers

| tier | grid certificate checker | interval arithmetic under `native_decide` | how to build |
|---|---|---|---|
| `c` | realfp's C grid checkers (`checkGridWT`, `checkGridXT`, `checkGridVT`; `c/grid_w.c`, `c/grid_x.c`, `c/grid_tape.c`) | C kernels | default `lake build` (Linux with a C compiler) |
| `iv` | pure-Lean checkers (`checkGridWPureF`, `checkGridVPureF`, `checkGridXPureF`) | C kernels | default build, pure-checker modules / `--pure` generated modules |
| `lean` | pure-Lean checkers | pure-Lean kernels, no C | `IV64_BACKEND=pure` in a separate checkout (or after `lake clean`) |

The tiers `iv` and `lean` remove the hand-written C grid checkers from the trust base; `lean` also removes the C
interval kernels. In both, `native_decide` still trusts the Lean compiler and the compiled code it produces.
`IV64_BACKEND=pure` by itself only changes the interval kernels ("Grid checkers: not covered by the pure
backend" above); the pure checkers are separate Lean functions that the modules must call explicitly.

### The three pure checkers and the certificate formats

| format | pure checker | files (under `RealFPMathlib/`) | main entry points |
|---|---|---|---|
| `xgrid` with its extensions (wleaf; e.g. the N=6 local certificate `local25w.hex`) | `checkGridWPureF` | `RealFPGridX/WPure.lean`, `RealFPGridX/WPureTape.lean`, `RealFPGridX/WPureProof.lean`, `RealFPGridXSound/WPure.lean`, `RealFPGridXSound/WPureValid.lean` | `checkGridWPureF`, `proveWPure_valid` |
| `grid` (pair tables, refinements, `grid` campaigns) | `checkGridVPureF` | `RealFPGridX/VPure.lean`, `RealFPGridX/VPureTab.lean`, `RealFPGridXSound/VPure.lean` | `checkGridVPureF`, `proveVPure`, `checkTabRowsP`, `checkRefRecsP`, `campaign_soundRP`, `proveCampaignRP` |
| basic `xgrid` (the subset without the extensions; the N=6 global campaign) | `checkGridXPureF` (runs `WProb.ofX P` through `checkGridWPureF`) | `RealFPGridX/XPure.lean`, `RealFPGridXSound/XPure.lean`, `RealFPGridND/CheckPure.lean`, `RealFPGridNDSound/NDPure.lean` | `checkGridXPureF`, `proveXPure`, the ND drivers in `RealFP.Grid.XP.ND` |

(The prototype `checkGridWPure` in `RealFPGridX/WPure.lean`, with its unproved `checkGridWPure_eq`, now in
`experimental/wpure-prototype/WPureUnproved.lean`, is superseded;
see "Tape validator" above.) The soundness theorems of all three pure checkers, and the pure campaign / stage /
shard / ND drivers, use only `[propext, Classical.choice, Quot.sound]` and have no `sorry`. A use of a checker by
`native_decide` adds the usual `…native_decide.ax…` axioms. The opt-in N=6 assemblies
`RealFPGridN6TabCertPure.lean`, `RealFPGridN6FineCertPure.lean` and `RealFPGridN6NDFullPure.lean`
(`RealFP.N6.NDFullPure.n6_campaign_box0_pure`) are on `main` too; none is a default target, and no C-checker
module imports them.

### Tactic and `grid` campaigns: `(check := iv)` and `campaign_lean.py --check iv`

`interval_grid` supports the pure-Lean `grid` checker directly:

* `interval_grid (check := iv)` (legacy `(check := vpure)`; and `(split := widest)` / `(param := …)`) checks the
  certificate with `RealFP.Grid.VPure.proveVPureAuto` (building and validating the atom tapes with
  `validV` and running `checkGridVPureF` in a single `native_decide`, with no C grid checker
  `rfg_check_v` and no `libm` in the trust base).
* `set_option realfp.grid.check "iv"` or `REALFP_GRID_CHECK=iv` (legacy `vpure`) overrides every
  `(check := …)` without editing any `.lean` file, reusing the exact same cached `grid`
  certificates as `c` / `gpu` / `auto`.
* For large `grid` goals split into parallel shards with `realfp-grid campaign`,
  `python3 grid/campaign_lean.py CAMPAIGN_DIR OUTDIR MODULE --check iv` (legacy `--pure`) validates the atom tapes once
  in `Problem.lean` and checks each shard group in parallel with `VPure.leafOKRP` /
  `VPure.proveCampaignRP`. Close the original goal with `interval_grid (use := MODULE.holds)`.

### Generators: `--pure` and `--backend-guard`

`sphere-packing/n6/realfp/gen_tabcert.py`, `sphere-packing/n6/realfp/gen_finecert.py` and `sphere-packing/n6/realfp/gen_ndfull.py` take `--pure`. It writes separate
folders `RealFPGridN6TabGenPure/`, `RealFPGridN6FineGenPure/` and `RealFPGridN6NDGenPure/` (gitignored) that check
the **same certificate files** with the pure checkers; without `--pure` the output is unchanged (byte-identical).
The inputs and their sha256 checks are those of [n6-rebuild.md](n6-rebuild.md):

    python3 sphere-packing/n6/realfp/gen_tabcert.py  tab_d2.table TABLE_JOBS_DIR OUT --pure [--backend-guard]
    python3 sphere-packing/n6/realfp/gen_finecert.py tab_fine_v2.refine FINE_JOBS_DIR OUT --pure [--backend-guard]
    python3 sphere-packing/n6/realfp/gen_ndfull.py --bulk CAMPAIGN_DIR --out OUT --pure [--backend-guard]

Generate the table and refinement modules before the ND modules (the ND modules use the pure table literals).
`--backend-guard` is only allowed with `--pure`. It adds a `Guard.lean` that fails the build unless
`Interval64.Directed.backendId () = 2`, so a `lean` build cannot silently run with the C kernels. Do not use
`--backend-guard` for an `iv` build, which runs with the C kernels. Then build, in `RealFPMathlib/`,
`lake build RealFPGridN6TabCertPure RealFPGridN6FineCertPure RealFPGridN6NDFullPure` (`iv`), or the same
with `IV64_BACKEND=pure` in front (`lean`, modules generated with `--backend-guard`).

### Building with `IV64_BACKEND=pure` (tier `lean`)

* Switching `IV64_BACKEND` changes realfp's core build flags, so Lake rebuilds the core and its dependents.
  Use a **separate checkout** for the pure build (a second clone, or a copy with its `.lake`), so the C build
  is not rebuilt back and forth; otherwise run `lake clean` in the core package before switching.
* Set `IV64_BACKEND=pure` in the environment. Lake does not pass `-K` options to required packages, so a
  downstream project such as sphere-packing's `lean-n6` must use the environment variable.
* **Linux caveat.** Under `IV64_BACKEND=pure`, a module whose `native_decide` calls a C grid checker fails at
  call time (`librealfpgrid.so: undefined symbol iv64_dir_cos_down`). Pure-checker modules must therefore never
  import a module that runs a C grid checker under `native_decide`; the pure modules, the `--pure` generated
  modules and their tests are written that way.
* Each pure module (or its driver) should check the backend. `N6Pure/CheckC.lean` / `CheckLean.lean` in
  sphere-packing's `lean-n6`, and `--backend-guard` here, stop the build if `backendId` is not the expected one.

### Measured cost on N=6 data (example benchmark; dual-backend sizing test, 2026-12-16, 8-vCPU AVX-512 box)

Times are the `native_decide` interpretation times of single generated modules (`/usr/bin/time` and Lean's
profiler), each module built on its own with `LEAN_NUM_THREADS=2`:

| check | `iv`: pure checker, C kernels | `lean`: pure checker, `IV64_BACKEND=pure` | `lean` / `iv` |
|---|---|---|---|
| pair table, 4 rows (4,800 cells) | 16.7 s | 342 s | ≈ 20.5× |
| refinement, 200 records | 7.34 s | 131 s | ≈ 17.8× |
| bulk ND shard B028, root 0 (78.5 KB) | 133 s | 374 s | ≈ 2.8× |
| bulk ND shard B028, roots 1–2 (178 KB) | 288 s | not run | |

The earlier `iv` figure for B028 root 0 was 127 s against 2.6 s for the C checker (about 49×). That
comparison is misleading for the campaign as a whole: root 0 is small, and the `iv` time of a bulk root
is dominated by a per-module fixed cost, while the C checker is far cheaper per byte. From the two `iv`
measurements the bulk cost is about **1.64 ms per byte + 0.9 s per module**, roughly 1,000–1,700× the C checker
per byte. The "about 49×" estimate is superseded.

Extrapolation to the full N=6 global campaign (all table, refinement and campaign checks; an extrapolation from
these samples, not a run):

| tier | full N=6 global campaign |
|---|---|
| `c`: C checkers, C kernels | ≈ 1.7 CPU-hours |
| `iv`: pure checkers, C kernels | ≈ 1,315 CPU-hours (≈ 21 h on 64 cores / 128 GB) |
| `lean`: pure checkers, pure-Lean kernels | ≈ 3,860 CPU-hours (≈ 60 h on 64 cores / 128 GB) |

The full pure global builds have not been run. The full pure checks of the N=6 local certificate
(sphere-packing `lean-n6/N6Pure/`, tiers `iv` and `lean`) were in progress on spark2 on 2026-12-16.
