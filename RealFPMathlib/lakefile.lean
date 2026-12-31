import Lake
open Lake DSL

/-! Optional Mathlib layer for Interval64 (realfp).

The core package (`..`) stays Mathlib-free. This package depends on both the
core and Mathlib and restates the core theorems over `ℝ`.

Mathlib must be built for exactly the same Lean version as the core
(`lean-toolchain` here and in `..` must agree); the Mathlib tag below matches
`leanprover/lean4:v4.37.1`. Upgrade both together. -/

/-- Lean 4.38 rejects `native_decide` unless the option `trustEvalAsAxioms` is set, and Lean
    before 4.38 does not know that option (passing it is an error). So pass
    `-DtrustEvalAsAxioms=true` only on Lean 4.38 and later. -/
def trustEvalArgs : Array String :=
  if Lean.version.major > 4 || (Lean.version.major == 4 && Lean.version.minor >= 38) then
    #["-DtrustEvalAsAxioms=true"]
  else
    #[]

/-- Native Windows defaults to the pure-Lean backend, which does not build or load dynamic
    libraries. Use the interpreter there for the Mathlib layer too (LP, SOS and grid). -/
def mathlibPrecompile : Bool := !System.Platform.isWindows

package «realfp_mathlib» where
  version := v!"0.3.2"
  description := "realfp: kernel-checked real-number bounds in Lean 4 + Mathlib via interval arithmetic"
  license := "Apache-2.0"
  homepage := "https://github.com/schlafly1/realfp"
  moreLeanArgs := #["-DautoImplicit=false"] ++ trustEvalArgs
  -- No `precompileModules` here: that would compile Mathlib to native code.
  -- The core package precompiles its own modules, so importing `Interval64`
  -- still loads the C kernels for `#eval` / `native_decide`.
  moreLinkArgs := #["-lm"]
  -- Our files are not `module`s (the core is not), so silence Lake's
  -- "imports Mathlib, which is designed for the module system" warning.
  allowNonModules := true

require realfp_core from ".."

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.37.1"

/-- `import RealFPMathlib` gives `Basic`, `Mem`, `Tight`. `RealFPMathlib.Demo`
    (uses `native_decide`) is built and checked but not imported by the root. -/
@[default_target]
lean_lib RealFPMathlib where
  globs := #[.andSubmodules `RealFPMathlib]

/-- **Optional, not a default target.** Slow first-round Float-spec examples (`decide +kernel` on
    the `Float` specification): `taylor_exp_pos`, `gauss_integral_bounds` (PolyQuad) and
    `hilbert_posDef` (6×6 Hilbert, MatrixPD); long native ODE runs (ODELong, ~18 min). Build with `lake build RealFPMathlibSlow`;
    axioms with `scripts/check_axioms.sh RealFPMathlib RealFPMathlibSlowAxioms.lean`. -/
lean_lib RealFPMathlibSlow where
  globs := #[.submodules `RealFPMathlibSlow]

/-! ### Optional: `RealFP.Grid` (many-box certificates, `docs/GPU.md`). Not default targets.

`lake build RealFPGrid` builds the native part (`RealFPGridNative`: Mathlib-free, precompiled, with
the C batch checker `c/grid_tape.c`) and the Mathlib layer (`RealFPGrid`: soundness theorems and
the `interval_grid` tactic). No GPU or CUDA is needed: the search tool `grid/` is separate. -/

/-- The C compiler for the grid's batch checker, chosen as in the core lakefile: `$CC` if set,
    else the first of `cc`, `gcc`, `clang` that runs. `none` when there is none. -/
def cCompiler? : IO (Option String) := do
  if let some c ← IO.getEnv "CC" then
    if !c.isEmpty then return some c
  for c in ["cc", "gcc", "clang"] do
    try
      let out ← IO.Process.output { cmd := c, args := #["--version"] }
      if out.exitCode == 0 then return some c
    catch _ => pure ()
  return none

/-! All grid C is compiled as GNU C11. GCC 15 and later default to GNU C23, where glibc ≥ 2.38
    redirects `strtol` (and `atol` compiled to it) to `__isoc23_strtol`. Lean's bundled glibc,
    used to link executables such as `grid_diff_test`, does not provide that symbol. -/

/-- The C batch checker. No backend flags: it calls realfp's `iv64_dir_*` kernels (from the core
    library), so it uses whatever backend the core was built with. -/
target grid_tape.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "grid_tape.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "grid_tape.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  let some cc ← cCompiler?
    | error "realfp grid: no C compiler found (set CC, or install cc, gcc or clang)"
  buildO oFile srcJob weakArgs
    #["-std=gnu11", "-fPIC", "-O2", "-ffp-contract=off", "-frounding-math", "-fno-math-errno"] cc
    (extraDepTrace := computeTrace (TextFilePath.mk (pkg.dir / "c" / "grid_gpu.h")))

/-- The opt-in GPU check's host side (`c/grid_gpu.c`, used by `rfg_gpu_check_v`). No CUDA is
    needed to build: libcuda and libnvrtc are loaded at run time and the kernel source
    (`c/grid_gpu_kernel.cu`, with CORE-MATH's atan tables pasted in by `c/gen_gpu_kernel.py`) is
    embedded as the string in `c/grid_gpu_kernel.h`. -/
target grid_gpu.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "grid_gpu.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "grid_gpu.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  let some cc ← cCompiler?
    | error "realfp grid: no C compiler found (set CC, or install cc, gcc or clang)"
  buildO oFile srcJob weakArgs
    #["-std=gnu11", "-fPIC", "-O2", "-ffp-contract=off", "-frounding-math", "-fno-math-errno"] cc
    (extraDepTrace := do
      let t1 : BuildTrace ← computeTrace (TextFilePath.mk (pkg.dir / "c" / "grid_gpu.h"))
      let t2 : BuildTrace ← computeTrace (TextFilePath.mk (pkg.dir / "c" / "grid_gpu_kernel.h"))
      let t3 : BuildTrace ← computeTrace (TextFilePath.mk (pkg.dir / "c" / "grid_gpu_slots.h"))
      return (t1.mix t2).mix t3)

/-- Crash-safe certificate files for the Lean side (`c/grid_persist.c`: SHA-256, fsync;
    `RealFPGridNative/Persist.lean`, `docs/Campaign.md`). Not used by any proof. -/
target iv_tape_batch.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "iv_tape_batch.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "iv_tape_batch.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  let some cc ← cCompiler?
    | error "realfp grid: no C compiler found (set CC, or install cc, gcc or clang)"
  buildO oFile srcJob weakArgs
    #["-std=gnu11", "-fPIC", "-O2", "-ffp-contract=off", "-frounding-math", "-fno-math-errno"] cc
    (extraDepTrace := computeTrace (TextFilePath.mk (pkg.dir / "c" / "grid_gpu.h")))

target grid_persist.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "grid_persist.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "grid_persist.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  let some cc ← cCompiler?
    | error "realfp grid: no C compiler found (set CC, or install cc, gcc or clang)"
  buildO oFile srcJob weakArgs #["-std=gnu11", "-fPIC", "-O2"] cc

/-- Is there a C compiler (`$CC`, `cc`, `gcc`, `clang`)? Without one (native Windows, pure-Lean core build) the grid's C
    batch checker cannot be built; the archive is then empty and `RealFPGridNative` is unusable
    (the rest of the package does not need it). -/
def haveCC : IO Bool := do
  -- Native Windows uses the pure-Lean backend by default, and the optional grid
  -- C libraries use POSIX APIs. Skip them there even if a C compiler is on PATH
  -- (for example on GitHub-hosted Windows runners), unless CC is set explicitly.
  if System.Platform.isWindows then
    let cc ← IO.getEnv "CC"
    if cc.getD "" == "" then
      return false
  return (← cCompiler?).isSome

extern_lib librealfpgrid pkg := do
  let lib := pkg.staticLibDir / nameToStaticLib "realfpgrid"
  if !(← haveCC) then
    IO.FS.createDirAll pkg.staticLibDir
    IO.FS.writeBinFile lib "!<arch>\n".toUTF8
    return Job.pure lib
  let o ← fetch <| pkg.target ``grid_tape.o
  let g ← fetch <| pkg.target ``grid_gpu.o
  let p ← fetch <| pkg.target ``grid_persist.o
  let b ← fetch <| pkg.target ``iv_tape_batch.o
  return (← buildStaticLib lib #[o, g, p, b])

/-- Native part of `RealFP.Grid` (no Mathlib), compiled to native code for `native_decide`. -/
lean_lib RealFPGridNative where
  globs := #[.andSubmodules `RealFPGridNative]
  precompileModules := mathlibPrecompile

/-- `import RealFPGrid`: soundness theorems and the `interval_grid` tactic (needs Mathlib). -/
lean_lib RealFPGrid where
  globs := #[.andSubmodules `RealFPGrid]

/-- Examples for `RealFP.Grid` (`docs/GPU.md`); certificates in `RealFPGridExamples/certs/`. -/
lean_lib RealFPGridExamples where
  globs := #[.andSubmodules `RealFPGridExamples]

/-- Showcases for `RealFP.Grid` with big certificates (`RealFPGridShowcase/README.md`): the
    proofs are generated by `grid/showcase.sh` (they need the `realfp-grid` tool and minutes to
    hours of CPU time), so this library is built only by that script. -/
lean_lib RealFPGridShowcase where
  globs := #[.andSubmodules `RealFPGridShowcase]

/-- **Experimental, not a default target** (`experimental/grid-split-q2/README.md`): split
    format-3 (second-order) certificates, moved out of `RealFPGridNative` / `RealFPGrid`. The
    explicit globs build the definitions, the soundness theorems and the tests; the showcases
    `LSE6Q2` / `M6Q2` and the generated `Gen/` modules are built on demand by
    `grid/showcase.sh` (every module under the root `RealFPGridSplitQ2` belongs to this library). -/
lean_lib RealFPGridSplitQ2 where
  srcDir := "../experimental/grid-split-q2"
  roots := #[`RealFPGridSplitQ2]
  globs := #[`RealFPGridSplitQ2, `RealFPGridSplitQ2.Native, `RealFPGridSplitQ2.Sound,
    `RealFPGridSplitQ2.SplitTests]

/-- Mathlib-free part of the SOS certificates (`docs/SOS.md`): data and the exact check over
    `Rat`, compiled to native code for `native_decide` and the `realfp_sos` tactic. Imported by
    `RealFPMathlib.SOS.Basic` (so it is built with the default target). -/
lean_lib RealFPSOSNative where
  roots := #[`RealFPSOSNative, `RealFPSOSGram, `RealFPSOSSolve]
  precompileModules := mathlibPrecompile

/-- Mathlib-free part of the LP certificates (`docs/LP.md`), compiled to native code:
    `RealFPLPNative` (rows, multipliers, the exact check over `Rat`; the `realfp_lp` pre-check)
    and `RealFPLPFloat` (phase 2: float duals, the Neumaier–Shcherbina check for
    `native_decide`), and `RealFPSDPFloat` (phase 3: SDP data, the float SDP check,
    `docs/SDP.md`). Imported by `RealFPMathlib.LP.Basic` / `LP.Float` / `SDP.Basic` (default target). -/
lean_lib RealFPLPNative where
  roots := #[`RealFPLPNative, `RealFPLPFloat, `RealFPSDPFloat, `RealFPMILP, `RealFPQP, `RealFPIntLP, `RealFPLPBatch, `RealFPLPTree, `RealFPLPITree]
  precompileModules := mathlibPrecompile

/-- DRAFT (wip-n6mvs): the format-5 checker `rfg_check_x` (`c/grid_x.c`, which includes
    `c/grid_tape.c` with its entry points renamed, plus `c/rfx_iv.h`, `c/rfx_split.h`). -/
target grid_x.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "grid_x.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "grid_x.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  let some cc ← cCompiler?
    | error "realfp grid: no C compiler found (set CC, or install cc, gcc or clang)"
  buildO oFile srcJob weakArgs
    #["-std=gnu11", "-fPIC", "-O2", "-ffp-contract=off", "-frounding-math", "-fno-math-errno"] cc
    (extraDepTrace := do
      let t1 : BuildTrace ← computeTrace (TextFilePath.mk (pkg.dir / "c" / "grid_tape.c"))
      let t2 : BuildTrace ← computeTrace (TextFilePath.mk (pkg.dir / "c" / "rfx_iv.h"))
      let t3 : BuildTrace ← computeTrace (TextFilePath.mk (pkg.dir / "c" / "rfx_split.h"))
      let t4 : BuildTrace ← computeTrace (TextFilePath.mk (pkg.dir / "c" / "grid_gpu.h"))
      return ((t1.mix t2).mix t3).mix t4)

/-- DRAFT (wip-n6mvs): archive of the format-5 checker. -/
extern_lib librealfpgridx pkg := do
  let lib := pkg.staticLibDir / nameToStaticLib "realfpgridx"
  if !(← haveCC) then
    IO.FS.createDirAll pkg.staticLibDir
    IO.FS.writeBinFile lib "!<arch>\n".toUTF8
    return Job.pure lib
  let o ← fetch <| pkg.target ``grid_x.o
  return (← buildStaticLib lib #[o])

/-- wip-wleaf: the extended format-5 checker `rfg_check_w` (`c/grid_w.c`, which includes `c/grid_x.c`
    with its entry points renamed; docs/wleaf.md). -/
target grid_w.o pkg : System.FilePath := do
  let oFile := pkg.buildDir / "c" / "grid_w.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "grid_w.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  let some cc ← cCompiler?
    | error "realfp grid: no C compiler found (set CC, or install cc, gcc or clang)"
  buildO oFile srcJob weakArgs
    #["-std=gnu11", "-fPIC", "-O2", "-ffp-contract=off", "-frounding-math", "-fno-math-errno"] cc
    (extraDepTrace := do
      let t0 : BuildTrace ← computeTrace (TextFilePath.mk (pkg.dir / "c" / "grid_x.c"))
      let t1 : BuildTrace ← computeTrace (TextFilePath.mk (pkg.dir / "c" / "grid_tape.c"))
      let t2 : BuildTrace ← computeTrace (TextFilePath.mk (pkg.dir / "c" / "rfx_iv.h"))
      let t3 : BuildTrace ← computeTrace (TextFilePath.mk (pkg.dir / "c" / "rfx_split.h"))
      let t4 : BuildTrace ← computeTrace (TextFilePath.mk (pkg.dir / "c" / "grid_gpu.h"))
      return (((t0.mix t1).mix t2).mix t3).mix t4)

/-- wip-wleaf: archive of the extended format-5 checker. -/
extern_lib librealfpgridw pkg := do
  let lib := pkg.staticLibDir / nameToStaticLib "realfpgridw"
  if !(← haveCC) then
    IO.FS.createDirAll pkg.staticLibDir
    IO.FS.writeBinFile lib "!<arch>\n".toUTF8
    return Job.pure lib
  let o ← fetch <| pkg.target ``grid_w.o
  return (← buildStaticLib lib #[o])

/-! ### Generic format-5 grid (wip-generic): moved out of the `RealFPGridN6*` libraries. Not default
targets (docs/generic-grid.md). The N=6 libraries below keep the N=6 problem, its certificates and
re-export shims under the old module names. -/

/-- Generic format-5 checker (no Mathlib, precompiled): `argMod2`, prebuilt tapes, pair tables, the
    tree checker `checkX` (C: `rfg_check_x`), the refinement (fine leaf), root lists, shard drivers. -/
lean_lib RealFPGridX where
  globs := #[.andSubmodules `RealFPGridX]
  precompileModules := mathlibPrecompile

/-- Randomized C-vs-Lean differential tests for grid formats 1-4 and iv-tape. -/
lean_exe grid_diff_test where
  srcDir := "tests"
  root := `GridDiffTest

/-- Soundness of `RealFPGridX` (Mathlib): `checkX_sound`, `RefCert`, `campaign_soundXD`, stages, shards. -/
lean_lib RealFPGridXSound where
  globs := #[.andSubmodules `RealFPGridXSound]

/-! ### DRAFT (branch wip-n6mvs): N=6 minimal build. Not default targets, outside every audit
umbrella; formats are drafts (N6-draft.md, sphere-packing; realfp history 5caf049). The generic modules moved to `RealFPGridX*` (above);
the old module names are shims. -/

/-- The N=6 problem (`Problem6`, `RealPath`) and re-export shims of the generic native modules
    (no Mathlib, precompiled). -/
lean_lib RealFPGridN6 where
  globs := #[.andSubmodules `RealFPGridN6]
  precompileModules := mathlibPrecompile

/-- `Problem6Stages` (N=6) and re-export shims of the generic soundness modules (Mathlib). -/
lean_lib RealFPGridN6Sound where
  globs := #[.andSubmodules `RealFPGridN6Sound]

/-- Tests and benchmarks of the N=6 additions (`native_decide`). -/
lean_lib RealFPGridN6Tests where
  globs := #[.andSubmodules `RealFPGridN6Tests]

/-- Axiom audit of the three N=6 libraries (`RealFPGridN6Audit.lean`). -/
lean_lib RealFPGridN6Audit where
  roots := #[`RealFPGridN6Audit]

/-! ### DRAFT (branch wip-n6-tabcert): formal certificate of the N=6 pair table. Not default
targets. `RealFPGridN6TabGen` is generated by `sphere-packing/n6/realfp/gen_tabcert.py` into a gitignored path. -/

/-- Generated: the table literal (`Data`), header check (`Hdr`), row certificates (`Rows*`,
`native_decide`) and their assembly (`Assemble`). -/
lean_lib RealFPGridN6TabGen where
  globs := #[.andSubmodules `RealFPGridN6TabGen]

/-- The final theorem (`RealFP.N6.TabCertD2.tab_d2_cert`) and its axiom audit. -/
lean_lib RealFPGridN6TabCert where
  roots := #[`RealFPGridN6TabCert, `RealFPGridN6TabCertAudit]

/-! ### DRAFT (branch wip-n6-fine): formal certificate of the N=6 table refinement (fine leaf). Not
default targets. `RealFPGridN6FineGen` is generated by `sphere-packing/n6/realfp/gen_finecert.py` into a gitignored path. -/

/-- Generated: the refinement literal (`Data`), fine header check (`Hdr`), record certificates
(`Recs*`, `native_decide`) and their assembly (`Assemble`). -/
lean_lib RealFPGridN6FineGen where
  globs := #[.andSubmodules `RealFPGridN6FineGen]

/-- The final theorems (`RealFP.N6.FineCertD2`) and their axiom audit. -/
lean_lib RealFPGridN6FineCert where
  roots := #[`RealFPGridN6FineCert, `RealFPGridN6FineCertAudit]


/-! ### DRAFT wip-n6-ndpilot: campaign data as `native_decide` theorems (N6-ndpilot.md, sphere-packing; realfp history 5caf049). Not default targets. -/

/-- Native part (no Mathlib, precompiled): decoding embedded chunk data and the stage check. Generic
    (wip-generic: moved to `RealFPGridND`; `RealFPGridN6ND.Check` is a shim). -/
lean_lib RealFPGridND where
  globs := #[.andSubmodules `RealFPGridND]
  precompileModules := mathlibPrecompile

/-- Soundness of the embedded-data check (needs Mathlib). Generic (`RealFPGridNDSound.ND`). -/
lean_lib RealFPGridNDSound where
  globs := #[.andSubmodules `RealFPGridNDSound]

/-- Shims for the old module names `RealFPGridN6ND.Check` (native, precompiled). -/
lean_lib RealFPGridN6ND where
  globs := #[.andSubmodules `RealFPGridN6ND]
  precompileModules := mathlibPrecompile

/-- Shim for the old module name `RealFPGridN6NDSound.ND`. -/
lean_lib RealFPGridN6NDSound where
  globs := #[.andSubmodules `RealFPGridN6NDSound]

/-- **Generated, gitignored**: data and `native_decide` modules written by `sphere-packing/n6/realfp/gen_ndcert.py`. -/
lean_lib RealFPGridN6NDGen where
  globs := #[.andSubmodules `RealFPGridN6NDGen]

/-- The pilot theorem (imports the generated modules) and its axiom audit. -/
lean_lib RealFPGridN6NDPilot where
  roots := #[`RealFPGridN6NDPilot, `RealFPGridN6NDPilotAudit]

/-! ### Phase 3b (wip-purecheck-vx): `--pure` generated modules (pure-Lean checker, choices (2) and (3);
docs/PURE_LEAN.md). Not default targets; gitignored. Written by `sphere-packing/n6/realfp/gen_tabcert.py --pure`,
`sphere-packing/n6/realfp/gen_finecert.py --pure` and `sphere-packing/n6/realfp/gen_ndfull.py --pure`; no module imports a C grid checker. -/

lean_lib RealFPGridN6TabGenPure where
  globs := #[.andSubmodules `RealFPGridN6TabGenPure]

lean_lib RealFPGridN6FineGenPure where
  globs := #[.andSubmodules `RealFPGridN6FineGenPure]

lean_lib RealFPGridN6NDGenPure where
  globs := #[.andSubmodules `RealFPGridN6NDGenPure]


/-- The full campaign theorem (imports all generated modules of sphere-packing/n6/realfp/gen_ndfull.py) and its axiom audit. -/
lean_lib RealFPGridN6NDFull where
  roots := #[`RealFPGridN6NDFull, `RealFPGridN6NDFullAudit]

/-! Phase 3c (wip-purecheck-vx): the opt-in pure assemblies over the `--pure` generated modules (pure-Lean checker,
choices (2) and (3); docs/PURE_LEAN.md). Not default targets; no C-checker file imports them. -/

/-- The pair table certified by the pure table check (`RealFP.N6.TabCertD2Pure`). -/
lean_lib RealFPGridN6TabCertPure where
  roots := #[`RealFPGridN6TabCertPure]

/-- The refined pair table certified by the pure check (`RealFP.N6.FineCertD2Pure`). -/
lean_lib RealFPGridN6FineCertPure where
  roots := #[`RealFPGridN6FineCertPure]

/-- The N=6 campaign on box0 by the pure-Lean checker (`RealFP.N6.NDFullPure.n6_campaign_box0_pure`). -/
lean_lib RealFPGridN6NDFullPure where
  roots := #[`RealFPGridN6NDFullPure]

/-- Generated, gitignored: `iv-tape` campaign modules (`sphere-packing/n6/realfp/gen_ndfull.py --iv-tape`). -/
lean_lib RealFPGridN6NDGenTape where
  globs := #[.andSubmodules `RealFPGridN6NDGenTape]

/-- Generated, gitignored: `iv-gpu` campaign modules (`sphere-packing/n6/realfp/gen_ndfull.py --iv-gpu`). -/
lean_lib RealFPGridN6NDGenGpu where
  globs := #[.andSubmodules `RealFPGridN6NDGenGpu]

/-- The N=6 campaign on box0 by the `iv-tape` checker (`RealFP.N6.NDFullTape.n6_campaign_box0_tape`). -/
lean_lib RealFPGridN6NDFullTape where
  roots := #[`RealFPGridN6NDFullTape]

/-- The N=6 campaign on box0 by the `iv-gpu` checker (`RealFP.N6.NDFullGpu.n6_campaign_box0_gpu`). -/
lean_lib RealFPGridN6NDFullGpu where
  roots := #[`RealFPGridN6NDFullGpu]
