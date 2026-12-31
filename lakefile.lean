import Lake
open System Lake DSL

/-- Run the C compiler `cc` on a tiny program that uses the C library headers realfp needs;
    true when that works. -/
def ccWorksIO (cc : String) : IO Bool := do
  let (h, f) ← IO.FS.createTempFile
  h.putStr "#include <math.h>\n#include <fenv.h>\n#include <stdint.h>\n#include <stdlib.h>\nint f(void){return 0;}\n"
  h.flush
  -- a unique name: `f.withExtension "c"` would replace the random suffix of `/tmp/tmp.XXXXXX`
  -- (Lean reads it as the extension), so every probe in every process would use `/tmp/tmp.c`
  -- and parallel `lake` runs would delete each other's probe file
  let src : System.FilePath := ⟨f.toString ++ ".c"⟩
  IO.FS.rename f src
  let out ← IO.Process.output { cmd := cc, args := #["-fsyntax-only", src.toString] }
  try IO.FS.removeFile src catch _ => pure ()
  return out.exitCode == 0

unsafe def ccWorksUnsafe (cc : String) : Bool :=
  match unsafeBaseIO (ccWorksIO cc).toBaseIO with
  | .ok b => b
  | .error _ => false

/-- Is some C compiler (`$CC`, `cc`, `gcc`, `clang`) able to compile a C file that includes the C
    library headers? (Evaluated when `lakefile.lean` is loaded.) -/
@[implemented_by ccWorksUnsafe] opaque ccWorks (cc : String) : Bool

unsafe def envUnsafe (name : String) : Option String := unsafeBaseIO do
  let v ← IO.getEnv name
  return v.filter (!·.isEmpty)

/-- The value of an environment variable (when `lakefile.lean` is loaded). -/
@[implemented_by envUnsafe] opaque envVar (name : String) : Option String

/-- A working C compiler exists. -/
def haveWorkingCC : Bool :=
  (envVar "CC").any ccWorks ||
  ["cc", "gcc", "clang"].any ccWorks

/-- Backend request: `-Kbackend=X` or `IV64_BACKEND=X`
    (`pure`, `c` / `rnerr` / `avx512`; default automatic). -/
def backendRequest : Option String := (get_config? backend).orElse fun _ => envVar "IV64_BACKEND"

/-- The pure-Lean backend (no C code, no loadable library) is used when requested
    (`-Kbackend=pure`, `IV64_BACKEND=pure`), and by default when this is native Windows
    (Smart App Control blocks the freshly built DLLs, so the C kernels cannot be loaded there) or no
    C compiler works. `-Kbackend=c` (or `rnerr`, `avx512`) forces the C backend. -/
def usePure : Bool :=
  match backendRequest with
  | some "pure" => true
  | some _ => false
  | none => System.Platform.isWindows || !haveWorkingCC

/-- Lean 4.38 rejects `native_decide` unless the option `trustEvalAsAxioms` is set, and Lean
    before 4.38 does not know that option (passing it is an error). So pass
    `-DtrustEvalAsAxioms=true` only on Lean 4.38 and later. -/
def trustEvalArgs : Array String :=
  if Lean.version.major > 4 || (Lean.version.major == 4 && Lean.version.minor >= 38) then
    #["-DtrustEvalAsAxioms=true"]
  else
    #[]

package «realfp_core» where
  version := v!"0.3.2"
  description := "Binary64 interval arithmetic with hardware directed rounding (realfp core)"
  license := "Apache-2.0"
  homepage := "https://github.com/schlafly1/realfp"
  -- Core library has no Mathlib dependency.
  moreLeanArgs := #["-DautoImplicit=false"] ++ trustEvalArgs ++ (if usePure then #["-Dweak.iv64.pure=true"] else #[])
  -- So `#eval` / the editor / `native_decide` load compiled modules
  -- (and therefore the `@[implemented_by]` C kernels). Off in the pure-Lean build: there is no
  -- C code to load, and building and loading a dynamic library is exactly what native Windows blocks.
  precompileModules := !usePure
  -- Pure build: the (never called) `@[extern]` stubs of the C kernels must not stay linked.
  -- Per-function sections let the linker drop them (on Windows/COFF, otherwise one `.text` section
  -- per object file keeps every reference alive and the link fails with undefined `iv64_*`).
  moreLeancArgs := if usePure then #["-ffunction-sections"] else #[]
  moreLinkArgs := #["-lm"] ++ (if usePure then #["-Wl,--gc-sections"] else #[])

/-- True when Lake runs on x86_64 (the C kernels are built for the host). -/
def isX86_64 : Bool := System.Platform.target.startsWith "x86_64"

/-- Backend selection. Default: AVX-512 on x86_64 machines that support it (asked from
    the C compiler, see `hostHasAvx512`), RN + exact error term elsewhere (aarch64, and
    x86_64 without AVX-512). `lake build -Kbackend=rnerr` or `IV64_BACKEND=rnerr` forces the
    portable backend on x86_64 (for testing it against the Lean spec, and for CI
    on machines without AVX-512). The env var is required when a downstream
    package such as RealFPMathlib builds this one: Lake `-K` options are not
    forwarded to required packages. -/
def forceRnErr : Bool := (get_config? backend) == some "rnerr"

def cArchArgsOf (force : Bool) : Array String :=
  if isX86_64 then
    if force then
      -- No -mavx512f: the object file must not contain AVX-512 instructions,
      -- so the binary runs on any x86_64 (GitHub-hosted runners included).
      -- AVX-512 kernels are therefore not compiled in this configuration;
      -- the default `lake build` on an AVX-512 machine is unchanged.
      #["-DIV64_FORCE_RNERR"]
    else
      #["-mavx512f", "-mavx512vl"]
  else #[]

def cArchArgs : Array String := cArchArgsOf forceRnErr

/-- The C compiler: `$CC` if set, else the first of `cc`, `gcc`, `clang` that compiles a file
    including the C library headers (the same probe, `ccWorksIO`, that selects the C backend in
    `haveWorkingCC`, so the compiler used for the build is one that passed it; an error with
    installation hints if there is none).
    Lean's bundled `clang` cannot be used: the toolchain ships no C library headers
    (`math.h`, `fenv.h`, …), so a system C compiler is required. -/
def cCompiler : IO String := do
  if let some c ← IO.getEnv "CC" then
    if !c.isEmpty then return c
  for c in ["cc", "gcc", "clang"] do
    try
      if ← ccWorksIO c then return c
    catch _ => pure ()
  throw <| IO.userError <|
    "realfp needs a C compiler with the C library headers (Lean's bundled clang has none), " ++
    "but none of cc, gcc, clang was found. Install one: Debian/Ubuntu/WSL `sudo apt install " ++
    "build-essential`; Fedora `sudo dnf install gcc`; macOS `xcode-select --install`; or set " ++
    "the CC environment variable. See docs/GETTING_STARTED.md."

/-- Whether the build machine supports AVX-512F, asked from the C compiler
    (`cc -march=native -dM -E`). If the probe fails, answer `false`, so the portable
    backend is used: an AVX-512 build would crash on a CPU without AVX-512.
    `IV64_BACKEND=avx512` skips the probe. -/
def hostHasAvx512 (cc : String) (dir : FilePath) : IO Bool := do
  if !isX86_64 then return false
  if (← IO.getEnv "IV64_BACKEND") == some "avx512" then return true
  try
    IO.FS.createDirAll dir
    let f := dir / "iv64_avx512_probe.c"
    IO.FS.writeFile f "\n"
    let out ← IO.Process.output { cmd := cc, args := #["-march=native", "-dM", "-E", f.toString] }
    return out.exitCode == 0 && (out.stdout.splitOn "__AVX512F__").length > 1
  catch _ => return false

/-- `true` when the portable RN + error-term backend must be used: `-Kbackend=rnerr`,
    `IV64_BACKEND=rnerr`, or an x86_64 machine without AVX-512. -/
def usePortable (cc : String) (dir : FilePath) : IO Bool := do
  if forceRnErr || (← IO.getEnv "IV64_BACKEND") == some "rnerr" then return true
  return isX86_64 && !(← hostHasAvx512 cc dir)

/-- C kernels: AVX-512 embedded rounding (x86_64) or RN + exact error term
    (aarch64 / other), plus fesetround fallbacks. Compiled with gcc (cc).
    The Lean 4.36 bundled clang is missing immintrin.h. -/
target interval64.o pkg : FilePath := do
  let oFile := pkg.buildDir / "c" / "interval64.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "interval64.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  let cc ← cCompiler
  let force ← usePortable cc (pkg.buildDir / "c")
  let args := #["-fPIC", "-O2"] ++ cArchArgsOf force ++
    #["-ffp-contract=off", "-frounding-math", "-fno-math-errno"]
  -- Headers are part of the trace, so editing them rebuilds the object.
  buildO oFile srcJob weakArgs args cc (extraDepTrace := do
    let h1 : BuildTrace ← computeTrace (TextFilePath.mk (pkg.dir / "c" / "iv64_rnerr.h"))
    let h2 : BuildTrace ← computeTrace (TextFilePath.mk (pkg.dir / "c" / "interval64.h"))
    return h1.mix h2)

/-- Interval128 C kernels (double-double; same backend selection as Interval64). -/
target interval128.o pkg : FilePath := do
  let oFile := pkg.buildDir / "c" / "interval128.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "interval128.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  let cc ← cCompiler
  let force ← usePortable cc (pkg.buildDir / "c")
  let args := #["-fPIC", "-O2"] ++ cArchArgsOf force ++ (if isX86_64 then #["-mfma"] else #[]) ++
    #["-ffp-contract=off", "-frounding-math", "-fno-math-errno"]
  buildO oFile srcJob weakArgs args cc (extraDepTrace := do
    let h1 : BuildTrace ← computeTrace (TextFilePath.mk (pkg.dir / "c" / "iv64_rnerr.h"))
    let h2 : BuildTrace ← computeTrace (TextFilePath.mk (pkg.dir / "c" / "interval128.h"))
    return h1.mix h2)

/-- Interval64 matrix / polynomial kernels (same backend selection). -/
target iv64_matrix.o pkg : FilePath := do
  let oFile := pkg.buildDir / "c" / "iv64_matrix.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "iv64_matrix.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  let cc ← cCompiler
  let force ← usePortable cc (pkg.buildDir / "c")
  let args := #["-fPIC", "-O2"] ++ cArchArgsOf force ++ (if isX86_64 then #["-mfma"] else #[]) ++
    #["-ffp-contract=off", "-frounding-math", "-fno-math-errno"]
  buildO oFile srcJob weakArgs args cc (extraDepTrace := do
    let h1 : BuildTrace ← computeTrace (TextFilePath.mk (pkg.dir / "c" / "iv64_rnerr.h"))
    let h2 : BuildTrace ← computeTrace (TextFilePath.mk (pkg.dir / "c" / "interval128.h"))
    let h3 : BuildTrace ← computeTrace (TextFilePath.mk (pkg.dir / "c" / "iv64_matrix.h"))
    let h4 : BuildTrace ← computeTrace (TextFilePath.mk (pkg.dir / "c" / "iv64_eigns.h"))
    let h5 : BuildTrace ← computeTrace (TextFilePath.mk (pkg.dir / "c" / "iv64_matrix_mt.h"))
    let h6 : BuildTrace ← computeTrace (TextFilePath.mk (pkg.dir / "c" / "iv64_threads.h"))
    return ((((h1.mix h2).mix h3).mix h4).mix h5).mix h6)

/-- A C string literal holding `s` (for embedding the NVRTC sources). -/
def cStringLit (s : String) : String :=
  let esc (l : String) : String :=
    "\"" ++ (l.replace "\\" "\\\\" |>.replace "\"" "\\\"") ++ "\\n\""
  "\n".intercalate ((s.splitOn "\n").map esc)

/-- The CUDA sources of the opt-in GPU path, compiled with NVRTC at run time. -/
def gpuSources : List (String × String) :=
  [("IV64G_SRC_PRELUDE", "iv64_gpu_prelude.h"), ("IV64G_SRC_I128", "interval128.h"),
   ("IV64G_SRC_MATRIX", "iv64_matrix.h"), ("IV64G_SRC_KERNELS", "iv64_gpu_kernels.cuh")]

/-- Opt-in GPU matrix products (`c/iv64_gpu.c`). No CUDA is needed to build: libcuda and
    libnvrtc are loaded at run time, and the kernels' sources (the same `interval128.h` /
    `iv64_matrix.h` as the CPU code) are embedded as strings in `iv64_gpu_embed.h`. -/
target iv64_gpu.o pkg : FilePath := do
  let oFile := pkg.buildDir / "c" / "iv64_gpu.o"
  let genDir := pkg.buildDir / "c" / "gpu_embed"
  let mut txt := "/* generated by lakefile.lean: NVRTC sources for c/iv64_gpu.c */\n"
  for (name, file) in gpuSources do
    let src ← IO.FS.readFile (pkg.dir / "c" / file)
    txt := txt ++ s!"static const char {name}[] =\n{cStringLit src};\n"
  IO.FS.createDirAll genDir
  let hdr := genDir / "iv64_gpu_embed.h"
  let old ← (do IO.FS.readFile hdr) <|> pure ""
  if old != txt then IO.FS.writeFile hdr txt
  let srcJob ← inputTextFile <| pkg.dir / "c" / "iv64_gpu.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString, "-I", genDir.toString]
  let cc ← cCompiler
  let force ← usePortable cc (pkg.buildDir / "c")
  let args := #["-fPIC", "-O2"] ++ cArchArgsOf force ++ (if isX86_64 then #["-mfma"] else #[]) ++
    #["-ffp-contract=off", "-frounding-math", "-fno-math-errno"]
  buildO oFile srcJob weakArgs args cc (extraDepTrace := do
    let mut t : BuildTrace ← computeTrace (TextFilePath.mk (pkg.dir / "c" / "iv64_rnerr.h"))
    for (_, file) in gpuSources do
      t := t.mix (← computeTrace (TextFilePath.mk (pkg.dir / "c" / file)))
    for file in ["iv64_matrix_mt.h", "iv64_threads.h"] do
      t := t.mix (← computeTrace (TextFilePath.mk (pkg.dir / "c" / file)))
    return t)

/-- Polynomial / Bernstein / quadrature kernels (`c/iv64_poly.{h,c}`, `c/iv64_quad.h`). -/
target iv64_poly.o pkg : FilePath := do
  let oFile := pkg.buildDir / "c" / "iv64_poly.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "iv64_poly.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  let cc ← cCompiler
  let force ← usePortable cc (pkg.buildDir / "c")
  let args := #["-fPIC", "-O2"] ++ cArchArgsOf force ++ (if isX86_64 then #["-mfma"] else #[]) ++
    #["-ffp-contract=off", "-frounding-math", "-fno-math-errno"]
  buildO oFile srcJob weakArgs args cc (extraDepTrace := do
    let h1 : BuildTrace ← computeTrace (TextFilePath.mk (pkg.dir / "c" / "iv64_rnerr.h"))
    let h2 : BuildTrace ← computeTrace (TextFilePath.mk (pkg.dir / "c" / "interval128.h"))
    let h3 : BuildTrace ← computeTrace (TextFilePath.mk (pkg.dir / "c" / "iv64_matrix.h"))
    let h4 : BuildTrace ← computeTrace (TextFilePath.mk (pkg.dir / "c" / "iv64_poly.h"))
    let h5 : BuildTrace ← computeTrace (TextFilePath.mk (pkg.dir / "c" / "iv64_quad.h"))
    return (((h1.mix h2).mix h3).mix h4).mix h5)

/-- Flags for the CORE-MATH objects (correctly rounded in the current rounding
    mode; must not be contracted or constant-folded across mode switches). -/
def coreMathArgs : Array String :=
  #["-fPIC", "-O2", "-frounding-math", "-ffp-contract=off", "-fno-math-errno"] ++
    (if isX86_64 then #["-mfma"] else #[])

/-- Compile one C file of the transcendental part (CORE-MATH or its wrapper). -/
def transcObj (pkg : Package) (src : String) (obj : String) : FetchM (Job FilePath) := do
  let oFile := pkg.buildDir / "c" / obj
  let srcJob ← inputTextFile <| pkg.dir / "c" / src
  buildO oFile srcJob #["-I", (← getLeanIncludeDir).toString] coreMathArgs (← cCompiler)
    (extraDepTrace := computeTrace (TextFilePath.mk (pkg.dir / "c" / "coremath" / "dint.h")))

target cm_exp.o pkg : FilePath := transcObj pkg "coremath/exp.c" "cm_exp.o"
target cm_log.o pkg : FilePath := transcObj pkg "coremath/log.c" "cm_log.o"
target cm_sin.o pkg : FilePath := transcObj pkg "coremath/sin.c" "cm_sin.o"
target cm_cos.o pkg : FilePath := transcObj pkg "coremath/cos.c" "cm_cos.o"
target cm_atan.o pkg : FilePath := transcObj pkg "coremath/atan.c" "cm_atan.o"
target cm_atan2.o pkg : FilePath := transcObj pkg "coremath/atan2.c" "cm_atan2.o"
target cm_tan.o pkg : FilePath := transcObj pkg "coremath/tan.c" "cm_tan.o"
target cm_asin.o pkg : FilePath := transcObj pkg "coremath/asin.c" "cm_asin.o"
target cm_acos.o pkg : FilePath := transcObj pkg "coremath/acos.c" "cm_acos.o"
target cm_sinh.o pkg : FilePath := transcObj pkg "coremath/sinh.c" "cm_sinh.o"
target cm_cosh.o pkg : FilePath := transcObj pkg "coremath/cosh.c" "cm_cosh.o"
target cm_tanh.o pkg : FilePath := transcObj pkg "coremath/tanh.c" "cm_tanh.o"
target cm_log2.o pkg : FilePath := transcObj pkg "coremath/log2.c" "cm_log2.o"
target cm_log10.o pkg : FilePath := transcObj pkg "coremath/log10/log10.c" "cm_log10.o"
target cm_pow.o pkg : FilePath := transcObj pkg "coremath/pow/pow.c" "cm_pow.o"
target iv64_transc.o pkg : FilePath := transcObj pkg "iv64_transc.c" "iv64_transc.o"

/-- The C symbol names `@[extern "sym"]` declared in the `.lean` files under `dir` (only the
    kernels' own `iv64_*` / `i128_*` names). -/
partial def externSyms (dir : FilePath) (acc : Array String) : IO (Array String) := do
  let mut acc := acc
  for e in (← dir.readDir) do
    if (← e.path.isDir) then
      acc ← externSyms e.path acc
    else if e.path.extension == some "lean" then
      for piece in ((← IO.FS.readFile e.path).splitOn "extern \"").drop 1 do
        let sym := (piece.takeWhile fun c => c.isAlphanum || c == '_').toString
        if (sym.startsWith "iv64_" || sym.startsWith "i128_") && !acc.contains sym then
          acc := acc.push sym
  return acc

/-- Static library of the C kernels. Lake links this into executables and
    dependents, and builds a shared object for `precompileModules` / `#eval`.
    (`extern_lib` is deprecated in Lake 4.36 but is still the supported way to
    expose a C library to module dynlibs; `moreLinkObjs` is not linked into
    per-module dynlibs.) -/
extern_lib libleaninterval64 pkg := do
  let name := nameToStaticLib "leaninterval64"
  if usePure then
    -- No C kernels. The compiled Lean code still carries (never executed) references to the
    -- `@[extern "iv64_…"]` symbols of the kernels it does not use; ELF linkers drop them, but
    -- lld on Windows (COFF) reports them as undefined. So the archive holds one empty stub per
    -- extern symbol found in the sources, compiled with the toolchain's own `clang` (the one
    -- that compiles Lean's generated C), so no system C compiler is needed.
    let syms := (← externSyms ((pkg : Package).dir / "Interval64") #[])
      ++ (← externSyms ((pkg : Package).dir / "Interval128") #[])
    let body := String.intercalate "\n" (syms.toList.map fun s => s!"void {s}(void) \{ __builtin_trap(); }")
    let cDir := (pkg : Package).buildDir / "c"
    IO.FS.createDirAll cDir
    let cFile := cDir / "iv64_pure_stubs.c"
    let text := "/* generated by lakefile.lean: pure-Lean build, link-only stubs (never called) */\n" ++ body ++ "\n"
    let old ← if (← cFile.pathExists) then IO.FS.readFile cFile else pure ""
    if old != text then IO.FS.writeFile cFile text
    let srcJob ← inputTextFile cFile
    let oFile ← buildLeanO (cDir / "iv64_pure_stubs.o") srcJob
    return (← buildStaticLib ((pkg : Package).staticLibDir / name) #[oFile])
  let oFile ← interval64.o.fetch
  let objs := #[oFile, ← cm_exp.o.fetch, ← cm_log.o.fetch, ← cm_sin.o.fetch, ← cm_cos.o.fetch,
    ← cm_atan.o.fetch, ← cm_atan2.o.fetch,
    ← cm_tan.o.fetch, ← cm_asin.o.fetch, ← cm_acos.o.fetch, ← cm_sinh.o.fetch, ← cm_cosh.o.fetch,
    ← cm_tanh.o.fetch, ← cm_log2.o.fetch, ← cm_log10.o.fetch, ← cm_pow.o.fetch,
    ← iv64_transc.o.fetch, ← interval128.o.fetch, ← iv64_matrix.o.fetch,
    ← iv64_poly.o.fetch, ← iv64_gpu.o.fetch]
  buildStaticLib ((pkg : Package).staticLibDir / name) objs

@[default_target]
lean_lib Interval64

@[default_target]
lean_lib Interval128


-- C code comes from `extern_lib libleaninterval64`, so executables must not
-- also list `moreLinkObjs` (that would duplicate symbols).
lean_exe interval64_tests where
  srcDir := "tests/lean"
  root := `Interval64Test
  moreLeancArgs := #["-O3"]

/-- Smoke + benchmark for the double-double residual solver (scripts/DDResSmoke.lean). -/
lean_exe ddres_smoke where
  srcDir := "scripts"
  root := `DDResSmoke
  moreLeancArgs := #["-O3"]

/-- End-to-end CPU vs GPU benchmark of the linear-algebra checks (scripts/GpuLinBench.lean). -/
lean_exe gpulin_lean_bench where
  srcDir := "scripts"
  root := `GpuLinBench
  moreLeancArgs := #["-O3"]

/-- Profile / CPU vs GPU benchmark of counting, singular values, nonsymmetric eigenvalues and
    least squares (scripts/GpuCountBench.lean). -/
lean_exe gpucount_bench where
  srcDir := "scripts"
  root := `GpuCountBench
  moreLeancArgs := #["-O3"]

/-- Thread-count timing of the trusted linear-algebra checks (scripts/MtLinBench.lean). -/
lean_exe mtlin_bench where
  srcDir := "scripts"
  root := `MtLinBench
  moreLeancArgs := #["-O3"]

/-- Differential test of the pure-Lean directed-rounding kernels against the spec and the C kernels. -/
lean_exe interval64_puretest where
  srcDir := "tests/lean"
  root := `Interval64PureTest
  moreLeancArgs := #["-O3"]

/-- Speed of the pure-Lean kernels vs the C kernels vs the spec (scripts/PureBenchC.lean). -/
lean_exe interval64_purebench where
  srcDir := "scripts"
  root := `PureBenchC
  moreLeancArgs := #["-O3"]

/-- Interval128 tests (`tests/lean`). -/
lean_lib Interval128Tests where
  srcDir := "tests/lean"

lean_lib Interval128DyTests where
  srcDir := "tests/lean"

/-- Lean-only reference copies of the C-backed specifications (tests, benchmarks). -/
lean_lib Interval64CSpec where
  srcDir := "tests/lean"

lean_exe interval128_tests where
  srcDir := "tests/lean"
  root := `Interval128Test
  moreLeancArgs := #["-O3"]

/-- Micro-benchmarks (experimental; not part of the library). -/
lean_exe interval64_bench where
  srcDir := "experimental"
  root := `Interval64Bench
  moreLeancArgs := #["-O3"]

/-- `native_decide` demo from the prototype (experimental; not part of the library). -/
lean_exe interval64_native where
  srcDir := "experimental"
  root := `Interval64Native

/-- Prints the `lean` flags (`--load-dynlib`, `--plugin`) that `lake lean File.lean` passes, so plain
    `lean` can be run with the same compiled code loaded: `lake exe realfp-lean-args File.lean`
    (scripts/RealFPLeanArgs.lean, `Interval64/LeanArgs.lean`; docs/GETTING_STARTED.md). -/
lean_exe «realfp-lean-args» where
  srcDir := "scripts"
  root := `RealFPLeanArgs

/-- Enclosure theorems about the Lean spec. Separate from the runtime library
    so the core stays light (and Mathlib-free). -/
lean_lib Interval64Proofs

lean_exe interval64_axioms where
  root := `Interval64Axioms
