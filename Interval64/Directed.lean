/-
Directed binary64 `+`, `-`, `*`, `/`, `sqrt`.

Each operator has a computable Lean specification (`*Spec` / `Interval64.Spec`)
that the kernel can unfold and reason about. The compiled runtime is the
C backend kernel (`iv64_dir_*`), attached with `@[implemented_by]`: AVX-512
embedded rounding on x86_64, round-to-nearest + exact error term on aarch64. The two are intended to
be bit-identical (all NaNs equal, signed zeros distinguished); the test
executable checks this differentially.

fesetround fallbacks remain opaque externs (save / compute / restore MXCSR).
They are not used as the logical model.
-/
import Interval64.Spec
import Interval64.Pure

namespace Interval64.Directed

/-- True if the CPU advertises AVX-512F (runtime `cpuid`; always `false` in the pure-Lean build). -/
@[extern "iv64_has_avx512f_unit"]
opaque hasAvx512fC (u : Unit) : IO Bool

/-- True if this CPU reports AVX-512F (`false` in the pure-Lean build). -/
@[iv64_by hasAvx512fC]
def hasAvx512f (_u : Unit) : IO Bool := pure false

/-- True if this CPU reports AVX-512F (from `hasAvx512f`). -/
def avx512fAvailable : IO Bool := hasAvx512f ()

/-- Compiled backend: 0 = C with AVX-512 embedded rounding, 1 = C with RN + exact error term,
    2 = pure Lean (no C; `lake build -Kbackend=pure`). -/
@[extern "iv64_backend_id_unit"]
opaque backendIdC (u : Unit) : IO UInt8

/-- Compiled backend id (see `backendIdC`; `2` = pure Lean). -/
@[iv64_by backendIdC]
def backendId (_u : Unit) : IO UInt8 := pure 2

/-- True if the compiled backend can run on this CPU (AVX-512F present, or the
    portable RN + exact-error backend, or the pure-Lean backend). -/
@[extern "iv64_backend_ok_unit"]
opaque backendOkC (u : Unit) : IO Bool

/-- True if the compiled backend can run (always in the pure-Lean build). -/
@[iv64_by backendOkC]
def backendOk (_u : Unit) : IO Bool := pure true

/-- Human-readable name of the compiled backend (`avx512`, `rn+err` or `pure Lean`). -/
def backendName : IO String := do
  let id ← backendId ()
  pure <| if id == 0 then "avx512 (embedded rounding)"
    else if id == 1 then "rn+err (round-to-nearest + exact error term)"
    else "pure Lean (no C kernels)"

/-- Next representable binary64 strictly above `x` (IEEE `nextUp`). -/
@[extern "iv64_next_up"]
opaque nextUpC (x : Float) : Float

/-- Next representable binary64 strictly above `x` (IEEE `nextUp`). -/
@[iv64_by nextUpC Pure.nextUp]
def nextUp (x : Float) : Float := Pure.nextUp x

/-- Next representable binary64 strictly below `x` (IEEE `nextDown`). -/
@[extern "iv64_next_down"]
opaque nextDownC (x : Float) : Float

/-- Next representable binary64 strictly below `x` (IEEE `nextDown`). -/
@[iv64_by nextDownC Pure.nextDown]
def nextDown (x : Float) : Float := Pure.nextDown x

/-- The `token` argument exists so calls are not treated as a constant
    `debugReset () = 0` and dead-code-eliminated (the C functions are impure). -/
@[extern "iv64_debug_reset"]
opaque debugReset (token : UInt64) : IO UInt64

@[extern "iv64_debug_count"]
opaque debugCount (token : UInt64) : IO UInt64

/-! # Specifications (kernel-visible, software IEEE directed rounding) -/

/-- Software IEEE addition rounded toward `-∞` (the kernel-visible specification). -/
def addDownSpec (a b : Float) : Float := Float.ofBits (Spec.addDown a.toBits b.toBits)
/-- Software IEEE addition rounded toward `+∞`. -/
def addUpSpec   (a b : Float) : Float := Float.ofBits (Spec.addUp   a.toBits b.toBits)
/-- Software IEEE subtraction rounded toward `-∞`. -/
def subDownSpec (a b : Float) : Float := Float.ofBits (Spec.subDown a.toBits b.toBits)
/-- Software IEEE subtraction rounded toward `+∞`. -/
def subUpSpec   (a b : Float) : Float := Float.ofBits (Spec.subUp   a.toBits b.toBits)
/-- Software IEEE multiplication rounded toward `-∞`. -/
def mulDownSpec (a b : Float) : Float := Float.ofBits (Spec.mulDown a.toBits b.toBits)
/-- Software IEEE multiplication rounded toward `+∞`. -/
def mulUpSpec   (a b : Float) : Float := Float.ofBits (Spec.mulUp   a.toBits b.toBits)
/-- Software IEEE division rounded toward `-∞`. -/
def divDownSpec (a b : Float) : Float := Float.ofBits (Spec.divDown a.toBits b.toBits)
/-- Software IEEE division rounded toward `+∞`. -/
def divUpSpec   (a b : Float) : Float := Float.ofBits (Spec.divUp   a.toBits b.toBits)
/-- Software IEEE square root rounded toward `-∞`. -/
def sqrtDownSpec (a : Float) : Float := Float.ofBits (Spec.sqrtDown a.toBits)
/-- Software IEEE square root rounded toward `+∞`. -/
def sqrtUpSpec   (a : Float) : Float := Float.ofBits (Spec.sqrtUp   a.toBits)

/-! # Compiled implementations (backend C kernels: AVX-512 or RN + exact error; no debug counter) -/

@[extern "iv64_dir_add_down"] opaque addDownImpl (a b : Float) : Float
@[extern "iv64_dir_add_up"]   opaque addUpImpl   (a b : Float) : Float
@[extern "iv64_dir_sub_down"] opaque subDownImpl (a b : Float) : Float
@[extern "iv64_dir_sub_up"]   opaque subUpImpl   (a b : Float) : Float
@[extern "iv64_dir_mul_down"] opaque mulDownImpl (a b : Float) : Float
@[extern "iv64_dir_mul_up"]   opaque mulUpImpl   (a b : Float) : Float
@[extern "iv64_dir_div_down"] opaque divDownImpl (a b : Float) : Float
@[extern "iv64_dir_div_up"]   opaque divUpImpl   (a b : Float) : Float
@[extern "iv64_dir_sqrt_down"] opaque sqrtDownImpl (a : Float) : Float
@[extern "iv64_dir_sqrt_up"]   opaque sqrtUpImpl   (a : Float) : Float

/-! # Public operators: spec for the kernel, backend C at runtime -/

/-- Addition rounded toward `-∞`. Lean specification `addDownSpec`; C kernel at runtime. -/
@[iv64_by addDownImpl Pure.addDown]
def addDown (a b : Float) : Float := addDownSpec a b
/-- Addition rounded toward `+∞`. -/
@[iv64_by addUpImpl Pure.addUp]
def addUp (a b : Float) : Float := addUpSpec a b
/-- Subtraction rounded toward `-∞`. -/
@[iv64_by subDownImpl Pure.subDown]
def subDown (a b : Float) : Float := subDownSpec a b
/-- Subtraction rounded toward `+∞`. -/
@[iv64_by subUpImpl Pure.subUp]
def subUp (a b : Float) : Float := subUpSpec a b
/-- Multiplication rounded toward `-∞`. -/
@[iv64_by mulDownImpl Pure.mulDown]
def mulDown (a b : Float) : Float := mulDownSpec a b
/-- Multiplication rounded toward `+∞`. -/
@[iv64_by mulUpImpl Pure.mulUp]
def mulUp (a b : Float) : Float := mulUpSpec a b
/-- Division rounded toward `-∞`. -/
@[iv64_by divDownImpl Pure.divDown]
def divDown (a b : Float) : Float := divDownSpec a b
/-- Division rounded toward `+∞`. -/
@[iv64_by divUpImpl Pure.divUp]
def divUp (a b : Float) : Float := divUpSpec a b
/-- Square root rounded toward `-∞`. -/
@[iv64_by sqrtDownImpl Pure.sqrtDown]
def sqrtDown (a : Float) : Float := sqrtDownSpec a
/-- Square root rounded toward `+∞`. -/
@[iv64_by sqrtUpImpl Pure.sqrtUp]
def sqrtUp (a : Float) : Float := sqrtUpSpec a

/-- Aliases kept for existing tests / call sites. -/
abbrev avxAddDown := addDown
abbrev avxAddUp := addUp
abbrev avxSubDown := subDown
abbrev avxSubUp := subUp
abbrev avxMulDown := mulDown
abbrev avxMulUp := mulUp
abbrev avxDivDown := divDown
abbrev avxDivUp := divUp
abbrev avxSqrtDown := sqrtDown
abbrev avxSqrtUp := sqrtUp

@[extern "iv64_fe_add_down"] opaque feAddDownC (a b : Float) : Float
@[iv64_by feAddDownC Pure.addDown] def feAddDown (a b : Float) : Float := Pure.addDown a b
@[extern "iv64_fe_add_up"] opaque feAddUpC (a b : Float) : Float
@[iv64_by feAddUpC Pure.addUp] def feAddUp (a b : Float) : Float := Pure.addUp a b
@[extern "iv64_fe_sub_down"] opaque feSubDownC (a b : Float) : Float
@[iv64_by feSubDownC Pure.subDown] def feSubDown (a b : Float) : Float := Pure.subDown a b
@[extern "iv64_fe_sub_up"] opaque feSubUpC (a b : Float) : Float
@[iv64_by feSubUpC Pure.subUp] def feSubUp (a b : Float) : Float := Pure.subUp a b
@[extern "iv64_fe_mul_down"] opaque feMulDownC (a b : Float) : Float
@[iv64_by feMulDownC Pure.mulDown] def feMulDown (a b : Float) : Float := Pure.mulDown a b
@[extern "iv64_fe_mul_up"] opaque feMulUpC (a b : Float) : Float
@[iv64_by feMulUpC Pure.mulUp] def feMulUp (a b : Float) : Float := Pure.mulUp a b
@[extern "iv64_fe_div_down"] opaque feDivDownC (a b : Float) : Float
@[iv64_by feDivDownC Pure.divDown] def feDivDown (a b : Float) : Float := Pure.divDown a b
@[extern "iv64_fe_div_up"] opaque feDivUpC (a b : Float) : Float
@[iv64_by feDivUpC Pure.divUp] def feDivUp (a b : Float) : Float := Pure.divUp a b
@[extern "iv64_fe_sqrt_down"] opaque feSqrtDownC (a : Float) : Float
@[iv64_by feSqrtDownC Pure.sqrtDown] def feSqrtDown (a : Float) : Float := Pure.sqrtDown a
@[extern "iv64_fe_sqrt_up"] opaque feSqrtUpC (a : Float) : Float
@[iv64_by feSqrtUpC Pure.sqrtUp] def feSqrtUp (a : Float) : Float := Pure.sqrtUp a

/-- Run the C self-test (backend vs fesetround vs software oracles, and RN+err vs fesetround) and print a report.
    Returns the number of recorded failures. The official gate is backend vs fesetround. -/
@[extern "iv64_selftest_report"]
opaque selftestReportC (u : Unit) : IO UInt64

/-- The C self-test report (`0` failures, nothing printed, in the pure-Lean build). -/
@[iv64_by selftestReportC]
def selftestReport (_u : Unit) : IO UInt64 := pure 0

@[extern "iv64_run_benches"]
opaque runCBenchesC (u : Unit) : IO UInt64

/-- The C micro-benchmarks (`0`, nothing run, in the pure-Lean build). -/
@[iv64_by runCBenchesC]
def runCBenches (_u : Unit) : IO UInt64 := pure 0

/-- Bit-identical, treating all NaNs as equal (payloads may differ). -/
def sameBitsOrNaN (a b : Float) : Bool :=
  if a.isNaN then b.isNaN else a.toBits == b.toBits

end Interval64.Directed
