import Lake
open Lake DSL

/-! A downstream project whose LP generator is compiled to native code (`precompileModules :=
true`, no Mathlib import), like realfp's own `RealFPLPNative`, and whose soundness module uses
Mathlib (see README.md).

Against a released or pinned realfp, use the git form with a commit (or a tag once there is one):
```
require realfp_mathlib from git "https://github.com/schlafly1/realfp" @ "<commit-sha>" / "RealFPMathlib"
```
Here the local checkout is used, so the example builds without network access. -/

package «lp_precompiled_demo»

require realfp_mathlib from "../../RealFPMathlib"

/-- Mathlib-free, compiled: builds the LP with `IntLP.ofRows` and checks it with `native_decide`. -/
lean_lib LPPre where
  precompileModules := true

/-- Soundness (Mathlib): turns the checked certificate into `False`. -/
@[default_target]
lean_lib LPPreSound
