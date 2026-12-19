# Precompiled downstream LP generator (`precompileModules := true`)

A small downstream Lake project that builds its LPs in Lean and checks them with realfp's compiled
interval LP checker. It shows the setup for a project whose LP generator and checker should run as
native code end to end.

```
lakefile.lean    require realfp_mathlib (local path here; the git form with a commit is in a comment)
lean-toolchain   leanprover/lean4:v4.36.0 (the toolchain realfp uses)
LPPre.lean       Mathlib-free, precompileModules := true; imports RealFPIntLP, RealFPLPITree, RealFPLPBatch
                 builds a tiny IntLP with IntLP.ofRows, reads a sparse `ys idx:hex ...` certificate with
                 certsOf, and proves mkLP.checkInf y = true by native_decide
LPPreSound.lean  imports RealFPMathlib.LP.IntTree and LPPre; proves False with
                 IntLP.false_of_checkInf_ofRows and IRow.holds_of_list
```

## Use

```sh
cd examples/downstream-lp-precompiled
lake build
```

To depend on realfp from git, pin a commit:

```lean
require realfp_mathlib from git "https://github.com/schlafly1/realfp" @ "<commit-sha>" / "RealFPMathlib"
```

Checked on Linux x86-64: `lake build` compiles `LPPre` to a shared library
(`liblp__precompiled__demo_LPPre.so`), and the `native_decide` checks run against it and the core's
C interval kernels. `#print axioms LPPre.no_point` gives the standard axioms `propext`,
`Classical.choice`, `Quot.sound` and the `native_decide` axiom of `LPPre.checked`.

See [docs/LP.md](../../docs/LP.md), "LPs built in Lean from rows" and "Sparse certificates".
