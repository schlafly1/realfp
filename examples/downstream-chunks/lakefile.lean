import Lake
open Lake DSL

/-! A downstream project that uses realfp's LP batch checker, one module per chunk of LPs
(see README.md). To test against a local clone of realfp, replace the `require` line by
`require realfp_mathlib from "/path/to/realfp/RealFPMathlib"`. -/

package «chunks_demo»

require realfp_mathlib from git "https://github.com/schlafly1/realfp" @ "main" / "RealFPMathlib"

/-- `Chunks` (the combining module) and every `Chunks.C…` module. `lake build` builds the chunk
    modules in parallel, then the combining one. -/
@[default_target]
lean_lib Chunks where
  globs := #[.one `Chunks, .submodules `Chunks]
