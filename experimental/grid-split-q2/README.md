# grid-split-q2 (experimental)

**What it is.** The *split* flow for format-3 certificates (`interval_grid (taylor := 2)`,
`#grid_export_taylor2`; second-order Taylor leaves, [docs/TAYLOR.md](../../docs/TAYLOR.md)). A
format-3 certificate too large for one process is cut by a top tree (`Top`, the same trees as
formats 1 and 2) into sub-certificates. Each group of sub-checks is a separate generated Lean
module (`Job.checkQ`, one `native_decide` per module, glued by `Top.soundQ`), and a generated
`Main.lean` glues the groups (`TopQ`, `proveTopQ2_le/ge`). `grid/showcase.sh` and
`grid/gen_lean.py` run it.

**Why it was moved out of the public surface.** It is a large-certificate workflow that the
library does not need: the single format-3 certificate (`proveQ_le/ge`, `interval_grid (taylor := 2)`)
is unchanged and stays in `RealFPGridNative/TM2.lean` and `RealFPGrid/TM2Sound.lean`. The split
flow does not make anything faster (the single-certificate C check is already threaded; see the
table in docs/TAYLOR.md) and is only useful for memory at about 10⁷ to 10⁸ leaves; it has two
showcases and no other users. The definitions are also additional trusted-surface-adjacent code
(`native_decide` per group), so they are kept out of the default libraries. Nothing was deleted
and nothing changed: the same definitions and proofs, in a library that is not a default target.

**What is here** (Lake library `RealFPGridSplitQ2`, declared in `RealFPMathlib/lakefile.lean`
with `srcDir := "../experimental/grid-split-q2"`):

| Path | What it is |
|---|---|
| `RealFPGridSplitQ2/Native.lean` | `Top.toCertQ`, `Job.checkQ`, `Top.soundQP`, `Top.soundQ`, `TopQ` (`toCert`, `midsOK`, `leaves`, `sound`). Mathlib-free; was in `RealFPGridNative/TM2.lean`. |
| `RealFPGridSplitQ2/Sound.lean` | `proveTopQ_le/ge`, `proveTopQ2_le/ge`. Was in `RealFPGrid/TM2Sound.lean`. |
| `RealFPGridSplitQ2/SplitTests.lean` | `quadTop_sound` (kernel glue) and `splitTestQ` (accepts a good split, rejects swapped and moved splits). Was in `RealFPGridExamples/Q2CheckerTests.lean`. |
| `RealFPGridSplitQ2/LSE6Q2.lean`, `M6Q2.lean` | the showcases `lse6_ge_q2_split` (4.1·10⁵ leaves) and `m6_ge_q2_split` (8.0·10⁷ leaves). Were in `RealFPGridShowcase/`. They need the generated `Gen/` modules. |

**Build and use.**

    cd RealFPMathlib
    lake build RealFPGridSplitQ2                 # definitions, soundness theorems, tests
    cd .. && grid/showcase.sh lse6_d0_q2 LSE6Q2 12 6 cpu    # about 40 s: generates RealFPGridSplitQ2/Gen/LSE6Q2/

`grid/showcase.sh` uses this library automatically for version-3 problem files (override with
`SHOWCASE_LIB` / `SHOWCASE_SRC`). Generated modules `import RealFPGridSplitQ2.Native` /
`.Sound`. To use the split flow from your own project, require `realfp_mathlib` and add a
`lean_lib` with this directory as `srcDir`, as in `RealFPMathlib/lakefile.lean`.
