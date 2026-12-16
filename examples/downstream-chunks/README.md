# Chunked LP batches in a downstream Lake project

A project of your own that `require`s realfp and proves a few thousand LP leaves infeasible. Each chunk
of a few hundred LPs is its own module (one `realfp_lp` theorem, `Chunks.C000.inf`, …), and one
combining module (`Chunks.lean`) joins them with `forall_mem_append`. `lake build` checks the chunk
modules in parallel, rebuilds only the chunks whose data changed, and needs no hand-made `.olean`,
`lake env` or flags. The data here are 4 tiny synthetic LPs (not real data); the layout is what matters.

```
lakefile.lean        require realfp_mathlib …; lean_lib Chunks (globs Chunks + Chunks.*)
lean-toolchain       the toolchain realfp uses (leanprover/lean4:v4.36.0)
split_chunks.py      writes data/ and Chunks/ and Chunks.lean from all.lps + all.certs
data/C000.lps …      the chunk data (each block starts with `realfp-lp-data 1`)
data/C000.certs …    their certificates (`realfp-lpf-cert 1` blocks, same order)
Chunks/C000.lean …   import RealFPMathlib.LP.BatchTactic; def D := IntLP.parseMany (include_str …);
                     theorem inf := by realfp_lp (cert := "../data/C000.certs")
Chunks.lean          imports every chunk; theorem all_inf := forall_mem_append C000.inf C001.inf
```

## Use

1. Make the data and certificates (see [docs/LP.md](../../docs/LP.md); `python3 lp/realfp_lp.py --batch
   all.lps -o all.certs`).
2. Copy this directory, `python3 split_chunks.py --lps all.lps --certs all.certs --per 200` (use `--point`
   for plain rational `RatLP` data). A few MB of data per chunk is a good size.
3. `lake build` (`lake build Chunks.C003` for one chunk). The first build fetches realfp and Mathlib; the
   `require` pins `@ "main"`: use a tag or a commit of realfp once you have one you trust.
4. `lake lean Chunks.lean` or `#print axioms Chunks.all_inf`: the standard axioms plus one
   `native_decide` axiom per chunk (`Chunks.C000.inf._native.native_decide.ax_1_1`). The statement is
   `∀ D ∈ C000.D ++ C001.D, ∀ a b, D.Encl a b → ¬ ∃ x, D.inBox x ∧ D.feasibleWith a b x`.

`include_str` and `cert :=` paths are relative to the `.lean` file, hence `../data/`. Commands that run a
single file, such as `lake lean Chunks/C000.lean`, work from this directory; do not use plain `lean` or
`lake env lean` without the flags of `lake exe realfp-lean-args Chunks/C000.lean` (the compiled checker
is then interpreted, 3–4 times slower; see docs/LP.md, "Running batch files").

## Testing against a local clone of realfp

Replace the `require` line by `require realfp_mathlib from "/path/to/realfp/RealFPMathlib"`. Lake then
wants Mathlib in `.lake/packages`: either run `lake update` (a full download and build), or reuse the
clone's: `mkdir -p .lake/packages && ln -s /path/to/realfp/RealFPMathlib/.lake/packages/* .lake/packages/` and copy
the clone's `lake-manifest.json` entries (the manifest must list the same packages with `"type": "path"`
for realfp_mathlib / realfp_core and the same revisions for the others).

## Measured

150 synthetic IntLP leaves (1575 rows × 865 columns each, 13 MB) in 6 chunks of 25: `lake build` 8 s wall
(8 cores, shared box). The combining module is a one-line proof from
imports; `lake lean Chunks.lean` peaks at 3.3 GB, against 3.1 GB for the bare import of
`RealFPMathlib.LP.BatchTactic` (so the chunks cost no memory in the combining module).
