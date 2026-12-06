import Lean

/-! # Global options of `interval_grid` (fast mode, trust level, certificate cache)

Set them with `set_option` in a file, for a whole Lake package with
`leanOptions := #[⟨`weak.realfp.grid.fast, true⟩]` in `lakefile.lean`, or (no edits at all)
with the environment variables, which override the options:

* `realfp.grid.fast` / `REALFP_GRID_FAST=1`: fast mode (`docs/Flyspeck.md`): every
  `interval_grid` uses format 4, the tool's `--engine fast` (GPU breadth-first search on big
  problems, CPU depth-first search otherwise), the certificate cache, and `(check := auto)`.
* `realfp.grid.check` / `REALFP_GRID_CHECK=cpu|gpu|auto`: overrides every `(check := …)`.
  `cpu` rechecks every certificate with `native_decide` only (the axiom
  `RealFP.Grid.gpu_check_trusted` disappears), with the same cached certificates.
* `realfp.grid.gpuMinHex`: `(check := auto)` uses the GPU check for certificates of at least this
  many hex digits (default 2·10⁶, about 2–5 s of CPU check), when the GPU is usable.
* `realfp.grid.cacheDir` / `REALFP_GRID_CACHE`: the certificate cache (relative paths: to the
  working directory, the package root under Lake); default `.realfp-grid-cache` in fast mode.
-/

register_option realfp.grid.fast : Bool := {
  defValue := false
  descr := "interval_grid fast mode: format 4, realfp-grid --engine fast, certificate cache, \
    (check := auto) (docs/Flyspeck.md; env REALFP_GRID_FAST=1)" }

register_option realfp.grid.check : String := {
  defValue := ""
  descr := "interval_grid: override every (check := …): \"cpu\", \"gpu\" or \"auto\"; \
    \"\" = as written (env REALFP_GRID_CHECK overrides)" }

register_option realfp.grid.gpuMinHex : Nat := {
  defValue := 2000000
  descr := "interval_grid (check := auto): GPU check for certificates of at least this many hex digits" }

register_option realfp.grid.cacheDir : String := {
  defValue := ""
  descr := "interval_grid certificate cache directory (relative to the working directory); \
    default .realfp-grid-cache in fast mode (env REALFP_GRID_CACHE overrides)" }
