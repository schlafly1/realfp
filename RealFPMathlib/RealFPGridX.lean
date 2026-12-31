import RealFPGridX.ArgMod2
import RealFPGridX.Split
import RealFPGridX.Tapes
import RealFPGridX.Tab
import RealFPGridX.X
import RealFPGridX.Refine
import RealFPGridX.RefineIO
import RealFPGridX.Roots
import RealFPGridX.Sha256
import RealFPGridX.Shards
import RealFPGridX.ShardIO
import RealFPGridX.W
import RealFPGridX.XGrid

/-! Generic format-5 grid checker (native part, Mathlib-free, precompiled): problems with plain, pair-table and family atoms,
the tree checker, the refinement (fine leaf), root lists, shard drivers. Soundness: `RealFPGridXSound`. Formerly the generic part of
`RealFPGridN6` (the N=6 problem itself moved to `sphere-packing/lean-n6/`); see docs/generic-grid.md. -/
