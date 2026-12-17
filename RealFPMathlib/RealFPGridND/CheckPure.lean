/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RealFPGridND.Check
import RealFPGridX.XPure

/-! # Pure-Lean ND campaign check (choices (2) and (3))

Copies of the D-dependent drivers of RealFPGridND/Check.lean with the pure checker (`XPData`,
`leafOKXP`), in namespace `RealFP.Grid.XP.ND`: `rootChainOKN`, `ndRange`, `ndChunkLeavesOK`,
`ndChunksLeavesOK`, `ndLeafRange`. The data helpers (`ndRoots`, `ndChain`, `ndOpens`, ...) are those of
`RealFP.Grid.ND` (unchanged, no C). Precompiled (lean_lib `RealFPGridND`). -/

open Interval64 Interval64.KF RealFP.Grid RealFP.Grid.ND RealFP.Grid.XP

namespace RealFP.Grid.XP.ND

/-- `rootChainOK` (RealFPGridXSound/Shards.lean), in the precompiled library. -/
def rootChainOKN [ExtTbl] {P : XProb} {Ts : List XTab} (D : XPData P Ts) (r : Nat × List KI)
    (passes : List (List PTree)) : Bool :=
  match chainOpenN splitOK kLower kUpper CLeaf.isOpen passes [r.2] with
  | some (ls, _) => ls.all (leafOKXP D)
  | none => false


/-- **The check of roots `a … b-1`**: each exists, has a chunk group and its chain passes `XP.ND.rootChainOKN`. -/
def ndRange [ExtTbl] {P : XProb} {Ts : List XTab} (D : XPData P Ts) (rootsTxt blob : String) (a b : Nat) : Bool :=
  let rs := ndRoots P.d rootsTxt
  let gs := ndGroups blob
  (List.range' a (b - a)).all fun i =>
    match ndChain P Ts rs gs i with
    | some (r, ps) => XP.ND.rootChainOKN D r ps
    | none => false


/-- The closed leaves of one chunk on its box `r` (a per-chunk sample check for timing, not a stage). -/
def ndChunkLeavesOK [ExtTbl] {P : XProb} {Ts : List XTab} (D : XPData P Ts) (r : Nat × List KI) (s : String) : Bool :=
  match ShardIO.parseChunk s.toUTF8 s.utf8ByteSize with
  | .ok c =>
    match topTreeX P Ts c.top c.recs.toList r.1 r.2 with
    | some t =>
      match leavesD t r.1 r.2 with
      | some lv => lv.all fun p => p.2.2.isOpen || leafOKXP D (p.2.1, p.2.2)
      | none => false
    | none => false
  | .error _ => false


/-- Per-chunk sample check (timing only, not a stage): every chunk of the blob parses and its closed leaves
pass `leafOKXP` on its own box line, at its decoded depth. -/
def ndChunksLeavesOK [ExtTbl] {P : XProb} {Ts : List XTab} (D : XPData P Ts) (blob : String) : Bool :=
  (ndChunks blob).all fun s =>
    match ShardIO.parseChunk s.toUTF8 s.utf8ByteSize with
    | .ok c => XP.ND.ndChunkLeavesOK D (chunkRootDepth P Ts c, c.box) s
    | .error _ => false


/-- **Closed leaves `a … b-1` of root `i`** pass `leafOKXP` (a big root split over modules). -/
def ndLeafRange [ExtTbl] {P : XProb} {Ts : List XTab} (D : XPData P Ts) (rootsTxt blob : String) (i a b : Nat) : Bool :=
  match ndRootLeaves P Ts rootsTxt blob i with
  | some (ls, _) => ((ls.drop a).take (b - a)).all (leafOKXP D)
  | none => false


end RealFP.Grid.XP.ND
