import RealFPGridSplitQ2.Sound
import RealFPGridExamples.Q2CheckerTests

/-! Tests of the split format-3 path (moved from `RealFPGridExamples/Q2CheckerTests.lean`). The build
fails (`#eval` throws) if a sub-check or the glue disagrees with the expected result. -/

open Interval64 Interval64.KF RealFP.Grid RealFP.Grid.Tests RealFP.Grid.TMTests RealFP.Grid.Q2Tests

namespace RealFP.Grid.Q2SplitTests

/-! ### Split format-3 certificates (`Top.toCertQ`, `Job.checkQ`, `Top.soundQ`, `TopQ`)

The quadratic on `[-1,1]²` split at `x = 0` (bits of `0.0` are `0`), each half certified by
the built-in search; the sub-checks must pass, the glued certificate must pass `checkQ`, and
swapping the halves' certificates or moving the split point must make some check fail. -/

/-- The split tree for `eQuad ≥ c` on `[-1,1]²`, cut at `x = 0`; `swap` exchanges the halves. -/
def quadTop (c : Rat) (swap : Bool) : Top :=
  let cb := (KI.ofRat c).hi
  let half (lo hi : Rat) : String :=
    match searchGridQ eQuad false cb 2 (env [(lo, hi), (-1,1)]) 200 1000000 with
    | .ok (hex, _) => hex
    | .error _ => "0"
  let l := half (-1) 0
  let r := half 0 1
  if swap then .split 0 0 (.sub 0 r) (.sub 0 l) else .split 0 0 (.sub 0 l) (.sub 0 r)

def quadE : List KI := boxes [(-1,1),(-1,1)]
def quadCb : Nat := (KI.ofRat (-1/318)).hi

/-- Kernel-checked glue: `Top.soundQ` with `native_decide` on the sub-checks. -/
theorem quadTop_sound :
    checkQ eQuad false (if false then gLe quadCb else gGe quadCb)
      ((quadTop (-1/318) false).toCertQ 2 quadE) (quadE.map toIC) = true :=
  Top.soundQ _ _ _ _ _ _ (by native_decide) (by native_decide)

/-- Runtime checks of the split path, including failures. -/
def splitTestQ : IO Unit := do
  let t := quadTop (-1/318) false
  let ok := (t.jobs quadE).all (Job.checkQ eQuad false quadCb 2)
  let glued := checkQ eQuad false (gGe quadCb) (t.toCertQ 2 quadE) (quadE.map toIC)
  let sw := quadTop (-1/318) true
  let swOk := (sw.jobs quadE).all (Job.checkQ eQuad false quadCb 2)
  let swGlued := checkQ eQuad false (gGe quadCb) (sw.toCertQ 2 quadE) (quadE.map toIC)
  -- split point moved to x = 1/2 (bits of 0.5): the halves' certificates no longer cover it
  let mv : Top := match t with
    | .split i _ l r => .split i 0x3FE0000000000000 l r
    | t => t
  let mvOk := (mv.jobs quadE).all (Job.checkQ eQuad false quadCb 2)
  -- two-level glue (`TopQ`) over the same halves
  let tq : TopQ := match t with
    | .split i m (.sub l0 h0) (.sub l1 h1) =>
      .split i m (.leaf (decodeGridQ 2 l0 h0 (env [(-1,0),(-1,1)])))
        (.leaf (decodeGridQ 2 l1 h1 (env [(0,1),(-1,1)])))
    | _ => .leaf default
  let tqOk := tq.midsOK && (tq.leaves quadE).all (fun p => checkQ eQuad false (gGe quadCb) p.1 (p.2.map toIC))
  let tqGlued := checkQ eQuad false (gGe quadCb) tq.toCert (quadE.map toIC)
  unless ok && glued && tqOk && tqGlued do
    throw <| .userError s!"split (format 3): rejected ({ok} {glued} {tqOk} {tqGlued})"
  if swOk || swGlued || mvOk then
    throw <| .userError s!"split (format 3): bad split accepted ({swOk} {swGlued} {mvOk})"
  IO.println s!"split (format 3): 2 sub-checks, Top and TopQ glue accepted; swapped / moved split rejected"

end RealFP.Grid.Q2SplitTests

open RealFP.Grid.Q2SplitTests in
#eval splitTestQ

#print axioms RealFP.Grid.Q2SplitTests.quadTop_sound
#print axioms RealFP.Grid.proveTopQ_le
#print axioms RealFP.Grid.proveTopQ_ge
#print axioms RealFP.Grid.proveTopQ2_le
#print axioms RealFP.Grid.proveTopQ2_ge
#print axioms RealFP.Grid.Top.soundQ
#print axioms RealFP.Grid.TopQ.sound
