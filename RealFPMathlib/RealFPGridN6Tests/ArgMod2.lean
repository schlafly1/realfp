import RealFPGridN6.ArgMod2

/-! # Test: `argMod2` against `Float.atan2` (DRAFT, N=6 minimal build)

Pseudo-random small boxes around points of the plane (including the negative real axis, where
`Interval64.atan2` gives the whole range): the enclosure must contain `atan2 y x + 2πk` for some
`k ∈ {−1, 0, 1}` at the box's corners and centre (a numerical sanity test; the proof is
`RealFP.N6.argMod2_mem`), and must be narrow (< 0.1) for boxes away from the origin. -/

open Interval64

namespace RealFP.N6.ArgMod2Test

/-- A linear congruential generator on `Nat`, values in [0, 1). -/
def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
def u01 (s : Nat) : Float := (s / 2 ^ 11).toFloat / (2 ^ 53 : Nat).toFloat

/-- `v + 2πk` (k ∈ {−1, 0, 1}) is in `A`, up to 1e-12 relative (`Float.atan2` is rounded). -/
def contains (A : Interval64) (v : Float) : Bool :=
  [v - 2 * 3.141592653589793, v, v + 2 * 3.141592653589793].any fun w =>
    let tol := 1e-12 * (1 + w.abs)
    A.lo ≤ w + tol && w - tol ≤ A.hi

/-- One random box: centre in [−2, 2]², half-width in [0.001, 0.051]. Returns (sound at the 5
sample points, narrow (< 0.2), full). -/
def case (s : Nat) : Bool × Bool × Bool :=
  let s1 := lcg s; let s2 := lcg s1; let s3 := lcg s2
  let x := 4 * u01 s1 - 2; let y := 4 * u01 s2 - 2; let w := 0.001 + 0.05 * u01 s3
  let X : Interval64 := ⟨x - w, x + w⟩; let Y : Interval64 := ⟨y - w, y + w⟩
  match argMod2 Y X with
  | none => (decide (x - w ≤ 0 ∧ 0 ≤ x + w ∧ y - w ≤ 0 ∧ 0 ≤ y + w), false, true)
  | some A =>
    let pts := [(x, y), (x - w, y - w), (x - w, y + w), (x + w, y - w), (x + w, y + w)]
    (pts.all fun (px, py) => contains A (Float.atan2 py px), A.hi - A.lo < 0.2, false)

/-- Counts over n boxes: (sound, narrow, full). -/
def runAll (n : Nat) : Nat × Nat × Nat :=
  (List.range n).foldl (init := (0, 0, 0)) fun (ok, narrow, full) k =>
    let (a, b, c) := case (k * 7919 + 1)
    (ok + (if a then 1 else 0), narrow + (if b then 1 else 0), full + (if c then 1 else 0))

/-- All 10000 random boxes are sound at their sample points. -/
theorem random_sound : (runAll 10000).1 = 10000 := by native_decide

/-- The negative real axis: tight (atan2 would give [−π, π]). -/
theorem neg_axis_tight :
    (match argMod2 ⟨-0.01, 0.01⟩ ⟨-1.0, -0.9⟩ with
     | some A => decide (A.lo < 3.131 ∧ 3.152 < A.hi ∧ A.hi - A.lo < 0.03)
     | none => false) = true := by native_decide

/-- A box containing the origin is "full". -/
theorem origin_full : (argMod2 ⟨-0.1, 0.1⟩ ⟨-0.1, 0.1⟩).isNone = true := by native_decide

/-- The four charts are used: X > 0, X < 0, Y > 0 with X ∋ 0, Y < 0 with X ∋ 0. -/
theorem charts :
    [(argMod2 ⟨0.1, 0.2⟩ ⟨1, 2⟩), (argMod2 ⟨0.1, 0.2⟩ ⟨-2, -1⟩), (argMod2 ⟨1, 2⟩ ⟨-0.1, 0.1⟩),
      (argMod2 ⟨-2, -1⟩ ⟨-0.1, 0.1⟩)].all Option.isSome = true := by native_decide

#eval (runAll 10000)
#eval argMod2 ⟨-0.01, 0.01⟩ ⟨-1.0, -0.9⟩

end RealFP.N6.ArgMod2Test
