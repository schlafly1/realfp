import RealFPGridN6.Split

/-! # Test: split rule `sr = 2` against the Python reference (DRAFT)

`grid/n6/split_vectors.txt` (from `grid/n6/gen_split_vectors.py`, using `grid/n6/n6ref.py`): per line
`l expected`, 15 box intervals (bits), 15 weights (`c <bits>` or `s <g> <bits>`). Includes ties,
degenerate variables and NaN weights. The C version is tested on the same file
(`grid/n6/test_split.sh`). -/

open Interval64 RealFP.Grid

namespace RealFP.N6.SplitTest

def hexNat (s : String) : Nat :=
  s.foldl (fun n c => n * 16 + (if c.isDigit then c.toNat - 48 else c.toNat - 87)) 0

def fb (s : String) : Float := Float.ofBits (hexNat s).toUInt64

partial def weights : List String → List SrW
  | "c" :: w :: t => .c (fb w) :: weights t
  | "s" :: g :: w :: t => .sinmax g.toNat! (fb w) :: weights t
  | _ => []

def parse (line : String) : Option (Array Interval64 × Array SrW × Nat × Nat) :=
  match line.splitOn " " with
  | l :: e :: rest =>
    let bx := (rest.take 30).toArray
    let env := (List.range 15).toArray.map fun i => (⟨fb bx[2 * i]!, fb bx[2 * i + 1]!⟩ : Interval64)
    some (env, (weights (rest.drop 30)).toArray, l.toNat!, e.toNat!)
  | _ => none

def vecs : List (Array Interval64 × Array SrW × Nat × Nat) :=
  ((include_str "../../grid/n6/split_vectors.txt").splitOn "\n").filterMap parse

theorem count : vecs.length = 200 := by native_decide

/-- Lean `splitVarWt` agrees with the Python reference on every vector. -/
theorem lean_eq_python :
    vecs.all (fun (env, ws, l, e) => splitVarWt ws 15 l env == e) = true := by native_decide

end RealFP.N6.SplitTest
