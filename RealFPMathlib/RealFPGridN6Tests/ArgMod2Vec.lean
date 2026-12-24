import RealFPGridX.ArgMod2
import RealFPGridNative.Disj

/-! # Tests: the argMod2 reference vectors and tiny strict constants (DRAFT 2)

* `vectors_eq_lean`: `RealFPGridN6Tests/argmod2_vectors.txt` (3000 boxes, written by
  `GenArgMod2.lean`, now in sphere-packing `n6/realfp/`) is exactly Lean's `argMod2`; `test_argmod2.sh` (sphere-packing `n6/realfp/`) checks the C
  reference `rfx_argmod2` (`c/rfx_iv.h`) against the same file (issue E4).
* `strict_bits` (issue E6): goals `f ≤ −2^-1100` and `f ≥ 2^-1100` get the bound bits
  `8000000000000001` (−2^-1074) and `0000000000000001` (2^-1074). -/

namespace RealFP.N6.ArgMod2Vec
open Interval64 RealFP.Grid

def vecs : String := include_str "argmod2_vectors.txt"

def hx (s : String) : UInt64 :=
  (s.foldl (fun n c => n * 16 + (if c.toNat ≤ 57 then c.toNat - 48 else c.toNat - 87)) 0).toUInt64

def lineOK (l : String) : Bool :=
  match l.splitOn " " with
  | [a, b, c, d, "none"] =>
    (argMod2 ⟨Float.ofBits (hx a), Float.ofBits (hx b)⟩ ⟨Float.ofBits (hx c), Float.ofBits (hx d)⟩).isNone
  | [a, b, c, d, e, f] =>
    match argMod2 ⟨Float.ofBits (hx a), Float.ofBits (hx b)⟩ ⟨Float.ofBits (hx c), Float.ofBits (hx d)⟩ with
    | some A => A.lo.toBits == hx e && A.hi.toBits == hx f
    | none => false
  | _ => false

def lines : List String := (vecs.splitOn "\n").filter (· ≠ "")

theorem vectors_eq_lean : lines.length = 3000 ∧ lines.all lineOK = true := by native_decide

def aLe : GAtom := { e := .var 0, upper := true, c := 0 - 1 / 2 ^ 1100, ord := 0 }
def aGe : GAtom := { e := .var 0, upper := false, c := 0 + 1 / 2 ^ 1100, ord := 0 }

theorem strict_bits : aLe.cb = 0x8000000000000001 ∧ aGe.cb = 0x0000000000000001 := by native_decide

end RealFP.N6.ArgMod2Vec
