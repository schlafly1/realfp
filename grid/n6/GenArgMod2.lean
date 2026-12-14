import RealFPGridN6.ArgMod2
/-! Adds Lean's `argMod2` results to the inputs (run: `cd RealFPMathlib && lake lean ../grid/n6/GenArgMod2.lean`). -/
open Interval64

def hx (s : String) : UInt64 := (s.foldl (fun n c => n * 16 + (if c.toNat ≤ 57 then c.toNat - 48 else c.toNat - 87)) 0).toUInt64
def h16 (x : Float) : String := let s := (Nat.toDigits 16 x.toBits.toNat).asString; "".pushn '0' (16 - s.length) ++ s

#eval show IO Unit from do
  let inp ← IO.FS.readFile "../grid/n6/argmod2_inputs.txt"
  let out := (inp.splitOn "\n").filterMap fun l =>
    match l.splitOn " " with
    | [a, b, c, d] =>
      let Y : Interval64 := ⟨Float.ofBits (hx a), Float.ofBits (hx b)⟩
      let X : Interval64 := ⟨Float.ofBits (hx c), Float.ofBits (hx d)⟩
      some (l ++ " " ++ match argMod2 Y X with
        | none => "none"
        | some A => h16 A.lo ++ " " ++ h16 A.hi)
    | _ => none
  IO.FS.writeFile "../grid/n6/argmod2_vectors.txt" (String.intercalate "\n" out ++ "\n")
  IO.println s!"{out.length} vectors"
