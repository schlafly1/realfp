/- Same as PureBench, plus the C kernels (`Interval64.Directed`). -/
import Interval64
import Interval64.Pure
open Interval64
def xs (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  s ^^^ (s <<< 17)
def mMant : UInt64 := 0x000FFFFFFFFFFFFF

def mkData (n : Nat) : Array Float := Id.run do
  let mut s : UInt64 := 88172645463325252
  let mut a := Array.mkEmpty n
  for _ in [0:n] do
    s := xs s
    let k : UInt64 := (s >>> 58) % 40
    let e : UInt64 := 0x3FF - 20 + k
    let bits : UInt64 := ((s >>> 3) &&& mMant) ||| (e <<< 52)
    a := a.push (Float.ofBits bits)
  return a
def timeIt (name : String) (n : Nat) (f : Float → Float → Float) (d : Array Float) : IO Unit := do
  let t0 ← IO.monoNanosNow
  let mut acc : Float := 0
  let m := d.size
  for i in [0:n] do
    acc := acc + f d[i % m]! d[(i * 7 + 3) % m]!
  let t1 ← IO.monoNanosNow
  let sec := (t1 - t0).toFloat / 1e9
  IO.println s!"{name}: {n.toFloat / sec / 1e6} Mops/s   (chk {acc.toBits % 1000})"
def main (args : List String) : IO Unit := do
  let n := (args.head?.bind String.toNat?).getD 20000000
  let d := mkData 4096
  timeIt "loop baseline (a+b)" n (fun a b => a + b) d
  timeIt "C    addUp" n Directed.addUp d
  timeIt "C    mulUp" n Directed.mulUp d
  timeIt "C    divUp" n Directed.divUp d
  timeIt "C    sqrtUp" n (fun a _ => Directed.sqrtUp a) d
  timeIt "pure addUp" n Pure.addUp d
  timeIt "pure mulUp" n Pure.mulUp d
  timeIt "pure divUp" n Pure.divUp d
  timeIt "pure sqrtUp" n (fun a _ => Pure.sqrtUp a) d
  timeIt "spec addUp" (n / 20) Directed.addUpSpec d
  timeIt "spec mulUp" (n / 20) Directed.mulUpSpec d
  timeIt "spec divUp" (n / 20) Directed.divUpSpec d
  timeIt "spec sqrtUp" (n / 20) (fun a _ => Directed.sqrtUpSpec a) d
