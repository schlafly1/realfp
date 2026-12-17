import RealFPGridX.X
import RealFPGridX.Sha256

/-! # The refine file `realfp-grid-refine 1` (FINE_SPEC.md; IO helpers; docs/grid-refinement.md)

* `parseRefine body`: the body (bytes before the `# sha256` trailer) to an `XRef` (with its base
  sha, qs fnv, zlo). Checks: header lines, `sub`, two axes, `cells N` = number of `C i j e…`
  lines, each with `16·sub²` lower-case hex digits, `i, j < 65536`, strictly increasing `(i, j)`.
* `refineText Th Rf`: the body emitted from an `XRef` (round trip: equal bytes, so equal sha256).
* `refineTab T Rf`: the table with the refinement attached (checks base sha, zlo, sub·n). -/

open Interval64 Interval64.KF

namespace RealFP.Grid.RefineIO

def hexPad (w n : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 n)
  "".pushn '0' (w - s.length) ++ s

def hexNat? (s : String) : Option Nat :=
  if !s.isEmpty && s.all hexLower then some (s.foldl (fun n c => n * 16 + hexDig c) 0) else none

structure RefHdr where
  base : String
  sub : Nat
  ax0 : TabAxis
  ax1 : TabAxis
  zlo : Nat
  qs : String
  cells : Nat

def parseAxis (l : String) : Except String TabAxis := do
  match l.splitOn " " with
  | ["axis", n, lo, hi] =>
    let some n := n.toNat? | throw s!"bad axis {l}"
    let some lo := hexNat? lo | throw s!"bad axis {l}"
    let some hi := hexNat? hi | throw s!"bad axis {l}"
    return { n, hlo := lo, hhi := hi }
  | _ => throw s!"bad axis line {l}"

/-- Parse the body; `sha` = its sha256 (stored as `XRef.sha`). -/
def parseRefine (body sha : String) : Except String (XRef × RefHdr) := do
  let ls := (body.splitOn "\n").toArray
  unless ls.size ≥ 10 do throw "refine: too short"
  unless ls[0]! == "realfp-grid-refine 1" && ls[1]! == "draft 1" do throw "refine: not realfp-grid-refine 1 / draft 1"
  let some base := (ls[2]!.dropPrefix? "base ").map (·.toString) | throw "refine: base line"
  let some sb := (ls[3]!.dropPrefix? "sub ").bind (·.toString.toNat?) | throw "refine: sub line"
  let ax0 ← parseAxis ls[4]!
  let ax1 ← parseAxis ls[5]!
  let some zlo := (ls[6]!.dropPrefix? "zlo ").bind (fun s => hexNat? s.toString) | throw "refine: zlo line"
  let some qs := (ls[7]!.dropPrefix? "qs ").map (·.toString) | throw "refine: qs line"
  let some cells := (ls[8]!.dropPrefix? "cells ").bind (·.toString.toNat?) | throw "refine: cells line"
  unless 0 < sb do throw "refine: sub = 0"
  let ne := 16 * (sb * sb)
  let mut parts : Array String := Array.mkEmpty cells
  let mut prev : Option (Nat × Nat) := none
  let mut n := 0
  for l in ls.extract 9 ls.size do
    if l.isEmpty then continue
    match l.splitOn " " with
    | ["C", i, j, e] =>
      let some i := i.toNat? | throw s!"refine: bad C line {n}"
      let some j := j.toNat? | throw s!"refine: bad C line {n}"
      unless i < 65536 && j < 65536 do throw s!"refine: index ≥ 65536 at record {n}"
      unless e.utf8ByteSize == ne && e.all hexLower do throw s!"refine: record {n}: entries"
      if let some (pi, pj) := prev then
        unless pi < i || (pi == i && pj < j) do throw s!"refine: record {n} not after the previous one"
      prev := some (i, j)
      parts := parts.push (hexPad 4 i ++ hexPad 4 j ++ e)
      n := n + 1
    | _ => throw s!"refine: bad line after record {n}"
  unless n == cells do throw s!"refine: {n} records ≠ cells {cells}"
  let Rf : XRef := { sub := sb, ax0, ax1, n, D := String.join parts.toList, base, qs, sha }
  return (Rf, { base, sub := sb, ax0, ax1, zlo, qs, cells })

/-- Record `k`'s entries (hex). -/
def recHex (Rf : XRef) (D : ByteArray) (k : Nat) : String :=
  let a := Rf.recLen * k + 8
  (String.fromUTF8? (D.extract a (a + 16 * (Rf.sub * Rf.sub)))).getD ""

/-- The refine body of `Rf` (zlo from the table header `Th`). -/
def refineText (Th : TabHdr) (Rf : XRef) : String := Id.run do
  let D := Rf.D.toUTF8
  let ax (a : TabAxis) := s!"axis {a.n} {hex16 a.hlo} {hex16 a.hhi}\n"
  let mut parts : Array String := #["realfp-grid-refine 1\ndraft 1\n", s!"base {Rf.base}\nsub {Rf.sub}\n",
    ax Rf.ax0, ax Rf.ax1, s!"zlo {hex16 Th.zlo}\nqs {Rf.qs}\ncells {Rf.n}\n"]
  for k in [0:Rf.n] do
    parts := parts.push s!"C {Rf.recI k} {Rf.recJ k} {recHex Rf D k}\n"
  return String.join parts.toList

/-- Attach a parsed refinement to its table: the base sha and zlo agree, the fine axes are `sub`
times the coarse ones. -/
def refineTab (T : XTab) (Rf : XRef) (H : RefHdr) : Except String XTab := do
  unless H.base == T.sha do throw s!"refine: base {H.base} ≠ table sha {T.sha}"
  unless H.zlo == T.hdr.zlo do throw "refine: zlo ≠ the table's"
  unless Rf.ax0.n == Rf.sub * T.hdr.ax0.n && Rf.ax1.n == Rf.sub * T.hdr.ax1.n do throw "refine: axes ≠ sub · n"
  return { T with ref := some Rf }

end RealFP.Grid.RefineIO
