/-
Copyright (c) 2026 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Reproducible randomized differential tests for the grid C checkers (formats 1-4)
and the iv-tape flat-tape batch evaluator (including malformed-tape tests):
  * Format 1: `checkTapeExt` vs `checkGridSpec`
  * Format 2: `checkTapeTExt` vs `checkGridTSpec`
  * Format 3: `checkTapeQExt` vs `checkGridQSpec`
  * Format 4: `checkTapeVExt` vs `checkGridVSpec` (and `checkGridVT`)
  * iv-tape:  `evalLeafBatchCpuExt` vs `evalLeafBatchSpec` (valid & malformed tapes)

Environment variables (for large local runs):
  * `GRID_DIFF_N`        — cases per format 1-4 (default: 2000)
  * `GRID_DIFF_IVTAPE_N` — iv-tape cases (default: 5000)
  * `GRID_DIFF_SEED`     — 64-bit RNG seed (default: 0x5245414C46503332)
-/
import RealFPGridNative.Tape
import RealFPGridNative.TM
import RealFPGridNative.TM2
import RealFPGridNative.Disj
import RealFPGridX.Tapes
import RealFPGridX.VPureBatch

open Interval64 Interval64.KF RealFP.Grid RealFP.Grid.VPure

namespace RealFP.Grid.DiffTest

/-- SplitMix64 PRNG for reproducible test generation. -/
private def rngNext (s : UInt64) : UInt64 × UInt64 :=
  let s' := s + 0x9e3779b97f4a7c15
  let z := (s' ^^^ (s' >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  (z ^^^ (z >>> 31), s')

private def rngNat (s : UInt64) (bound : Nat) : Nat × UInt64 :=
  let (r, s') := rngNext s
  (if bound == 0 then 0 else r.toNat % bound, s')

private def rngBool (s : UInt64) : Bool × UInt64 :=
  let (r, s') := rngNext s
  ((r &&& 1) == 1, s')

private def rngRat (s : UInt64) : Rat × UInt64 :=
  let (n, s) := rngNat s 17
  let (d, s) := rngNat s 4
  let num : Int := (n : Int) - 8
  let den : Nat := match d with | 0 => 1 | 1 => 2 | 2 => 4 | _ => 3
  ((num : Rat) / (den : Rat), s)

/-- Random interval box of dimension `d`, mixing narrow, wide, point, and sign-crossing intervals. -/
private def rngBox (s : UInt64) (d : Nat) : List Interval64 × UInt64 := Id.run do
  let mut st := s
  let mut out : Array Interval64 := Array.mkEmpty d
  for _ in [0:d] do
    let (kind, st1) := rngNat st 10
    let (a, st2) := rngNat st1 1000
    let (w, st3) := rngNat st2 500
    st := st3
    let lo : Float :=
      if kind == 0 then 0.0
      else if kind == 1 then -1.0
      else if kind == 2 then 0.5
      else (Float.ofNat a - 500.0) / 100.0
    let hi : Float :=
      if kind == 0 then 0.0
      else if kind == 3 then lo
      else lo + Float.ofNat (w + 1) / 400.0
    out := out.push ⟨lo, hi⟩
  return (out.toList, st)

/-- Random `IExpr` over variables `0 .. d-1` of bounded depth. -/
private def rngIExpr (s : UInt64) (d : Nat) : Nat → IExpr × UInt64
  | 0 =>
    let (k, s) := rngNat s 3
    if k == 0 then
      let (q, s) := rngRat s
      (.rat q, s)
    else
      let (v, s) := rngNat s d
      (.var v, s)
  | depth + 1 =>
    let (op, s) := rngNat s 15
    match op with
    | 0 => let (v, s) := rngNat s d; (.var v, s)
    | 1 => let (q, s) := rngRat s; (.rat q, s)
    | 2 => let (a, s) := rngIExpr s d depth; let (b, s) := rngIExpr s d depth; (.add a b, s)
    | 3 => let (a, s) := rngIExpr s d depth; let (b, s) := rngIExpr s d depth; (.sub a b, s)
    | 4 => let (a, s) := rngIExpr s d depth; let (b, s) := rngIExpr s d depth; (.mul a b, s)
    | 5 => let (a, s) := rngIExpr s d depth; (.neg a, s)
    | 6 => let (a, s) := rngIExpr s d depth; let (p, s) := rngNat s 4; (.pow a p, s)
    | 7 => let (a, s) := rngIExpr s d depth; let (b, s) := rngIExpr s d depth; (.div a b, s)
    | 8 => let (a, s) := rngIExpr s d depth; (.sqrt a, s)
    | 9 => let (a, s) := rngIExpr s d depth; (.exp a, s)
    | 10 => let (a, s) := rngIExpr s d depth; (.log a, s)
    | 11 => let (a, s) := rngIExpr s d depth; (.sin a, s)
    | 12 => let (a, s) := rngIExpr s d depth; (.cos a, s)
    | 13 => let (a, s) := rngIExpr s d depth; (.atan a, s)
    | _ => let (a, s) := rngIExpr s d depth; (.abs a, s)

/-- Random hex certificate string (mixes short valid-looking trees, empty, odd, and garbage strings). -/
private def rngHex (s : UInt64) (maxNibbles : Nat) : String × UInt64 := Id.run do
  let (kind, s1) := rngNat s 12
  if kind == 0 then return ("", s1)
  if kind == 1 then return ("0", s1)
  if kind == 2 then return ("z!", s1)
  let (len, s2) := rngNat s1 maxNibbles
  let len := len + 1
  let mut st := s2
  let mut chars : List Char := []
  let digits : Array Char := #['0','1','2','3','4','5','6','7','8','9','a','b','c','d','e','f']
  for _ in [0:len] do
    let (k, st') := rngNat st 16
    st := st'
    chars := digits[k]! :: chars
  return (String.ofList chars, st)

/-- Pick a bound `c` near the evaluated range of `e` so both true and false outcomes occur often. -/
private def pickBound (s : UInt64) (e : IExpr) (env : List Interval64) (upper : Bool) :
    Rat × Nat × UInt64 :=
  let R := evalI env e
  let (mode, s) := rngNat s 5
  let q : Rat :=
    if R.lo.isNaN || R.hi.isNaN || R.lo.isInf || R.hi.isInf then 0
    else
      let loQ := (Interval64.Spec.bitsToRat? R.lo.toBits).getD 0
      let hiQ := (Interval64.Spec.bitsToRat? R.hi.toBits).getD 0
      let midQ := (loQ + hiQ) / 2
      match mode with
      | 0 => if upper then hiQ + 1 else loQ - 1   -- likely true
      | 1 => if upper then loQ - 1 else hiQ + 1   -- likely false
      | 2 => midQ                                 -- borderline (splits may succeed)
      | 3 => if upper then hiQ else loQ           -- exact endpoint
      | _ => 0
  let cNat := if upper then (KI.ofRat q).lo else (KI.ofRat q).hi
  (q, cNat, s)

/-- Format 1: raw C `checkTapeExt` vs Lean spec `checkGridSpec`. -/
def diffFormat1 (n : Nat) (s0 : UInt64) : IO (Nat × Nat × UInt64) := do
  let mut s := s0
  let mut mismatches : Nat := 0
  let mut nTrue : Nat := 0
  for i in [0:n] do
    let (d0, s1) := rngNat s 4
    let d := d0 + 1
    let (depth, s2) := rngNat s1 3
    let (e, s3) := rngIExpr s2 d (depth + 1)
    let (env, s4) := rngBox s3 d
    let (upper, s5) := rngBool s4
    let (_, c, s6) := pickBound s5 e env upper
    let (l0, s7) := rngNat s6 4
    let (hex, s8) := rngHex s7 6
    s := s8
    let fe := compile e
    let spec := checkGridSpec fe upper c d l0 hex env
    let cRes :=
      match toTape fe with
      | some (code, ks) =>
          if env.length == d && 0 < d && d ≤ gridMaxD && c < 2 ^ 64 && l0 < 2 ^ 20 then
            checkTapeExt code ks (if upper then 1 else 0) c.toUInt64 d.toUInt32 l0.toUInt32 hex
              (boxFA env) Tape.unaryFns Tape.atan2Fn
          else spec
      | none => spec
    if spec then nTrue := nTrue + 1
    if cRes != spec then
      mismatches := mismatches + 1
      if mismatches ≤ 5 then
        IO.eprintln s!"[fmt1 #{i}] MISMATCH c={cRes} spec={spec} d={d} l0={l0} hex={hex}"
  return (mismatches, nTrue, s)

/-- Format 2: raw C `checkTapeTExt` vs Lean spec `checkGridTSpec`. -/
def diffFormat2 (n : Nat) (s0 : UInt64) : IO (Nat × Nat × UInt64) := do
  let mut s := s0
  let mut mismatches : Nat := 0
  let mut nTrue : Nat := 0
  for i in [0:n] do
    let (d0, s1) := rngNat s 3
    let d := d0 + 1
    let (depth, s2) := rngNat s1 2
    let (e, s3) := rngIExpr s2 d (depth + 1)
    let (env, s4) := rngBox s3 d
    let (upper, s5) := rngBool s4
    let (_, c, s6) := pickBound s5 e env upper
    let (l0, s7) := rngNat s6 3
    let (hex, s8) := rngHex s7 6
    s := s8
    let spec := checkGridTSpec e upper c d l0 hex env
    let cRes :=
      match tapeTOf e d with
      | some (code, ks, outs, cs) =>
          if env.length == d && 0 < d && d ≤ gridMaxD && c < 2 ^ 64 && l0 < 2 ^ 20 then
            checkTapeTExt (u32Bytes code) ⟨ks⟩ (u32Bytes outs) (u32Bytes cs) (if upper then 1 else 0)
              c.toUInt64 d.toUInt32 l0.toUInt32 hex (boxFA env) Tape.unaryFns Tape.atan2Fn
          else spec
      | none => spec
    if spec then nTrue := nTrue + 1
    if cRes != spec then
      mismatches := mismatches + 1
      if mismatches ≤ 5 then
        IO.eprintln s!"[fmt2 #{i}] MISMATCH c={cRes} spec={spec} d={d} l0={l0} hex={hex}"
  return (mismatches, nTrue, s)

/-- Format 3: raw C `checkTapeQExt` vs Lean spec `checkGridQSpec`. -/
def diffFormat3 (n : Nat) (s0 : UInt64) : IO (Nat × Nat × UInt64) := do
  let mut s := s0
  let mut mismatches : Nat := 0
  let mut nTrue : Nat := 0
  for i in [0:n] do
    let (d0, s1) := rngNat s 2
    let d := d0 + 1
    let (depth, s2) := rngNat s1 2
    let (e, s3) := rngIExpr s2 d (depth + 1)
    let (env, s4) := rngBox s3 d
    let (upper, s5) := rngBool s4
    let (_, c, s6) := pickBound s5 e env upper
    let (l0, s7) := rngNat s6 3
    let (hex, s8) := rngHex s7 6
    s := s8
    let spec := checkGridQSpec e upper c d l0 hex env
    let cRes :=
      match tapeQOf e d with
      | some (code, ks, outs, cs, ne) =>
          if env.length == d && 0 < d && d ≤ gridMaxD && c < 2 ^ 64 && l0 < 2 ^ 20 && ne < 2 ^ 32 then
            checkTapeQExt (u32Bytes code) ⟨ks⟩ (u32Bytes outs) (u32Bytes cs) ne.toUInt32 q2Consts
              (if upper then 1 else 0) c.toUInt64 d.toUInt32 l0.toUInt32 hex (boxFA env)
              Tape.unaryFns Tape.atan2Fn
          else spec
      | none => spec
    if spec then nTrue := nTrue + 1
    if cRes != spec then
      mismatches := mismatches + 1
      if mismatches ≤ 5 then
        IO.eprintln s!"[fmt3 #{i}] MISMATCH c={cRes} spec={spec} d={d} l0={l0} hex={hex}"
  return (mismatches, nTrue, s)

/-- Random list of `GAtom`s for format 4 and iv-tape tests. -/
private def rngAtoms (s : UInt64) (d : Nat) (env : List Interval64) (maxAtoms : Nat) :
    List GAtom × UInt64 := Id.run do
  let (na0, s1) := rngNat s maxAtoms
  let na := na0 + 1
  let mut st := s1
  let mut acc : List GAtom := []
  for _ in [0:na] do
    let (depth, st1) := rngNat st 2
    let (e, st2) := rngIExpr st1 d (depth + 1)
    let (upper, st3) := rngBool st2
    let (q, _, st4) := pickBound st3 e env upper
    let (ord, st5) := rngNat st4 3
    st := st5
    acc := { e := e, upper := upper, c := q, ord := ord } :: acc
  return (acc.reverse, st)

/-- Format 4: raw C `checkTapeVExt` vs Lean spec `checkGridVSpec` (and `checkGridVT`). -/
def diffFormat4 (n : Nat) (s0 : UInt64) : IO (Nat × Nat × UInt64) := do
  let mut s := s0
  let mut mismatches : Nat := 0
  let mut nTrue : Nat := 0
  for i in [0:n] do
    let (nv0, s1) := rngNat s 3
    let nv := nv0 + 1
    let (d0, s2) := rngNat s1 nv
    let d := d0 + 1
    let (env, s3) := rngBox s2 nv
    let (as, s4) := rngAtoms s3 nv env 3
    let (l0, s5) := rngNat s4 3
    let (sr, s6) := rngNat s5 2
    let (hasAct, s7) := rngNat s6 4
    let (actIdx, s8) := rngNat s7 as.length
    let act : Option Nat := if hasAct == 0 then some actIdx else none
    let (hex, s9) := rngHex s8 6
    s := s9
    let spec := checkGridVSpec as d l0 hex act env sr
    let a := match act with | none => 0 | some j => j + 1
    let cRes :=
      match tapesV as env.length with
      | some (cs, ks, os, ds, mt) =>
          if d ≤ env.length && 0 < d && env.length ≤ gridMaxD && 0 < as.length &&
              as.length ≤ gridMaxAtoms && l0 < 2 ^ 20 && a < 2 ^ 32 && sr ≤ 1 then
            checkTapeVExt cs ks os ds mt q2Consts (d + 256 * sr).toUInt32 l0.toUInt32 a.toUInt32 hex
              (boxFA env) Tape.unaryFns Tape.atan2Fn
          else spec
      | none => spec
    let T := TapesFor.build as env.length
    let vtRes := checkGridVT T d l0 hex act env sr
    if spec then nTrue := nTrue + 1
    if cRes != spec || vtRes != spec then
      mismatches := mismatches + 1
      if mismatches ≤ 5 then
        IO.eprintln s!"[fmt4 #{i}] MISMATCH c={cRes} vt={vtRes} spec={spec} nv={nv} d={d} sr={sr} hex={hex}"
  return (mismatches, nTrue, s)

/-- iv-tape: raw C `evalLeafBatchCpuExt` vs Lean spec `evalLeafBatchSpec`, plus malformed tapes. -/
def diffIvTape (n : Nat) (s0 : UInt64) : IO (Nat × Nat × Nat × UInt64) := do
  let mut s := s0
  let mut mismatches : Nat := 0
  let mut nTrue : Nat := 0
  let mut nMalformed : Nat := 0
  for i in [0:n] do
    let (d0, s1) := rngNat s 3
    let d := d0 + 1
    let (env0, s2) := rngBox s1 d
    let (as, s3) := rngAtoms s2 d env0 3
    let A := buildATs as d
    let P := PackedFor.build as A
    let (nt0, s4) := rngNat s3 4
    let nt := nt0 + 1
    let mut st := s4
    let mut tasks : Array LeafTask := Array.mkEmpty nt
    for _ in [0:nt] do
      let (box, st1) := rngBox st d
      let (j, st2) := rngNat st1 as.length
      let (cen, st3) := rngNat st2 2
      st := st3
      tasks := tasks.push { env := box.toArray, tag := (2 * j + cen).toUInt32 }
    s := st
    let spec := evalLeafBatchSpec as A tasks
    let cRes :=
      if P.pt.ok && 0 < d && d ≤ gridMaxD then
        evalLeafBatchCpuExt P.pt.codes P.pt.kss P.pt.outss P.pt.condss P.pt.mt d.toUInt32 tasks
          Tape.unaryFns Tape.atan2Fn
      else spec
    if spec then nTrue := nTrue + 1
    if cRes != spec then
      mismatches := mismatches + 1
      if mismatches ≤ 5 then
        IO.eprintln s!"[iv-tape #{i}] MISMATCH c={cRes} spec={spec} d={d} nt={nt}"

    -- Every 10th iteration, also test malformed tapes / wrong-sized boxes / bad tags:
    -- C must never crash and must return false on malformed tapes.
    if i % 10 == 0 && P.pt.ok then
      let (mkind, stM) := rngNat s 5
      s := stM
      nMalformed := nMalformed + 1
      let badRes : Bool :=
        match mkind with
        | 0 => -- truncated bytecode
          let badCodes := P.pt.codes.modify 0 fun b => b.extract 0 (b.size / 2)
          evalLeafBatchCpuExt badCodes P.pt.kss P.pt.outss P.pt.condss P.pt.mt d.toUInt32 tasks
            Tape.unaryFns Tape.atan2Fn
        | 1 => -- invalid opcode (0xff)
          let badCodes := P.pt.codes.modify 0 fun b =>
            if b.size ≥ 4 then b.set! 0 0xff else b
          evalLeafBatchCpuExt badCodes P.pt.kss P.pt.outss P.pt.condss P.pt.mt d.toUInt32 tasks
            Tape.unaryFns Tape.atan2Fn
        | 2 => -- truncated outs
          let badOuts := P.pt.outss.modify 0 fun _ => ByteArray.empty
          evalLeafBatchCpuExt P.pt.codes P.pt.kss badOuts P.pt.condss P.pt.mt d.toUInt32 tasks
            Tape.unaryFns Tape.atan2Fn
        | 3 => -- truncated meta
          evalLeafBatchCpuExt P.pt.codes P.pt.kss P.pt.outss P.pt.condss ByteArray.empty d.toUInt32 tasks
            Tape.unaryFns Tape.atan2Fn
        | _ => -- wrong box dimension in task (d + 1)
          let badTasks := tasks.modify 0 fun t => { t with env := t.env.push ⟨0.0, 1.0⟩ }
          evalLeafBatchCpuExt P.pt.codes P.pt.kss P.pt.outss P.pt.condss P.pt.mt d.toUInt32 badTasks
            Tape.unaryFns Tape.atan2Fn
      if badRes then
        mismatches := mismatches + 1
        if mismatches ≤ 5 then
          IO.eprintln s!"[iv-tape malformed #{i} kind={mkind}] C unexpectedly returned true"
  return (mismatches, nTrue, nMalformed, s)

private def envNat (name : String) (default : Nat) : IO Nat := do
  match ← IO.getEnv name with
  | some v => return (v.toNat?).getD default
  | none => return default

def main : IO UInt32 := do
  let nFmt ← envNat "GRID_DIFF_N" 2000
  let nIv ← envNat "GRID_DIFF_IVTAPE_N" 5000
  let seed ← envNat "GRID_DIFF_SEED" 0x5245414C46503332
  let s0 : UInt64 := UInt64.ofNat seed
  IO.println s!"grid_diff_test: seed=0x{String.ofList (Nat.toDigits 16 seed)} fmtN={nFmt} ivTapeN={nIv}"
  let (m1, t1, s1) ← diffFormat1 nFmt s0
  IO.println s!"  format 1 (checkTapeExt vs checkGridSpec):    {nFmt} cases ({t1} true), {m1} mismatches"
  let (m2, t2, s2) ← diffFormat2 nFmt s1
  IO.println s!"  format 2 (checkTapeTExt vs checkGridTSpec):  {nFmt} cases ({t2} true), {m2} mismatches"
  let (m3, t3, s3) ← diffFormat3 nFmt s2
  IO.println s!"  format 3 (checkTapeQExt vs checkGridQSpec):  {nFmt} cases ({t3} true), {m3} mismatches"
  let (m4, t4, s4) ← diffFormat4 nFmt s3
  IO.println s!"  format 4 (checkTapeVExt vs checkGridVSpec):  {nFmt} cases ({t4} true), {m4} mismatches"
  let (m5, t5, nm, _) ← diffIvTape nIv s4
  IO.println s!"  iv-tape  (evalLeafBatchCpuExt vs Spec):      {nIv} cases ({t5} true) + {nm} malformed, {m5} mismatches"
  let total := m1 + m2 + m3 + m4 + m5
  if total == 0 then
    IO.println "grid_diff_test: PASS (0 mismatches)"
    return 0
  else
    IO.eprintln s!"grid_diff_test: FAIL ({total} mismatches)"
    return 1

end RealFP.Grid.DiffTest

def main : IO UInt32 := RealFP.Grid.DiffTest.main
