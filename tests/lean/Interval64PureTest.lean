/-
Differential test of the pure-Lean directed-rounding kernels (`Interval64.Pure`) against
the logical specification (software IEEE rounding) and against the C kernels (when the library
was built with C, `Interval64.Directed.*` runs the C code; with the pure backend it runs `Pure`
and the comparison is vacuous).
Usage: `interval64_puretest [count]`
-/
import Interval64
import Interval64.Pure

open Interval64

def xs (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  s ^^^ (s <<< 17)

def specials : Array UInt64 :=
  #[0, 0x8000000000000000, 1, 0x8000000000000001, 0x000FFFFFFFFFFFFF, 0x0010000000000000,
    0x0010000000000001, 0x7FEFFFFFFFFFFFFF, 0xFFEFFFFFFFFFFFFF, 0x7FF0000000000000,
    0xFFF0000000000000, 0x7FF8000000000000, 0xFFF8000000000001, 0x3FF0000000000000,
    0xBFF0000000000000, 0x3FF0000000000001, 0x3FEFFFFFFFFFFFFF, 0x4000000000000000,
    0x07B0000000000000, 0x07AFFFFFFFFFFFFF, 0x7E20000000000000, 0x7E1FFFFFFFFFFFFF,
    0x7FB0000000000000, 0x7FAFFFFFFFFFFFFF, 0x3CA0000000000000, 0x3FE0000000000000,
    0x4340000000000000, 0x3CB0000000000000, 0x7FD0000000000000, 0x0200000000000000]

/-- A pseudo-random double from one of several distributions. -/
def mSign : UInt64 := 0x8000000000000000
def mMant : UInt64 := 0x000FFFFFFFFFFFFF
def mNoExp : UInt64 := 0x800FFFFFFFFFFFFF
def mExp : UInt64 := 0x7FF0000000000000

def gen (s : UInt64) (k : UInt64) : UInt64 × Float :=
  let s := xs s
  let m := s % 8
  let s2 := xs s
  let bits : UInt64 :=
    if m == 0 then s2                                           -- uniform bits (wild exponents)
    else if m == 1 then specials[(s2 % specials.size.toUInt64).toNat]!
    else if m == 2 then (s2 &&& mNoExp) ||| ((0x3FF + (k % 5) : UInt64) <<< 52)  -- moderate
    else if m == 3 then (s2 &&& mNoExp) ||| ((0x3FF + (k % 200) - 100 : UInt64) <<< 52)
    else if m == 4 then (s2 &&& mNoExp) ||| ((0x3FF - 900 + (k % 100) : UInt64) <<< 52)  -- tiny
    else if m == 5 then (s2 &&& mNoExp) ||| ((0x3FF + 900 + (k % 124) : UInt64) <<< 52)  -- huge
    else if m == 6 then (s2 &&& mSign) ||| ((s2 >>> 12) &&& mMant) -- subnormal
    else (s2 &&& mNoExp) ||| ((0x3FF : UInt64) <<< 52)       -- [1,2)
  (s2, Float.ofBits bits)

def same (a b : Float) : Bool := Interval64.Directed.sameBitsOrNaN a b

structure Counts where
  n : Nat := 0
  badSpec : Nat := 0
  badC : Nat := 0

def run (name : String) (count : Nat) (specN : Nat)
    (pure_ : Float → Float → Float) (spec : Float → Float → Float) (c : Float → Float → Float)
    (seed : UInt64) : IO Nat := do
  let mut s := seed
  let mut bad := 0
  let mut badC := 0
  let mut shown := 0
  for i in [0:count] do
    let (s1, a) := gen s i.toUInt64
    let (s2, b0) := gen s1 (i.toUInt64 / 7)
    s := s2
    -- every 4th case: b close to a's exponent
    let b := if i % 4 == 0 then Float.ofBits ((b0.toBits &&& mNoExp) ||| (a.toBits &&& mExp)) else b0
    let r := pure_ a b
    let rc := c a b
    if !same r rc then
      badC := badC + 1
      if shown < 5 then
        shown := shown + 1
        IO.println s!"  {name} C mismatch a={a.toBits} b={b.toBits} pure={r.toBits} c={rc.toBits}"
    if i < specN then
      let rs := spec a b
      if !same r rs then
        bad := bad + 1
        if shown < 5 then
          shown := shown + 1
          IO.println s!"  {name} SPEC mismatch a={a.toBits} b={b.toBits} pure={r.toBits} spec={rs.toBits}"
  IO.println s!"{name}: {count} cases ({specN} vs spec): spec mismatches {bad}, C mismatches {badC}"
  return bad + badC

def runU (name : String) (count : Nat) (specN : Nat) (pure_ : Float → Float) (spec : Float → Float)
    (c : Float → Float) (seed : UInt64) : IO Nat :=
  run name count specN (fun a _ => pure_ a) (fun a _ => spec a) (fun a _ => c a) seed

/-- Like `run`, with both operands drawn from the exponent range `[elo, ehi]` (biased exponents):
    targets the overflow / underflow edges of the error-free transformations. -/
def runRange (name : String) (count specN : Nat) (elo ehi : UInt64)
    (pure_ : Float → Float → Float) (spec : Float → Float → Float) (c : Float → Float → Float)
    (seed : UInt64) : IO Nat := do
  let mut s := seed
  let mut bad := 0
  let mut shown := 0
  for i in [0:count] do
    s := xs s
    let s1 := xs s
    let s2 := xs s1
    s := s2
    let e1 : UInt64 := elo + (s1 >>> 40) % (ehi - elo + 1)
    let e2 : UInt64 := elo + (s2 >>> 40) % (ehi - elo + 1)
    let a := Float.ofBits ((s1 &&& mNoExp) ||| (e1 <<< 52))
    let b := Float.ofBits ((s2 &&& mNoExp) ||| (e2 <<< 52))
    let r := pure_ a b
    let rc := c a b
    let ok := same r rc && (i >= specN || same r (spec a b))
    if !ok then
      bad := bad + 1
      if shown < 5 then
        shown := shown + 1
        IO.println s!"  {name} range mismatch a={a.toBits} b={b.toBits} pure={r.toBits} c={rc.toBits}"
  IO.println s!"{name} exp [{elo},{ehi}]: {count} cases: mismatches {bad}"
  return bad

def runRanges (count : Nat) (elo ehi : UInt64) : IO Nat := do
  let sp := count / 10
  let mut bad := 0
  bad := bad + (← runRange "addDown" count sp elo ehi Pure.addDown Directed.addDownSpec Directed.addDown 31)
  bad := bad + (← runRange "addUp" count sp elo ehi Pure.addUp Directed.addUpSpec Directed.addUp 32)
  bad := bad + (← runRange "subDown" count sp elo ehi Pure.subDown Directed.subDownSpec Directed.subDown 33)
  bad := bad + (← runRange "subUp" count sp elo ehi Pure.subUp Directed.subUpSpec Directed.subUp 34)
  bad := bad + (← runRange "mulDown" count sp elo ehi Pure.mulDown Directed.mulDownSpec Directed.mulDown 35)
  bad := bad + (← runRange "mulUp" count sp elo ehi Pure.mulUp Directed.mulUpSpec Directed.mulUp 36)
  bad := bad + (← runRange "divDown" count sp elo ehi Pure.divDown Directed.divDownSpec Directed.divDown 37)
  bad := bad + (← runRange "divUp" count sp elo ehi Pure.divUp Directed.divUpSpec Directed.divUp 38)
  bad := bad + (← runRange "sqrtDown" count sp elo ehi (fun a _ => Pure.sqrtDown a) (fun a _ => Directed.sqrtDownSpec a) (fun a _ => Directed.sqrtDown a) 39)
  bad := bad + (← runRange "sqrtUp" count sp elo ehi (fun a _ => Pure.sqrtUp a) (fun a _ => Directed.sqrtUpSpec a) (fun a _ => Directed.sqrtUp a) 40)
  return bad

def main (args : List String) : IO UInt32 := do
  let count := (args.head?.bind String.toNat?).getD 200000
  let specN := count / 10
  -- exhaustive pairs of specials
  let mut badSp := 0
  for x in specials do
    for y in specials do
      let a := Float.ofBits x
      let b := Float.ofBits y
      let chk (nm : String) (p s c : Float) : IO Nat := do
        if same p s && same p c then return 0
        IO.println s!"  special {nm} a={x} b={y} pure={p.toBits} spec={s.toBits} c={c.toBits}"
        return 1
      badSp := badSp + (← chk "addDown" (Pure.addDown a b) (Directed.addDownSpec a b) (Directed.addDown a b))
      badSp := badSp + (← chk "addUp" (Pure.addUp a b) (Directed.addUpSpec a b) (Directed.addUp a b))
      badSp := badSp + (← chk "subDown" (Pure.subDown a b) (Directed.subDownSpec a b) (Directed.subDown a b))
      badSp := badSp + (← chk "subUp" (Pure.subUp a b) (Directed.subUpSpec a b) (Directed.subUp a b))
      badSp := badSp + (← chk "mulDown" (Pure.mulDown a b) (Directed.mulDownSpec a b) (Directed.mulDown a b))
      badSp := badSp + (← chk "mulUp" (Pure.mulUp a b) (Directed.mulUpSpec a b) (Directed.mulUp a b))
      badSp := badSp + (← chk "divDown" (Pure.divDown a b) (Directed.divDownSpec a b) (Directed.divDown a b))
      badSp := badSp + (← chk "divUp" (Pure.divUp a b) (Directed.divUpSpec a b) (Directed.divUp a b))
    let a := Float.ofBits x
    let chk1 (nm : String) (p s c : Float) : IO Nat := do
      if same p s && same p c then return 0
      IO.println s!"  special {nm} a={x} pure={p.toBits} spec={s.toBits} c={c.toBits}"
      return 1
    badSp := badSp + (← chk1 "sqrtDown" (Pure.sqrtDown a) (Directed.sqrtDownSpec a) (Directed.sqrtDown a))
    badSp := badSp + (← chk1 "sqrtUp" (Pure.sqrtUp a) (Directed.sqrtUpSpec a) (Directed.sqrtUp a))
  IO.println s!"special pairs: {specials.size * specials.size} x 8 binary ops + sqrt: mismatches {badSp}"
  let mut bad := badSp
  bad := bad + (← run "addDown" count specN Pure.addDown Directed.addDownSpec Directed.addDown 11)
  bad := bad + (← run "addUp" count specN Pure.addUp Directed.addUpSpec Directed.addUp 12)
  bad := bad + (← run "subDown" count specN Pure.subDown Directed.subDownSpec Directed.subDown 13)
  bad := bad + (← run "subUp" count specN Pure.subUp Directed.subUpSpec Directed.subUp 14)
  bad := bad + (← run "mulDown" count specN Pure.mulDown Directed.mulDownSpec Directed.mulDown 15)
  bad := bad + (← run "mulUp" count specN Pure.mulUp Directed.mulUpSpec Directed.mulUp 16)
  bad := bad + (← run "divDown" count specN Pure.divDown Directed.divDownSpec Directed.divDown 17)
  bad := bad + (← run "divUp" count specN Pure.divUp Directed.divUpSpec Directed.divUp 18)
  bad := bad + (← runU "sqrtDown" count specN Pure.sqrtDown Directed.sqrtDownSpec Directed.sqrtDown 19)
  bad := bad + (← runU "sqrtUp" count specN Pure.sqrtUp Directed.sqrtUpSpec Directed.sqrtUp 20)
  -- edge exponent ranges: top of the range (overflow in TwoSum / split), bottom (underflow of error terms),
  -- and the moderate window around 1
  let rc := count
  bad := bad + (← runRanges rc 2040 2046)
  bad := bad + (← runRanges rc 1018 1046)
  bad := bad + (← runRanges rc 1 80)
  bad := bad + (← runRanges rc 0 3)
  bad := bad + (← runRanges rc 60 140)
  bad := bad + (← runRanges rc 1000 1046)
  IO.println s!"TOTAL mismatches: {bad}"
  return (if bad == 0 then 0 else 1)
