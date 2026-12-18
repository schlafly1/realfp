import RealFPGridNative.TM2
import RealFPGridNative.Search

/-! # RealFP.Grid: disjunctive goals and monotonicity nodes (certificate format 4)

A *format 4* certificate proves a **disjunction** `P₀ ∨ … ∨ P_{k−1}` of atoms on a box, each atom
`Pⱼ` being `eⱼ ≤ cⱼ` or `cⱼ ≤ eⱼ` (`GAtom`). A conjunction of such disjunctions is proved one
conjunct at a time by the tactic. The tree has four kinds of nodes (`VCert`):

* `split i m l r`: bisection, as in formats 1–3;
* `leaf j k`: atom `j` holds on the whole box by the natural (`k = .nat`) or nested centred-form
  (`k = cenOf env`) enclosure of `eⱼ` (`encF`, as format 2);
* `q2 j`: atom `j` holds on the whole box by the second-order leaf `q2F` (as format 3);
* `mono j i inc c`: **monotonicity / derivative sign.** On the box, `∂ᵢeⱼ ≥ 0` (`inc`) or `≤ 0`,
  enclosed by the natural extension of the symbolic derivative `eⱼ.deriv i`, and `eⱼ` is
  differentiable there (the side conditions `domConds eⱼ`). Then the worst value of `eⱼ` in
  variable `i` is at one end of `Xᵢ` (`hi` if `inc = upper`, else `lo`), so it suffices to prove
  atom `j` on that **face** (variable `i` fixed to the endpoint): the subtree `c` does that, in
  dimension one less, and may use `mono` again. Below a `mono` node only atom `j` is used.

The checker carries `act : Option Nat`: `none` = any atom may close a leaf, `some j` = only atom
`j` (below a `mono j` node). Soundness: `RealFPGrid/DisjSound.lean` (`checkV_sound`).

**Recorded disjunct.** Each leaf names its atom `j` (⌈log₂ k⌉ bits, only where `act = none`),
instead of the checker trying the atoms in order: the search already knows which atom closed
the leaf, so the checker evaluates exactly one atom's tape per leaf (trying in order costs up to
`k` tape evaluations on every leaf whose atom is not the first, and most leaves of a disjunctive
goal are closed by a later atom on part of the domain). The index costs a few bits per leaf.

**Bits** (preorder, hex as before): `1` = split; `0 b₁ b₂` = node, `00` natural leaf, `01`
centred leaf, `10` second-order leaf, `11` mono; then, if `act = none`, the atom index (`wOf k`
bits, most significant first); a mono node then has the variable (`wOf d` bits) and `inc`
(1 bit), followed by its subtree. An index out of range decodes to `bad` (rejected).

**Split variable** (`splitVar`): the first variable with `lo < hi` in the cyclic order from
`l % d` (faces have fixed variables, which are never split); split at `midF`, as before. -/

open Interval64 Interval64.KF

namespace RealFP.Grid

/-- An atom of a disjunctive goal: `e ≤ c` (`upper`) or `c ≤ e`. -/
structure GAtom where
  e : IExpr
  upper : Bool
  c : Rat
  /-- Leaf methods the search tries for this atom: `0` natural only, `1` also centred, `≥ 2`
  also second order (its tape then includes the Hessian, which the checker requires for a
  second-order leaf). Monotonicity nodes are available for every atom. -/
  ord : Nat := 0
  deriving Inhabited, DecidableEq

/-- The bound's bit pattern (`(KI.ofRat c).lo` for `≤`, `.hi` for `≥`). -/
def GAtom.cb (a : GAtom) : Nat := if a.upper then (KI.ofRat a.c).lo else (KI.ofRat a.c).hi

/-- The goal test on an enclosure. -/
def GAtom.g (a : GAtom) : KI → Bool := if a.upper then gLe a.cb else gGe a.cb

/-- Which atoms may close a leaf: `none` = all, `some j` = only `j`. -/
def actOK : Option Nat → Nat → Bool
  | none, _ => true
  | some k, j => k == j

/-- Format-4 tree. -/
inductive VCert where
  | leaf (j : Nat) (k : CenF)
  | q2 (j : Nat)
  | mono (j i : Nat) (inc : Bool) (c : VCert)
  | split (i m : Nat) (l r : VCert)
  | bad
  deriving Inhabited

/-- The face of a `mono` node: `hi` of variable `i` if `inc = upper` (the worst value of `e` is
there), else `lo`. -/
def monoPt (upper inc : Bool) (env : List Interval64) (i : Nat) : Float :=
  if inc == upper then (env.getD i (toIC zeroK)).hi else (env.getD i (toIC zeroK)).lo

/-- The sign test of a `mono` node on the box `env`: variable `i` exists, `e` is differentiable
on the box (`domConds`), the natural enclosure of `∂ᵢe` is `≥ 0` (`inc`) or `≤ 0`, and the face
point is a finite float. -/
def monoOK [ExtTbl] (e : IExpr) (upper inc : Bool) (i : Nat) (env : List Interval64) : Bool :=
  Nat.blt i env.length && (domConds e).all (condF env) &&
    (if inc then gGe zeroHi (bitsOf (evalFE env (compile (e.deriv i))))
     else gLe zeroLo (bitsOf (evalFE env (compile (e.deriv i))))) &&
    finK (monoPt upper inc env i).toBits.toNat

/-- The format-4 checker (specification). A second-order leaf needs `a.ord ≥ 2` (its tape has
the Hessian); natural and centred leaves are always allowed (the tape always has the gradient,
which monotonicity nodes need anyway). Each atom has its own `ord`, and the search uses it to
pick the methods it tries (plain intervals for a short disjunct, Taylor leaves for a long one). -/
def checkV [ExtTbl] (as : List GAtom) : Option Nat → VCert → List Interval64 → Bool
  | act, .leaf j k, env => actOK act j &&
      (match as[j]? with
       | some a => a.g (bitsOf (encF a.e k env))
       | none => false)
  | act, .q2 j, env => actOK act j &&
      (match as[j]? with
       | some a => Nat.ble 2 a.ord && q2F a.e a.upper a.g env
       | none => false)
  | act, .mono j i inc c, env => actOK act j &&
      (match as[j]? with
       | some a => monoOK a.e a.upper inc i env &&
           checkV as (some j) c
             (env.set i ⟨monoPt a.upper inc env i, monoPt a.upper inc env i⟩)
       | none => false)
  | act, .split i m l r, env =>
    !isNaN m && Nat.blt m (2 ^ 64) &&
      checkV as act l (env.set i ⟨(env.getD i (toIC zeroK)).lo, toFlC m⟩) &&
      checkV as act r (env.set i ⟨toFlC m, (env.getD i (toIC zeroK)).hi⟩)
  | _, .bad, _ => false

/-! ### Decoding -/

/-- Bits needed for an index below `n`. -/
def wOf (n : Nat) : Nat := if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

/-- `w` bits from `pos`, most significant first. -/
def readBits (s : ByteArray) (pos w : Nat) : Nat :=
  (List.range w).foldl (fun acc t => 2 * acc + (if bitAtC s (pos + t) then 1 else 0)) 0

/-- The split variable at depth `l`: the first variable with `lo < hi` in the cyclic order from
`l % d` (or `l % d` if there is none). -/
def splitVar (d l : Nat) (env : Array Interval64) : Nat :=
  let i0 := l % d
  match (List.range d).find? (fun t => let X := env.getD ((i0 + t) % d) zeroI; X.lo < X.hi) with
  | some t => (i0 + t) % d
  | none => i0

/-- **Format 4c** split variable (`splitrule widest` in the problem, `interval_grid
(split := widest)`): among the variables `i < d` with `lo < hi`, the one with the largest
binary64 width `hi - lo` (round to nearest); ties (and NaN widths, which never compare greater)
go to the first in the cyclic order from `l % d`; `l % d` if every variable is degenerate. A
function of the box only, so the certificate stores no variable: the bits are those of format 4.
Soundness does not depend on it (`checkV` takes the variable from the decoded tree). -/
def splitVarW (d l : Nat) (env : Array Interval64) : Nat :=
  let i0 := l % d
  let r := (List.range d).foldl (init := (none : Option (Nat × Float))) fun acc t =>
    let i := (i0 + t) % d
    let X := env.getD i zeroI
    if X.lo < X.hi then
      let w := X.hi - X.lo
      match acc with
      | none => some (i, w)
      | some (j, bw) => if bw < w then some (i, w) else some (j, bw)
    else acc
  match r with
  | some (i, _) => i
  | none => i0

/-- The split rule `sr`: `1` = `splitVarW` (format 4c), anything else = `splitVar` (format 4). -/
def splitVarR (sr d l : Nat) (env : Array Interval64) : Nat :=
  if sr == 1 then splitVarW d l env else splitVar d l env

/-- Format-4 preorder decoding; `ups` are the atoms' directions (`upper`); `sr` the split rule
(`splitVarR`; `0` = format 4 as before). -/
partial def decV (sr : Nat) (ups : Array Bool) (d : Nat) (s : ByteArray) (act : Option Nat) (l : Nat)
    (env : Array Interval64) (pos : Nat) : VCert × Nat :=
  if bitAtC s pos then
    let i := splitVarR sr d l env
    let X := env.getD i zeroI
    let m := midF X.lo X.hi
    let (L, p1) := decV sr ups d s act (l + 1) (env.set! i ⟨X.lo, m⟩) (pos + 1)
    let (R, p2) := decV sr ups d s act (l + 1) (env.set! i ⟨m, X.hi⟩) p1
    (.split i m.toBits.toNat L R, p2)
  else
    let b1 := bitAtC s (pos + 1)
    let b2 := bitAtC s (pos + 2)
    let (j, p) := match act with
      | some j => (j, pos + 3)
      | none => (readBits s (pos + 3) (wOf ups.size), pos + 3 + wOf ups.size)
    if !b1 then (.leaf j (if b2 then cenOf env.toList else .nat), p)
    else if !b2 then (.q2 j, p)
    else
      let i := readBits s p (wOf d)
      let inc := bitAtC s (p + wOf d)
      let p := p + wOf d + 1
      if h : j < ups.size ∧ i < d then
        let X := env.getD i zeroI
        let pt := if inc == ups[j] then X.hi else X.lo
        let (c, p') := decV sr ups d s (some j) l (env.set! i ⟨pt, pt⟩) p
        (.mono j i inc c, p')
      else (.bad, p)

def decodeGridV (as : List GAtom) (d l0 : Nat) (hex : String) (act : Option Nat)
    (env : List Interval64) (sr : Nat := 0) : VCert :=
  (decV sr (as.map (·.upper)).toArray d hex.toUTF8 act l0 env.toArray 0).1

def checkGridVSpec [ExtTbl] (as : List GAtom) (d l0 : Nat) (hex : String) (act : Option Nat)
    (env : List Interval64) (sr : Nat := 0) : Bool :=
  checkV as act (decodeGridV as d l0 hex act env sr) env

/-! ### Native checker -/

/-- Per-atom tape: as `tapeQOf` (`ord ≥ 2`, with the Hessian) or `tapeTOf` (then every side
condition is one of `e`'s). -/
def tapeVOf (e : IExpr) (ord d : Nat) :
    Option (Array UInt32 × Array Float × Array UInt32 × Array UInt32 × Nat) :=
  if 2 ≤ ord then tapeQOf e d
  else (tapeTOf e d).map fun (code, ks, outs, cs) => (code, ks, outs, cs, cs.size / 2)

/-- The atoms' tapes and metadata for the C checker: per atom `upper`, the bound bits (two
32-bit halves), the number of side conditions of `e` itself, and `ord`. -/
def tapesV (as : List GAtom) (d : Nat) :
    Option (Array ByteArray × Array FloatArray × Array ByteArray × Array ByteArray × ByteArray) :=
  as.foldlM (init := (#[], #[], #[], #[], ByteArray.empty)) fun (cs, ks, os, ds, mt) a =>
    (tapeVOf a.e a.ord d).bind fun (code, k, outs, conds, ne) =>
      if ne < 2 ^ 32 && a.ord < 2 ^ 32 then
        some (cs.push (u32Bytes code), ks.push ⟨k⟩, os.push (u32Bytes outs), ds.push (u32Bytes conds),
          mt |> (u32le · (if a.upper then 1 else 0)) |> (u32le · (a.cb % 2 ^ 32).toUInt32)
            |> (u32le · (a.cb / 2 ^ 32).toUInt32) |> (u32le · ne.toUInt32)
            |> (u32le · a.ord.toUInt32))
      else none

/-- The C runtime for format 4 (`c/grid_tape.c`). `act`: `0` = none, `j + 1` = `some j`. -/
@[extern "rfg_check_v"]
opaque checkTapeVExt (codes : @& Array ByteArray) (kss : @& Array FloatArray)
  (outss : @& Array ByteArray) (condss : @& Array ByteArray) (mt : @& ByteArray)
  (qk : @& FloatArray) (d : UInt32) (l0 : UInt32) (act : UInt32) (hex : @& String)
  (box : @& FloatArray) (fns : @& Array (Interval64 → Interval64))
  (atan2 : @& (Interval64 → Interval64 → Interval64)) : Bool

/-- The C checker gets the split rule in bits 8.. of its `d` argument (`d ≤ gridMaxD = 32` uses bits 0..5):
`d + 256 * sr`, `sr ≤ 1`; the C code takes `d & 255` and `d >> 8` (`rfg_check_v`). -/
def checkGridVImpl [ExtTbl] (as : List GAtom) (d l0 : Nat) (hex : String) (act : Option Nat)
    (env : List Interval64) (sr : Nat := 0) : Bool :=
  let a := match act with | none => 0 | some j => j + 1
  match tapesV as env.length with
  | some (cs, ks, os, ds, mt) =>
      if d ≤ env.length && 0 < d && env.length ≤ gridMaxD && 0 < as.length && as.length ≤ gridMaxAtoms &&
          l0 < 2 ^ 20 && a < 2 ^ 32 && sr ≤ 1 then
        checkTapeVExt cs ks os ds mt q2Consts (d + 256 * sr).toUInt32 l0.toUInt32 a.toUInt32 hex
          (boxFA env) Tape.unaryFns Tape.atan2Fn
      else checkGridVSpec as d l0 hex act env sr
  | none => checkGridVSpec as d l0 hex act env sr

/-- Format-4 certificate check of the (sub)tree `hex` rooted at depth `l0` on the box `env`;
`sr = 1`: format 4c (`splitVarW`). -/
@[implemented_by checkGridVImpl]
def checkGridV [ExtTbl] (as : List GAtom) (d l0 : Nat) (hex : String) (act : Option Nat)
    (env : List Interval64) (sr : Nat := 0) : Bool :=
  checkGridVSpec as d l0 hex act env sr

theorem checkGridV_eq [ExtTbl] (as : List GAtom) (d l0 : Nat) (hex : String)
    (act : Option Nat) (env : List Interval64) (sr : Nat := 0) :
    checkGridV as d l0 hex act env sr =
      checkV as act (decodeGridV as d l0 hex act env sr) env := rfl

/-! ### Problem file (version 4) for `realfp-grid` -/

/-- `realfp-grid-problem 4`: the box, then per atom its goal, `ord`, constants, tape, outputs
(`f`, gradient, and with `ord ≥ 2` the Hessian), `econds` and side conditions. `ds < env.length`
(parameters, `interval_grid (param := x)`): the line `split ds` after `d`: only the first `ds`
variables are split (`splitVar ds`), the others are parameters (their interval stays whole). -/
def problemTextV (as : List GAtom) (env : List Interval64) (ds : Nat := env.length) (sr : Nat := 0) :
    Option String := do
  let d := env.length
  let mut s := "realfp-grid-problem 4\n"
  s := s ++ s!"d {d}\n"
  if ds < d then s := s ++ s!"split {ds}\n"
  -- format 4c (`interval_grid (split := widest)`): only then the line; format-4 problems unchanged
  if sr == 1 then s := s ++ "splitrule widest\n"
  for X in env do
    s := s ++ s!"box {hex16 X.lo.toBits.toNat} {hex16 X.hi.toBits.toNat}\n"
  s := s ++ s!"atoms {as.length}\n"
  for a in as do
    let (code, ks, outs, cs, ne) ← tapeVOf a.e a.ord d
    s := s ++ s!"goal {if a.upper then "le" else "ge"} {hex16 a.cb}\nord {a.ord}\n"
    s := s ++ s!"consts {ks.size / 2}\n"
    for i in [0:ks.size / 2] do
      s := s ++ s!"{hex16 ks[2 * i]!.toBits.toNat} {hex16 ks[2 * i + 1]!.toBits.toNat}\n"
    s := s ++ s!"tape {code.size / 3}\n"
    for i in [0:code.size / 3] do
      s := s ++ s!"{code[3 * i]!} {code[3 * i + 1]!} {code[3 * i + 2]!}\n"
    s := s ++ s!"outs {outs.size}\n"
    s := s ++ " ".intercalate (outs.toList.map toString) ++ "\n"
    s := s ++ s!"econds {ne}\n"
    s := s ++ s!"conds {cs.size / 2}\n"
    for i in [0:cs.size / 2] do
      s := s ++ s!"{cs[2 * i]!} {cs[2 * i + 1]!}\n"
  return s

end RealFP.Grid
