/-
Mathlib-free, precompiled part of the batch LP certificates (`docs/LP.md`, "Batches"):
many LPs, one check, one theorem.

* `parseMany` / `IntLP.parseMany`: a concatenation of `realfp-lp-data 1` blocks (each block
  starts with its header line) as an array of LPs.
* `certsOf`: the `y` lines (dense `y ...` or sparse `ys idx:hex ...`) of a concatenation of
  `realfp-lpf-cert 1` certificates, in order.
* `checkInfAll Ds ys` / `IntLP.checkInfAll Ds ys`: the sizes agree and every `checkInf` passes.
  `firstFail` names the first index that fails (for error messages; not used by proofs).
* `infBound D y` / `IntLP.boundHi`: the checked bound (negative = infeasible), for `#eval`.
-/
import RealFPIntLP

namespace RealFP.LP.F

/-- The blocks of a concatenation: each block starts at a line equal to `header` (after
    trimming); text before the first header is dropped. One lazy pass over the text (no list of
    all lines, no per-line copies; the old version, kept in `experimental/lp-split-old/`, gave
    the same blocks). -/
def splitBlocks (header : String) (s : String) : Array String := Id.run do
  let mut out : Array String := #[]
  let mut start : Option String.Pos.Raw := none
  let mut prevEnd : String.Pos.Raw := 0
  for line in s.split "\n" do
    if line.trimAscii.copy == header then
      if let some st := start then out := out.push (String.Pos.Raw.extract s st prevEnd)
      start := some line.startInclusive.offset
    prevEnd := line.endExclusive.offset
  if let some st := start then out := out.push (String.Pos.Raw.extract s st prevEnd)
  return out

/-- A concatenation of `realfp-lp-data 1` blocks. -/
def parseMany (s : String) : Array RatLP := (splitBlocks "realfp-lp-data 1" s).map parse

/-- A concatenation of `realfp-lp-data 1` blocks with interval tokens. -/
def IntLP.parseMany (s : String) : Array IntLP := (splitBlocks "realfp-lp-data 1" s).map IntLP.parse

/-- One `idx:hex` token of a sparse certificate line: the index and the binary64 value. -/
def parseSparseEntry? (w : String) : Option (Nat × Float) :=
  match w.splitOn ":" with
  | [i, h] => do
    let i ← (if i.isEmpty || !i.all Char.isDigit then none else some i.toNat!)
    let v ← parseHexFloat? h
    some (i, v)
  | _ => none

/-- Parse the `idx:hex` tokens of a sparse certificate line: the vector of length
    `max index + 1` with the listed values and `0` elsewhere. `none` on a bad token or on
    indices that are not strictly increasing (in particular, repeated indices). -/
def parseSparse? (ws : List String) : Option FloatArray := do
  let es ← ws.foldr (fun w acc => acc.bind fun l => (parseSparseEntry? w).map (· :: l)) (some [])
  let ok := (es.zip es.tail).all fun p => decide (p.1.1 < p.2.1)
  if !ok then none else
  let size := match es.getLast? with | some e => e.1 + 1 | none => 0
  let a := es.foldl (fun (a : Array Float) e => a.set! e.1 e.2) (Array.replicate size 0)
  some (a.foldl (fun y v => y.push v) (FloatArray.emptyWithCapacity size))

/-- `parseSparse?`, with the empty array on a parse error. -/
def parseSparse (ws : List String) : FloatArray :=
  (parseSparse? ws).getD (FloatArray.emptyWithCapacity 0)

/-- The vector of one certificate line: a dense line `y HEX HEX ...`, or a sparse line
    `ys idx:hex ...` (entries not listed are `0`). Anything else gives the empty vector. -/
def certLine (l : String) : FloatArray :=
  match words l with
  | "y" :: hs => parseFloats (" ".intercalate hs)
  | "ys" :: es => parseSparse es
  | _ => FloatArray.emptyWithCapacity 0

/-- Is `l` a certificate line: `y ...`, or the sparse `ys ...` (leading whitespace allowed)? -/
def isCertLine (l : String) : Bool :=
  match words l with
  | "y" :: _ => true
  | "ys" :: _ => true
  | _ => false

/-- The `y` vectors of a concatenation of `realfp-lpf-cert 1` certificates (every dense line
    `y ...` and every sparse line `ys ...`, in order; a bad line gives the empty vector, which
    fails the check).

Sparse line: `ys idx:hex idx:hex ...` lists only the nonzero multipliers, as `index:bits`
    pairs (decimal index, 16 hex digits of the binary64 bits) with strictly increasing indices;
    every other entry is `0`. The vector has length `max index + 1`, so trailing zeros may be
    omitted: `checkInf` reads `yᵢ` with `fget`, which gives `0` past the end of the array, so a
    sparse line gives exactly the same check as the dense line of the same vector. A bare `ys`
    is the all-zero vector. -/
def certsOf (s : String) : Array FloatArray :=
  ((s.splitOn "\n").filter fun l => l.startsWith "y " || isCertLine l).toArray.map certLine

/-- The empty float vector. -/
def emptyF : FloatArray := FloatArray.emptyWithCapacity 0

/-- **Batch infeasibility**: as many certificates as LPs, and each `checkInf` passes. -/
def checkInfAll (Ds : Array RatLP) (ys : Array FloatArray) : Bool :=
  Ds.size == ys.size && (List.range Ds.size).all fun i => checkInf (Ds.getD i default) (ys.getD i emptyF)

/-- The first index whose certificate fails (`none`: all pass). -/
def firstFail (Ds : Array RatLP) (ys : Array FloatArray) : Option Nat :=
  (List.range Ds.size).find? fun i => !checkInf (Ds.getD i default) (ys.getD i emptyF)

/-- The checked infeasibility bound of one LP (negative: `checkInf` passes, given valid
    indices and signs). Approximate upper end, for display. -/
def infBound (D : RatLP) (y : FloatArray) : Float := boundHi D.zeroObj y

/-- The checked bounds of a batch. -/
def infBounds (Ds : Array RatLP) (ys : Array FloatArray) : Array Float :=
  (List.range Ds.size).toArray.map fun i => infBound (Ds.getD i default) (ys.getD i emptyF)

namespace IntLP

/-- **Batch infeasibility** for interval data. -/
def checkInfAll (Ds : Array IntLP) (ys : Array FloatArray) : Bool :=
  Ds.size == ys.size && (List.range Ds.size).all fun i => (Ds.getD i default).checkInf (ys.getD i emptyF)

def firstFail (Ds : Array IntLP) (ys : Array FloatArray) : Option Nat :=
  (List.range Ds.size).find? fun i => !(Ds.getD i default).checkInf (ys.getD i emptyF)

def boundsAll (Ds : Array IntLP) (ys : Array FloatArray) : Array Float :=
  (List.range Ds.size).toArray.map fun i => (Ds.getD i default).boundHi (ys.getD i emptyF)

end IntLP

/-! ### Streaming checks (low memory)

checkInfAll (parseMany s) ys builds the whole array of parsed LPs before it checks the first
one (about 0.75 MB per Flyspeck-size LP stays alive until the end). The "Text" versions below
parse one block, check it and drop it, so the peak is one LP. They are equal to the array
versions (checkInfAllText_eq, RealFPMathlib/LP/Batch.lean). -/

/-- checkInfAll (parseMany s) ys, one block at a time. -/
def checkInfAllText (s : String) (ys : Array FloatArray) : Bool :=
  let bs := splitBlocks "realfp-lp-data 1" s
  bs.size == ys.size && (List.range bs.size).all fun i => checkInf (parse (bs.getD i "")) (ys.getD i emptyF)

/-- infBounds (parseMany s) ys, one block at a time. -/
def infBoundsText (s : String) (ys : Array FloatArray) : Array Float :=
  let bs := splitBlocks "realfp-lp-data 1" s
  (List.range bs.size).toArray.map fun i => infBound (parse (bs.getD i "")) (ys.getD i emptyF)

namespace IntLP

/-- IntLP.checkInfAll (IntLP.parseMany s) ys, one block at a time. -/
def checkInfAllText (s : String) (ys : Array FloatArray) : Bool :=
  let bs := splitBlocks "realfp-lp-data 1" s
  bs.size == ys.size && (List.range bs.size).all fun i => (IntLP.parse (bs.getD i "")).checkInf (ys.getD i emptyF)

/-- IntLP.boundsAll (IntLP.parseMany s) ys, one block at a time. -/
def boundsAllText (s : String) (ys : Array FloatArray) : Array Float :=
  let bs := splitBlocks "realfp-lp-data 1" s
  (List.range bs.size).toArray.map fun i => (IntLP.parse (bs.getD i "")).boundHi (ys.getD i emptyF)

end IntLP

end RealFP.LP.F

namespace RealFP.LP.F

/-- The checked upper bound of `c·x` for a dual `y` (`check D y v` needs it `≤ v`), for `#eval`. -/
def leBound (D : RatLP) (y : FloatArray) : Float := boundHi D y

/-- The checked lower bound of `c·x` for a dual `y` (`checkGe D y v` needs it `≥ v`). -/
def geBound (D : RatLP) (y : FloatArray) : Float := -(boundHi D.negObj y)

end RealFP.LP.F
