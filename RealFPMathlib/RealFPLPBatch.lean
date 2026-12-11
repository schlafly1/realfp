/-
Mathlib-free, precompiled part of the batch LP certificates (`docs/LP.md`, "Batches"):
many LPs, one check, one theorem.

* `parseMany` / `IntLP.parseMany`: a concatenation of `realfp-lp-data 1` blocks (each block
  starts with its header line) as an array of LPs.
* `certsOf`: the `y` lines of a concatenation of `realfp-lpf-cert 1` certificates, in order.
* `checkInfAll Ds ys` / `IntLP.checkInfAll Ds ys`: the sizes agree and every `checkInf` passes.
  `firstFail` names the first index that fails (for error messages; not used by proofs).
* `infBound D y` / `IntLP.boundHi`: the checked bound (negative = infeasible), for `#eval`.
-/
import RealFPIntLP

namespace RealFP.LP.F

/-- The blocks of a concatenation: each block starts at a line equal to `header` (after
    trimming); text before the first header is dropped. -/
def splitBlocks (header : String) (s : String) : Array String := Id.run do
  let mut out : Array String := #[]
  let mut cur : Array String := #[]
  let mut inBlock := false
  for line in s.splitOn "\n" do
    if line.trimAscii.toString == header then
      if inBlock then out := out.push ("\n".intercalate cur.toList)
      cur := #[line]
      inBlock := true
    else if inBlock then
      cur := cur.push line
  if inBlock then out := out.push ("\n".intercalate cur.toList)
  return out

/-- A concatenation of `realfp-lp-data 1` blocks. -/
def parseMany (s : String) : Array RatLP := (splitBlocks "realfp-lp-data 1" s).map parse

/-- A concatenation of `realfp-lp-data 1` blocks with interval tokens. -/
def IntLP.parseMany (s : String) : Array IntLP := (splitBlocks "realfp-lp-data 1" s).map IntLP.parse

/-- The `y` vectors of a concatenation of `realfp-lpf-cert 1` certificates (every line that
    starts with `y `, in order; a bad line gives the empty vector, which fails the check). -/
def certsOf (s : String) : Array FloatArray :=
  ((s.splitOn "\n").filter (·.startsWith "y ")).toArray.map fun l =>
    parseFloats (l.drop 2).toString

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

end RealFP.LP.F

namespace RealFP.LP.F

/-- The checked upper bound of `c·x` for a dual `y` (`check D y v` needs it `≤ v`), for `#eval`. -/
def leBound (D : RatLP) (y : FloatArray) : Float := boundHi D y

/-- The checked lower bound of `c·x` for a dual `y` (`checkGe D y v` needs it `≥ v`). -/
def geBound (D : RatLP) (y : FloatArray) : Float := -(boundHi D.negObj y)

end RealFP.LP.F
