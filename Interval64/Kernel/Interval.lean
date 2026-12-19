/-
Kernel fast path for intervals: `KI` is an interval given by two `Nat` bit patterns, and each
operation below mirrors the `Interval64` operation of the same name using the `KF` scalar
functions (Nat arithmetic only on the arithmetic path). `Interval64Proofs/KernelInterval.lean`
proves `toI (KI.add X Y) = toI X + toI Y` etc., so nothing here is trusted.
`exp` / `log` / `sin` / `cos` call the existing bit-level specifications (`Transc` / `Trig`),
which are much slower in the kernel. Runtime code never calls these functions.
-/
import Interval64.Kernel.Nat
import Interval64.Transc
import Interval64.Trig
import Interval64.InvTrig
import Interval64.Hyp
import Interval64.Asin
import Interval64.OfRat

namespace Interval64.KF

/-- An interval as two bit patterns. -/
structure KI where
  lo : Nat
  hi : Nat
  deriving Repr, Inhabited, DecidableEq

namespace KI

def negInfBits : Nat := 0xFFF0000000000000
def oneBits : Nat := 0x3FF0000000000000

def invalid : KI := ⟨qNaN, qNaN⟩
def whole : KI := ⟨negInfBits, infBits⟩
def one : KI := ⟨oneBits, oneBits⟩

def isInvalid (a : KI) : Bool := isNaN a.lo || isNaN a.hi
def anyNan (a b : KI) : Bool := isNaN a.lo || isNaN a.hi || isNaN b.lo || isNaN b.hi

def fmin (x y : Nat) : Nat := bif lt x y then x else y
def fmax (x y : Nat) : Nat := bif lt y x then x else y

def containsZero (a : KI) : Bool := !isInvalid a && le a.lo 0 && le 0 a.hi

def add (a b : KI) : KI :=
  bif anyNan a b then invalid else ⟨KF.add a.lo b.lo false, KF.add a.hi b.hi true⟩

def sub (a b : KI) : KI :=
  bif anyNan a b then invalid else ⟨KF.sub a.lo b.hi false, KF.sub a.hi b.lo true⟩

def accCorner (x y lo hi : Nat) (got : Bool) : Nat × Nat × Bool :=
  bif (beq x 0 && isInf y) || (beq y 0 && isInf x) then (lo, hi, got)
  else
    let d := KF.mul x y false
    let u := KF.mul x y true
    bif isNaN d || isNaN u then (lo, hi, got)
    else bif !got then (d, u, true)
    else (bif lt d lo then d else lo, bif lt hi u then u else hi, true)

def accStep (x y : Nat) (r : Nat × Nat × Bool) : Nat × Nat × Bool := accCorner x y r.1 r.2.1 r.2.2

def mulEnd (r : Nat × Nat × Bool) : KI := bif !r.2.2 then whole else ⟨r.1, r.2.1⟩

def mul (a b : KI) : KI :=
  bif anyNan a b then invalid
  else mulEnd (accStep a.hi b.hi (accStep a.hi b.lo (accStep a.lo b.hi (accCorner a.lo b.lo 0 0 false))))

def neg (a : KI) : KI := ⟨negBits a.hi, negBits a.lo⟩

/-- A computed endpoint [lo, hi], or whole if an endpoint is NaN. -/
def orWhole (lo hi : Nat) : KI := bif isNaN lo || isNaN hi then whole else ⟨lo, hi⟩

/-- Interval64.divZeroWith on bit patterns. -/
def divZero (a b : KI) : KI :=
  bif beq b.lo 0 && beq b.hi 0 then invalid
  else bif lt b.lo 0 && lt 0 b.hi then whole
  else
    let bpos := beq b.lo 0
    bif beq a.lo 0 && beq a.hi 0 then ⟨0, 0⟩
    else bif le 0 a.lo then
      bif bpos then orWhole (KF.div a.lo b.hi false) infBits
      else orWhole negInfBits (KF.div a.lo b.lo true)
    else bif le a.hi 0 then
      bif bpos then orWhole negInfBits (KF.div a.hi b.hi true)
      else orWhole (KF.div a.hi b.lo false) infBits
    else whole

def fminN (x y : Nat) : Nat := bif isNaN x then y else bif isNaN y then x else fmin x y
def fmaxN (x y : Nat) : Nat := bif isNaN x then y else bif isNaN y then x else fmax x y

/-- Interval64.divNaNCorners on bit patterns. -/
def divNaNCorners (d0 d1 d2 d3 u0 u1 u2 u3 : Nat) : KI :=
  let lo := fminN d0 (fminN d1 (fminN d2 d3))
  let hi := fmaxN u0 (fmaxN u1 (fmaxN u2 u3))
  bif isNaN lo || isNaN hi then whole else ⟨lo, hi⟩

/-- Interval64.div on bit patterns (tight IEEE 1788 style when 0 ∈ b). -/
def div (a b : KI) : KI :=
  bif anyNan a b then invalid
  else bif containsZero b then divZero a b
  else
    let d0 := KF.div a.lo b.lo false
    let d1 := KF.div a.lo b.hi false
    let d2 := KF.div a.hi b.lo false
    let d3 := KF.div a.hi b.hi false
    let u0 := KF.div a.lo b.lo true
    let u1 := KF.div a.lo b.hi true
    let u2 := KF.div a.hi b.lo true
    let u3 := KF.div a.hi b.hi true
    let lo := fmin d0 (fmin d1 (fmin d2 d3))
    let hi := fmax u0 (fmax u1 (fmax u2 u3))
    bif isNaN lo || isNaN hi then divNaNCorners d0 d1 d2 d3 u0 u1 u2 u3 else ⟨lo, hi⟩

/-- Interval64.inv on bit patterns (tight IEEE 1788 style). -/
def inv (a : KI) : KI :=
  bif isNaN a.lo || isNaN a.hi then invalid
  else bif !containsZero a then ⟨KF.div oneBits a.hi false, KF.div oneBits a.lo true⟩
  else bif beq a.lo 0 && beq a.hi 0 then invalid
  else bif lt a.lo 0 && lt 0 a.hi then whole
  else bif beq a.lo 0 then orWhole (KF.div oneBits a.hi false) infBits
  else orWhole negInfBits (KF.div oneBits a.lo true)

/-- Interval64.invTotal on bit patterns (whole if 0 ∈ a). -/
def invTotal (a : KI) : KI := bif containsZero a then whole else inv a

def sqrt (a : KI) : KI :=
  bif isNaN a.lo || isNaN a.hi then invalid
  else bif lt a.hi 0 then invalid
  else ⟨KF.sqrt (bif lt a.lo 0 then 0 else a.lo) false, KF.sqrt a.hi true⟩

def abs (a : KI) : KI :=
  bif isNaN a.lo || isNaN a.hi then invalid
  else bif le 0 a.lo then a
  else bif le a.hi 0 then ⟨negBits a.hi, negBits a.lo⟩
  else ⟨0, fmax (negBits a.lo) a.hi⟩

def square (a : KI) : KI :=
  bif isNaN a.lo || isNaN a.hi then invalid
  else bif le 0 a.lo then ⟨KF.mul a.lo a.lo false, KF.mul a.hi a.hi true⟩
  else bif le a.hi 0 then ⟨KF.mul a.hi a.hi false, KF.mul a.lo a.lo true⟩
  else ⟨0, fmax (KF.mul a.lo a.lo true) (KF.mul a.hi a.hi true)⟩

def ipowAux : Nat → KI → Nat → KI → KI
  | 0, _, e, acc => bif Nat.beq e 0 then acc else whole
  | fuel + 1, b, e, acc =>
    bif Nat.beq e 0 then acc
    else ipowAux fuel (square b) (Nat.div e 2) (bif Nat.beq (Nat.mod e 2) 1 then mul acc b else acc)

def ipow (b : KI) (e : Nat) : KI := ipowAux 64 b e one

def powLo (f : Nat) (n : Nat) : Nat := bif isInf f then f else (ipow ⟨f, f⟩ n).lo
def powHi (f : Nat) (n : Nat) : Nat := bif isInf f then f else (ipow ⟨f, f⟩ n).hi

def pown (a : KI) (n : Nat) : KI :=
  bif isNaN a.lo || isNaN a.hi then invalid
  else if n == 0 then one
  else if n % 2 == 1 then ⟨powLo a.lo n, powHi a.hi n⟩
  else
    let b := abs a
    ⟨powLo b.lo n, powHi b.hi n⟩

def hull (a b : KI) : KI :=
  bif isNaN a.lo || isNaN a.hi then b
  else bif isNaN b.lo || isNaN b.hi then a
  else ⟨fmin a.lo b.lo, fmax a.hi b.hi⟩

/-- `ofRat q` (endpoint rounding through the rational `Spec` functions). -/
def ofRat (q : Rat) : KI := ⟨(Spec.ofRatDown q).toNat, (Spec.ofRatUp q).toNat⟩
def ofRatInterval (lo hi : Rat) : KI := ⟨(Spec.ofRatDown lo).toNat, (Spec.ofRatUp hi).toNat⟩

def exp (a : KI) : KI :=
  bif isNaN a.lo || isNaN a.hi then invalid
  else ⟨(Transc.expDownBits (UInt64.ofNat a.lo)).toNat, (Transc.expUpBits (UInt64.ofNat a.hi)).toNat⟩

def logLo (x : Nat) : Nat :=
  match Spec.unpackBits (UInt64.ofNat x) with
  | .finite .positive .. => (Transc.logDownBits (UInt64.ofNat x)).toNat
  | .infinity .positive => infBits
  | .notANumber => qNaN
  | _ => negInfBits

def log (a : KI) : KI :=
  bif isNaN a.lo || isNaN a.hi then invalid
  else
    match Spec.unpackBits (UInt64.ofNat a.hi) with
    | .finite .positive .. => ⟨logLo a.lo, (Transc.logUpBits (UInt64.ofNat a.hi)).toNat⟩
    | .zero _ => ⟨logLo a.lo, negInfBits⟩
    | .infinity .positive => ⟨logLo a.lo, infBits⟩
    | _ => invalid

def minusOne : Nat := (Spec.ofRatDown (-1)).toNat
def plusOne : Nat := (Spec.ofRatUp 1).toNat

def sin (a : KI) : KI :=
  bif isNaN a.lo || isNaN a.hi then invalid
  else
    match Spec.bitsToRat? (UInt64.ofNat a.lo), Spec.bitsToRat? (UInt64.ofNat a.hi) with
    | some x, some y =>
      ⟨if Trig.avoids x y 3 then fmin (Trig.sinDownBits (UInt64.ofNat a.lo)).toNat
          (Trig.sinDownBits (UInt64.ofNat a.hi)).toNat else minusOne,
       if Trig.avoids x y 1 then fmax (Trig.sinUpBits (UInt64.ofNat a.lo)).toNat
          (Trig.sinUpBits (UInt64.ofNat a.hi)).toNat else plusOne⟩
    | _, _ => ⟨minusOne, plusOne⟩

def cos (a : KI) : KI :=
  bif isNaN a.lo || isNaN a.hi then invalid
  else
    match Spec.bitsToRat? (UInt64.ofNat a.lo), Spec.bitsToRat? (UInt64.ofNat a.hi) with
    | some x, some y =>
      ⟨if Trig.avoids x y 2 then fmin (Trig.cosDownBits (UInt64.ofNat a.lo)).toNat
          (Trig.cosDownBits (UInt64.ofNat a.hi)).toNat else minusOne,
       if Trig.avoids x y 0 then fmax (Trig.cosUpBits (UInt64.ofNat a.lo)).toNat
          (Trig.cosUpBits (UInt64.ofNat a.hi)).toNat else plusOne⟩
    | _, _ => ⟨minusOne, plusOne⟩

def atan (a : KI) : KI :=
  bif isNaN a.lo || isNaN a.hi then invalid
  else ⟨(InvTrig.atanDownBits (UInt64.ofNat a.lo)).toNat, (InvTrig.atanUpBits (UInt64.ofNat a.hi)).toNat⟩

def pi : KI := ⟨InvTrig.piDownBits.toNat, InvTrig.piUpBits.toNat⟩
def halfPi : KI := ⟨InvTrig.halfPiDownBits.toNat, InvTrig.halfPiUpBits.toNat⟩
def negHalfPi : KI := ⟨InvTrig.negHalfPiDownBits.toNat, InvTrig.negHalfPiUpBits.toNat⟩
def argHull : KI := ⟨InvTrig.negPiDownBits.toNat, InvTrig.piUpBits.toNat⟩

def sinh (a : KI) : KI :=
  bif isNaN a.lo || isNaN a.hi then invalid
  else ⟨(Hyp.sinhDownBits (UInt64.ofNat a.lo)).toNat, (Hyp.sinhUpBits (UInt64.ofNat a.hi)).toNat⟩

def tanh (a : KI) : KI :=
  bif isNaN a.lo || isNaN a.hi then invalid
  else ⟨(Hyp.tanhDownBits (UInt64.ofNat a.lo)).toNat, (Hyp.tanhUpBits (UInt64.ofNat a.hi)).toNat⟩

def oneDown : Nat := (Spec.ofRatDown 1).toNat
def coshD (x : Nat) : Nat := (Hyp.coshDownBits (UInt64.ofNat x)).toNat
def coshU (x : Nat) : Nat := (Hyp.coshUpBits (UInt64.ofNat x)).toNat

def cosh (a : KI) : KI :=
  bif isNaN a.lo || isNaN a.hi then invalid
  else bif le 0 a.lo then ⟨coshD a.lo, coshU a.hi⟩
  else bif le a.hi 0 then ⟨coshD a.hi, coshU a.lo⟩
  else ⟨oneDown, fmax (coshU a.lo) (coshU a.hi)⟩

def logBLo (ten : Bool) (x : Nat) : Nat :=
  match Spec.unpackBits (UInt64.ofNat x) with
  | .finite .positive .. => (Hyp.logBBitsD ten (UInt64.ofNat x) false).1.toNat
  | .infinity .positive => infBits
  | .notANumber => qNaN
  | _ => negInfBits

def logB (ten : Bool) (a : KI) : KI :=
  bif isNaN a.lo || isNaN a.hi then invalid
  else
    match Spec.unpackBits (UInt64.ofNat a.hi) with
    | .finite .positive .. => ⟨logBLo ten a.lo, (Hyp.logBBitsD ten (UInt64.ofNat a.hi) true).1.toNat⟩
    | .zero _ => ⟨logBLo ten a.lo, negInfBits⟩
    | .infinity .positive => ⟨logBLo ten a.lo, infBits⟩
    | _ => invalid

def tan (a : KI) : KI :=
  bif isNaN a.lo || isNaN a.hi then invalid
  else
    match Spec.bitsToRat? (UInt64.ofNat a.lo), Spec.bitsToRat? (UInt64.ofNat a.hi) with
    | some x, some y =>
      if Trig.avoids x y 1 && Trig.avoids x y 3 then
        ⟨(Tan.tanDownBits (UInt64.ofNat a.lo)).toNat, (Tan.tanUpBits (UInt64.ofNat a.hi)).toNat⟩
      else whole
    | _, _ => whole

def negOneBits : Nat := negBits oneBits

def asinLo (x : Nat) : Nat :=
  bif lt x negOneBits then negHalfPi.lo else bif lt oneBits x then halfPi.lo
  else (Asin.asinDownBits (UInt64.ofNat x)).toNat
def asinHi (x : Nat) : Nat :=
  bif lt x negOneBits then negHalfPi.hi else bif lt oneBits x then halfPi.hi
  else (Asin.asinUpBits (UInt64.ofNat x)).toNat
def acosLo (x : Nat) : Nat :=
  bif lt x negOneBits then pi.lo else bif lt oneBits x then 0
  else (Asin.acosDownBits (UInt64.ofNat x)).toNat
def acosHi (x : Nat) : Nat :=
  bif lt x negOneBits then pi.hi else bif lt oneBits x then 0
  else (Asin.acosUpBits (UInt64.ofNat x)).toNat

def asin (a : KI) : KI :=
  bif isNaN a.lo || isNaN a.hi then invalid else ⟨asinLo a.lo, asinHi a.hi⟩
def acos (a : KI) : KI :=
  bif isNaN a.lo || isNaN a.hi then invalid else ⟨acosLo a.hi, acosHi a.lo⟩

end KI

end Interval64.KF
