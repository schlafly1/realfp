/-
Finite sums (Mathlib-free part): the evaluator behind the `realfp_sum` tactic.

`SumSpec` describes `∑ i ∈ Finset.Ico lo (lo + n), e(i)`, where `e : IExpr` is an expression in
the *atoms* of the summand: `var j` stands for the `j`-th atom (`SAtom`) at the index `i`
(`i` itself as a real, `q ^ i` for a rational `q`, `i !`). Each term is enclosed by the existing
reflective evaluator (`evalK` / `evalI`), and the enclosures are added by a pairwise tree
(`treeG`): blocks of at most `blk` terms are accumulated left to right, blocks are combined
pairwise, so the rounding error grows like `log n` instead of `n` and the kernel's lazy
accumulator stays shallow.

Nothing here is trusted: `RealFPMathlib/FiniteSum.lean` proves that the enclosures contain the real
sums. The kernel version (`KI`, `Nat` arithmetic) is closed by `decide +kernel`; the native version
(`Interval64`, the C or pure-Lean kernels, compiled) by `native_decide`.
-/
import Interval64.Kernel.Reflect

namespace Interval64.KF

/-- Atoms of a summand at the index `i`. They are the variables of the summand after the
constants (`SumSpec.consts`). -/
inductive SAtom where
  /-- the index `i` (as a real) -/
  | idx
  /-- `c ^ i`, `c` = constant number `j` of the summand -/
  | qpow (j : Nat)
  /-- `i !` -/
  | fact
  deriving Repr, Inhabited, DecidableEq

def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

/-- Kernel enclosure of the atom (`cs` = the enclosures of the constants). -/
def SAtom.encK (cs : List KI) : SAtom → Nat → KI
  | .idx, i => KI.ofRat (i : Rat)
  | .qpow j, i => KI.pown (cs.getD j zeroK) i
  | .fact, i => KI.ofRat (natFact i : Rat)

/-- `Interval64` enclosure of the atom (the specification). -/
def SAtom.encI (cs : List Interval64) : SAtom → Nat → Interval64
  | .idx, i => ofRat (i : Rat)
  | .qpow j, i => pown (cs.getD j zeroI) i
  | .fact, i => ofRat (natFact i : Rat)

/-- Compiled version of `SAtom.encI`: the index `i < 2 ^ 53` is converted by `Nat.toFloat` (exact)
instead of rounding the rational `i`. Only `native_decide` trusts this (the kernel and the
soundness proofs use `SAtom.encI`). -/
def SAtom.encIFast (cs : List Interval64) : SAtom → Nat → Interval64
  | .idx, i => bif Nat.blt i 9007199254740992 then ⟨i.toFloat, i.toFloat⟩ else ofRat (i : Rat)
  | .qpow j, i => pown (cs.getD j zeroI) i
  | .fact, i => ofRat (natFact i : Rat)

attribute [implemented_by SAtom.encIFast] SAtom.encI

/-- `∑ i ∈ Ico lo (lo + n), e(env i)`, summed in blocks of at most `blk` terms. The summand `e` has
the variables `consts ++ atoms`: first the rational constants (enclosed once), then the atoms at
`i`. -/
structure SumSpec where
  e : IExpr
  consts : List Rat
  atoms : List SAtom
  lo : Nat
  n : Nat
  blk : Nat
  deriving Repr, Inhabited, DecidableEq

/-- Accumulate `f a, f (a+1), …` (`n` terms) onto `acc`, left to right. -/
def leafG {α} (add : α → α → α) (f : Nat → α) : Nat → Nat → α → α
  | 0, _, acc => acc
  | n + 1, a, acc => leafG add f n (a + 1) (add acc (f a))

/-- Pairwise tree over `a, …, a + n - 1`: ranges of at most `blk` terms are leaves, the others are
halved. `fuel = 64` suffices for every `n < 2 ^ 64`. -/
def treeG {α} (add : α → α → α) (zero : α) (f : Nat → α) : Nat → Nat → Nat → Nat → α
  | 0, _, a, n => leafG add f n a zero
  | fuel + 1, blk, a, n =>
    bif Nat.ble n blk then leafG add f n a zero
    else add (treeG add zero f fuel blk a (n / 2)) (treeG add zero f fuel blk (a + n / 2) (n - n / 2))

variable [ExtTbl]

/-- The summand at `i` (`cs` = enclosures of the constants). -/
def SumSpec.termK (s : SumSpec) (cs : List KI) (i : Nat) : KI :=
  evalK (cs ++ s.atoms.map (·.encK cs i)) s.e
def SumSpec.termI (s : SumSpec) (cs : List Interval64) (i : Nat) : Interval64 :=
  evalI (cs ++ s.atoms.map (·.encI cs i)) s.e

/-- Kernel enclosure of the sum. -/
def SumSpec.encK (s : SumSpec) : KI :=
  let cs := s.consts.map KI.ofRat
  treeG KI.add zeroK (s.termK cs) 64 s.blk s.lo s.n
/-- Native (`Interval64`) enclosure of the sum. The constants are enclosed once. -/
def SumSpec.encI (s : SumSpec) : Interval64 :=
  let cs := s.consts.map ofRat
  treeG (· + ·) zeroI (s.termI cs) 64 s.blk s.lo s.n

/-- Enclosures of the sums, then of the outer expression in them (`var j` = sum `j`). -/
def sumsK (ss : List SumSpec) : List KI := ss.map SumSpec.encK
def sumsI (ss : List SumSpec) : List Interval64 := ss.map SumSpec.encI

def sumEvalK (outer : IExpr) (ss : List SumSpec) : KI := evalK (sumsK ss) outer
def sumEvalI (outer : IExpr) (ss : List SumSpec) : KI := ofI (evalI (sumsI ss) outer)

/-- Checks `outer(sums) ≤ c` etc. (`c` = bit pattern as for `gLe`), by the kernel or natively. -/
def sumLeK (outer : IExpr) (ss : List SumSpec) (c : Nat) : Bool := gLe c (sumEvalK outer ss)
def sumLtK (outer : IExpr) (ss : List SumSpec) (c : Nat) : Bool := gLt c (sumEvalK outer ss)
def sumGeK (outer : IExpr) (ss : List SumSpec) (c : Nat) : Bool := gGe c (sumEvalK outer ss)
def sumGtK (outer : IExpr) (ss : List SumSpec) (c : Nat) : Bool := gGt c (sumEvalK outer ss)
def sumLeI (outer : IExpr) (ss : List SumSpec) (c : Nat) : Bool := gLe c (sumEvalI outer ss)
def sumLtI (outer : IExpr) (ss : List SumSpec) (c : Nat) : Bool := gLt c (sumEvalI outer ss)
def sumGeI (outer : IExpr) (ss : List SumSpec) (c : Nat) : Bool := gGe c (sumEvalI outer ss)
def sumGtI (outer : IExpr) (ss : List SumSpec) (c : Nat) : Bool := gGt c (sumEvalI outer ss)

end Interval64.KF
