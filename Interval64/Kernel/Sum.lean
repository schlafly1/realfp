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

/-- What `var j` of a summand stands for at index `i`. -/
inductive SAtom where
  /-- the index `i` (as a real) -/
  | idx
  /-- `q ^ i` for a rational `q` -/
  | qpow (q : Rat)
  /-- `i !` -/
  | fact
  deriving Repr, Inhabited, DecidableEq

def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

def SAtom.encK : SAtom → Nat → KI
  | .idx, i => KI.ofRat (i : Rat)
  | .qpow q, i => KI.pown (KI.ofRat q) i
  | .fact, i => KI.ofRat (natFact i : Rat)

def SAtom.encI : SAtom → Nat → Interval64
  | .idx, i => ofRat (i : Rat)
  | .qpow q, i => pown (ofRat q) i
  | .fact, i => ofRat (natFact i : Rat)

/-- `∑ i ∈ Ico lo (lo + n), e(atoms i)`, summed in blocks of at most `blk` terms. -/
structure SumSpec where
  e : IExpr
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

def SumSpec.termK (s : SumSpec) (i : Nat) : KI := evalK (s.atoms.map (·.encK i)) s.e
def SumSpec.termI (s : SumSpec) (i : Nat) : Interval64 := evalI (s.atoms.map (·.encI i)) s.e

/-- Kernel enclosure of the sum. -/
def SumSpec.encK (s : SumSpec) : KI := treeG KI.add zeroK s.termK 64 s.blk s.lo s.n
/-- Native (`Interval64`) enclosure of the sum. -/
def SumSpec.encI (s : SumSpec) : Interval64 := treeG (· + ·) zeroI s.termI 64 s.blk s.lo s.n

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
