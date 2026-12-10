import RealFPGridNative.Disj

/-! # RealFP.Grid: campaign certificates (multi-pass, `docs/Campaign.md`)

A *campaign* (`realfp-grid campaign`) proves a format-4 goal in passes. Pass 0 splits the box
into chunks; each chunk's tree has **job** leaves (format-4 sub-certificates, `checkGridV`) and
**open** leaves (boxes left over when the chunk's box budget ran out). The open leaves of pass `p`,
re-split, are the chunk roots of pass `p + 1`; the last pass has no open leaves.

This file is the Mathlib-free data and the Boolean side:

* `CTree ι μ L`: a split tree with explicit split variables `ι` and points `μ` and leaves `L`
  (generic: also used for real boxes in `RealFPGrid/Pass.lean`); `CTree.leaves` lists the leaf
  boxes in preorder, or `none` if a split fails the test `ok`;
* `chainLeaves`: the closed leaves of a chain of passes, or `none` if the chain is malformed
  (pass `p + 1` must have exactly one tree per open leaf of pass `p`, the last pass no open leaf);
* the realfp instance: `PTree` over boxes `List KI` (bit patterns; split points are explicit, so
  the kernel never evaluates a `Float`), `campaignLeaves`, and the per-leaf check `leafOK`.

Soundness (`RealFPGrid/Campaign.lean`): `campaignLeaves = some ls` and `leafOK` on every element
of `ls` prove the goal on the whole box (`RealFP.Grid.campaign_sound`). The split variables and
points of a tree need not be the checker's `splitVar` / `midF`: any non-NaN 64-bit split point
covers the box, so the search tool's choices are not trusted. -/

namespace RealFP.Grid

open Interval64 Interval64.KF

/-- A split tree: a leaf, or a split of variable `i` at the point `m` (lower child first). -/
inductive CTree (ι μ L : Type) where
  | leaf (k : L)
  | split (i : ι) (m : μ) (l r : CTree ι μ L)
  deriving Inhabited

namespace CTree

variable {ι μ L B : Type}

/-- The leaf boxes of a tree on the root box `b`, in preorder, with their leaves; `none` if a
split fails `ok`. -/
def leaves (ok : ι → μ → Bool) (lower upper : B → ι → μ → B) :
    CTree ι μ L → B → Option (List (B × L))
  | leaf k, b => some [(b, k)]
  | split i m l r, b =>
    if ok i m then
      match leaves ok lower upper l (lower b i m), leaves ok lower upper r (upper b i m) with
      | some x, some y => some (x ++ y)
      | _, _ => none
    else none

end CTree

/-- The leaves of the trees `ts` on the roots `bs` (paired in order), concatenated; `none` if the
lengths differ or a tree has a bad split. -/
def leavesAll {ι μ L B : Type} (ok : ι → μ → Bool) (lower upper : B → ι → μ → B) :
    List B → List (CTree ι μ L) → Option (List (B × L))
  | [], [] => some []
  | b :: bs, t :: ts =>
    match t.leaves ok lower upper b, leavesAll ok lower upper bs ts with
    | some x, some y => some (x ++ y)
    | _, _ => none
  | _, _ => none

/-- **A chain of passes.** `passes[p]` are the trees of pass `p`, on the roots `roots` (pass 0) or
on the open leaf boxes of pass `p - 1` in preorder (`isOpen`), one tree each. The result is the
list of all closed (non-open) leaves; `none` unless the last pass has no open leaf. -/
def chainLeaves {ι μ L B : Type} (ok : ι → μ → Bool) (lower upper : B → ι → μ → B)
    (isOpen : L → Bool) : List (List (CTree ι μ L)) → List B → Option (List (B × L))
  | [], roots => if roots.isEmpty then some [] else none
  | ts :: rest, roots =>
    match leavesAll ok lower upper roots ts with
    | none => none
    | some lv =>
      match chainLeaves ok lower upper isOpen rest
          ((lv.filter (fun p => isOpen p.2)).map (·.1)) with
      | none => none
      | some c => some (lv.filter (fun p => !isOpen p.2) ++ c)

/-! ### The realfp instance: boxes of bit patterns, format-4 job leaves -/

/-- A campaign leaf: a format-4 sub-certificate `hex` whose tree starts at depth `l0` (only its
decoding depends on `l0`), or an open box (continued by the next pass). -/
inductive CLeaf where
  | job (l0 : Nat) (hex : String)
  | opn
  deriving Inhabited

def CLeaf.isOpen : CLeaf → Bool
  | .opn => true
  | .job .. => false

/-- A chunk tree: split variable index and split point (binary64 bits). -/
abbrev PTree := CTree Nat Nat CLeaf

/-- The checker's condition on a split point (as `checkV`'s `split`): not NaN, a 64-bit pattern. -/
def splitOK (_ : Nat) (m : Nat) : Bool := !isNaN m && Nat.blt m (2 ^ 64)

def kLower (env : List KI) (i m : Nat) : List KI := env.set i ⟨(env.getD i zeroK).lo, m⟩
def kUpper (env : List KI) (i m : Nat) : List KI := env.set i ⟨m, (env.getD i zeroK).hi⟩

/-- The closed leaves of a campaign on the box `env0`: `passes[0]` is `[t]`, the pre-split tree
of the box (its open leaves are the pass-0 chunks' roots), and so on. -/
def campaignLeaves (passes : List (List PTree)) (env0 : List KI) :
    Option (List (List KI × CLeaf)) :=
  chainLeaves splitOK kLower kUpper CLeaf.isOpen passes [env0]

/-- The check of one closed leaf: its format-4 sub-certificate on its box (the C checker). -/
def leafOK [ExtTbl] (as : List GAtom) (d : Nat) (p : List KI × CLeaf) : Bool :=
  match p.2 with
  | .job l0 hex => checkGridV as d l0 hex none (p.1.map toIC)
  | .opn => false

/-- The check of one closed leaf of a campaign whose sub-certificates use the split rule `sr`
(`0`: format 4, as `leafOK`; `1`: format 4c, `splitrule widest`, `interval_grid (split := widest)`).
The chunk trees themselves have explicit split variables and points, so only the jobs depend on
`sr`. -/
def leafOKR [ExtTbl] (as : List GAtom) (d sr : Nat) (p : List KI × CLeaf) : Bool :=
  match p.2 with
  | .job l0 hex => checkGridV as d l0 hex none (p.1.map toIC) sr
  | .opn => false

end RealFP.Grid
