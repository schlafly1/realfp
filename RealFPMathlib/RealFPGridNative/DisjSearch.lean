import RealFPGridNative.Disj

/-! # RealFP.Grid: built-in search for format-4 certificates (disjunctions, monotonicity)

Depth first. On a box it tries the atoms allowed here (`act`), **cheapest first** (by the length
of the tape of `e`): the natural enclosure of each, then the centred form of each atom with
`ord ≥ 1`, then the second-order leaf of each atom with `ord ≥ 2`; then (`mono`) the first atom
(same order) and variable whose derivative has a sign on the box (`monoOK`), proving that atom on
the face (one variable fewer) — if the face search fails, the box is split instead; else it
splits. One atom per leaf: a box no single atom proves is split further.
Untrusted: the output is checked by `checkGridV`. -/

open Interval64 Interval64.KF

namespace RealFP.Grid

structure SearchVSt where
  bits : Bits := {}
  /-- Boxes evaluated (work, including failed face searches). -/
  boxes : Nat := 0
  leaves : Nat := 0
  cen : Nat := 0
  q2 : Nat := 0
  mono : Nat := 0
  /-- Leaves per atom (which disjunct each leaf proves). -/
  perAtom : Array Nat := #[]

def Bits.pushNum (s : Bits) (v w : Nat) : Bits :=
  (List.range w).foldl (fun s t => s.push (v.testBit (w - 1 - t))) s

/-- Precomputed per atom: `compile e` and `compile (e.deriv i)`. -/
structure VAtomC where
  a : GAtom
  fe : FExpr
  dfe : Array FExpr
  /-- Tape length of `e` (the search tries cheap atoms first). -/
  cost : Nat
  deriving Inhabited

partial def searchVAux [ExtTbl] (as : Array VAtomC) (order : List Nat) (mono : Bool)
    (faceCap d maxDepth maxBoxes : Nat) (inFace : Option Nat) (act : Option Nat) (l : Nat)
    (env : Array Interval64)
    (st : SearchVSt) (sr : Nat := 0) : Bool × SearchVSt :=
  let st := { st with boxes := st.boxes + 1 }
  let envL := env.toList
  let js : List Nat := match act with | some j => [j] | none => order
  let idx (st : SearchVSt) (j : Nat) : SearchVSt :=
    match act with
    | some _ => st
    | none => { st with bits := st.bits.pushNum j (wOf as.size) }
  let leafBits (st : SearchVSt) (b1 b2 : Bool) (j : Nat) : SearchVSt :=
    let bs := (st.bits.push false).push b1 |>.push b2
    let pa := st.perAtom.modify j (· + 1)
    idx { st with bits := bs, leaves := st.leaves + 1, perAtom := pa } j
  -- natural
  match js.find? (fun j => let A := as[j]!; A.a.g (bitsOf (evalFE envL A.fe))) with
  | some j => (true, leafBits st false false j)
  | none =>
  match js.find? (fun j => let A := as[j]!; 1 ≤ A.a.ord && A.a.g (bitsOf (encF A.a.e (cenOf envL) envL))) with
  | some j => (true, { leafBits st false true j with cen := st.cen + 1 })
  | none =>
  match js.find? (fun j => let A := as[j]!; 2 ≤ A.a.ord && q2F A.a.e A.a.upper A.a.g envL) with
  | some j => (true, { leafBits st true false j with q2 := st.q2 + 1 })
  | none =>
  if l ≥ maxDepth || st.boxes ≥ maxBoxes || st.boxes ≥ inFace.getD maxBoxes then (false, st) else
  -- in a face search: give up as soon as the atom fails at the centre of a box
  let ctrFails : Bool := inFace.isSome && js.all fun j =>
    let ctr := envL.map fun Y => let m := midF Y.lo Y.hi; (⟨m, m⟩ : Interval64)
    !(as[j]!).a.g (bitsOf (evalFE ctr (as[j]!).fe))
  if ctrFails then (false, st) else
  -- monotonicity: the first (atom, variable) with a sign whose face passes a point test (the
  -- atom holds at the centre of the face); the face search gets at most `faceCap` boxes
  let cands : List (Nat × Nat × Bool) := if !mono then [] else
    js.flatMap fun j =>
      let A := as[j]!
      if !(domConds A.a.e).all (condF envL) then [] else
      (List.range d).filterMap fun i =>
        let X := env.getD i zeroI
        if !(X.lo < X.hi) then none else
        let D := bitsOf (evalFE envL (A.dfe.getD i (.const zeroI)))
        let inc? := if gGe zeroHi D then some true else if gLe zeroLo D then some false else none
        inc?.bind fun inc =>
          let pt := monoPt A.a.upper inc envL i
          if !finK pt.toBits.toNat then none else
          let ctr := (env.set! i ⟨pt, pt⟩).toList.map fun Y => let m := midF Y.lo Y.hi; (⟨m, m⟩ : Interval64)
          if A.a.g (bitsOf (evalFE ctr A.fe)) then some (j, i, inc) else none
  let cand := cands.head?
  let tryMono : Bool × SearchVSt := match cand with
    | none => (false, st)
    | some (j, i, inc) =>
      let A := as[j]!
      let pt := monoPt A.a.upper inc envL i
      let st1 := idx { st with bits := st.bits.push false |>.push true |>.push true, mono := st.mono + 1 } j
      let st1 := { st1 with bits := (st1.bits.pushNum i (wOf d)).push inc }
      let lim := inFace.getD (min maxBoxes (st.boxes + faceCap))
      searchVAux as order mono faceCap d maxDepth maxBoxes (some lim) (some j) l
        (env.set! i ⟨pt, pt⟩) st1 sr
  if tryMono.1 then tryMono else
  -- a failed face search: keep only its work count
  let st := { st with boxes := tryMono.2.boxes }
  if st.boxes ≥ maxBoxes then (false, st) else
  let i := splitVarR sr d l env
  let X := env.getD i zeroI
  let m := midF X.lo X.hi
  if m.isNaN then (false, st) else
  let st := { st with bits := st.bits.push true }
  let (ok, st) := searchVAux as order mono faceCap d maxDepth maxBoxes inFace act (l + 1) (env.set! i ⟨X.lo, m⟩) st sr
  if !ok then (false, st) else
  searchVAux as order mono faceCap d maxDepth maxBoxes inFace act (l + 1) (env.set! i ⟨m, X.hi⟩) st sr

/-- Append the bits of `b` to `a`. -/
def Bits.append (a b : Bits) : Bits := Id.run do
  let mut s := a
  for c in b.out.toList do
    let v := if c.toNat < 97 then c.toNat - 48 else c.toNat - 87
    for t in [0:4] do s := s.push (v.testBit (3 - t))
  for t in [0:b.n] do s := s.push (b.cur.testBit (b.n - 1 - t))
  return s

/-- The `2 ^ k` boxes of the complete tree of depth `k` below `env` at level `l` (forced splits
by `splitVar`), left to right. -/
def forcedBoxes (d k l : Nat) (env : Array Interval64) (sr : Nat := 0) : List (Array Interval64) :=
  match k with
  | 0 => [env]
  | k + 1 =>
    let i := splitVarR sr d l env
    let X := env.getD i zeroI
    let m := midF X.lo X.hi
    forcedBoxes d k (l + 1) (env.set! i ⟨X.lo, m⟩) sr ++ forcedBoxes d k (l + 1) (env.set! i ⟨m, X.hi⟩) sr

/-- Preorder bits of the complete tree of depth `k` with the given subtree bits at its leaves. -/
def forcedBits (k : Nat) (subs : Array Bits) : Bits :=
  go k 0 {}
where
  go : Nat → Nat → Bits → Bits
  | 0, i, b => b.append (subs.getD i {})
  | k + 1, i, b => go k (2 * i + 1) (go k (2 * i) (b.push true))

/-- A format-4 certificate for `checkGridV as d 0 · none env` (hex and statistics), or the
number of boxes tried. `par = k > 0`: the top `k` levels are forced splits and the `2 ^ k`
subtrees are searched in parallel (`Task.spawn`), each with `maxBoxes / 2 ^ k`. -/
def searchGridV [ExtTbl] (as : List GAtom) (mono : Bool) (d : Nat)
    (env : List Interval64) (maxDepth maxBoxes : Nat) (faceCap : Nat := 128) (par : Nat := 0)
    (sr : Nat := 0) : Except Nat (String × SearchVSt) :=
  let cs := as.toArray.map fun a =>
    { a := a, fe := compile a.e, dfe := (List.range d).toArray.map fun i => compile (a.e.deriv i),
      cost := ((tapeOf (compile a.e)).map (·.1.size)).getD 0 : VAtomC }
  let order := ((List.range cs.size).toArray.qsort fun i j =>
    cs[i]!.cost < cs[j]!.cost || (cs[i]!.cost == cs[j]!.cost && i < j)).toList
  let st0 : SearchVSt := { perAtom := Array.replicate cs.size 0 }
  if par == 0 || maxDepth < par then
    let (ok, st) := searchVAux cs order mono faceCap d maxDepth maxBoxes none none 0 env.toArray st0 sr
    if ok then .ok (st.bits.toHex, st) else .error st.boxes
  else
    let mb := max 1 (maxBoxes / 2 ^ par)
    let tasks := (forcedBoxes d par 0 env.toArray sr).map fun E =>
      Task.spawn (prio := .dedicated) fun _ =>
        searchVAux cs order mono faceCap d maxDepth mb none none par E st0 sr
    let rs := tasks.map Task.get
    let st : SearchVSt := rs.foldl (fun acc (_, s) =>
      let pa := (acc.perAtom.zip s.perAtom).map fun (a, b) => a + b
      { acc with boxes := acc.boxes + s.boxes, leaves := acc.leaves + s.leaves, cen := acc.cen + s.cen,
                 q2 := acc.q2 + s.q2, mono := acc.mono + s.mono, perAtom := pa }) st0
    if rs.all (·.1) then
      .ok ((forcedBits par (rs.map (·.2.bits)).toArray).toHex, { st with boxes := st.boxes + 2 ^ par - 1 })
    else .error st.boxes

end RealFP.Grid
