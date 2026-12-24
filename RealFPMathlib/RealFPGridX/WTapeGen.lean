import RealFPGridX.WTapeCheck

/-! # Witness generator for the tape validator (untrusted)

`genWit` builds the witness `TWit` that `WV.tapeValid` checks: the node table (the atom's expression, its
`dsimp` forms, derivatives and Hessian entries, hash-consed), the node of each tape register, and the condition
witnesses. Nothing here is trusted: a wrong witness only makes the validator answer `false`. The rules mirror
`WV.dsimpRule` / `WV.derivRule` / `WV.ownC` with insertion instead of lookup. -/

open Interval64 Interval64.KF RealFP.Grid RealFP.Grid.WPure Std

namespace RealFP.Grid.WV

structure GS where
  G : Array VN := #[]
  idx : HashMap VN Nat := {}
  S : HashMap Nat Nat := {}
  D : Array (HashMap Nat Nat) := #[]
  ok : Bool := true

abbrev GM := StateM GS

def fnd (v : VN) : GM Nat := do
  let s ← get
  match s.idx[v]? with
  | some i => pure i
  | none =>
    let i := s.G.size
    set { s with G := s.G.push v, idx := s.idx.insert v i }
    pure i

def gnode (x : Nat) : GM VN := do pure ((← get).G.getD x default)
def grq (x : Nat) : GM (Option Rat) := do
  match ← gnode x with
  | .rat q => pure (some q)
  | _ => pure none
def gnq (x : Nat) : GM (Option Nat) := do
  match ← gnode x with
  | .neg a => pure (some a)
  | _ => pure none
def gmq (x : Nat) : GM (Option (Rat × Nat)) := do
  match ← gnode x with
  | .mul y z => pure ((← grq y).map fun q => (q, z))
  | _ => pure none

def gNeg (x : Nat) : GM Nat := do
  match ← grq x, ← gnq x with
  | some p, _ => fnd (.rat (-p))
  | none, some a => pure a
  | none, none => fnd (.neg x)

def gAdd (x y : Nat) : GM Nat := do
  match ← grq x, ← grq y with
  | some p, some q => fnd (.rat (p + q))
  | some p, none => if p == 0 then pure y else fnd (.add x y)
  | none, some q => if q == 0 then pure x else fnd (.add x y)
  | none, none => fnd (.add x y)

def gSub (x y : Nat) : GM Nat := do
  match ← grq x, ← grq y with
  | some p, some q => fnd (.rat (p - q))
  | some p, none => if p == 0 then gNeg y else fnd (.sub x y)
  | none, some q => if q == 0 then pure x else fnd (.sub x y)
  | none, none => fnd (.sub x y)

def gMulC (p : Rat) (y : Nat) : GM Nat := do
  match ← grq y, ← gmq y with
  | some q, _ => fnd (.rat (p * q))
  | none, some (q, d) =>
    if p * q == 0 then fnd (.rat 0) else if p * q == 1 then pure d else
      do let r ← fnd (.rat (p * q)); fnd (.mul r d)
  | none, none =>
    if p == 0 then fnd (.rat 0) else if p == 1 then pure y else
      do let r ← fnd (.rat p); fnd (.mul r y)

def gMul (x y : Nat) : GM Nat := do
  match ← grq x, ← grq y with
  | some p, _ => gMulC p y
  | none, some q => gMulC q x
  | none, none => fnd (.mul x y)

def gDiv (x y : Nat) : GM Nat := do
  match ← grq y with
  | some q => if q == 0 then fnd (.rat 0) else gMulC (1 / q) x
  | none => fnd (.div x y)

def gPow (x n : Nat) : GM Nat := do
  match ← grq x with
  | some p => fnd (.rat (p ^ n))
  | none => if n == 0 then fnd (.rat 1) else if n == 1 then pure x else fnd (.pow x n)

/-- Insert an expression tree (fails on `ext`). -/
def ins : IExpr → GM Nat
  | .var i => fnd (.var i)
  | .rat q => fnd (.rat q)
  | .pi => fnd .pi
  | .add a b => do let x ← ins a; let y ← ins b; fnd (.add x y)
  | .sub a b => do let x ← ins a; let y ← ins b; fnd (.sub x y)
  | .mul a b => do let x ← ins a; let y ← ins b; fnd (.mul x y)
  | .div a b => do let x ← ins a; let y ← ins b; fnd (.div x y)
  | .atan2 a b => do let x ← ins a; let y ← ins b; fnd (.atan2 x y)
  | .neg a => do let x ← ins a; fnd (.neg x)
  | .inv a => do let x ← ins a; fnd (.inv x)
  | .sqrt a => do let x ← ins a; fnd (.sqrt x)
  | .abs a => do let x ← ins a; fnd (.abs x)
  | .pow a n => do let x ← ins a; fnd (.pow x n)
  | .exp a => do let x ← ins a; fnd (.un 0 x)
  | .log a => do let x ← ins a; fnd (.un 1 x)
  | .sin a => do let x ← ins a; fnd (.un 2 x)
  | .cos a => do let x ← ins a; fnd (.un 3 x)
  | .atan a => do let x ← ins a; fnd (.un 4 x)
  | .sinh a => do let x ← ins a; fnd (.un 5 x)
  | .cosh a => do let x ← ins a; fnd (.un 6 x)
  | .tanh a => do let x ← ins a; fnd (.un 7 x)
  | .log2 a => do let x ← ins a; fnd (.un 8 x)
  | .log10 a => do let x ← ins a; fnd (.un 9 x)
  | .tan a => do let x ← ins a; fnd (.un 10 x)
  | .asin a => do let x ← ins a; fnd (.un 11 x)
  | .acos a => do let x ← ins a; fnd (.un 12 x)
  | .matan a => do let x ← ins a; fnd (.un 13 x)
  | .ext _ _ _ | .extN _ _ _ => do modify fun s => { s with ok := false }; fnd (.rat 0)

partial def dsim (x : Nat) : GM Nat := do
  match (← get).S[x]? with
  | some z => pure z
  | none =>
    let z ← match ← gnode x with
      | .add a b => do let u ← dsim a; let v ← dsim b; gAdd u v
      | .sub a b => do let u ← dsim a; let v ← dsim b; gSub u v
      | .mul a b => do let u ← dsim a; let v ← dsim b; gMul u v
      | .div a b => do let u ← dsim a; let v ← dsim b; gDiv u v
      | .neg a => do let u ← dsim a; gNeg u
      | .pow a n => do let u ← dsim a; gPow u n
      | .inv a => do let u ← dsim a; fnd (.inv u)
      | .sqrt a => do let u ← dsim a; fnd (.sqrt u)
      | .abs a => do let u ← dsim a; fnd (.abs u)
      | .un f a => do let u ← dsim a; fnd (.un f u)
      | _ => pure x
    modify fun s => { s with S := s.S.insert x z }
    pure z

def gUn (f da sa : Nat) : GM Nat := do
  match f with
  | 0 => do let e ← fnd (.un 0 sa); gMul e da
  | 1 => gDiv da sa
  | 2 => do let e ← fnd (.un 3 sa); gMul e da
  | 3 => do let e ← fnd (.un 2 sa); let m ← gMul e da; gNeg m
  | 4 => do let o ← fnd (.rat 1); let p ← gPow sa 2; let q ← gAdd o p; gDiv da q
  | 5 => do let e ← fnd (.un 6 sa); gMul e da
  | 6 => do let e ← fnd (.un 5 sa); gMul e da
  | 7 => do let e ← fnd (.un 6 sa); let p ← gPow e 2; gDiv da p
  | 8 => do let q ← gDiv da sa; let t ← fnd (.rat 2); let l ← fnd (.un 1 t); gDiv q l
  | 9 => do let q ← gDiv da sa; let t ← fnd (.rat 10); let l ← fnd (.un 1 t); gDiv q l
  | 10 => do let e ← fnd (.un 3 sa); let p ← gPow e 2; gDiv da p
  | 11 => do
    let o ← fnd (.rat 1); let p ← gPow sa 2; let s ← gSub o p; let r ← fnd (.sqrt s); gDiv da r
  | 12 => do
    let o ← fnd (.rat 1); let p ← gPow sa 2; let s ← gSub o p; let r ← fnd (.sqrt s); let q ← gDiv da r; gNeg q
  | _ => fnd (.rat 0)

partial def der (i x : Nat) : GM Nat := do
  match ((← get).D.getD i {})[x]? with
  | some z => pure z
  | none =>
    let z ← match ← gnode x with
      | .var j => fnd (.rat (if j == i then 1 else 0))
      | .rat _ | .pi | .atan2 _ _ => fnd (.rat 0)
      | .add a b => do let u ← der i a; let v ← der i b; gAdd u v
      | .sub a b => do let u ← der i a; let v ← der i b; gSub u v
      | .mul a b => do
        let da ← der i a; let db ← der i b; let sa ← dsim a; let sb ← dsim b
        let u ← gMul da sb; let v ← gMul sa db; gAdd u v
      | .div a b0 => do
        match ← gnode b0 with
        | .pow b (m + 1) => do
          let da ← der i a; let db ← der i b; let sa ← dsim a; let sb ← dsim b
          let n1 ← gMul da sb; let r ← fnd (.rat ((m + 1 : Nat) : Rat)); let t ← gMul r sa; let n2 ← gMul t db
          let nm ← gSub n1 n2; let p ← gPow sb (m + 2); gDiv nm p
        | _ => do
          let da ← der i a; let db ← der i b0; let sa ← dsim a; let sb ← dsim b0
          let n1 ← gMul da sb; let n2 ← gMul sa db; let nm ← gSub n1 n2; let p ← gPow sb 2; gDiv nm p
      | .neg a => do let da ← der i a; gNeg da
      | .inv a => do let da ← der i a; let sa ← dsim a; let p ← gPow sa 2; let q ← gDiv da p; gNeg q
      | .sqrt a => do
        let da ← der i a; let sa ← dsim a; let r ← fnd (.rat 2); let q ← fnd (.sqrt sa); let m ← gMul r q; gDiv da m
      | .abs a => do
        let da ← der i a; let sa ← dsim a; let ab ← fnd (.abs sa); let q ← gDiv sa ab; gMul q da
      | .pow a n => do
        let da ← der i a; let sa ← dsim a; let r ← fnd (.rat (n : Rat)); let p ← gPow sa (n - 1)
        let m ← gMul r p; gMul m da
      | .un f a => do let da ← der i a; let sa ← dsim a; gUn f da sa
    modify fun s =>
      let D0 := if s.D.size ≤ i then s.D ++ Array.replicate (i + 1 - s.D.size) {} else s.D
      { s with D := D0.modify i (fun m => m.insert x z) }
    pure z

/-- The own condition's node, inserted (mirrors `ownC`). -/
def gOwn (y : Nat) : GM Unit := do
  match ← gnode y with
  | .un 10 a => discard <| fnd (.un 3 a)
  | .un 11 a | .un 12 a => do
    let o ← fnd (.rat 1); let p ← fnd (.pow a 2); discard <| fnd (.sub o p)
  | _ => pure ()

/-- Marks below the roots (as `domConds` descends) with a parent for each. -/
partial def marks (G : Array VN) (roots : List Nat) : Array Bool × Array (Option Nat) := Id.run do
  let mut M := Array.replicate G.size false
  let mut P : Array (Option Nat) := Array.replicate G.size none
  let mut st : Array Nat := #[]
  for r in roots do
    if !M.getD r false then
      M := M.set! r true; st := st.push r
  while !st.isEmpty do
    let p := st.back!
    st := st.pop
    for k in ckids (G.getD p default) do
      if !M.getD k false then
        M := M.set! k true; P := P.set! k (some p); st := st.push k
  return (M, P)

def condKey (rg : Array Nat) (kr : Nat × Nat) : Nat × Nat :=
  if kr.1 ≥ 2 then (2, 0) else (kr.1, rg.getD kr.2 0)

def mkCW (c : VC) (T : AT) (rg : Array Nat) (roots : List Nat) (lo hi : Nat) : CW := Id.run do
  let (M, P) := marks c.G roots
  let mut byKey : HashMap (Nat × Nat) Nat := {}
  for j in [lo:hi] do
    let key := condKey rg (T.conds.getD j (0, 0))
    if !byKey.contains key then byKey := byKey.insert key j
  let mut YW := Array.replicate c.G.size 0
  let mut byOwn : HashMap (Nat × Nat) Nat := {}
  for y in [0:c.G.size] do
    if M.getD y false then
      let o := ownC c y
      if o.1 < 3 then
        YW := YW.set! y (byKey.getD o 0)
        if !byOwn.contains o then byOwn := byOwn.insert o y
  let TW := (Array.range (hi - lo)).map fun i => byOwn.getD (condKey rg (T.conds.getD (lo + i) (0, 0))) 0
  return { M := M, P := P, YW := YW, TW := TW }

/-- Registers to nodes: top-down from the outputs, then bottom-up for the rest. -/
partial def assignRg (G : Array VN) (idx : HashMap VN Nat) (T : AT) (tops : List (Nat × Nat)) : Array Nat := Id.run do
  let nr := T.code.size / 3
  let mut rg : Array (Option Nat) := Array.replicate nr none
  let mut st : Array (Nat × Nat) := tops.toArray
  while !st.isEmpty do
    let (k, z) := st.back!
    st := st.pop
    if k < nr && (rg.getD k none).isNone then
      rg := rg.set! k (some z)
      let a := (T.code.getD (3 * k + 1) 0).toNat
      let b := (T.code.getD (3 * k + 2) 0).toNat
      match G.getD z default with
      | .add x y | .sub x y | .mul x y | .div x y | .atan2 x y => st := (st.push (a, x)).push (b, y)
      | .neg x | .inv x | .sqrt x | .abs x | .pow x _ | .un _ x => st := st.push (a, x)
      | _ => pure ()
  -- constants by their float bits
  let mut consts : HashMap (UInt64 × UInt64) Nat := {}
  for z in [0:G.size] do
    match G.getD z default with
    | .rat q => let I := ofRat q; if !consts.contains (I.lo.toBits, I.hi.toBits) then
        consts := consts.insert (I.lo.toBits, I.hi.toBits) z
    | .pi => consts := consts.insert (Interval64.pi.lo.toBits, Interval64.pi.hi.toBits) z
    | _ => pure ()
  let mut out : Array Nat := Array.mkEmpty nr
  for k in [0:nr] do
    let z ← match rg.getD k none with
      | some z => pure z
      | none =>
        let op := (T.code.getD (3 * k) 0).toNat
        let a := (T.code.getD (3 * k + 1) 0).toNat
        let b := (T.code.getD (3 * k + 2) 0).toNat
        let ra := out.getD a 0
        let rb := out.getD b 0
        let v? : Option VN := match op with
          | 0 => some (.var a) | 2 => some (.add ra rb) | 3 => some (.sub ra rb) | 4 => some (.mul ra rb)
          | 5 => some (.neg ra) | 6 => some (.pow ra b) | 7 => some (.div ra rb) | 8 => some (.sqrt ra)
          | 9 => some (.un b ra) | 10 => some (.abs ra) | 11 => some (.inv ra) | 12 => some (.atan2 ra rb)
          | _ => none
        match v? with
        | some v => pure (idx.getD v 0)
        | none => pure (consts.getD ((T.ks.get! (2 * a)).toBits, (T.ks.get! (2 * a + 1)).toBits) 0)
    out := out.push z
  return out

/-- The witness for a tape of `e` on `n` variables (`two`: with the Hessian). -/
def genWit (n : Nat) (T : AT) (e : IExpr) (two : Bool) : TWit := Id.run do
  let act : GM (Nat × List Nat × List (Nat × Nat)) := do
    let r ← ins e
    let ds ← (List.range n).mapM fun i => der i r
    let hs ← if two then
        (List.range (n * n)).mapM fun t => do
          let z1 ← der (max (t / n) (t % n)) r
          der (min (t / n) (t % n)) z1
      else pure []
    -- side-condition nodes below the roots
    let G1 := (← get).G
    let (M0, _) := marks G1 (r :: (if two then ds else []))
    for y in [0:G1.size] do
      if M0.getD y false then gOwn y
    let outsL := (T.outs.getD 0 0, r) :: ((List.range n).zip ds).map (fun (i, z) => (T.outs.getD (1 + i) 0, z)) ++
      ((List.range (n * n)).zip hs).map (fun (t, z) => (T.outs.getD (1 + n + t) 0, z))
    pure (r, ds, outsL)
  let ((r, ds, outsL), s) := act.run {}
  let c : VC := ⟨s.G, s.idx⟩
  let S := (Array.range s.G.size).map fun x => s.S[x]?
  let Ds := (Array.range n).map fun i => (Array.range s.G.size).map fun x => (s.D.getD i {})[x]?
  let rg := assignRg s.G s.idx T outsL
  let W0 := mkCW c T rg [r] 0 T.ne
  let W1 := if two then mkCW c T rg ds T.ne T.conds.size else default
  return { c := c, S := S, Ds := Ds, rg := rg, r := r, W0 := W0, W1 := W1 }

/-- Witnesses for every atom of `ctxOf D`. -/
def genWits [ExtTbl] {P : WProb} {Ts : List XTab} (D : WData P Ts) : Array TWit :=
  match ctxOf D with
  | some C => ((List.range P.cAtoms.length).map fun idx =>
      match P.cAtoms[idx]? with
      | some a => genWit P.d (C.ats.getD idx default) a.e (Nat.ble 2 a.ord)
      | none => default).toArray
  | none => #[]

end RealFP.Grid.WV
