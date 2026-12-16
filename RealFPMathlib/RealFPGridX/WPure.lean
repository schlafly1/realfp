import RealFPGridX.W

/-! # A pure-Lean checker for the extended format 5 (PROTOTYPE, wip-purecheck)

`checkGridWPure` has the signature of `checkGridWT` (RealFPGridX/W.lean) and no C: no `@[extern]`, no
`implemented_by`. It is the specification `checkW (decodeW …)` with two changes:

* **the interval evaluation of an atom's expression, of its derivatives and Hessian, and its side
  conditions run on the prebuilt shared-graph tapes of `WData` (`D.tp`), not on expression trees.** The
  tapes (instructions, constants, output registers, conditions) are the ones the C checker
  `rfg_check_w` is given (`wData`, built from `WD.tapeQD` / `WD.tapeTD`, RealFPGridX/WTape.lean). Each
  tape is run by `evalTo` (the same operations as `evalFE`, register by register, as `eval_reg` in
  `c/grid_tape.c`); the leaf rules are those of `checkV` / `compOK` / `conjOK` / `autoOKW` / `wleafOK` with
  `evalFE env (compile (e.deriv i))` replaced by the value of register `outs[1+i]` and so on;
* **decoding and checking are one walk** (`walkW`, `walkWV` follow `decW`, `decWV` branch by branch and check
  each node as `checkW`, `checkV` do), so the certificate is never held as a tree. The verdict is the
  same: the spec decodes the whole tree first and then `&&`s the leaf verdicts in preorder.

Table, fine and family leaves (`tabOK`, `fineOK`, `famOK`) and the small expressions of the weighted
leaf and of the second-order leaf (`rowA`, `bE`, `wValE`, `wSumE`, `wFinE`) are the specification's own
functions, unchanged.

**Status: prototype.** `checkGridWPure_eq` below is stated and **not proved** (one `sorry`): nothing
in the library, and no theorem of lean-n6, depends on this module. It is tested differentially against the
C checker and the specification (`RealFPGridN6Tests/WPure.lean`). Slow by design: every register
of the needed tape prefix is recomputed at every leaf, as the C checker does, but with boxed intervals.
See docs/PURE_LEAN.md ("Prototype: a pure-Lean checker for the W grid format") for the measurements and the proof plan. -/

open Interval64 Interval64.KF

namespace RealFP.Grid.WPure

/-! ### Tapes -/

/-- One atom's tape, decoded from the C data: instructions `(op, a, b)` flat, constants, output
registers (value, gradient, Hessian), conditions `(kind, register)` (the first `ne` are `domConds e`). -/
structure AT where
  code : Array UInt32
  ks : FloatArray
  outs : Array Nat
  conds : Array (Nat × Nat)
  ne : Nat
  deriving Inhabited

def u32at (b : ByteArray) (i : Nat) : UInt32 :=
  (b.get! (4 * i)).toUInt32 ||| ((b.get! (4 * i + 1)).toUInt32 <<< 8) |||
    ((b.get! (4 * i + 2)).toUInt32 <<< 16) ||| ((b.get! (4 * i + 3)).toUInt32 <<< 24)

def u32arr (b : ByteArray) : Array UInt32 := (Array.range (b.size / 4)).map (u32at b)

def AT.ofData (code : ByteArray) (ks : FloatArray) (outs conds : ByteArray) (ne : Nat) : AT :=
  let cs := u32arr conds
  { code := u32arr code, ks := ks, outs := (u32arr outs).map (·.toNat),
    conds := (Array.range (cs.size / 2)).map fun j => (cs[2 * j]!.toNat, cs[2 * j + 1]!.toNat), ne := ne }

/-- Registers `0 … upto` of the tape on the box `env` (opcodes of `tapeAux` / `regD`: 0 var, 1 const, 2 add,
3 sub, 4 mul, 5 neg, 6 pown, 7 div = `a * inv b`, 8 sqrt, 9 elementary function `Tape.unaryFns[b]`, 10 abs,
11 inv, 12 atan2; `evalFE` / `evalI` give each of them). An unknown opcode gives NaN (the C checker rejects). -/
def evalTo [ExtTbl] (T : AT) (env : Array Interval64) (upto : Nat) : Array Interval64 := Id.run do
  let mut R : Array Interval64 := Array.mkEmpty (upto + 1)
  for k in [0:upto + 1] do
    let op := (T.code.getD (3 * k) 0).toNat
    let a := (T.code.getD (3 * k + 1) 0).toNat
    let b := (T.code.getD (3 * k + 2) 0).toNat
    let v : Interval64 :=
      match op with
      | 0 => env.getD a zeroI
      | 1 => ⟨T.ks.get! (2 * a), T.ks.get! (2 * a + 1)⟩
      | 2 => R.getD a zeroI + R.getD b zeroI
      | 3 => R.getD a zeroI - R.getD b zeroI
      | 4 => R.getD a zeroI * R.getD b zeroI
      | 5 => -R.getD a zeroI
      | 6 => pown (R.getD a zeroI) b
      | 7 => R.getD a zeroI * inv (R.getD b zeroI)
      | 8 => sqrtI (R.getD a zeroI)
      | 9 => match Tape.unaryFns[b]? with
        | some f => f (R.getD a zeroI)
        | none => Interval64.invalid
      | 10 => Interval64.abs (R.getD a zeroI)
      | 11 => inv (R.getD a zeroI)
      | 12 => Tape.atan2Fn (R.getD a zeroI) (R.getD b zeroI)
      | _ => Interval64.invalid
    R := R.push v
  return R

def regAt (T : AT) (R : Array Interval64) (k : Nat) : Interval64 := R.getD (T.outs.getD k 0) zeroI

/-- The largest register among conditions `lo … hi-1`. -/
def condTop (T : AT) (lo hi : Nat) : Nat := Id.run do
  let mut t := 0
  for j in [lo:hi] do t := max t (T.conds.getD j (0, 0)).2
  return t

/-- `(domConds …).all (condF env)` for the conditions `lo … hi-1` of the tape, on its registers `R`. -/
def condsOKR (T : AT) (R : Array Interval64) (lo hi : Nat) : Bool := Id.run do
  for j in [lo:hi] do
    match T.conds[j]? with
    | some (k, r) =>
      let X := bitsOf (R.getD r zeroI)
      let ok := if k == 0 then posK X else if k == 1 then nzK X else false
      if !ok then return false
    | none => return false
  return true

/-! ### Leaf rules (as `cenOKF`, `encF`, `q2F`, `monoOK`, over tape registers) -/

/-- `cenOKF` with its side-condition test `cok = (domConds e).all (condF env)` given. -/
def cenOKP (cok : Bool) (env : Array Interval64) (i m : Nat) : Bool :=
  Nat.blt i env.size && cok && finK m &&
    !isNaN (env.getD i (toIC zeroK)).lo.toBits.toNat &&
    !isNaN (env.getD i (toIC zeroK)).hi.toBits.toNat &&
    le (env.getD i (toIC zeroK)).lo.toBits.toNat m && le m (env.getD i (toIC zeroK)).hi.toBits.toNat

/-- `evalFE env (compile e)` (the natural enclosure). -/
def natVal [ExtTbl] (T : AT) (env : Array Interval64) : Interval64 :=
  let top := T.outs.getD 0 0
  (evalTo T env top).getD top zeroI

/-- `encF e k env` (nested centred form). -/
def encP [ExtTbl] (T : AT) : CenF → Array Interval64 → Interval64
  | .nat, env => natVal T env
  | .cen i m k, env =>
    let top := max (max (T.outs.getD 0 0) (T.outs.getD (1 + i) 0)) (condTop T 0 T.ne)
    let R := evalTo T env top
    if cenOKP (condsOKR T R 0 T.ne) env i m then
      encP T k (env.set! i ⟨toFlC m, toFlC m⟩) +
        regAt T R (1 + i) * (env.getD i (toIC zeroK) - ⟨toFlC m, toFlC m⟩)
    else regAt T R 0

/-- `Nat.ble 2 a.ord && q2F a.e a.upper a.g env` (second-order leaf). -/
def q2P [ExtTbl] (a : GAtom) (T : AT) (env : Array Interval64) : Bool :=
  Nat.ble 2 a.ord &&
  (let n := env.size
   let top := max (T.outs.foldl max 0) (condTop T 0 T.conds.size)
   let R := evalTo T env top
   let envL := env.toList
   let ms := envL.map centreBits
   condsOKR T R 0 T.conds.size &&
   (List.range n).all (fun k => cenOKP true env k (ms.getD k 0)) &&
   (let Pl : List Interval64 := ms.map fun m => ⟨toFlC m, toFlC m⟩
    let Hl := (List.range (n * n)).map fun t => regAt T R (1 + n + t)
    let Rk := (List.range n).map fun k => evalFE Hl (compile (rowA n k a.upper))
    let fl := Rk.map fun r => posK (bitsOf r)
    let topP := (List.range (n + 1)).foldl (fun t k => max t (T.outs.getD k 0)) 0
    let RP := evalTo T Pl.toArray topP
    let B := regAt T RP 0 :: ((List.range n).map (fun k => regAt T RP (1 + k)) ++ (Pl ++ (envL ++ Rk)))
    a.g (bitsOf (evalFE B (compile (bE n a.upper fl))))))

/-- `monoOK a.e a.upper inc i env`. -/
def monoP [ExtTbl] (a : GAtom) (T : AT) (inc : Bool) (i : Nat) (env : Array Interval64) : Bool :=
  Nat.blt i env.size &&
  (let top := max (T.outs.getD (1 + i) 0) (condTop T 0 T.ne)
   let R := evalTo T env top
   condsOKR T R 0 T.ne &&
   (if inc then gGe zeroHi (bitsOf (regAt T R (1 + i))) else gLe zeroLo (bitsOf (regAt T R (1 + i))))) &&
  finK ((if inc == a.upper then (env.getD i (toIC zeroK)).hi else (env.getD i (toIC zeroK)).lo).toBits.toNat)

/-- `compOK a k env` (0 natural, 1 centred, 2 second order). -/
def compOKP [ExtTbl] (a : GAtom) (T : AT) (k : Nat) (env : Array Interval64) : Bool :=
  if k == 0 then a.g (bitsOf (natVal T env))
  else if k == 1 then Nat.ble 1 a.ord && a.g (bitsOf (encP T (cenOf env.toList) env))
  else q2P a T env

def guardP [ExtTbl] (a : GAtom) (T : AT) (env : Array Interval64) : Bool :=
  compOKP a T 0 env || compOKP a T 1 env || compOKP a T 2 env

/-! ### Context -/

structure Ctx where
  ats : Array AT
  /-- `P.toX.as` -/
  sl : Array GAtom
  /-- tape of component 0 of each slot (`j` for a single atom, `nslots + first` for a conjunction) -/
  firstIdx : Array Nat
  ws : Array SrW

def mkCtx (P : WProb) (cs : Array ByteArray) (ks : Array FloatArray) (os ds : Array ByteArray)
    (mt : ByteArray) : Ctx := Id.run do
  let ats := (Array.range cs.size).map fun j =>
    AT.ofData cs[j]! ks[j]! os[j]! ds[j]! (u32at mt (5 * j + 3)).toNat
  let ns := P.xas.length
  let mut idx : Array Nat := #[]
  let mut first := 0
  let mut j := 0
  for xa in P.xas do
    match xa with
    | .one _ => idx := idx.push j
    | .conj c => idx := idx.push (ns + first); first := first + c.length
    j := j + 1
  return { ats := ats, sl := (P.xas.map XAtom.slot).toArray, firstIdx := idx, ws := P.weights.toArray }

/-! ### Conjunctive and weighted leaves -/

def conjP [ExtTbl] (P : WProb) (C : Ctx) (j k : Nat) (env : Array Interval64) : Bool :=
  match P.xas[j]? with
  | some (.conj cs) => (List.range cs.length).all fun i =>
      compOKP (cs.getD i default) (C.ats.getD (C.firstIdx.getD j 0 + i) default) k env
  | _ => false

def autoP [ExtTbl] (P : WProb) (Ts : List XTab) (C : Ctx) (env : Array Interval64) : Bool :=
  (List.range P.xas.length).any (fun j => match P.xas[j]? with
    | some (.conj cs) => (List.range cs.length).all fun i =>
        compOKP (cs.getD i default) (C.ats.getD (C.firstIdx.getD j 0 + i) default) 0 env
    | _ => match C.sl[j]? with
      | some a => a.g (bitsOf (natVal (C.ats.getD j default) env))
      | none => false) ||
    (List.range P.tabs.length).any (fun t => tabOK P.toX Ts t env.toList)

def wSlackP [ExtTbl] (o : Bool) (a : GAtom) (T : AT) (env : Array Interval64) : Bool :=
  Nat.ble (if o then 2 else 1) a.ord &&
  (let R := evalTo T env (condTop T 0 (if o then T.conds.size else T.ne))
   condsOKR T R 0 T.ne && (!o || condsOKR T R T.ne T.conds.size)) &&
  a.g ⟨a.cb, a.cb⟩ && cenOKF [cbPt a] (.rat 0) 0 a.cb

/-- `wFinEnv` on tapes: atom, signed weight, tape. -/
def wFinEnvP [ExtTbl] (o : Bool) (ws : List (GAtom × Rat × AT)) (env : Array Interval64) : List Interval64 :=
  let n := env.size
  let envL := env.toList
  let Pt : List Interval64 := (envL.map centreBits).map fun m => ⟨toFlC m, toFlC m⟩
  let Pta := Pt.toArray
  let sws := ws.map (·.2.1)
  let wsS : List (GAtom × Rat) := ws.map fun p => (p.1, p.2.1)
  let tops (T : AT) (lo hi : Nat) : Nat := (List.range' lo (hi - lo)).foldl (fun t k => max t (T.outs.getD k 0)) 0
  let RP := ws.map fun p => evalTo p.2.2 Pta (if o then tops p.2.2 0 (n + 1) else p.2.2.outs.getD 0 0)
  let RE := ws.map fun p =>
    evalTo p.2.2 env (if o then tops p.2.2 (1 + n) (1 + n + n * n) else tops p.2.2 1 (1 + n))
  let v0 := (ws.zip RP).map fun (p, R) => regAt p.2.2 R 0
  let V := evalFE (v0 ++ ws.map (fun p => cbPt p.1)) (compile (wValE wsS))
  let sumC := compile (wSumE sws)
  let G := (List.range n).map fun k =>
    evalFE ((ws.zip (if o then RP else RE)).map fun (p, R) => regAt p.2.2 R (1 + k)) sumC
  let H := if o then (List.range (n * n)).map (fun t =>
      evalFE ((ws.zip RE).map fun (p, R) => regAt p.2.2 R (1 + n + t)) sumC)
    else []
  V :: (G ++ (envL ++ (Pt ++ H)))

def wCoreP [ExtTbl] (o : Bool) (ws : List (GAtom × Rat × AT)) (env : Array Interval64) : Bool :=
  let envL := env.toList
  ws.all (fun p => wSlackP o p.1 p.2.2 env) &&
  (List.range env.size).all (fun k => cenOKF envL (.rat 0) k ((envL.map centreBits).getD k 0)) &&
  zeroAtom.g (bitsOf (evalFE (wFinEnvP o ws env) (compile (wFinE o env.size))))

def wleafP [ExtTbl] (P : WProb) (C : Ctx) (o : Bool) (ts : List WTerm) (env : Array Interval64) : Bool :=
  match termParts P ts with
  | none => false
  | some ps =>
    let base (t : WTerm) : Nat := C.firstIdx.getD t.j 0
    let aidx := ts.map fun t => base t + t.s
    let gidx := ts.map fun t =>
      ((List.range (match P.xas[t.j]? with | some xa => xa.comps.length | none => 0)).filter (· != t.s)).map (base t + ·)
    !ps.isEmpty &&
    (ps.zip gidx).all (fun (q, gi) => (q.2.1.zip gi).all fun (g, ix) => guardP g (C.ats.getD ix default) env) &&
    wCoreP o ((ps.zip aidx).map fun (q, ix) => (q.1, q.2.2, C.ats.getD ix default)) env

/-! ### The walk (decoding and checking in one pass) -/

/-- A split of variable `i` at `q` (the node `.split i q.toBits.toNat L R` of `checkW`): the point must not be NaN;
then the left and the right subtree (decoded one after the other from `pos`). -/
@[inline] def splitStep (i : Nat) (q : Float) (env : Array Interval64) (pos : Nat)
    (k : Array Interval64 → Nat → Bool × Nat) : Bool × Nat :=
  let mb := q.toBits.toNat
  if isNaN mb || !Nat.blt mb (2 ^ 64) then (false, pos) else
  let X := env.getD i zeroI
  let (ok1, p1) := k (env.set! i ⟨X.lo, q⟩) pos
  if !ok1 then (false, p1) else
  k (env.set! i ⟨q, X.hi⟩) p1

/-- Inside a monotonicity node on atom `j` (`decWV` with `checkV … (some j)`). -/
partial def walkWV [ExtTbl] (P : WProb) (Ts : List XTab) (C : Ctx) (s : ByteArray) (a : GAtom) (T : AT)
    (l : Nat) (env : Array Interval64) (pos : Nat) : Bool × Nat :=
  if bitAtC s pos then
    let i := splitVarX P.sr C.ws P.ds l env
    let X := env.getD i zeroI
    let m := midF X.lo X.hi
    splitStep i m env (pos + 1) fun env' p => walkWV P Ts C s a T (l + 1) env' p
  else
    let b1 := bitAtC s (pos + 1)
    let b2 := bitAtC s (pos + 2)
    if !b1 then (a.g (bitsOf (encP T (if b2 then cenOf env.toList else .nat) env)), pos + 3)
    else if !b2 then (q2P a T env, pos + 3)
    else if bitAtC s (pos + 3) then
      if bitAtC s (pos + 4) && bitAtC s (pos + 5) then
        match readCutW P Ts s env (pos + 6) with
        | (some (i, q), p) => splitStep i q env p fun env' p' => walkWV P Ts C s a T (l + 1) env' p'
        | (none, p) => (false, p)
      else (false, pos + 4)
    else
      let p := pos + 4
      let i := readBits s p (wOf P.ds)
      let inc := bitAtC s (p + wOf P.ds)
      let p := p + wOf P.ds + 1
      if i < P.ds then
        let X := env.getD i zeroI
        let pt := if inc == a.upper then X.hi else X.lo
        if monoP a T inc i env then walkWV P Ts C s a T l (env.set! i ⟨pt, pt⟩) p else (false, p)
      else (false, p)

/-- `checkW P Ts (decodeW …)` in one walk: the verdict and the position after the subtree. -/
partial def walkW [ExtTbl] (P : WProb) (Ts : List XTab) (C : Ctx) (s : ByteArray) (l : Nat)
    (env : Array Interval64) (pos : Nat) : Bool × Nat :=
  let wk := wOf P.xas.length
  if bitAtC s pos then
    let i := splitVarX P.sr C.ws P.ds l env
    let X := env.getD i zeroI
    let m := midF X.lo X.hi
    splitStep i m env (pos + 1) fun env' p => walkW P Ts C s (l + 1) env' p
  else
    let b1 := bitAtC s (pos + 1)
    let b2 := bitAtC s (pos + 2)
    if P.auto && b1 && !b2 then (autoP P Ts C env, pos + 3)
    else if !b1 || !b2 then
      let j := readBits s (pos + 3) wk
      let p := pos + 3 + wk
      match P.xas[j]? with
      | some (.conj _) => (conjP P C j (if !b1 then (if b2 then 1 else 0) else 2) env, p)
      | _ =>
        match C.sl[j]? with
        | some a =>
          if !b1 then (a.g (bitsOf (encP (C.ats.getD j default) (if b2 then cenOf env.toList else .nat) env)), p)
          else (q2P a (C.ats.getD j default) env, p)
        | none => (false, p)
    else if !bitAtC s (pos + 3) then
      let j := readBits s (pos + 4) wk
      let p := pos + 4 + wk
      let i := readBits s p (wOf P.ds)
      let inc := bitAtC s (p + wOf P.ds)
      let p := p + wOf P.ds + 1
      match P.xas[j]? with
      | some (.one a) =>
        if i < P.ds then
          let X := env.getD i zeroI
          let pt := if inc == a.upper then X.hi else X.lo
          let T := C.ats.getD j default
          if monoP a T inc i env then walkWV P Ts C s a T l (env.set! i ⟨pt, pt⟩) p else (false, p)
        else (false, p)
      | _ => (false, p)
    else if !bitAtC s (pos + 4) then
      let wt := wOf P.tabs.length
      let t := readBits s (pos + 5) wt
      if t + 1 == 2 ^ wt && P.tabs.length < 2 ^ wt then
        (fineOK P.toX Ts (readBits s (pos + 5 + wt) wt) env.toList, pos + 5 + 2 * wt)
      else (tabOK P.toX Ts t env.toList, pos + 5 + wt)
    else if !bitAtC s (pos + 5) then
      if P.wleaf && bitAtC s (pos + 6) then
        let o := bitAtC s (pos + 7)
        let M := readBits s (pos + 8) 5 + 1
        match readTerms P s M (pos + 13) [] with
        | (some ts, p) => (wleafP P C o ts env, p)
        | (none, p) => (false, p)
      else
        let q := if P.wleaf then pos + 7 else pos + 6
        let wf := wOf P.fams.length
        let f := readBits s q wf
        let K := match P.fams[f]? with | some F => F.rows.size | none => 0
        (famOK P.toX f (readBits s (q + wf) (wOf K)) env.toList, q + wf + wOf K)
    else
      match readCutW P Ts s env (pos + 6) with
      | (some (i, q), p) => splitStep i q env p fun env' p' => walkW P Ts C s (l + 1) env' p'
      | (none, p) => (false, p)

/-! ### The checker -/

/-- **The pure-Lean extended format-5 checker** (prototype): same signature as `checkGridWT`. Runs the
tapes of `D` in Lean; the specification `checkGridW` when the data do not fit. -/
def checkGridWPure [ExtTbl] {P : WProb} {Ts : List XTab} (D : WData P Ts) (l0 : Nat) (hex : String)
    (env : List Interval64) : Bool :=
  if D.ok && P.valid && env.length == P.d then
    match D.tp with
    | some (((cs, ks, os, ds, mt), _), _) =>
      if cs.size == P.cAtoms.length && ks.size == cs.size && os.size == cs.size && ds.size == cs.size then
        (walkW P Ts (mkCtx P cs ks os ds mt) hex.toUTF8 l0 env.toArray 0).1
      else checkGridW P Ts l0 hex env
    | none => checkGridW P Ts l0 hex env
  else false

/-! ### The theorem (UNPROVED) -/

/-- **UNPROVED (prototype).** The pure checker computes the specification. This is the only `sorry` of the module.
Proof plan: docs/PURE_LEAN.md, "Prototype: a pure-Lean checker for the W grid format". -/
theorem checkGridWPure_eq [ExtTbl] {P : WProb} {Ts : List XTab} (D : WData P Ts) (l0 : Nat) (hex : String)
    (env : List Interval64) : checkGridWPure D l0 hex env = checkGridW P Ts l0 hex env := by
  sorry -- UNPROVED: see the proof plan

/-- Soundness of the pure checker w.r.t. the specification (from the equality above). -/
theorem checkGridWPure_sound [ExtTbl] {P : WProb} {Ts : List XTab} (D : WData P Ts) (l0 : Nat) (hex : String)
    (env : List Interval64) (h : checkGridWPure D l0 hex env = true) : checkGridW P Ts l0 hex env = true := by
  rw [← checkGridWPure_eq D l0 hex env]; exact h

end RealFP.Grid.WPure
