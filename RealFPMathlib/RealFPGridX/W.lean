import RealFPGridX.X
import RealFPGridX.WTape

/-! # Format 5, opt-in extensions: conjunctive atoms, the weighted-combination leaf,
the explicit-point cut, parameters

Spec: math's WEIGHTED_LEAF_SPEC.md (sha256 dd1de913…aded), decisions in docs/wleaf.md. This is a
**separate checker** next to `checkX` (`RealFPGridX/X.lean`, unchanged): a problem is a `WProb`,
the tree is decoded by `decodeW` and checked by `checkW`; `checkGridW` (spec) and `checkGridWT`
(C implementation `rfg_check_w`, `c/grid_w.c`) are equal by `rfl`. Without the new features
(`WProb.ofX P`: no `conj`, `wleaf`, `xcut`, `ds = d`) the bit grammar and every leaf rule are those
of format 5 (tested against `checkGridX` on the format-5 test trees; `WHolds (WProb.ofX P) ↔ XHolds P`).

* `XAtom`: a plain atom is `.one a` (format 5 as before) or `.conj cs` (2 ≤ |cs| ≤ 16, text
  `conj r` + r ordinary blocks): holds iff every component holds. Leaves `000/001/010 [j]` on a
  conjunctive atom: every component passes by the natural / centred (needs ord ≥ 1) / second-order
  (ord ≥ 2) leaf (`conjOK`). A monotonicity node on a conjunctive atom is bad.
* `wleaf 1`: the fam prefix gets one more bit: `011110 0 f r` fam leaf, `011110 1 o M' term…`
  weighted leaf (`wleafOK`), term = `j s e m` (`wOf k`, `wOf r_j`, 6, 16 bits), weight m·2^-e.
* `xcut 1`: cut `s = 3` gets one more bit: `0 [t i j]` table point, `1 p` explicit point (64 bits).
* parameters: `ds < d` (text line `split ds`): only variables `< ds` are split (also cut and
  monotonicity variables, `wOf ds` bits); the others keep their whole interval. -/

open Interval64 Interval64.KF

namespace RealFP.Grid

/-- A plain atom of an extended format-5 problem. -/
inductive XAtom where
  | one (a : GAtom)
  | conj (cs : List GAtom)
  deriving Inhabited

/-- The components (`[a]` for a single atom). -/
def XAtom.comps : XAtom → List GAtom
  | .one a => [a]
  | .conj cs => cs

/-- The placeholder of a conjunctive slot in the format-4 atom list `WProb.toX.as`: it never holds
(`0 ≤ -1`), and the decoder never gives it a leaf. -/
def slotDummy : GAtom := { e := .rat 0, upper := true, c := -1, ord := 0 }

def XAtom.slot : XAtom → GAtom
  | .one a => a
  | .conj _ => slotDummy

/-- An extended format-5 problem (the box is given separately). -/
structure WProb where
  /-- variables of the box -/
  d : Nat
  /-- split variables (the first `ds`); `ds < d`: the rest are parameters (never split) -/
  ds : Nat := d
  sr : Nat := 0
  weights : List SrW := []
  xas : List XAtom := []
  tabs : List TabAtom := []
  fams : List FamAtoms := []
  auto : Bool := false
  /-- weighted-combination leaf flag (text line `wleaf 1`) -/
  wleaf : Bool := false
  /-- explicit-point cut flag (text line `xcut 1`) -/
  xcut : Bool := false

/-- The format-5 view used for the shared parts (tab, fine, fam leaves, cut fields): its `d` is
the number of split variables `ds`. -/
def WProb.toX (P : WProb) : XProb :=
  { d := P.ds, sr := P.sr, weights := P.weights, as := P.xas.map XAtom.slot, tabs := P.tabs,
    fams := P.fams, auto := P.auto }

/-- A format-5 problem as an extended one (no new feature). -/
def WProb.ofX (P : XProb) : WProb :=
  { d := P.d, ds := P.d, sr := P.sr, weights := P.weights, xas := P.as.map .one, tabs := P.tabs,
    fams := P.fams, auto := P.auto }

/-- Validity: the auto flag needs every component of ord < 2 (as `XProb.autoValid`),
`0 < ds ≤ d`, and every conjunctive atom has 2 … 16 components. -/
def WProb.valid (P : WProb) : Bool :=
  (!P.auto || P.xas.all (fun xa => xa.comps.all (·.ord < 2))) && 0 < P.ds && P.ds ≤ P.d &&
    P.xas.all (fun xa => match xa with
      | .one _ => true
      | .conj cs => 2 ≤ cs.length && cs.length ≤ 16)

/-- One weighted term: atom `j`, slack component `s`, weight `m · 2^-e`. -/
structure WTerm where
  j : Nat
  s : Nat
  e : Nat
  m : Nat
  deriving Inhabited, Repr

def WTerm.w (t : WTerm) : Rat := (t.m : Rat) / ((2 ^ t.e : Nat) : Rat)

/-- Extended format-5 tree. -/
inductive WCert where
  /-- a format-4 node on a single atom (`act = none`), as `XCert.plain` -/
  | plain (v : VCert)
  | split (i m : Nat) (l r : WCert)
  | tab (t : Nat)
  | fine (t : Nat)
  | fam (f r : Nat)
  | auto
  /-- leaf on conjunctive atom `j`: method `k` = 0 natural, 1 centred, 2 second order -/
  | conj (j k : Nat)
  /-- weighted-combination leaf: `o` = false centred (ord 1), true second order (ord 2) -/
  | wl (o : Bool) (ts : List WTerm)
  | bad
  deriving Inhabited

/-! ### Leaf rules -/

/-- One atom by one leaf method (`k` = 0 natural, 1 centred (needs ord ≥ 1), 2 second order),
as the format-4 leaf of the one-atom list `[a]`. -/
def compOK [ExtTbl] (a : GAtom) (k : Nat) (env : List Interval64) : Bool :=
  if k == 0 then checkV [a] none (.leaf 0 .nat) env
  else if k == 1 then Nat.ble 1 a.ord && checkV [a] none (.leaf 0 (cenOf env)) env
  else checkV [a] none (.q2 0) env

/-- Leaf `k` on conjunctive atom `j`: every component passes by method `k`. -/
def conjOK [ExtTbl] (P : WProb) (j k : Nat) (env : List Interval64) : Bool :=
  match P.xas[j]? with
  | some (.conj cs) => cs.all fun c => compOK c k env
  | _ => false

/-- A guard: natural, else centred (ord ≥ 1), else second order (ord ≥ 2). -/
def guardOK [ExtTbl] (a : GAtom) (env : List Interval64) : Bool :=
  compOK a 0 env || compOK a 1 env || compOK a 2 env

/-- The auto leaf: per plain atom in order, a single atom by its natural leaf, a conjunctive one
when every component passes naturally; then the tab atoms. -/
def autoOKW [ExtTbl] (P : WProb) (Ts : List XTab) (env : List Interval64) : Bool :=
  (List.range P.xas.length).any (fun j => match P.xas[j]? with
    | some (.conj cs) => cs.all fun c => compOK c 0 env
    | _ => checkV P.toX.as none (.leaf j .nat) env) ||
    (List.range P.tabs.length).any (fun t => tabOK P.toX Ts t env)

/-! ### The weighted-combination leaf (docs/wleaf.md)

Terms `(a_m, w_m)` with `w_m = σ_m · weight` (σ = +1 for `le`, −1 for `ge`). With `p` the centre
(`centreBits`), `P` the point box, `X` the box, `δ_k = X_k − P_k`:
* `V = Σ_m w_m (E_m(P) − C_m)`, `C_m` = the point interval of the goal's binary64 pattern `cb`
  (`cbPt`; the slack needs `cb` finite),
* `G_k = Σ_m w_m ∂_k E_m(Y)`, `Y = X` (o = 0) or `P` (o = 1),
* `H_kl = Σ_m w_m ∂_k∂_l E_m(X)` (`hessQ`, o = 1),
* `U = V + Σ_k G_k δ_k` (o = 0), `U = (V + Σ_k G_k δ_k) + ½ Σ_k Σ_l T_kl`, `T_kk = H_kk δ_k²`
  (`pown`), `T_kl = (H_kl δ_k) δ_l` (o = 1);
every sum is `sumQ` (right-nested, from `ofRat 0`), every operation `evalFE` of the expressions
below. Pass iff `gLe` of 0 (`U.hi ≤ 0`, no NaN). -/

/-- `Σ_m sw_m · var m`. -/
def wSumE (sws : List Rat) : IExpr :=
  sumQ ((List.range sws.length).map fun m => .mul (.rat (sws.getD m 0)) (.var m))

/-- `Σ_m w_m · (var m − var (M + m))` (`M` terms: the values, then the goal points). -/
def wValE (ws : List (GAtom × Rat)) : IExpr :=
  sumQ ((List.range ws.length).map fun m =>
    .mul (.rat (ws.getD m default).2) (.sub (.var m) (.var (ws.length + m))))

/-- The goal constant of a slack as a point interval: its binary64 pattern `cb` (as in the problem
text's `goal` line). -/
def cbPt (a : GAtom) : Interval64 := ⟨toFlC a.cb, toFlC a.cb⟩

/-- `δ_k` in the final environment `V :: (G ++ (X ++ (P ++ H)))`. -/
def wDel (n k : Nat) : IExpr := .sub (.var (1 + n + k)) (.var (1 + 2 * n + k))

def wQuadT (n k l : Nat) : IExpr :=
  if k = l then .mul (.var (1 + 3 * n + k * n + l)) (.pow (wDel n k) 2)
  else .mul (.mul (.var (1 + 3 * n + k * n + l)) (wDel n k)) (wDel n l)

def wLinE (n : Nat) : IExpr := sumQ ((List.range n).map fun k => .mul (.var (1 + k)) (wDel n k))

def wQuadE (n : Nat) : IExpr :=
  sumQ ((List.range n).map fun k => sumQ ((List.range n).map fun l => wQuadT n k l))

def wFinE (o : Bool) (n : Nat) : IExpr :=
  if o then .add (.add (.var 0) (wLinE n)) (.mul (.rat (1 / 2)) (wQuadE n))
  else .add (.var 0) (wLinE n)

/-- The pass test `U ≤ 0` as an atom's goal test. -/
def zeroAtom : GAtom := { e := .rat 0, upper := true, c := 0, ord := 0 }

/-- A slack: ord ≥ 1 (o = 0) or ≥ 2 (o = 1); `domConds e` on the box, with o = 1 also
`domConds (∂_k e)`; its goal pattern `cb` is finite (`a.g` passes on the point `cb`, and `cenOKF`
on the one-point box: i.e. `cb` is neither NaN nor infinite). -/
def wSlackOK [ExtTbl] (o : Bool) (a : GAtom) (env : List Interval64) : Bool :=
  Nat.ble (if o then 2 else 1) a.ord && (domConds a.e).all (condF env) &&
    (!o || (List.range env.length).all fun k => (domConds (a.e.deriv k)).all (condF env)) &&
    a.g ⟨a.cb, a.cb⟩ && cenOKF [cbPt a] (.rat 0) 0 a.cb

/-- The final environment of the weighted leaf. -/
def wFinEnv [ExtTbl] (o : Bool) (ws : List (GAtom × Rat)) (env : List Interval64) : List Interval64 :=
  let n := env.length
  let Pt : List Interval64 := (env.map centreBits).map fun m => ⟨toFlC m, toFlC m⟩
  let sws := ws.map (·.2)
  let V := evalFE (ws.map (fun p => evalFE Pt (compile p.1.e)) ++ ws.map (fun p => cbPt p.1))
    (compile (wValE ws))
  let G := (List.range n).map fun k =>
    evalFE (ws.map fun p => evalFE (if o then Pt else env) (compile (p.1.e.deriv k))) (compile (wSumE sws))
  let H := if o then (List.range (n * n)).map (fun t =>
      evalFE (ws.map fun p => evalFE env (compile (hessQ p.1.e (t / n) (t % n)))) (compile (wSumE sws)))
    else []
  V :: (G ++ (env ++ (Pt ++ H)))

/-- The combined enclosure test of the weighted leaf on the terms `ws` (atom, signed weight). -/
def wCore [ExtTbl] (o : Bool) (ws : List (GAtom × Rat)) (env : List Interval64) : Bool :=
  ws.all (fun p => wSlackOK o p.1 env) &&
  (List.range env.length).all (fun k => cenOKF env (.rat 0) k ((env.map centreBits).getD k 0)) &&
  zeroAtom.g (bitsOf (evalFE (wFinEnv o ws env) (compile (wFinE o env.length))))

/-- A term's slack, guards and signed weight (`none`: bad term). -/
def termPart (P : WProb) (t : WTerm) : Option (GAtom × List GAtom × Rat) :=
  if t.m = 0 then none else
  match P.xas[t.j]? with
  | none => none
  | some xa =>
    match xa.comps[t.s]? with
    | none => none
    | some a => some (a, xa.comps.eraseIdx t.s, if a.upper then t.w else -t.w)

def termParts (P : WProb) : List WTerm → Option (List (GAtom × List GAtom × Rat))
  | [] => some []
  | t :: ts =>
    match termPart P t, termParts P ts with
    | some q, some r => some (q :: r)
    | _, _ => none

/-- **The weighted-combination leaf**: valid terms (at least one), every guard passes, and the
combined enclosure (`wCore`) is `≤ 0`. -/
def wleafOK [ExtTbl] (P : WProb) (o : Bool) (ts : List WTerm) (env : List Interval64) : Bool :=
  match termParts P ts with
  | none => false
  | some ps =>
    !ps.isEmpty && ps.all (fun q => q.2.1.all fun g => guardOK g env) &&
      wCore o (ps.map fun q => (q.1, q.2.2)) env

/-- The extended format-5 checker (specification). -/
def checkW [ExtTbl] (P : WProb) (Ts : List XTab) : WCert → List Interval64 → Bool
  | .plain v, env => checkV P.toX.as none v env
  | .split i m l r, env =>
    !isNaN m && Nat.blt m (2 ^ 64) &&
      checkW P Ts l (env.set i ⟨(env.getD i (toIC zeroK)).lo, toFlC m⟩) &&
      checkW P Ts r (env.set i ⟨toFlC m, (env.getD i (toIC zeroK)).hi⟩)
  | .tab t, env => tabOK P.toX Ts t env
  | .fine t, env => fineOK P.toX Ts t env
  | .fam f r, env => famOK P.toX f r env
  | .auto, env => autoOKW P Ts env
  | .conj j k, env => conjOK P j k env
  | .wl o ts, env => wleafOK P o ts env
  | .bad, _ => false

/-! ### Decoding -/

/-- A cut (`readCut` with `ds` split variables); with `xcut`, `s = 3` is followed by one bit:
0 = table point `[t i j]`, 1 = explicit point (64 bits, a binary64 pattern, MSB first). -/
def readCutW (P : WProb) (Ts : List XTab) (s : ByteArray) (env : Array Interval64) (pos : Nat) :
    Option (Nat × Float) × Nat :=
  if !P.xcut then readCut P.toX Ts s env pos else
  let v := readBits s pos (wOf P.ds)
  let p := pos + wOf P.ds
  let sc := readBits s p 2
  let p := p + 2
  if v < P.ds then
    let X := env.getD v zeroI
    let m := midF X.lo X.hi
    if sc == 3 then
      if bitAtC s p then
        cutChk v X (Float.ofBits (readBits s (p + 1) 64).toUInt64) (p + 65)
      else
        let p := p + 1
        let t := readBits s p (wOf Ts.length)
        let p := p + wOf Ts.length
        match Ts[t]? with
        | none => (none, p)
        | some T =>
          let i := readBits s p (wOf T.hdr.ax0.n)
          let p := p + wOf T.hdr.ax0.n
          let j := readBits s p (wOf T.hdr.ax1.n)
          let p := p + wOf T.hdr.ax1.n
          if i < T.hdr.ax0.n && j < T.hdr.ax1.n then cutChk v X (tabEntry T.hdr T.L i j) p
          else (none, p)
    else cutChk v X (if sc == 0 then midF X.lo m else if sc == 1 then m else midF m X.hi) p
  else (none, p)

/-- Inside a monotonicity node (as `decXV`, with `ds` and `readCutW`). -/
partial def decWV (P : WProb) (Ts : List XTab) (ws : Array SrW) (s : ByteArray) (j : Nat) (up : Bool) (l : Nat)
    (env : Array Interval64) (pos : Nat) : VCert × Nat :=
  if bitAtC s pos then
    let i := splitVarX P.sr ws P.ds l env
    let X := env.getD i zeroI
    let m := midF X.lo X.hi
    let (L, p1) := decWV P Ts ws s j up (l + 1) (env.set! i ⟨X.lo, m⟩) (pos + 1)
    let (R, p2) := decWV P Ts ws s j up (l + 1) (env.set! i ⟨m, X.hi⟩) p1
    (.split i m.toBits.toNat L R, p2)
  else
    let b1 := bitAtC s (pos + 1)
    let b2 := bitAtC s (pos + 2)
    if !b1 then (.leaf j (if b2 then cenOf env.toList else .nat), pos + 3)
    else if !b2 then (.q2 j, pos + 3)
    else if bitAtC s (pos + 3) then
      if bitAtC s (pos + 4) && bitAtC s (pos + 5) then
        match readCutW P Ts s env (pos + 6) with
        | (some (i, q), p) =>
          let X := env.getD i zeroI
          let (L, p1) := decWV P Ts ws s j up (l + 1) (env.set! i ⟨X.lo, q⟩) p
          let (R, p2) := decWV P Ts ws s j up (l + 1) (env.set! i ⟨q, X.hi⟩) p1
          (.split i q.toBits.toNat L R, p2)
        | (none, p) => (.bad, p)
      else (.bad, pos + 4)
    else
      let p := pos + 4
      let i := readBits s p (wOf P.ds)
      let inc := bitAtC s (p + wOf P.ds)
      let p := p + wOf P.ds + 1
      if i < P.ds then
        let X := env.getD i zeroI
        let pt := if inc == up then X.hi else X.lo
        let (c, p') := decWV P Ts ws s j up l (env.set! i ⟨pt, pt⟩) p
        (.mono j i inc c, p')
      else (.bad, p)

/-- The terms of a weighted leaf (`none` = bad), and the position after them. -/
def readTerms (P : WProb) (s : ByteArray) : Nat → Nat → List WTerm → Option (List WTerm) × Nat
  | 0, pos, acc => (some acc.reverse, pos)
  | n + 1, pos, acc =>
    let j := readBits s pos (wOf P.xas.length)
    let p := pos + wOf P.xas.length
    match P.xas[j]? with
    | none => (none, p)
    | some xa =>
      let r := xa.comps.length
      let sl := readBits s p (wOf r)
      let p := p + wOf r
      let e := readBits s p 6
      let m := readBits s (p + 6) 16
      let p := p + 22
      if sl < r && 0 < m then readTerms P s n p ({ j := j, s := sl, e := e, m := m } :: acc)
      else (none, p)

/-- Extended format-5 preorder decoding (`act = none`). -/
partial def decW (P : WProb) (Ts : List XTab) (ws : Array SrW) (s : ByteArray) (l : Nat) (env : Array Interval64)
    (pos : Nat) : WCert × Nat :=
  let wk := wOf P.xas.length
  if bitAtC s pos then
    let i := splitVarX P.sr ws P.ds l env
    let X := env.getD i zeroI
    let m := midF X.lo X.hi
    let (L, p1) := decW P Ts ws s (l + 1) (env.set! i ⟨X.lo, m⟩) (pos + 1)
    let (R, p2) := decW P Ts ws s (l + 1) (env.set! i ⟨m, X.hi⟩) p1
    (.split i m.toBits.toNat L R, p2)
  else
    let b1 := bitAtC s (pos + 1)
    let b2 := bitAtC s (pos + 2)
    if P.auto && b1 && !b2 then (.auto, pos + 3)
    else if !b1 || !b2 then
      let j := readBits s (pos + 3) wk
      let p := pos + 3 + wk
      match P.xas[j]? with
      | some (.conj _) => (.conj j (if !b1 then (if b2 then 1 else 0) else 2), p)
      | _ =>
        if !b1 then (.plain (.leaf j (if b2 then cenOf env.toList else .nat)), p)
        else (.plain (.q2 j), p)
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
          let (c, p') := decWV P Ts ws s j a.upper l (env.set! i ⟨pt, pt⟩) p
          (.plain (.mono j i inc c), p')
        else (.bad, p)
      | _ => (.bad, p)
    else if !bitAtC s (pos + 4) then
      let wt := wOf P.tabs.length
      let t := readBits s (pos + 5) wt
      if t + 1 == 2 ^ wt && P.tabs.length < 2 ^ wt then
        (.fine (readBits s (pos + 5 + wt) wt), pos + 5 + 2 * wt)
      else (.tab t, pos + 5 + wt)
    else if !bitAtC s (pos + 5) then
      if P.wleaf && bitAtC s (pos + 6) then
        let o := bitAtC s (pos + 7)
        let M := readBits s (pos + 8) 5 + 1
        match readTerms P s M (pos + 13) [] with
        | (some ts, p) => (.wl o ts, p)
        | (none, p) => (.bad, p)
      else
        let q := if P.wleaf then pos + 7 else pos + 6
        let wf := wOf P.fams.length
        let f := readBits s q wf
        let K := match P.fams[f]? with | some F => F.rows.size | none => 0
        (.fam f (readBits s (q + wf) (wOf K)), q + wf + wOf K)
    else
      match readCutW P Ts s env (pos + 6) with
      | (some (i, q), p) =>
        let X := env.getD i zeroI
        let (L, p1) := decW P Ts ws s (l + 1) (env.set! i ⟨X.lo, q⟩) p
        let (R, p2) := decW P Ts ws s (l + 1) (env.set! i ⟨q, X.hi⟩) p1
        (.split i q.toBits.toNat L R, p2)
      | (none, p) => (.bad, p)

def decodeW (P : WProb) (Ts : List XTab) (l0 : Nat) (hex : String) (env : List Interval64) : WCert :=
  (decW P Ts P.weights.toArray hex.toUTF8 l0 env.toArray 0).1

/-- **Extended format-5 check** (specification). -/
def checkGridW [ExtTbl] (P : WProb) (Ts : List XTab) (l0 : Nat) (hex : String)
    (env : List Interval64) : Bool :=
  Ts.all XTab.ok && P.valid && env.length == P.d && checkW P Ts (decodeW P Ts l0 hex env) env

/-! ### Deduplicated side conditions (problems with `wleaf 1` only)

For a problem with the weighted leaf, the side conditions of an atom's tapes are listed once per distinct
subexpression: a per-expression visited set (by structural equality), in the order of `domConds`
(children left to right, then the node's own conditions). This is the order of math's producer
(`wexpr.py`, `domconds(e, out, seen)` with a fresh `seen` for f and for each ∂_k f). A node
`atan2`, `matan`, `ext` contributes `never` (once per distinct node; its arguments are not walked, as in `domConds`).
The listed conditions are a sub-list of `domConds e` with the same members, so the C checker's verdict
is unchanged; the specification (`checkW`) never reads these lists. Problems without `wleaf 1`
(in particular every format-5 problem, `WProb.ofX P`) keep `tapeVOf` and their text unchanged. -/

/-- State: the id of every subexpression already visited (key: operation and child ids), and the
conditions listed so far. -/
abbrev DCW := Std.HashMap String Nat × Array DCond

/-- Visit a node with key `key` after its children: list `cs` the first time. -/
def dcNode (key : String) (cs : List DCond) : StateM DCW Nat := do
  let (m, out) ← get
  match m[key]? with
  | some i => return i
  | none =>
    let i := m.size
    set (m.insert key i, out ++ cs.toArray)
    return i

/-- `domConds` with a visited set; returns the node's id. -/
def dcW : IExpr → StateM DCW Nat
  | .var i => dcNode s!"v{i}" []
  | .rat q => dcNode s!"q{q}" []
  | .pi => dcNode "p" []
  | .add a b => do let x ← dcW a; let y ← dcW b; dcNode s!"(+{x} {y})" []
  | .sub a b => do let x ← dcW a; let y ← dcW b; dcNode s!"(-{x} {y})" []
  | .mul a b => do let x ← dcW a; let y ← dcW b; dcNode s!"(*{x} {y})" []
  | .div a b => do let x ← dcW a; let y ← dcW b; dcNode s!"(/{x} {y})" [.nz b]
  | .neg a => do let x ← dcW a; dcNode s!"(n{x})" []
  | .inv a => do let x ← dcW a; dcNode s!"(i{x})" [.nz a]
  | .sqrt a => do let x ← dcW a; dcNode s!"(r{x})" [.pos a]
  | .abs a => do let x ← dcW a; dcNode s!"(a{x})" [.nz a]
  | .pow a n => do let x ← dcW a; dcNode s!"(^{x} {n})" []
  | .exp a => do let x ← dcW a; dcNode s!"(exp{x})" []
  | .log a => do let x ← dcW a; dcNode s!"(log{x})" [.pos a]
  | .sin a => do let x ← dcW a; dcNode s!"(sin{x})" []
  | .cos a => do let x ← dcW a; dcNode s!"(cos{x})" []
  | .atan a => do let x ← dcW a; dcNode s!"(atan{x})" []
  | e@(.atan2 _ _) => dcNode s!"!{reprStr e}" [.never]
  | .sinh a => do let x ← dcW a; dcNode s!"(sinh{x})" []
  | .cosh a => do let x ← dcW a; dcNode s!"(cosh{x})" []
  | .tanh a => do let x ← dcW a; dcNode s!"(tanh{x})" []
  | .log2 a => do let x ← dcW a; dcNode s!"(log2{x})" [.pos a]
  | .log10 a => do let x ← dcW a; dcNode s!"(log10{x})" [.pos a]
  | .tan a => do let x ← dcW a; dcNode s!"(tan{x})" [.nz (.cos a)]
  | .asin a => do let x ← dcW a; dcNode s!"(asin{x})" [.pos (.sub (.rat 1) (.pow a 2))]
  | .acos a => do let x ← dcW a; dcNode s!"(acos{x})" [.pos (.sub (.rat 1) (.pow a 2))]
  | e@(.matan _) => dcNode s!"!{reprStr e}" [.never]
  | e@(.ext _ _ _) | e@(.extN _ _ _) => dcNode s!"!{reprStr e}" [.never]

/-- The side conditions of `e`, each distinct subexpression's once (fresh visited set). -/
def domCondsW (e : IExpr) : List DCond := ((dcW e).run ({}, #[])).2.2.toList

/-- `tapeTOf` with `domCondsW`. -/
def tapeTW (e : IExpr) (d : Nat) :
    Option (Array UInt32 × Array Float × Array UInt32 × Array UInt32) :=
  let act : StateT TapeSt Option (Array UInt32 × Array UInt32) := do
    let (r0, _) ← tapeAux (compile e)
    let mut outs : Array UInt32 := #[r0.toUInt32]
    for i in [0:d] do
      let (r, _) ← tapeAux (compile (e.deriv i))
      outs := outs.push r.toUInt32
    let mut cs : Array UInt32 := #[]
    for c in domCondsW e do
      let (k, r) ← condTape c
      cs := cs.push k.toUInt32 |>.push r.toUInt32
    return (outs, cs)
  match act.run (#[], #[], {}) with
  | some ((outs, cs), (code, ks, _)) =>
    if 0 < code.size && code.size ≤ 3 * maxTapeLen then some (code, ks, outs, cs) else none
  | none => none

/-- `tapeQOf` with `domCondsW` (for `e` and for each `e.deriv k`, separately). -/
def tapeQW (e : IExpr) (d : Nat) :
    Option (Array UInt32 × Array Float × Array UInt32 × Array UInt32 × Nat) :=
  let act : StateT TapeSt Option (Array UInt32 × Array UInt32 × Nat) := do
    let (r0, _) ← tapeAux (compile e)
    let mut outs : Array UInt32 := #[r0.toUInt32]
    for i in [0:d] do
      let (r, _) ← tapeAux (compile (e.deriv i))
      outs := outs.push r.toUInt32
    for t in [0:d * d] do
      let (r, _) ← tapeAux (compile (hessQ e (t / d) (t % d)))
      outs := outs.push r.toUInt32
    let mut cs : Array UInt32 := #[]
    for c in domCondsW e do
      let (k, r) ← condTape c
      cs := cs.push k.toUInt32 |>.push r.toUInt32
    let ne := cs.size / 2
    for i in [0:d] do
      for c in domCondsW (e.deriv i) do
        let (k, r) ← condTape c
        cs := cs.push k.toUInt32 |>.push r.toUInt32
    return (outs, cs, ne)
  match act.run (#[], #[], {}) with
  | some ((outs, cs, ne), (code, ks, _)) =>
    if 0 < code.size && code.size ≤ 3 * maxTapeLen then some (code, ks, outs, cs, ne) else none
  | none => none

/-- Per-atom tape, reference version: as `tapeVOf` with `domCondsW` (tree walks; used by the tests). -/
def tapeVWRef (e : IExpr) (ord d : Nat) :
    Option (Array UInt32 × Array Float × Array UInt32 × Array UInt32 × Nat) :=
  if 2 ≤ ord then tapeQW e d
  else (tapeTW e d).map fun (code, ks, outs, cs) => (code, ks, outs, cs, cs.size / 2)

/-- Per-atom tape: `dd = true` (`wleaf 1`): `tapeVWRef` computed on the shared DAG (`WD.tapeQD`,
`WD.tapeTD`, RealFPGridX/WTape.lean; same output); else `tapeVOf`. -/
def tapeVW (dd : Bool) (e : IExpr) (ord d : Nat) :
    Option (Array UInt32 × Array Float × Array UInt32 × Array UInt32 × Nat) :=
  if dd then
    if 2 ≤ ord then WD.tapeQD e d
    else (WD.tapeTD e d).map fun (code, ks, outs, cs) => (code, ks, outs, cs, cs.size / 2)
  else tapeVOf e ord d

/-- `tapesV` with `tapeVW dd` (`dd = false`: `tapesV`). -/
def tapesVW (dd : Bool) (as : List GAtom) (d : Nat) : Option TapesVData :=
  if dd then
    as.foldlM (init := (#[], #[], #[], #[], ByteArray.empty)) fun (cs, ks, os, ds, mt) a =>
      (tapeVW true a.e a.ord d).bind fun (code, k, outs, conds, ne) =>
        if ne < 2 ^ 32 && a.ord < 2 ^ 32 then
          some (cs.push (u32Bytes code), ks.push ⟨k⟩, os.push (u32Bytes outs), ds.push (u32Bytes conds),
            mt |> (u32le · (if a.upper then 1 else 0)) |> (u32le · (a.cb % 2 ^ 32).toUInt32)
              |> (u32le · (a.cb / 2 ^ 32).toUInt32) |> (u32le · ne.toUInt32)
              |> (u32le · a.ord.toUInt32))
        else none
  else tapesV as d

/-- `atomBlockX` with `tapeVW dd` (`dd = false`: `atomBlockX`). -/
def atomBlockW (dd : Bool) (a : GAtom) (n : Nat) : Option String := do
  if !dd || a.ord == 0 then atomBlockX a n
  else
    let g := s!"goal {if a.upper then "le" else "ge"} {hex16 a.cb}\nord {a.ord}\n"
    let (code, ks, outs, cs, ne) ← tapeVW true a.e a.ord n
    let mut s := g ++ tapeBlock ks code ++ s!"outs {outs.size}\n" ++ outsLine outs
    s := s ++ s!"econds {ne}\nconds {cs.size / 2}\n"
    for i in [0:cs.size / 2] do
      s := s ++ s!"{cs[2 * i]!} {cs[2 * i + 1]!}\n"
    return s

/-! ### Data for the C checker (`c/grid_w.c`) -/

/-- All atoms for the C checker: the slots (`toX.as`), then the components of every conjunctive
atom in order. -/
def WProb.cAtoms (P : WProb) : List GAtom :=
  P.xas.map XAtom.slot ++ P.xas.flatMap fun xa => match xa with | .conj cs => cs | .one _ => []

/-- The extra metadata (u32): `ds, wleaf, xcut, nslots, natoms, zero cb (2)`; per slot
`(kind, first, r)` (kind 1: conjunctive, components at `nslots + first …`); per C atom its goal
pattern `cb` twice (the point `C_m`, as lo, hi: 2 + 2 u32). -/
def wMeta (P : WProb) : ByteArray := Id.run do
  let as := P.cAtoms
  let mut mt := u32s ByteArray.empty [P.ds, if P.wleaf then 1 else 0, if P.xcut then 1 else 0,
    P.xas.length, as.length, zeroAtom.cb % 2 ^ 32, zeroAtom.cb / 2 ^ 32]
  let mut first := 0
  for xa in P.xas do
    match xa with
    | .one _ => mt := u32s mt [0, 0, 1]
    | .conj cs => mt := u32s mt [1, first, cs.length]; first := first + cs.length
  for a in as do
    let b := a.cb
    mt := u32s mt [b % 2 ^ 32, b / 2 ^ 32 % 2 ^ 32, b % 2 ^ 32, b / 2 ^ 32 % 2 ^ 32]
  return mt

/-- Atoms the C checker of `WProb` takes (slots and components). -/
def wMaxAtoms : Nat := 1024

/-- The C data: `xData` of the format-5 view with all `d` variables and all C atoms, and `wMeta`;
`none` if it does not fit (then `checkGridWT` runs the specification). -/
def wData (P : WProb) (Ts : List XTab) : Option (XCData × ByteArray) := do
  guard (P.weights.all fun w => match w with | .sinmax g _ => g < P.ds | .c _ => true)
  if P.wleaf then
    -- the plain atoms' tapes with deduplicated side conditions; the rest of `xData` does not read `as`
    let (_, rest) ← xData { P.toX with d := P.d, as := [] } Ts
    let plain ← tapesVW true P.cAtoms P.d
    return ((plain, rest), wMeta P)
  else
    let x ← xData { P.toX with d := P.d, as := P.cAtoms } Ts
    return (x, wMeta P)

/-- The C runtime (`c/grid_w.c`). -/
@[extern "rfg_check_w"]
opaque checkTapeWExt (codes : @& Array ByteArray) (kss : @& Array FloatArray)
  (outss : @& Array ByteArray) (condss : @& Array ByteArray) (mt : @& ByteArray)
  (qk : @& FloatArray) (xcodes : @& Array ByteArray) (xks : @& Array FloatArray)
  (xmeta : @& ByteArray) (xf : @& FloatArray) (Ls : @& Array String) (wmeta : @& ByteArray) (l0 : UInt32)
  (hex : @& String) (box : @& FloatArray) (fns : @& Array (Interval64 → Interval64))
  (atan2 : @& (Interval64 → Interval64 → Interval64)) : Bool

/-- Prebuilt data for `checkGridWT` (as `XData`). -/
structure WData (P : WProb) (Ts : List XTab) where
  ok : Bool
  okEq : ok = Ts.all XTab.ok
  tp : Option (XCData × ByteArray)
  tpEq : tp = wData P Ts

def WData.build (P : WProb) (Ts : List XTab) : WData P Ts := ⟨_, rfl, _, rfl⟩

def checkGridWTImpl [ExtTbl] {P : WProb} {Ts : List XTab} (D : WData P Ts) (l0 : Nat) (hex : String)
    (env : List Interval64) : Bool :=
  if D.ok && P.valid && env.length == P.d then
    match D.tp with
    | some (((cs, ks, os, ds, mt), xc, xk, xm, xf, Ls), wm) =>
      if 0 < P.d && P.d ≤ gridMaxD && P.cAtoms.length ≤ wMaxAtoms && l0 < 2 ^ 20 && P.sr ≤ 2 then
        checkTapeWExt cs ks os ds mt q2Consts xc xk xm xf Ls wm l0.toUInt32 hex (boxFA env)
          Tape.unaryFns Tape.atan2Fn
      else checkGridW P Ts l0 hex env
    | none => checkGridW P Ts l0 hex env
  else false

/-- `checkGridW` with prebuilt data, run by the C checker. Equal to `checkGridW` by definition. -/
@[implemented_by checkGridWTImpl]
def checkGridWT [ExtTbl] {P : WProb} {Ts : List XTab} (_D : WData P Ts) (l0 : Nat) (hex : String)
    (env : List Interval64) : Bool :=
  checkGridW P Ts l0 hex env

theorem checkGridWT_eq [ExtTbl] {P : WProb} {Ts : List XTab} (D : WData P Ts) (l0 : Nat)
    (hex : String) (env : List Interval64) :
    checkGridWT D l0 hex env = checkGridW P Ts l0 hex env := rfl

/-! ### Problem text -/

/-- The `realfp-grid-problem 5` text of an extended problem: as `problemTextX`, plus the lines
`split ds` (after `d`, only if `ds < d`), `wleaf 1`, `xcut 1` (after `auto 1`, only with the flag),
and a conjunctive atom as `conj r` followed by its `r` ordinary blocks. `weights` lists the `ds`
split variables. -/
def problemTextW (P : WProb) (Ts : List XTab) (env : List Interval64) : Option String := do
  let mut s := s!"realfp-grid-problem 5\ndraft 1\nd {P.d}\n"
  if P.ds < P.d then s := s ++ s!"split {P.ds}\n"
  if P.auto then s := s ++ "auto 1\n"
  if P.wleaf then s := s ++ "wleaf 1\n"
  if P.xcut then s := s ++ "xcut 1\n"
  if P.sr == 1 then s := s ++ "splitrule widest\n"
  if P.sr == 2 then
    s := s ++ s!"splitrule weighted\nweights {P.ds}\n"
    for i in [0:P.ds] do
      match P.weights.getD i (.c 1) with
      | .c w => s := s ++ s!"c {hex16 w.toBits.toNat}\n"
      | .sinmax g w => s := s ++ s!"sinmax {g} {hex16 w.toBits.toNat}\n"
  for X in env do
    s := s ++ s!"box {hex16 X.lo.toBits.toNat} {hex16 X.hi.toBits.toNat}\n"
  s := s ++ s!"atoms {P.xas.length}\n"
  for xa in P.xas do
    match xa with
    | .one a => s := s ++ (← atomBlockW P.wleaf a P.d)
    | .conj cs =>
      s := s ++ s!"conj {cs.length}\n"
      for c in cs do
        s := s ++ (← atomBlockW P.wleaf c P.d)
  s := s ++ s!"tables {Ts.length}\n"
  for T in Ts do
    let h := T.hdr
    s := s ++ s!"table {T.sha} {h.ax0.n} {h.ax1.n} {h.num} {h.den} {hex16 h.ax0.hlo} {hex16 h.ax0.hhi} {hex16 h.ax1.hlo} {hex16 h.ax1.hhi} {hex16 h.zlo}\n"
    if let some Rf := T.ref then
      s := s ++ s!"refine {Rf.sha} {Rf.ax0.n} {Rf.ax1.n} {Rf.sub}\n"
  s := s ++ s!"tabatoms {P.tabs.length}\n"
  for ta in P.tabs do
    match ta.ax with
    | [(s0, y0, x0, g0), (s1, y1, x1, g1)] =>
      let (code, ks, outs) ← tapeMulti [ta.w, s0, y0, x0, s1, y1, x1]
      s := s ++ s!"tab {ta.tab}\n" ++ tapeBlock ks code ++ "outs 7\n" ++ outsLine outs
      s := s ++ s!"axes {if g0 then "arg" else "plain"} {if g1 then "arg" else "plain"}\n"
    | _ => none
  s := s ++ s!"fams {P.fams.length}\n"
  for F in P.fams do
    s := s ++ s!"fam {F.c} {F.rows.size} {F.as.length}\n"
    for a in F.as do
      s := s ++ (← atomBlockX { a with ord := 0 } (P.d + F.c))
    for r in F.rows do
      s := s ++ " ".intercalate (r.flatMap fun X => [hex16 X.lo, hex16 X.hi]) ++ "\n"
  return s ++ "end\n"

end RealFP.Grid
