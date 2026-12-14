import RealFPGridN6.Tab
import RealFPGridN6.Refine
import RealFPGridN6.Split

/-! # Format 5: problems with tab and fam atoms, the tree checker `checkX` (DRAFT)

N=6 minimal build, docs/N6-draft.md §2, §3. Mathlib-free; soundness in
`RealFPGridN6Sound/X.lean` (`checkX_sound`, `proveX`).

* `XProb`: plain atoms (`GAtom`, format 4 semantics), tab atoms (`TabAtom`), families
  (`FamAtoms`), the split rule (`sr`, `weights`).
* `XTab`: a pair table (header, L literal, the witness atoms `qs` it is certified for, sha256).
* `XCert`, `checkX` (specification): plain leaf / q2 / monotonicity nodes are format-4 nodes,
  checked by `checkV` (a monotonicity subtree is a format-4 `VCert`); split nodes as in format 4;
  `tab t`, `fam f r` leaves.
* `decodeX`: the format-5 bit grammar (§3.1), split variable `splitVarX`.
* `checkGridX` (spec) and `checkGridXT` (C implementation `rfg_check_x`, `c/grid_x.c`, through
  the prebuilt data `XData`), equal by `rfl`.
* `problemTextX`: the `realfp-grid-problem 5` text (§2).

DRAFT 3 (Roger's approval, Dec 12): cut nodes (E1, prop1 with lean's amendments) are decoder-only:
`011111 v s [t i j]` decodes to an ordinary `split v p` with the point `p` stored (`readCut`), so
`checkX` and its soundness are unchanged; they are allowed both at `act = none` and inside a
monotonicity subtree (then a format-4 `VCert.split`). The fam leaf is `011110 f r`. Range minima
(E5) are a C implementation detail of the tab-leaf scan; the specification only adds the table check
`XTab.noNaN` (no entry is NaN), which makes the range-minimum answer equal the scan.

Fine leaf (wip-n6-fine, FINE_SPEC.md, Roger's approval Dec 13): a table may carry a refinement
`XTab.ref` (`XRef`, `RealFPGridN6/Refine.lean`; problem line `refine <sha> n0 n1 sub` after its
`table` line). The leaf `01110 E t` with `E` = `wOf m` one bits, the tab-atom index that is unused
when `m < 2^wOf m` (`m` = number of tab atoms), decodes to `fine t`: the tab rule on the fine grid
(`fineOK`, `tabLeafCoreF (fineHdr …) (fineBits …)`). Before this change that code decoded to the
tab leaf of a nonexistent atom (always rejected), so every previously accepted tree is unchanged. -/

open Interval64 Interval64.KF

namespace RealFP.Grid

/-- A tab atom (§3.4): compared value `w`, and per axis `(s, Y, X, isArg)` (2 axes). -/
structure TabAtom where
  tab : Nat
  w : IExpr
  ax : List (IExpr × IExpr × IExpr × Bool)

/-- A family (§3.5): `c` row constants, rows of `c` enclosures (bits, `lo hi`), atoms over the
`d + c` variables (search variables first). -/
structure FamAtoms where
  c : Nat
  rows : Array (List KI)
  as : List GAtom

/-- A format-5 problem (the box is given separately). -/
structure XProb where
  d : Nat
  sr : Nat := 0
  weights : List SrW := []
  as : List GAtom := []
  tabs : List TabAtom := []
  fams : List FamAtoms := []
  /-- **[D4]** auto leaf flag (problem text line `auto 1`): the leaf code `010` at `act = none` is
  the auto leaf (plain atoms, then tab atoms, in problem order; the first that passes). -/
  auto : Bool := false

/-- A pair table as the checker gets it: header, L literal, the witness problem `qs` it is
certified for (`TabCert qs hdr L`, a hypothesis of `proveX`), and its file's sha256 (only copied
into the problem text). -/
structure XTab where
  qs : List GAtom
  hdr : TabHdr
  L : String
  sha : String := ""
  /-- an optional refinement (fine leaf); certified by `RefCert` (`RealFPGridN6Sound/Refine.lean`) -/
  ref : Option XRef := none

/-- Lower-case hex digit. -/
@[inline] def hexLower (c : Char) : Bool := ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

/-- Entries `k' < k` (row-major, `k' = i·n1 + j`) are not NaN (tail-recursive scan). -/
def XTab.noNaNBelow (T : XTab) : Nat → Bool
  | 0 => true
  | k + 1 => if (fb (hexAcc T.L (16 * k) 16 0 % 2 ^ 64)).isNaN then false else T.noNaNBelow k

/-- **[D3] (E5)** No table entry is NaN. -/
def XTab.noNaN (T : XTab) : Bool := T.noNaNBelow (T.hdr.ax0.n * T.hdr.ax1.n)

/-- A valid table: header (§4.1), an L literal of exactly `16·n0·n1` lower-case hex digits, and
**[D3]** no NaN entry. -/
def XTab.ok (T : XTab) : Bool :=
  T.hdr.ok && T.L.utf8ByteSize == 16 * (T.hdr.ax0.n * T.hdr.ax1.n) && T.L.all hexLower && T.noNaN

/-- Format-5 tree. -/
inductive XCert where
  /-- a plain leaf, second-order leaf or monotonicity node (a format-4 node, `act = none`) -/
  | plain (v : VCert)
  | split (i m : Nat) (l r : XCert)
  | tab (t : Nat)
  /-- fine leaf (tab atom `t` on its table's refinement) -/
  | fine (t : Nat)
  | fam (f r : Nat)
  /-- **[D4]** auto leaf: some plain atom (natural leaf) or some tab atom passes -/
  | auto
  | bad
  deriving Inhabited

/-- Tab leaf `t` on the box: the natural enclosures of the 7 expressions, then `tabLeafCore`. -/
def tabOK [ExtTbl] (P : XProb) (Ts : List XTab) (t : Nat) (env : List Interval64) : Bool :=
  match P.tabs[t]? with
  | none => false
  | some ta =>
    match Ts[ta.tab]? with
    | none => false
    | some T =>
      match ta.ax with
      | [(s0, y0, x0, g0), (s1, y1, x1, g1)] =>
        tabLeafCore T.hdr T.L (evalFE env (compile ta.w)) (evalFE env (compile s0))
          (evalFE env (compile y0)) (evalFE env (compile x0)) (evalFE env (compile s1))
          (evalFE env (compile y1)) (evalFE env (compile x1)) g0 g1
      | _ => false

/-- Fine leaf `t` on the box: as `tabOK`, on the refined grid of the atom's table (`false` if the
table has no refinement). -/
def fineOK [ExtTbl] (P : XProb) (Ts : List XTab) (t : Nat) (env : List Interval64) : Bool :=
  match P.tabs[t]? with
  | none => false
  | some ta =>
    match Ts[ta.tab]? with
    | none => false
    | some T =>
      match T.ref with
      | none => false
      | some Rf =>
        match ta.ax with
        | [(s0, y0, x0, g0), (s1, y1, x1, g1)] =>
          tabLeafCoreF (fineHdr T.hdr Rf) (fineBits T.hdr T.L Rf) (evalFE env (compile ta.w))
            (evalFE env (compile s0)) (evalFE env (compile y0)) (evalFE env (compile x0))
            (evalFE env (compile s1)) (evalFE env (compile y1)) (evalFE env (compile x1)) g0 g1
        | _ => false

/-- A row entry is a pair of binary64 bit patterns. -/
@[inline] def rowOK (X : KI) : Bool := Nat.blt X.lo (2 ^ 64) && Nat.blt X.hi (2 ^ 64)

/-- Fam leaf `(f, r)`: on `env ++ row r`, every atom of family `f` meets its goal by its natural
enclosure. -/
def famOK [ExtTbl] (P : XProb) (f r : Nat) (env : List Interval64) : Bool :=
  match P.fams[f]? with
  | none => false
  | some F =>
    match F.rows[r]? with
    | none => false
    | some row => row.all rowOK &&
        F.as.all fun a => a.g (bitsOf (evalFE (env ++ row.map toIC) (compile a.e)))

/-- **[D4]** The auto leaf: the plain atoms (natural leaf), then the tab atoms, in problem order;
passes iff one of them passes. -/
def autoOK [ExtTbl] (P : XProb) (Ts : List XTab) (env : List Interval64) : Bool :=
  (List.range P.as.length).any (fun j => checkV P.as none (.leaf j .nat) env) ||
    (List.range P.tabs.length).any (fun t => tabOK P Ts t env)

/-- **[D4]** A problem with the auto flag has no atom of `ord ≥ 2` (else the problem is invalid). -/
def XProb.autoValid (P : XProb) : Bool := !P.auto || P.as.all (·.ord < 2)

/-- The format-5 checker (specification). -/
def checkX [ExtTbl] (P : XProb) (Ts : List XTab) : XCert → List Interval64 → Bool
  | .plain v, env => checkV P.as none v env
  | .split i m l r, env =>
    !isNaN m && Nat.blt m (2 ^ 64) &&
      checkX P Ts l (env.set i ⟨(env.getD i (toIC zeroK)).lo, toFlC m⟩) &&
      checkX P Ts r (env.set i ⟨toFlC m, (env.getD i (toIC zeroK)).hi⟩)
  | .tab t, env => tabOK P Ts t env
  | .fine t, env => fineOK P Ts t env
  | .fam f r, env => famOK P f r env
  | .auto, env => autoOK P Ts env
  | .bad, _ => false

/-! ### Decoding (§3.1) -/

/-- A cut point (DRAFT 3, E1): accept `q` on `X` iff `lo < q < hi` (so `q` is not NaN). -/
@[inline] def cutChk (v : Nat) (X : Interval64) (q : Float) (p : Nat) : Option (Nat × Float) × Nat :=
  if X.lo < q && q < X.hi then (some (v, q), p) else (none, p)

/-- The fields of a cut node at `pos` (after its prefix): `v` (`wOf d` bits), `s` (2 bits), and for
`s = 3` the table `t` (`wOf T` bits, always written), `i` (`wOf n0`), `j` (`wOf n1`). The point:
`s = 0`: `midF lo (midF lo hi)`, `1`: `midF lo hi`, `2`: `midF (midF lo hi) hi`, `3`: `L_t[i][j]`.
Result: the variable and the point, or `none` (bad), and the position after the fields. -/
def readCut (P : XProb) (Ts : List XTab) (s : ByteArray) (env : Array Interval64) (pos : Nat) :
    Option (Nat × Float) × Nat :=
  let v := readBits s pos (wOf P.d)
  let p := pos + wOf P.d
  let sc := readBits s p 2
  let p := p + 2
  if v < P.d then
    let X := env.getD v zeroI
    let m := midF X.lo X.hi
    if sc == 3 then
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

/-- Inside a monotonicity node of atom `j` (`up` = its direction): a format-4 subtree with
`act = some j`, except that a monotonicity node is `0110 var inc`, a cut is `011111 v s [t i j]`
(DRAFT 3), and any other `0111…` is `bad`. -/
partial def decXV (P : XProb) (Ts : List XTab) (ws : Array SrW) (s : ByteArray) (j : Nat) (up : Bool) (l : Nat)
    (env : Array Interval64) (pos : Nat) : VCert × Nat :=
  if bitAtC s pos then
    let i := splitVarX P.sr ws P.d l env
    let X := env.getD i zeroI
    let m := midF X.lo X.hi
    let (L, p1) := decXV P Ts ws s j up (l + 1) (env.set! i ⟨X.lo, m⟩) (pos + 1)
    let (R, p2) := decXV P Ts ws s j up (l + 1) (env.set! i ⟨m, X.hi⟩) p1
    (.split i m.toBits.toNat L R, p2)
  else
    let b1 := bitAtC s (pos + 1)
    let b2 := bitAtC s (pos + 2)
    if !b1 then (.leaf j (if b2 then cenOf env.toList else .nat), pos + 3)
    else if !b2 then (.q2 j, pos + 3)
    else if bitAtC s (pos + 3) then
      if bitAtC s (pos + 4) && bitAtC s (pos + 5) then
        match readCut P Ts s env (pos + 6) with
        | (some (i, q), p) =>
          let X := env.getD i zeroI
          let (L, p1) := decXV P Ts ws s j up (l + 1) (env.set! i ⟨X.lo, q⟩) p
          let (R, p2) := decXV P Ts ws s j up (l + 1) (env.set! i ⟨q, X.hi⟩) p1
          (.split i q.toBits.toNat L R, p2)
        | (none, p) => (.bad, p)
      else (.bad, pos + 4)
    else
      let p := pos + 4
      let i := readBits s p (wOf P.d)
      let inc := bitAtC s (p + wOf P.d)
      let p := p + wOf P.d + 1
      if i < P.d then
        let X := env.getD i zeroI
        let pt := if inc == up then X.hi else X.lo
        let (c, p') := decXV P Ts ws s j up l (env.set! i ⟨pt, pt⟩) p
        (.mono j i inc c, p')
      else (.bad, p)

/-- Format-5 preorder decoding (`act = none`). -/
partial def decX (P : XProb) (Ts : List XTab) (ws : Array SrW) (s : ByteArray) (l : Nat) (env : Array Interval64)
    (pos : Nat) : XCert × Nat :=
  let wk := wOf P.as.length
  if bitAtC s pos then
    let i := splitVarX P.sr ws P.d l env
    let X := env.getD i zeroI
    let m := midF X.lo X.hi
    let (L, p1) := decX P Ts ws s (l + 1) (env.set! i ⟨X.lo, m⟩) (pos + 1)
    let (R, p2) := decX P Ts ws s (l + 1) (env.set! i ⟨m, X.hi⟩) p1
    (.split i m.toBits.toNat L R, p2)
  else
    let b1 := bitAtC s (pos + 1)
    let b2 := bitAtC s (pos + 2)
    if P.auto && b1 && !b2 then (.auto, pos + 3)
    else if !b1 || !b2 then
      let j := readBits s (pos + 3) wk
      let p := pos + 3 + wk
      if !b1 then (.plain (.leaf j (if b2 then cenOf env.toList else .nat)), p)
      else (.plain (.q2 j), p)
    else if !bitAtC s (pos + 3) then
      let j := readBits s (pos + 4) wk
      let p := pos + 4 + wk
      let i := readBits s p (wOf P.d)
      let inc := bitAtC s (p + wOf P.d)
      let p := p + wOf P.d + 1
      match P.as[j]? with
      | some a =>
        if i < P.d then
          let X := env.getD i zeroI
          let pt := if inc == a.upper then X.hi else X.lo
          let (c, p') := decXV P Ts ws s j a.upper l (env.set! i ⟨pt, pt⟩) p
          (.plain (.mono j i inc c), p')
        else (.bad, p)
      | none => (.bad, p)
    else if !bitAtC s (pos + 4) then
      let wt := wOf P.tabs.length
      let t := readBits s (pos + 5) wt
      if t + 1 == 2 ^ wt && P.tabs.length < 2 ^ wt then   -- the unused index: fine leaf `01110 E t`
        (.fine (readBits s (pos + 5 + wt) wt), pos + 5 + 2 * wt)
      else (.tab t, pos + 5 + wt)
    else if !bitAtC s (pos + 5) then
      let wf := wOf P.fams.length
      let f := readBits s (pos + 6) wf
      let K := match P.fams[f]? with | some F => F.rows.size | none => 0
      (.fam f (readBits s (pos + 6 + wf) (wOf K)), pos + 6 + wf + wOf K)
    else
      match readCut P Ts s env (pos + 6) with
      | (some (i, q), p) =>
        let X := env.getD i zeroI
        let (L, p1) := decX P Ts ws s (l + 1) (env.set! i ⟨X.lo, q⟩) p
        let (R, p2) := decX P Ts ws s (l + 1) (env.set! i ⟨q, X.hi⟩) p1
        (.split i q.toBits.toNat L R, p2)
      | (none, p) => (.bad, p)

/-- The format-5 tree `hex` (root at depth `l0`) on the box `env`. -/
def decodeX (P : XProb) (Ts : List XTab) (l0 : Nat) (hex : String) (env : List Interval64) : XCert :=
  (decX P Ts P.weights.toArray hex.toUTF8 l0 env.toArray 0).1

/-- **Format-5 check** (specification): valid tables, `d` variables, and `checkX` on the
decoded tree. -/
def checkGridX [ExtTbl] (P : XProb) (Ts : List XTab) (l0 : Nat) (hex : String)
    (env : List Interval64) : Bool :=
  Ts.all XTab.ok && P.autoValid && env.length == P.d && checkX P Ts (decodeX P Ts l0 hex env) env

/-! ### Data for the C checker -/

/-- One tape for several expressions (shared subexpressions once): instructions, constants, the
output register of each `compile e`. Register `outs[k]` of the tape computes
`evalFE env (compile es[k])`, as for `tapeTOf`. -/
def tapeMulti (es : List IExpr) : Option (Array UInt32 × Array Float × Array UInt32) :=
  let act : StateT TapeSt Option (Array UInt32) := es.foldlM (init := #[]) fun outs e => do
    let (r, _) ← tapeAux (compile e)
    return outs.push r.toUInt32
  match act.run (#[], #[], {}) with
  | some (outs, (code, ks, _)) =>
    if 0 < code.size && code.size ≤ 3 * maxTapeLen then some (code, ks, outs) else none
  | none => none

/-- `tapesV`-style data: plain atoms (format-4 tapes), then the extra tapes (tab atoms, then
family atoms), a u32 metadata stream, a float stream, the L literals. Layout in `c/grid_x.c`. -/
abbrev XCData := TapesVData × Array ByteArray × Array FloatArray × ByteArray × FloatArray ×
  Array String

/-- Append little-endian u32s. -/
def u32s (b : ByteArray) (xs : List Nat) : ByteArray := xs.foldl (fun b x => u32le b x.toUInt32) b

/-- A refinement the C checker can take (else `xData` is `none` and the specification runs): sizes,
the fine axes are `sub` times the coarse ones, `D` is `recLen · n` lower-case hex digits. -/
def XRef.okC (Rf : XRef) (Th : TabHdr) : Bool :=
  0 < Rf.sub && Rf.sub ≤ 16 && Rf.ax0.n == Rf.sub * Th.ax0.n && Rf.ax1.n == Rf.sub * Th.ax1.n &&
    Rf.ax0.n < 2 ^ 32 && Rf.ax1.n < 2 ^ 32 && Rf.n < 2 ^ 31 && Rf.ax0.hlo < 2 ^ 64 && Rf.ax0.hhi < 2 ^ 64 &&
    Rf.ax1.hlo < 2 ^ 64 && Rf.ax1.hhi < 2 ^ 64 && Rf.D.utf8ByteSize == Rf.recLen * Rf.n && Rf.D.all hexLower

/-- The C checker's data, or `none` (then `checkGridXT` runs the specification) if some piece
does not fit the C checker's limits. -/
def xData (P : XProb) (Ts : List XTab) : Option XCData := do
  let plain ← tapesV P.as P.d
  guard (P.tabs.length ≤ 64 && Ts.length ≤ 4 && P.fams.length ≤ 8 &&
    (P.fams.map (·.as.length)).sum ≤ 128)
  let ws := (P.weights.take P.d).toArray
  let mut cs : Array ByteArray := #[]
  let mut ks : Array FloatArray := #[]
  let mut mt := u32s ByteArray.empty [P.d, P.sr, P.tabs.length, Ts.length, P.fams.length,
    (P.fams.map (·.as.length)).sum, ws.size, if P.auto then 1 else 0]
  let mut fl : Array Float := #[]
  for w in ws do
    match w with
    | .c x => mt := u32s mt [0, 0]; fl := fl.push x
    | .sinmax g x => guard (g < 2 ^ 32); mt := u32s mt [1, g]; fl := fl.push x
  for ta in P.tabs do
    match ta.ax with
    | [(s0, y0, x0, g0), (s1, y1, x1, g1)] =>
      let (code, k, outs) ← tapeMulti [ta.w, s0, y0, x0, s1, y1, x1]
      guard (ta.tab < 2 ^ 32)
      cs := cs.push (u32Bytes code); ks := ks.push ⟨k⟩
      mt := u32s mt (outs.toList.map (·.toNat) ++ [ta.tab, if g0 then 1 else 0, if g1 then 1 else 0])
    | _ => none
  for T in Ts do
    guard (T.hdr.ax0.n < 2 ^ 32 && T.hdr.ax1.n < 2 ^ 32)
    mt := u32s mt [T.hdr.ax0.n, T.hdr.ax1.n]
    fl := fl ++ #[fb T.hdr.ax0.hlo, fb T.hdr.ax0.hhi, fb T.hdr.ax1.hlo, fb T.hdr.ax1.hhi, fb T.hdr.zlo]
  let mut a0 := 0
  for F in P.fams do
    guard (P.d + F.c ≤ gridMaxD && F.rows.size ≤ 65536 &&
      F.rows.all (fun r => r.length == F.c && r.all rowOK))
    mt := u32s mt [F.c, F.rows.size, a0, F.as.length]
    a0 := a0 + F.as.length
    for r in F.rows do
      for X in r do fl := fl ++ #[toFlC X.lo, toFlC X.hi]
  for F in P.fams do
    for a in F.as do
      let (code, k, outs) ← tapeMulti [a.e]
      cs := cs.push (u32Bytes code); ks := ks.push ⟨k⟩
      mt := u32s mt [outs[0]!.toNat, if a.upper then 1 else 0, a.cb % 2 ^ 32, a.cb / 2 ^ 32]
  -- refinements (wip-n6-fine): per table (has, sub, n0, n1, records) and 4 floats; the D strings after the L's
  let mut Rs : Array String := #[]
  for T in Ts do
    match T.ref with
    | none => mt := u32s mt [0, 0, 0, 0, 0]; fl := fl ++ #[0, 0, 0, 0]
    | some Rf =>
      guard (Rf.okC T.hdr)
      mt := u32s mt [1, Rf.sub, Rf.ax0.n, Rf.ax1.n, Rf.n]
      fl := fl ++ #[fb Rf.ax0.hlo, fb Rf.ax0.hhi, fb Rf.ax1.hlo, fb Rf.ax1.hhi]
      Rs := Rs.push Rf.D
  return (plain, cs, ks, mt, ⟨fl⟩, (Ts.map (·.L)).toArray ++ Rs)

/-- The C runtime for format 5 (`c/grid_x.c`). -/
@[extern "rfg_check_x"]
opaque checkTapeXExt (codes : @& Array ByteArray) (kss : @& Array FloatArray)
  (outss : @& Array ByteArray) (condss : @& Array ByteArray) (mt : @& ByteArray)
  (qk : @& FloatArray) (xcodes : @& Array ByteArray) (xks : @& Array FloatArray)
  (xmeta : @& ByteArray) (xf : @& FloatArray) (Ls : @& Array String) (l0 : UInt32)
  (hex : @& String) (box : @& FloatArray) (fns : @& Array (Interval64 → Interval64))
  (atan2 : @& (Interval64 → Interval64 → Interval64)) : Bool

/-- Test hook (E5): the C checker's tab-range query (range minima; the scan if the table has a NaN
entry) on the table `(L, n0, n1, zlo)`. Used only to compare it with `tabScan` in tests. -/
@[extern "rfg_x_tabq"]
opaque tabQueryExt (L : @& String) (n0 n1 : UInt32) (zlo whi : Float) (r0 : UInt8) (a0 b0 : UInt64)
  (r1 : UInt8) (a1 b1 : UInt64) : Bool

/-- `tabQueryExt` on an index range pair as `tabScan` takes it. -/
def tabQueryC (T : XTab) (whi : Float) (r0 r1 : Option (Int × Int)) : Bool :=
  let enc : Option (Int × Int) → UInt8 × UInt64 × UInt64
    | none => (0, 0, 0)
    | some (a, b) => (1, (a % 2 ^ 64).toNat.toUInt64, (b % 2 ^ 64).toNat.toUInt64)
  let (f0, a0, b0) := enc r0
  let (f1, a1, b1) := enc r1
  tabQueryExt T.L T.hdr.ax0.n.toUInt32 T.hdr.ax1.n.toUInt32 (fb T.hdr.zlo) whi f0 a0 b0 f1 a1 b1

/-- Prebuilt data for `checkGridXT`: the table check and the C data, each with the proof that
it is the value `checkGridX` / `xData` would compute. Write
`def D : XData P Ts := XData.build P Ts` at top level (a closed term: built once per process). -/
structure XData (P : XProb) (Ts : List XTab) where
  ok : Bool
  okEq : ok = Ts.all XTab.ok
  tp : Option XCData
  tpEq : tp = xData P Ts

def XData.build (P : XProb) (Ts : List XTab) : XData P Ts := ⟨_, rfl, _, rfl⟩

/-- The implementation: the C checker on the prebuilt data (the specification when the data do
not fit it). -/
def checkGridXTImpl [ExtTbl] {P : XProb} {Ts : List XTab} (D : XData P Ts) (l0 : Nat) (hex : String)
    (env : List Interval64) : Bool :=
  if D.ok && P.autoValid && env.length == P.d then
    match D.tp with
    | some ((cs, ks, os, ds, mt), xc, xk, xm, xf, Ls) =>
      if 0 < P.d && P.d ≤ gridMaxD && P.as.length ≤ gridMaxAtoms && l0 < 2 ^ 20 && P.sr ≤ 2 then
        checkTapeXExt cs ks os ds mt q2Consts xc xk xm xf Ls l0.toUInt32 hex (boxFA env)
          Tape.unaryFns Tape.atan2Fn
      else checkGridX P Ts l0 hex env
    | none => checkGridX P Ts l0 hex env
  else false

/-- `checkGridX` with prebuilt data, run by the C checker. Equal to `checkGridX` by definition. -/
@[implemented_by checkGridXTImpl]
def checkGridXT [ExtTbl] {P : XProb} {Ts : List XTab} (_D : XData P Ts) (l0 : Nat) (hex : String)
    (env : List Interval64) : Bool :=
  checkGridX P Ts l0 hex env

theorem checkGridXT_eq [ExtTbl] {P : XProb} {Ts : List XTab} (D : XData P Ts) (l0 : Nat)
    (hex : String) (env : List Interval64) :
    checkGridXT D l0 hex env = checkGridX P Ts l0 hex env := rfl

/-! ### Problem text, `realfp-grid-problem 5` (§2) -/

/-- `consts` and `tape` lines. -/
def tapeBlock (ks : Array Float) (code : Array UInt32) : String := Id.run do
  let mut s := s!"consts {ks.size / 2}\n"
  for i in [0:ks.size / 2] do
    s := s ++ s!"{hex16 ks[2 * i]!.toBits.toNat} {hex16 ks[2 * i + 1]!.toBits.toNat}\n"
  s := s ++ s!"tape {code.size / 3}\n"
  for i in [0:code.size / 3] do
    s := s ++ s!"{code[3 * i]!} {code[3 * i + 1]!} {code[3 * i + 2]!}\n"
  return s

/-- Registers, space-separated, one line. -/
def outsLine (outs : Array UInt32) : String := " ".intercalate (outs.toList.map toString) ++ "\n"

/-- A plain atom block: as version 4; `ord 0`: the tape of `f` only, `outs 1`, no conditions. -/
def atomBlockX (a : GAtom) (n : Nat) : Option String := do
  let g := s!"goal {if a.upper then "le" else "ge"} {hex16 a.cb}\nord {a.ord}\n"
  if a.ord == 0 then
    let (code, ks, outs) ← tapeMulti [a.e]
    return g ++ tapeBlock ks code ++ s!"outs 1\n" ++ outsLine outs ++ "econds 0\nconds 0\n"
  else
    let (code, ks, outs, cs, ne) ← tapeVOf a.e a.ord n
    let mut s := g ++ tapeBlock ks code ++ s!"outs {outs.size}\n" ++ outsLine outs
    s := s ++ s!"econds {ne}\nconds {cs.size / 2}\n"
    for i in [0:cs.size / 2] do
      s := s ++ s!"{cs[2 * i]!} {cs[2 * i + 1]!}\n"
    return s

/-- The `realfp-grid-problem 5` text of `P` with the tables `Ts` on the box `env`
(docs/N6-draft.md §2); `none` if some expression has no tape. -/
def problemTextX (P : XProb) (Ts : List XTab) (env : List Interval64) : Option String := do
  let mut s := s!"realfp-grid-problem 5\ndraft 1\nd {P.d}\n"
  if P.auto then s := s ++ "auto 1\n"
  if P.sr == 1 then s := s ++ "splitrule widest\n"
  if P.sr == 2 then
    s := s ++ s!"splitrule weighted\nweights {P.d}\n"
    for i in [0:P.d] do
      match P.weights.getD i (.c 1) with
      | .c w => s := s ++ s!"c {hex16 w.toBits.toNat}\n"
      | .sinmax g w => s := s ++ s!"sinmax {g} {hex16 w.toBits.toNat}\n"
  for X in env do
    s := s ++ s!"box {hex16 X.lo.toBits.toNat} {hex16 X.hi.toBits.toNat}\n"
  s := s ++ s!"atoms {P.as.length}\n"
  for a in P.as do
    s := s ++ (← atomBlockX a P.d)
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
