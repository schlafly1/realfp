import RealFPGridX.X

/-! # Format-5 campaigns and the root list (docs/CertificateFormats.md §2.9.7)

* `leafOKX D`: a closed campaign leaf `CLeaf.job l0 hex` checked as a format-5 tree on its box
  (C checker, `checkGridXT`).
* `campaignLeavesN passes roots`: the closed leaves of a chain of passes whose pass 0 has one tree
  per root (mode B, trusted root list). Mode A (recommended): `roots = [box0]`, pass 0 is the
  "above" tree, i.e. `campaignLeaves passes box0`.
* `openRoots t env0`: the open leaves of a pass-0 tree, in preorder: the cross-check that a root
  list is exactly the above tree's open leaves (mode A).
* The root list file `realfp-grid-roots 1` (§6.2): `rootsText` and `parseRoots` (the
  `# sha256` line is written and checked by the tool, ignored here).
* **[D3] (E2)** `topTreeX`: a chunk's `top` bits and records as a `PTree`: `1` = rule split
  (variable by `sr`, point `midF`), `01 v s [t i j]` = cut (point as `readCut`), `00` = the next
  record (`job` or `open`). Untrusted: every `PTree` split point is checked by the chain
  (`splitOK`), and any non-NaN point is sound.
* **[D4]** Per-root depths: the root list `draft 2` writes each root's starting depth
  (`rootsTextD` / `parseRootsD`); `openRootsD` gives the open leaves with their depths;
  `campaignLeavesD` takes depth-annotated roots (the chain itself needs no depth: every job record
  carries its own). -/

open Interval64 Interval64.KF

namespace RealFP.Grid

/-- A closed leaf: its format-5 tree on its box. -/
def leafOKX [ExtTbl] {P : XProb} {Ts : List XTab} (D : XData P Ts) (p : List KI × CLeaf) : Bool :=
  match p.2 with
  | .job l0 hex => checkGridXT D l0 hex (p.1.map toIC)
  | .opn => false

/-- The closed leaves of a campaign over the roots `roots` (pass 0: one tree per root, in order). -/
def campaignLeavesN (passes : List (List PTree)) (roots : List (List KI)) :
    Option (List (List KI × CLeaf)) :=
  chainLeaves splitOK kLower kUpper CLeaf.isOpen passes roots

theorem campaignLeaves_eq_N (passes : List (List PTree)) (env0 : List KI) :
    campaignLeaves passes env0 = campaignLeavesN passes [env0] := rfl

/-- The open leaf boxes of a tree on `env0`, in preorder (`none` on a bad split). -/
def openRoots (t : PTree) (env0 : List KI) : Option (List (List KI)) :=
  (t.leaves splitOK kLower kUpper env0).map fun lv => (lv.filter (fun p => p.2.isOpen)).map (·.1)

/-- `realfp-grid-roots 1` text (without the `# sha256` line). -/
def rootsText (fnv : String) (d : Nat) (roots : List (List KI)) : String :=
  s!"realfp-grid-roots 1\ndraft 1\nproblem fnv {fnv}\nd {d}\nroots {roots.length}\n" ++
    String.join (roots.map fun r => " ".intercalate (r.flatMap fun X => [hex16 X.lo, hex16 X.hi]) ++ "\n")

/-- 16 lower-case hex digits. -/
def hex16? (s : String) : Option Nat :=
  if s.length == 16 && s.all hexLower then some (s.foldl (fun n c => 16 * n + hexDig c) 0) else none

/-- One root line: `2d` hex words. -/
def parseRootLine (d : Nat) (l : String) : Option (List KI) := do
  let ws := (l.splitOn " ").filter (· ≠ "")
  guard (ws.length == 2 * d)
  let ns ← ws.mapM hex16?
  return (List.range d).map fun i => ⟨ns.getD (2 * i) 0, ns.getD (2 * i + 1) 0⟩

/-- Parse a root list (problem fnv, d, roots); `# ...` lines are skipped. -/
def parseRoots (s : String) : Option (String × Nat × List (List KI)) := do
  let ls := (s.splitOn "\n").filter fun l => l ≠ "" && !l.startsWith "#"
  match ls with
  | h1 :: h2 :: h3 :: h4 :: h5 :: rest =>
    guard (h1 == "realfp-grid-roots 1" && h2 == "draft 1")
    let fnv ← (h3.dropPrefix? "problem fnv ").map (·.toString)
    let d ← (h4.dropPrefix? "d ").bind (·.toString.toNat?)
    let n ← (h5.dropPrefix? "roots ").bind (·.toString.toNat?)
    guard (rest.length == n)
    let roots ← rest.mapM (parseRootLine d)
    return (fnv, d, roots)
  | _ => none

/-- Chunk `top` decoding from bit `pos` at depth `l`, record `k` next: the tree, the next bit,
the next record; `none` on a bad cut or too few records. -/
partial def decTop (P : XProb) (Ts : List XTab) (ws : Array SrW) (s : ByteArray) (recs : Array CLeaf)
    (l : Nat) (env : Array Interval64) (pos k : Nat) : Option (PTree × Nat × Nat) := do
  if bitAtC s pos then
    let i := splitVarX P.sr ws P.d l env
    let X := env.getD i zeroI
    let m := midF X.lo X.hi
    let (L, p1, k1) ← decTop P Ts ws s recs (l + 1) (env.set! i ⟨X.lo, m⟩) (pos + 1) k
    let (R, p2, k2) ← decTop P Ts ws s recs (l + 1) (env.set! i ⟨m, X.hi⟩) p1 k1
    return (.split i m.toBits.toNat L R, p2, k2)
  else if bitAtC s (pos + 1) then
    match readCut P Ts s env (pos + 2) with
    | (some (i, q), p) =>
      let X := env.getD i zeroI
      let (L, p1, k1) ← decTop P Ts ws s recs (l + 1) (env.set! i ⟨X.lo, q⟩) p k
      let (R, p2, k2) ← decTop P Ts ws s recs (l + 1) (env.set! i ⟨q, X.hi⟩) p1 k1
      return (.split i q.toBits.toNat L R, p2, k2)
    | (none, _) => none
  else
    let c ← recs[k]?
    return (.leaf c, pos + 2, k + 1)

/-- **[D3] (E2)** The `PTree` of a chunk: `top` (hex), its records in order, the chunk root's depth
`l0` and box `env0`; `none` unless the records are used exactly. -/
def topTreeX (P : XProb) (Ts : List XTab) (top : String) (recs : List CLeaf) (l0 : Nat)
    (env0 : List KI) : Option PTree :=
  match decTop P Ts P.weights.toArray top.toUTF8 recs.toArray l0 (env0.map toIC).toArray 0 0 with
  | some (t, _, k) => if k == recs.length then some t else none
  | none => none

/-! ### [D4] Per-root depths -/

/-- The leaves of a `PTree` with their depths (root at depth `l`), as `CTree.leaves`. -/
def leavesD : PTree → Nat → List KI → Option (List (Nat × List KI × CLeaf))
  | .leaf k, l, env => some [(l, env, k)]
  | .split i m a b, l, env =>
    if splitOK i m then
      match leavesD a (l + 1) (kLower env i m), leavesD b (l + 1) (kUpper env i m) with
      | some x, some y => some (x ++ y)
      | _, _ => none
    else none

/-- The open leaves of a tree on `env0` (root depth `l0`) with their depths, in preorder. -/
def openRootsD (t : PTree) (l0 : Nat) (env0 : List KI) : Option (List (Nat × List KI)) :=
  (leavesD t l0 env0).map fun lv => (lv.filter (fun p => p.2.2.isOpen)).map fun p => (p.1, p.2.1)

/-- The closed leaves of a campaign over depth-annotated roots (the depths are for decoding the
pass-0 chunks, `topTreeX` at the root's depth; the chain does not use them). -/
def campaignLeavesD (passes : List (List PTree)) (roots : List (Nat × List KI)) :
    Option (List (List KI × CLeaf)) :=
  campaignLeavesN passes (roots.map (·.2))

/-- `realfp-grid-roots 1`, `draft 2` text: one line per root, `<depth> <2d hex words>`. -/
def rootsTextD (fnv : String) (d : Nat) (roots : List (Nat × List KI)) : String :=
  s!"realfp-grid-roots 1\ndraft 2\nproblem fnv {fnv}\nd {d}\nroots {roots.length}\n" ++
    String.join (roots.map fun (l, r) =>
      s!"{l} " ++ " ".intercalate (r.flatMap fun X => [hex16 X.lo, hex16 X.hi]) ++ "\n")

/-- One `draft 2` root line: a depth, then `2d` hex words. -/
def parseRootLineD (d : Nat) (l : String) : Option (Nat × List KI) := do
  let ws := (l.splitOn " ").filter (· ≠ "")
  match ws with
  | w :: rest =>
    let dep ← w.toNat?
    let r ← parseRootLine d (" ".intercalate rest)
    return (dep, r)
  | [] => none

/-- Parse a `draft 2` root list (problem fnv, d, depth-annotated roots). -/
def parseRootsD (s : String) : Option (String × Nat × List (Nat × List KI)) := do
  let ls := (s.splitOn "\n").filter fun l => l ≠ "" && !l.startsWith "#"
  match ls with
  | h1 :: h2 :: h3 :: h4 :: h5 :: rest =>
    guard (h1 == "realfp-grid-roots 1" && h2 == "draft 2")
    let fnv ← (h3.dropPrefix? "problem fnv ").map (·.toString)
    let d ← (h4.dropPrefix? "d ").bind (·.toString.toNat?)
    let n ← (h5.dropPrefix? "roots ").bind (·.toString.toNat?)
    guard (rest.length == n)
    let roots ← rest.mapM (parseRootLineD d)
    return (fnv, d, roots)
  | _ => none

end RealFP.Grid
