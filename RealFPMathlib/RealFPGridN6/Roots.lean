import RealFPGridN6.X

/-! # Format-5 campaigns and the root list (DRAFT, docs/N6-draft.md §6)

* `leafOKX D`: a closed campaign leaf `CLeaf.job l0 hex` checked as a format-5 tree on its box
  (C checker, `checkGridXT`).
* `campaignLeavesN passes roots`: the closed leaves of a chain of passes whose pass 0 has one tree
  per root (mode B, trusted root list). Mode A (recommended): `roots = [box0]`, pass 0 is the
  "above" tree, i.e. `campaignLeaves passes box0`.
* `openRoots t env0`: the open leaves of a pass-0 tree, in preorder: the cross-check that a root
  list is exactly the above tree's open leaves (mode A).
* The root list file `realfp-grid-roots 1` (§6.2): `rootsText` and `parseRoots` (the
  `# sha256` line is written and checked by the tool, ignored here). -/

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

end RealFP.Grid
