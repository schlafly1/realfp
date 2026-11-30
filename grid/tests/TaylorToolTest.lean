import RealFPGrid

/-! `interval_grid (taylor := true) (tool := cpu)` end to end (not part of any build; needs
`grid/build/realfp-grid`). Run from `RealFPMathlib/`: `lake lean ../grid/tests/TaylorToolTest.lean`. -/

theorem lse3_tool : ∀ x ∈ Set.Icc (-2 : ℝ) 2, ∀ y ∈ Set.Icc (-2 : ℝ) 2, ∀ z ∈ Set.Icc (-2 : ℝ) 2,
    (109 / 100 - 1 / 256 : ℝ) ≤ Real.log (Real.exp x + Real.exp y + Real.exp z) - (x + y + z) / 3 := by
  interval_grid (taylor := true) (tool := cpu)
example : ∀ a ∈ Set.Icc (1 : ℝ) 3, ∀ b ∈ Set.Icc (1 : ℝ) 3, ∀ c ∈ Set.Icc (1 : ℝ) 3,
    3 / 2 - 1 / 1024 ≤ a / (b + c) + b / (c + a) + c / (a + b) := by
  interval_grid (taylor := true) (tool := cpu)
example : ∀ a ∈ Set.Icc (1 : ℝ) 3, ∀ b ∈ Set.Icc (1 : ℝ) 3, ∀ c ∈ Set.Icc (1 : ℝ) 3,
    3 / 2 - 1 / 1024 ≤ a / (b + c) + b / (c + a) + c / (a + b) := by
  interval_grid (tool := cpu)
example : ∀ x ∈ Set.Icc (0 : ℝ) 2, ∀ y ∈ Set.Icc (1/2 : ℝ) 3,
    Real.sqrt x + Real.log y - x * y ≤ 5/4 := by
  interval_grid (taylor := true) (tool := cpu)
theorem lse3_tool2 : ∀ x ∈ Set.Icc (-2 : ℝ) 2, ∀ y ∈ Set.Icc (-2 : ℝ) 2, ∀ z ∈ Set.Icc (-2 : ℝ) 2,
    (109 / 100 - 1 / 1024 : ℝ) ≤ Real.log (Real.exp x + Real.exp y + Real.exp z) - (x + y + z) / 3 := by
  interval_grid (taylor := 2) (tool := cpu)
example : ∀ a ∈ Set.Icc (1 : ℝ) 3, ∀ b ∈ Set.Icc (1 : ℝ) 3, ∀ c ∈ Set.Icc (1 : ℝ) 3,
    3 / 2 - 1 / 1024 ≤ a / (b + c) + b / (c + a) + c / (a + b) := by
  interval_grid (taylor := 2) (tool := cpu)
example : ∀ x ∈ Set.Icc (0 : ℝ) 2, ∀ y ∈ Set.Icc (1/2 : ℝ) 3,
    Real.sqrt x + Real.log y - x * y ≤ 5/4 := by
  interval_grid (taylor := 2) (tool := cpu)
#print axioms lse3_tool
#print axioms lse3_tool2

/-! The C checker's threaded path (certificates of ≥ 4096 hex digits) against the Lean
specification `checkGridTSpec`, on Nesbitt with margin 2⁻¹⁶ (about 50000 leaves), and on
mutated copies of that certificate. -/
open Interval64 Interval64.KF RealFP.Grid in
#eval show IO Unit from do
  let tool := (← IO.getEnv "REALFP_GRID").getD "../grid/build/realfp-grid"
  let e : IExpr := .add (.add (.div (.var 0) (.add (.var 1) (.var 2)))
    (.div (.var 1) (.add (.var 2) (.var 0)))) (.div (.var 2) (.add (.var 0) (.var 1)))
  let E := (boxes [(1, 3), (1, 3), (1, 3)]).map toIC
  let c := (KI.ofRat (3 / 2 - 1 / 65536)).hi
  let some prob := problemTextT e false c E | throw <| .userError "no tape"
  IO.FS.writeFile "/tmp/rfg-tmthr.problem" prob
  let out ← IO.Process.output { cmd := tool, args := #["prove", "/tmp/rfg-tmthr.problem", "-o",
    "/tmp/rfg-tmthr.cert", "--engine", "cpu"] }
  if out.exitCode != 0 then throw <| .userError out.stderr
  let txt ← IO.FS.readFile "/tmp/rfg-tmthr.cert"
  let some hex := (txt.splitOn "\n").find? (fun l => !l.isEmpty && !l.startsWith "#") | throw <| .userError "no cert"
  if hex.length < 4096 then throw <| .userError "certificate too small for the threaded path"
  let mut bad := 0
  let mut acc := 0
  for k in [0:40] do
    let h := if k == 0 then hex else
      let i := (k * 7919 * 104729) % hex.length
      let ch := String.Pos.Raw.get hex ⟨i⟩
      let nc := if ch == '0' then '1' else if ch == 'f' then 'e' else if ch == '9' then 'a' else Char.ofNat (ch.toNat + 1)
      String.Pos.Raw.set hex ⟨i⟩ nc
    let a := checkGridT e false c 3 0 h E
    let b := checkGridTSpec e false c 3 0 h E
    if a != b then bad := bad + 1
    if a then acc := acc + 1
    if k == 0 && !a then throw <| .userError "the tool's certificate was rejected"
  IO.println s!"threaded C checker vs spec: {hex.length} hex digits, 40 certificates, {acc} accepted, {bad} disagreements"
  if bad > 0 then throw <| .userError "C checker and specification disagree"

/-! The same for format 3 (`checkGridQ` vs `checkGridQSpec`), Nesbitt with margin 2⁻²⁰. -/
open Interval64 Interval64.KF RealFP.Grid in
#eval show IO Unit from do
  let tool := (← IO.getEnv "REALFP_GRID").getD "../grid/build/realfp-grid"
  let e : IExpr := .add (.add (.div (.var 0) (.add (.var 1) (.var 2)))
    (.div (.var 1) (.add (.var 2) (.var 0)))) (.div (.var 2) (.add (.var 0) (.var 1)))
  let E := (boxes [(1, 3), (1, 3), (1, 3)]).map toIC
  let c := (KI.ofRat (3 / 2 - 1 / 1048576)).hi
  let some prob := problemTextQ e false c E | throw <| .userError "no tape"
  IO.FS.writeFile "/tmp/rfg-q2thr.problem" prob
  let out ← IO.Process.output { cmd := tool, args := #["prove", "/tmp/rfg-q2thr.problem", "-o",
    "/tmp/rfg-q2thr.cert", "--engine", "cpu"] }
  if out.exitCode != 0 then throw <| .userError out.stderr
  let txt ← IO.FS.readFile "/tmp/rfg-q2thr.cert"
  let some hex := (txt.splitOn "\n").find? (fun l => !l.isEmpty && !l.startsWith "#") | throw <| .userError "no cert"
  if hex.length < 4096 then throw <| .userError s!"certificate too small for the threaded path ({hex.length})"
  let mut bad := 0
  let mut acc := 0
  for k in [0:40] do
    let h := if k == 0 then hex else
      let i := (k * 7919 * 104729) % hex.length
      let ch := String.Pos.Raw.get hex ⟨i⟩
      let nc := if ch == '0' then '1' else if ch == 'f' then 'e' else if ch == '9' then 'a' else Char.ofNat (ch.toNat + 1)
      String.Pos.Raw.set hex ⟨i⟩ nc
    let a := checkGridQ e false c 3 0 h E
    let b := checkGridQSpec e false c 3 0 h E
    if a != b then bad := bad + 1
    if a then acc := acc + 1
    if k == 0 && !a then throw <| .userError "the tool's certificate was rejected"
  IO.println s!"format 3, threaded C checker vs spec: {hex.length} hex digits, 40 certificates, {acc} accepted, {bad} disagreements"
  if bad > 0 then throw <| .userError "C checker and specification disagree"
