import RealFPGridN6.Problem6

/-! Emit the N=6 problem text: from RealFPMathlib/, 
  lake lean ../grid/n6/EmitProblem6.lean
writes ../grid/n6/n6.problem (goal constants: the D2 defaults of RealFP.N6.P6.Goals) and, [D4],
../grid/n6/n6.auto.problem (the same with the auto-leaf flag line `auto 1`). -/

open RealFP.N6.P6

#eval show IO Unit from do
  match problemText6 {} with
  | some s => IO.FS.writeFile "../grid/n6/n6.problem" s; IO.println s!"wrote {s.length} chars"
  | none => IO.println "problemText6 = none"

#eval show IO Unit from do
  match problemText6 {} (auto := true) with
  | some s => IO.FS.writeFile "../grid/n6/n6.auto.problem" s; IO.println s!"wrote {s.length} chars (auto)"
  | none => IO.println "problemText6 auto = none"
