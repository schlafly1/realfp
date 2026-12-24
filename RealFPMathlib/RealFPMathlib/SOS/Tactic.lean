/-
`realfp_sos` and `realfp_sos?`: polynomial inequalities by exact sum-of-squares certificates
(`docs/SOS.md`).

```
example (x y : ℝ) : 2 * x * y ≤ x ^ 2 + y ^ 2 := by realfp_sos
example : ∀ x ∈ Set.Icc (0 : ℝ) 1, x ^ 3 ≤ x := by realfp_sos
example (a b : ℕ) : a ^ 2 * b + a * b ^ 2 ≤ a ^ 3 + b ^ 3 := by realfp_sos
example (x y : ℚ) : 2 * x * y ≤ x ^ 2 + y ^ 2 := by realfp_sos?
```

Goal shapes (after `intros`): `a ≤ b`, `a < b`, `a ≥ b`, `a > b` over `ℝ`, `ℚ`, `ℤ`, or `ℕ`,
with `a`, `b` polynomials (`+ - * ^` and rational numerals; any other subterm is treated as a
variable). Goals over `ℕ`, `ℤ`, and `ℚ` are lifted to `ℝ`, and `ℕ` atoms automatically
contribute `0 ≤ (x : ℝ)` constraints. Hypotheses `a ≤ b`, `a < b`, `a = b`, `x ∈ Set.Icc a b`
(and the other intervals), and conjunctions of these (over `ℝ`, `ℚ`, `ℤ`, or `ℕ`), are used as
constraints `b - a ≥ 0` when they mention only the goal's variables; `realfp_sos [h₁, h₂]` uses
exactly the listed proofs instead.

The certificate (untrusted) comes from
* `(cert := "realfp-sos-cert 1 …")`: inline text, or `(cert := "file")` (path relative to the
  current file; if the file is missing, the solver is run and the file written);
* otherwise the **in-Lean pure-Lean SOS solver** (`RealFPSOSSolve`: HKM primal-dual interior-point
  SDP solver with symmetry reduction, rational rounding/projection, and exact `LDLᵀ` or interval
  Cholesky Gram extraction), with automatic fallback to the external `realfp-sos` Python tool
  (`sos/realfp_sos.py`) when available (use `(tool := true)` to force the external tool, or
  `(tool := false)` for pure Lean only). `(symmetry := false)` disables symmetry reduction.
  `(mult := 1)` enables the Artin multiplier `1 + Σ xᵢ²` directly. `(args := "--mult 1")` passes
  options to the external tool. `(problem := "file")` writes the problem file and stops.

`realfp_sos?` runs the same solver and prints a `Try this: realfp_sos ... (cert := "...")`
suggestion so future builds check the certificate directly without re-running numerical search.

The certificate is checked by `decide +kernel` (default: only Lean's kernel is trusted) or, with
`(native := true)`, by `native_decide` (faster for big certificates; trusts the compiler).

`(float := true)`: emit/check a **Gram-matrix** certificate (`realfp-sos-gram 1`: basis and
rational Gram matrix per block, no exact `LDLᵀ`); the identity is still exact over `ℚ`, and
`Q ≻ 0` is checked by interval Cholesky, all by `native_decide`. A `realfp-sos-gram 1`
certificate given with `(cert := …)` is always checked this way. Scales to bigger Gram
matrices; needs `Q` positive definite (not just semidefinite).
-/
import RealFPMathlib.TacUtil
import RealFPMathlib.SOS.Basic
import RealFPMathlib.SOS.Gram
import RealFPSOSSolve
import Mathlib.Tactic.NormNum.Core
import Mathlib.Order.Interval.Set.Defs
import Lean.Meta.Tactic.TryThis

open Lean Meta Elab Tactic

namespace RealFP.SOS

/-- The point given by a list of atoms. -/
def envOf (l : List ℝ) (i : ℕ) : ℝ := l.getD i 0

theorem le_of_cert (c : Cert) (p : PExpr) (gs : List PExpr) (env : ℕ → ℝ)
    (hc : c.check p gs = true) (hg : ∀ g ∈ gs, 0 ≤ g.eval env) {a b : ℝ}
    (he : p.eval env = b - a) : a ≤ b := by
  have := c.nonneg p gs hc env hg
  rw [he] at this; linarith

theorem lt_of_cert (c : Cert) (p : PExpr) (gs : List PExpr) (env : ℕ → ℝ)
    (hc : c.check p gs = true) (heps : decide (0 < c.eps) = true)
    (hg : ∀ g ∈ gs, 0 ≤ g.eval env) {a b : ℝ} (he : p.eval env = b - a) : a < b := by
  have := c.pos p gs hc (of_decide_eq_true heps) env hg
  rw [he] at this; linarith

theorem le_of_gcert (s : String) (p : PExpr) (gs : List PExpr) (env : ℕ → ℝ)
    (hc : GCert.checkText s p gs = true) (hg : ∀ g ∈ gs, 0 ≤ g.eval env) {a b : ℝ}
    (he : p.eval env = b - a) : a ≤ b := by
  have := GCert.nonneg_text s p gs hc env hg
  rw [he] at this; linarith

theorem lt_of_gcert (s : String) (p : PExpr) (gs : List PExpr) (env : ℕ → ℝ)
    (hc : GCert.checkPosText s p gs = true) (hg : ∀ g ∈ gs, 0 ≤ g.eval env) {a b : ℝ}
    (he : p.eval env = b - a) : a < b := by
  have := GCert.pos_text s p gs hc env hg
  rw [he] at this; linarith

theorem all_nil (env : ℕ → ℝ) : ∀ g ∈ ([] : List PExpr), 0 ≤ g.eval env := by simp

theorem all_cons {env : ℕ → ℝ} {g : PExpr} {gs : List PExpr} {t : ℝ} (he : g.eval env = t)
    (h : 0 ≤ t) (hs : ∀ g ∈ gs, 0 ≤ g.eval env) : ∀ x ∈ g :: gs, 0 ≤ x.eval env := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · rw [he]; exact h
  · exact hs x hx

theorem nonneg_sub_of_le {a b : ℝ} (h : a ≤ b) : 0 ≤ b - a := sub_nonneg.mpr h
theorem nonneg_sub_of_lt {a b : ℝ} (h : a < b) : 0 ≤ b - a := (sub_pos.mpr h).le
theorem nonneg_sub_of_eq {a b : ℝ} (h : a = b) : 0 ≤ b - a := by rw [h, sub_self]
theorem nonneg_sub_of_eq' {a b : ℝ} (h : a = b) : 0 ≤ a - b := by rw [h, sub_self]

theorem nonneg_sub_of_le_rat {a b : ℚ} (h : a ≤ b) : (0 : ℝ) ≤ (b : ℝ) - (a : ℝ) :=
  sub_nonneg.mpr (Rat.cast_le.mpr h)
theorem nonneg_sub_of_lt_rat {a b : ℚ} (h : a < b) : (0 : ℝ) ≤ (b : ℝ) - (a : ℝ) :=
  (sub_pos.mpr (Rat.cast_lt.mpr h)).le
theorem nonneg_sub_of_eq_rat {a b : ℚ} (h : a = b) : (0 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
  rw [h, sub_self]
theorem nonneg_sub_of_eq_rat' {a b : ℚ} (h : a = b) : (0 : ℝ) ≤ (a : ℝ) - (b : ℝ) := by
  rw [h, sub_self]

theorem nonneg_sub_of_le_int {a b : ℤ} (h : a ≤ b) : (0 : ℝ) ≤ (b : ℝ) - (a : ℝ) :=
  sub_nonneg.mpr (Int.cast_le.mpr h)
theorem nonneg_sub_of_lt_int {a b : ℤ} (h : a < b) : (0 : ℝ) ≤ (b : ℝ) - (a : ℝ) :=
  (sub_pos.mpr (Int.cast_lt.mpr h)).le
theorem nonneg_sub_of_eq_int {a b : ℤ} (h : a = b) : (0 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
  rw [h, sub_self]
theorem nonneg_sub_of_eq_int' {a b : ℤ} (h : a = b) : (0 : ℝ) ≤ (a : ℝ) - (b : ℝ) := by
  rw [h, sub_self]

theorem nonneg_sub_of_le_nat {a b : ℕ} (h : a ≤ b) : (0 : ℝ) ≤ (b : ℝ) - (a : ℝ) :=
  sub_nonneg.mpr (Nat.cast_le.mpr h)
theorem nonneg_sub_of_lt_nat {a b : ℕ} (h : a < b) : (0 : ℝ) ≤ (b : ℝ) - (a : ℝ) :=
  (sub_pos.mpr (Nat.cast_lt.mpr h)).le
theorem nonneg_sub_of_eq_nat {a b : ℕ} (h : a = b) : (0 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
  rw [h, sub_self]
theorem nonneg_sub_of_eq_nat' {a b : ℕ} (h : a = b) : (0 : ℝ) ≤ (a : ℝ) - (b : ℝ) := by
  rw [h, sub_self]

theorem le_of_rat_cast {a b : ℚ} (h : (a : ℝ) ≤ (b : ℝ)) : a ≤ b := Rat.cast_le.mp h
theorem lt_of_rat_cast {a b : ℚ} (h : (a : ℝ) < (b : ℝ)) : a < b := Rat.cast_lt.mp h
theorem le_of_int_cast {a b : ℤ} (h : (a : ℝ) ≤ (b : ℝ)) : a ≤ b := Int.cast_le.mp h
theorem lt_of_int_cast {a b : ℤ} (h : (a : ℝ) < (b : ℝ)) : a < b := Int.cast_lt.mp h
theorem le_of_nat_cast {a b : ℕ} (h : (a : ℝ) ≤ (b : ℝ)) : a ≤ b := Nat.cast_le.mp h
theorem lt_of_nat_cast {a b : ℕ} (h : (a : ℝ) < (b : ℝ)) : a < b := Nat.cast_lt.mp h
theorem nat_cast_nonneg_real (n : ℕ) : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n

namespace Tac

/-! ### Reification -/

def natOf? (e : Expr) : MetaM (Option Nat) := do
  let e ← instantiateMVars e
  if e.hasFVar || e.hasMVar then return none
  if let some n := e.rawNatLit? then return some n
  if let some n := e.nat? then return some n
  try
    let r ← Mathlib.Meta.NormNum.derive (u := Level.zero) (α := mkConst ``Nat) e
    match r.toRat with
    | some q => if q.den == 1 && 0 ≤ q.num then return some q.num.toNat else return none
    | none => return none
  catch _ => return none

/-- Reify a real expression; unknown subterms become atoms (variables).
    Also peels `Nat.cast`, `Int.cast`, and `Rat.cast` through ring operations so lifted
    hypotheses over `ℕ`, `ℤ`, `ℚ` share atoms with the lifted goal. -/
partial def reify (atoms : IO.Ref (Array Expr)) (e : Expr) : MetaM PExpr := do
  let e ← instantiateMVars e
  if let some q ← ratOf? e then return .const q
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => return .add (← reify atoms a) (← reify atoms b)
  | (``HSub.hSub, #[_, _, _, _, a, b]) => return .sub (← reify atoms a) (← reify atoms b)
  | (``HMul.hMul, #[_, _, _, _, a, b]) => return .mul (← reify atoms a) (← reify atoms b)
  | (``Neg.neg, #[_, _, a]) => return .neg (← reify atoms a)
  | (``HPow.hPow, #[_, _, _, _, a, n]) =>
    if let some k ← natOf? n then return .pow (← reify atoms a) k
    atom e
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) =>
    if let some q ← ratOf? b then
      if q ≠ 0 then return .mul (← reify atoms a) (.const q⁻¹)
    atom e
  | (``Nat.cast, #[_, _, inner]) =>
    match inner.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
      return .add (← reify atoms (← mkAppOptM ``Nat.cast #[some (mkConst ``Real), none, some a])) (← reify atoms (← mkAppOptM ``Nat.cast #[some (mkConst ``Real), none, some b]))
    | (``HMul.hMul, #[_, _, _, _, a, b]) =>
      return .mul (← reify atoms (← mkAppOptM ``Nat.cast #[some (mkConst ``Real), none, some a])) (← reify atoms (← mkAppOptM ``Nat.cast #[some (mkConst ``Real), none, some b]))
    | (``HPow.hPow, #[_, _, _, _, a, n]) =>
      if let some k ← natOf? n then
        return .pow (← reify atoms (← mkAppOptM ``Nat.cast #[some (mkConst ``Real), none, some a])) k
      atom e
    | _ => atom e
  | (``Int.cast, #[_, _, inner]) =>
    match inner.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
      return .add (← reify atoms (← mkAppOptM ``Int.cast #[some (mkConst ``Real), none, some a])) (← reify atoms (← mkAppOptM ``Int.cast #[some (mkConst ``Real), none, some b]))
    | (``HSub.hSub, #[_, _, _, _, a, b]) =>
      return .sub (← reify atoms (← mkAppOptM ``Int.cast #[some (mkConst ``Real), none, some a])) (← reify atoms (← mkAppOptM ``Int.cast #[some (mkConst ``Real), none, some b]))
    | (``HMul.hMul, #[_, _, _, _, a, b]) =>
      return .mul (← reify atoms (← mkAppOptM ``Int.cast #[some (mkConst ``Real), none, some a])) (← reify atoms (← mkAppOptM ``Int.cast #[some (mkConst ``Real), none, some b]))
    | (``Neg.neg, #[_, _, a]) =>
      return .neg (← reify atoms (← mkAppOptM ``Int.cast #[some (mkConst ``Real), none, some a]))
    | (``HPow.hPow, #[_, _, _, _, a, n]) =>
      if let some k ← natOf? n then
        return .pow (← reify atoms (← mkAppOptM ``Int.cast #[some (mkConst ``Real), none, some a])) k
      atom e
    | _ => atom e
  | (``Rat.cast, #[_, _, inner]) =>
    match inner.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
      return .add (← reify atoms (← mkAppOptM ``Rat.cast #[some (mkConst ``Real), none, some a])) (← reify atoms (← mkAppOptM ``Rat.cast #[some (mkConst ``Real), none, some b]))
    | (``HSub.hSub, #[_, _, _, _, a, b]) =>
      return .sub (← reify atoms (← mkAppOptM ``Rat.cast #[some (mkConst ``Real), none, some a])) (← reify atoms (← mkAppOptM ``Rat.cast #[some (mkConst ``Real), none, some b]))
    | (``HMul.hMul, #[_, _, _, _, a, b]) =>
      return .mul (← reify atoms (← mkAppOptM ``Rat.cast #[some (mkConst ``Real), none, some a])) (← reify atoms (← mkAppOptM ``Rat.cast #[some (mkConst ``Real), none, some b]))
    | (``Neg.neg, #[_, _, a]) =>
      return .neg (← reify atoms (← mkAppOptM ``Rat.cast #[some (mkConst ``Real), none, some a]))
    | (``HPow.hPow, #[_, _, _, _, a, n]) =>
      if let some k ← natOf? n then
        return .pow (← reify atoms (← mkAppOptM ``Rat.cast #[some (mkConst ``Real), none, some a])) k
      atom e
    | (``HDiv.hDiv, #[_, _, _, _, a, b]) =>
      let bCast ← mkAppOptM ``Rat.cast #[some (mkConst ``Real), none, some b]
      if let some q ← ratOf? bCast then
        if q ≠ 0 then return .mul (← reify atoms (← mkAppOptM ``Rat.cast #[some (mkConst ``Real), none, some a])) (.const q⁻¹)
      atom e
    | _ => atom e
  | _ => atom e
where
  atom (e : Expr) : MetaM PExpr := do
    let as ← atoms.get
    for i in [0:as.size] do
      if ← withReducible (isDefEq e as[i]!) then return .var i
    atoms.set (as.push e)
    return .var as.size

partial def _root_.RealFP.SOS.PExpr.vars : PExpr → List ℕ
  | .const _ => []
  | .var i => [i]
  | .add a b | .sub a b | .mul a b => a.vars ++ b.vars
  | .neg a | .pow a _ => a.vars

partial def _root_.RealFP.SOS.PExpr.toE : PExpr → Expr
  | .const q => mkApp (mkConst ``PExpr.const) (toExpr q)
  | .var i => mkApp (mkConst ``PExpr.var) (toExpr i)
  | .add a b => mkApp2 (mkConst ``PExpr.add) a.toE b.toE
  | .sub a b => mkApp2 (mkConst ``PExpr.sub) a.toE b.toE
  | .mul a b => mkApp2 (mkConst ``PExpr.mul) a.toE b.toE
  | .neg a => mkApp (mkConst ``PExpr.neg) a.toE
  | .pow a n => mkApp2 (mkConst ``PExpr.pow) a.toE (toExpr n)

def certE (c : Cert) : Expr :=
  mkApp5 (mkConst ``Cert.mk) (toExpr c.qc) (toExpr c.qsq) (toExpr c.eps) (toExpr c.blocks)
    (toExpr c.qlin)

/-! ### Problem and certificate text -/

def ratStr (q : ℚ) : String := if q.den == 1 then s!"{q.num}" else s!"{q.num}/{q.den}"

def polyStr (p : Poly) : String :=
  " ".intercalate (p.map fun (m, c) => s!"{ratStr c}@{",".intercalate (m.map toString)}")

def problemText (n : Nat) (strict : Bool) (p : Poly) (gs : List Poly) : String :=
  let gl := gs.map fun g => s!"g {polyStr g}\n"
  s!"realfp-sos-problem 1\nvars {n}\ngoal {if strict then "pos" else "nonneg"}\np {polyStr p}\n" ++
    String.join gl

def parsePoly (ts : List String) : Except String Poly :=
  ts.mapM fun t => do
    match t.splitOn "@" with
    | [c, e] =>
      let q ← parseRat c
      let m ← if e.isEmpty then pure [] else (e.splitOn ",").mapM fun s =>
        match s.toNat? with | some k => .ok k | none => .error s!"bad exponent {s}"
      return (m, q)
    | _ => .error s!"bad term {t}"

def parseCert (txt : String) : Except String Cert := do
  let mut c : Cert := { blocks := [] }
  let mut blocks : Array (List ℕ × Array (ℚ × Poly)) := #[]
  for ln in txt.splitOn "\n" do
    let ln := ((ln.splitOn "#").headD "").trimAscii.toString
    if ln.isEmpty then continue
    let ws := (ln.splitOn " ").filter (· ≠ "")
    match ws with
    | "realfp-sos-cert" :: _ => pure ()
    | ["qc", q] => c := { c with qc := ← parseRat q }
    | ["eps", q] => c := { c with eps := ← parseRat q }
    | ["qlin", d, k] =>
      match k.toNat? with
      | some k => c := { c with qlin := c.qlin ++ [(← parseRat d, k)] }
      | none => throw s!"bad constraint index {k}"
    | "qsq" :: d :: ts => c := { c with qsq := c.qsq ++ [(← parseRat d, ← parsePoly ts)] }
    | ["block", k] =>
      let K ← if k == "-" then pure [] else (k.splitOn ",").mapM fun s =>
        match s.toNat? with | some i => .ok i | none => .error s!"bad block {k}"
      blocks := blocks.push (K, #[])
    | "sq" :: d :: ts =>
      if blocks.isEmpty then throw "`sq` before `block`"
      let t := (← parseRat d, ← parsePoly ts)
      blocks := blocks.modify (blocks.size - 1) fun (K, L) => (K, L.push t)
    | _ => throw s!"bad certificate line: {ln}"
  return { c with blocks := blocks.toList.map fun (K, L) => (K, L.toList) }

/-! ### The external tool (optional fallback) -/

/-- Command (and leading arguments) of the `realfp-sos` tool, if found. -/
def findTool : IO (Option (String × Array String)) := do
  let py := (← IO.getEnv "REALFP_SOS_PYTHON").getD "python3"
  if let some p ← IO.getEnv "REALFP_SOS" then
    if ← System.FilePath.pathExists p then
      return some (if p.endsWith ".py" then (py, #[p]) else (p, #[]))
  if let some path ← IO.getEnv "PATH" then
    for d in path.splitOn ":" do
      let p := System.FilePath.mk d / "realfp-sos"
      if ← p.pathExists then return some (p.toString, #[])
  let sp ← Lean.searchPathRef.get
  for d in sp do
    for up in [["..", "..", "..", "..", ".."], ["..", "..", "..", "..", "..", "..", "..", ".."]] do
      let p := up.foldl (· / ·) d / "sos" / "realfp_sos.py"
      if ← p.pathExists then return some (py, #[p.toString])
  return none

def runTool (problem : String) (extra : Array String) : MetaM String := do
  let some (cmd, pre) ← findTool | throwError
    "realfp_sos: no certificate given and the realfp-sos tool was not found (set REALFP_SOS, \
     or give (cert := …)); see docs/SOS.md"
  let (h, path) ← IO.FS.createTempFile
  h.putStr problem; h.flush
  let args := pre ++ #[path.toString] ++ extra
  let out ← IO.Process.output { cmd := cmd, args := args }
  IO.FS.removeFile path
  if out.exitCode != 0 then
    throwError "realfp_sos: the tool found no certificate (exit {out.exitCode}):\n{out.stderr}"
  return out.stdout

/-! ### Tactic options -/

declare_syntax_cat sosOpt
syntax "(" ident " := " str ")" : sosOpt
syntax "(" ident " := " ident ")" : sosOpt
syntax "(" ident " := " num ")" : sosOpt

structure SCfg where
  cert : Option String := none
  args : Array String := #[]
  native : Bool := false
  export? : Option String := none
  timing : Bool := false
  float : Bool := false
  symmetry : Bool := true
  tool : Option Bool := none
  mult : Nat := 0

def parseOpts (opts : Array (TSyntax `sosOpt)) : TacticM SCfg := do
  let mut c : SCfg := {}
  for o in opts do
    match o with
    | `(sosOpt| (cert := $s:str)) => c := { c with cert := some s.getString }
    | `(sosOpt| (args := $s:str)) =>
      c := { c with args := ((s.getString.splitOn " ").filter (· ≠ "")).toArray }
    | `(sosOpt| (problem := $s:str)) => c := { c with export? := some s.getString }
    | `(sosOpt| (native := true)) => c := { c with native := true }
    | `(sosOpt| (native := false)) => c := { c with native := false }
    | `(sosOpt| (timing := true)) => c := { c with timing := true }
    | `(sosOpt| (timing := false)) => c := { c with timing := false }
    | `(sosOpt| (float := true)) => c := { c with float := true }
    | `(sosOpt| (float := false)) => c := { c with float := false }
    | `(sosOpt| (symmetry := true)) => c := { c with symmetry := true }
    | `(sosOpt| (symmetry := false)) => c := { c with symmetry := false }
    | `(sosOpt| (tool := true)) => c := { c with tool := some true }
    | `(sosOpt| (tool := false)) => c := { c with tool := some false }
    | `(sosOpt| (mult := $n:num)) => c := { c with mult := n.getNat }
    | _ => throwErrorAt o "realfp_sos: unknown option"
  return c

/-! ### Constraints from ℝ, ℚ, ℤ, ℕ hypotheses -/

/-- Constraints `(t, proof of 0 ≤ t)` from a proof `h : ty` over `ℝ`, `ℚ`, `ℤ`, or `ℕ`. -/
partial def constraintsOf (h ty : Expr) : MetaM (List (Expr × Expr)) := do
  let ty ← instantiateMVars (← whnfR ty)
  match ty.getAppFnArgs with
  | (``And, #[a, b]) =>
    return (← constraintsOf (← mkAppM ``And.left #[h]) a) ++
      (← constraintsOf (← mkAppM ``And.right #[h]) b)
  | (``LE.le, #[t, _, a, b]) => mkIneq t false a b h
  | (``LT.lt, #[t, _, a, b]) => mkIneq t true a b h
  | (``GE.ge, #[t, _, a, b]) => mkIneq t false b a h
  | (``GT.gt, #[t, _, a, b]) => mkIneq t true b a h
  | (``Eq, #[t, a, b]) =>
    let t ← instantiateMVars t
    if t.isConstOf ``Real then
      return [(← mkAppM ``HSub.hSub #[b, a], ← mkAppM ``nonneg_sub_of_eq #[h]),
        (← mkAppM ``HSub.hSub #[a, b], ← mkAppM ``nonneg_sub_of_eq' #[h])]
    else if t.isConstOf ``Rat then
      let ar ← mkAppOptM ``Rat.cast #[some (mkConst ``Real), none, some a]; let br ← mkAppOptM ``Rat.cast #[some (mkConst ``Real), none, some b]
      return [(← mkAppM ``HSub.hSub #[br, ar], ← mkAppM ``nonneg_sub_of_eq_rat #[h]),
        (← mkAppM ``HSub.hSub #[ar, br], ← mkAppM ``nonneg_sub_of_eq_rat' #[h])]
    else if t.isConstOf ``Int then
      let ar ← mkAppOptM ``Int.cast #[some (mkConst ``Real), none, some a]; let br ← mkAppOptM ``Int.cast #[some (mkConst ``Real), none, some b]
      return [(← mkAppM ``HSub.hSub #[br, ar], ← mkAppM ``nonneg_sub_of_eq_int #[h]),
        (← mkAppM ``HSub.hSub #[ar, br], ← mkAppM ``nonneg_sub_of_eq_int' #[h])]
    else if t.isConstOf ``Nat then
      let ar ← mkAppOptM ``Nat.cast #[some (mkConst ``Real), none, some a]; let br ← mkAppOptM ``Nat.cast #[some (mkConst ``Real), none, some b]
      return [(← mkAppM ``HSub.hSub #[br, ar], ← mkAppM ``nonneg_sub_of_eq_nat #[h]),
        (← mkAppM ``HSub.hSub #[ar, br], ← mkAppM ``nonneg_sub_of_eq_nat' #[h])]
    else return []
  | _ => return []
where
  mkIneq (t : Expr) (strict : Bool) (a b h : Expr) : MetaM (List (Expr × Expr)) := do
    let t ← instantiateMVars t
    if t.isConstOf ``Real then
      let lem := if strict then ``nonneg_sub_of_lt else ``nonneg_sub_of_le
      return [(← mkAppM ``HSub.hSub #[b, a], ← mkAppM lem #[h])]
    else if t.isConstOf ``Rat then
      let ar ← mkAppOptM ``Rat.cast #[some (mkConst ``Real), none, some a]; let br ← mkAppOptM ``Rat.cast #[some (mkConst ``Real), none, some b]
      let lem := if strict then ``nonneg_sub_of_lt_rat else ``nonneg_sub_of_le_rat
      return [(← mkAppM ``HSub.hSub #[br, ar], ← mkAppM lem #[h])]
    else if t.isConstOf ``Int then
      let ar ← mkAppOptM ``Int.cast #[some (mkConst ``Real), none, some a]; let br ← mkAppOptM ``Int.cast #[some (mkConst ``Real), none, some b]
      let lem := if strict then ``nonneg_sub_of_lt_int else ``nonneg_sub_of_le_int
      return [(← mkAppM ``HSub.hSub #[br, ar], ← mkAppM lem #[h])]
    else if t.isConstOf ``Nat then
      let ar ← mkAppOptM ``Nat.cast #[some (mkConst ``Real), none, some a]; let br ← mkAppOptM ``Nat.cast #[some (mkConst ``Real), none, some b]
      let lem := if strict then ``nonneg_sub_of_lt_nat else ``nonneg_sub_of_le_nat
      return [(← mkAppM ``HSub.hSub #[br, ar], ← mkAppM lem #[h])]
    else return []

def proveBy (goal : MVarId) (tac : Syntax) : TacticM Unit := do
  let gs ← Tactic.run goal (evalTactic tac)
  unless gs.isEmpty do throwError "realfp_sos: could not prove {goal}"

def evalTacE : TacticM Syntax :=
  `(tactic| (simp only [PExpr.eval, envOf, List.getD_cons_zero,
      List.getD_cons_succ]; try push_cast; try ring))

/-- The constraint hypotheses `∀ g ∈ gs, 0 ≤ g.eval env`. -/
def hypsProof (env : Expr) (gs : Array (PExpr × Expr × Expr)) : TacticM Expr := do
  let evalTac ← evalTacE
  let mut hg := mkApp (mkConst ``all_nil) env
  for (g, t, pf) in gs.reverse do
    let heTy ← mkEq (mkApp2 (mkConst ``PExpr.eval) env g.toE) t
    let he ← mkFreshExprMVar heTy
    proveBy he.mvarId! evalTac
    hg ← mkAppM ``all_cons #[he, pf, hg]
  return hg

/-- Format a `Try this:` suggestion for `realfp_sos?`. -/
def formatSuggestion (cfg : SCfg) (hyps : Option (Array Term)) (certTxt : String) :
    TacticM String := do
  let mut parts : Array String := #["realfp_sos"]
  if cfg.native then parts := parts.push "(native := true)"
  if cfg.float && (certTxt.splitOn "realfp-sos-gram").length == 1 then
    parts := parts.push "(float := true)"
  if let some hs := hyps then
    let mut hStrs : Array String := #[]
    for h in hs do
      let fmt ← PrettyPrinter.ppTerm h
      hStrs := hStrs.push fmt.pretty
    parts := parts.push s!"[{", ".intercalate hStrs.toList}]"
  let cleanLines := (certTxt.splitOn "\n").filter (· ≠ "")
  let body := "\n".intercalate cleanLines
  parts := parts.push s!"(cert := \"{body}\")"
  return " ".intercalate parts.toList

/-- Lift a goal over `ℕ`, `ℤ`, or `ℚ` to `ℝ`. Leaves `ℝ` goals unchanged. -/
def liftGoalToReal : TacticM Unit := do
  let goal ← getMainGoal
  let tgt ← goal.withContext do instantiateMVars (← whnfR (← goal.getType))
  let liftWith (lem : Name) : TacticM Unit := do
    let newGoals ← goal.apply (mkConst lem)
    replaceMainGoal newGoals
    evalTactic (← `(tactic| try push_cast))
  match tgt.getAppFnArgs with
  | (``LE.le, #[t, _, _, _]) =>
    let t ← instantiateMVars t
    if t.isConstOf ``Rat then liftWith ``le_of_rat_cast
    else if t.isConstOf ``Int then liftWith ``le_of_int_cast
    else if t.isConstOf ``Nat then liftWith ``le_of_nat_cast
  | (``LT.lt, #[t, _, _, _]) =>
    let t ← instantiateMVars t
    if t.isConstOf ``Rat then liftWith ``lt_of_rat_cast
    else if t.isConstOf ``Int then liftWith ``lt_of_int_cast
    else if t.isConstOf ``Nat then liftWith ``lt_of_nat_cast
  | (``GE.ge, #[t, _, _, _]) =>
    let t ← instantiateMVars t
    if t.isConstOf ``Rat then liftWith ``le_of_rat_cast
    else if t.isConstOf ``Int then liftWith ``le_of_int_cast
    else if t.isConstOf ``Nat then liftWith ``le_of_nat_cast
  | (``GT.gt, #[t, _, _, _]) =>
    let t ← instantiateMVars t
    if t.isConstOf ``Rat then liftWith ``lt_of_rat_cast
    else if t.isConstOf ``Int then liftWith ``lt_of_int_cast
    else if t.isConstOf ``Nat then liftWith ``lt_of_nat_cast
  | _ => pure ()

/-- Gram-matrix certificates (`realfp-sos-gram 1`), checked by `native_decide`. -/
def gramCore (cfg : SCfg) (stx? : Option Syntax) (hyps : Option (Array Term))
    (goal : MVarId) (a b : Expr) (strict : Bool)
    (atoms : IO.Ref (Array Expr)) (p : PExpr) (gs : Array (PExpr × Expr × Expr))
    (certTxt : String) (fromTool : Bool) (solveMs : Nat := 0)
    (symNote : Option String := none) : TacticM Unit := do
  let gsP := gs.toList.map (·.1)
  let some c := parseGCert? certTxt | throwError "realfp_sos: bad realfp-sos-gram certificate"
  if strict && !(decide (0 < c.base.eps)) then
    throwError "realfp_sos: the goal is strict but the certificate has eps = {c.base.eps} (need > 0)"
  unless c.base.signsOk do throwError "realfp_sos: a sign in the certificate is wrong"
  for (blk, k) in c.grams.zipIdx do
    unless blk.psdF do
      throwError "realfp_sos: Gram block {k} ({blk.r}×{blk.r}) is not proved positive definite \
        (interval Cholesky failed; the matrix may be singular — use the exact certificate)"
  unless (c.residual p.toPoly (gsP.map PExpr.toPoly)).all (fun t => t.2 == 0) do
    throwError "realfp_sos: the certificate does not check (q·p ≠ eps + Σ g σ)"
  if let some stx := stx? then
    let sugg ← formatSuggestion cfg hyps certTxt
    Lean.Meta.Tactic.TryThis.addSuggestion stx { suggestion := .string sugg }
  else if fromTool then
    let txt := (certTxt.splitOn "\n").filter (· ≠ "")
    logInfo m!"realfp_sos: Gram certificate from realfp-sos ({c.grams.map (·.r)} Gram blocks). \
      To check it without the tool:\n  realfp_sos (cert := \"{"\n".intercalate txt}\")"
  let env := mkApp (mkConst ``envOf) (listE (mkConst ``Real) (← atoms.get).toList)
  let pE := p.toE
  let gsE := listE (mkConst ``PExpr) (gs.toList.map (·.1.toE))
  let sE := toExpr certTxt
  let chk := if strict then ``GCert.checkPosText else ``GCert.checkText
  let hc ← mkFreshExprMVar (← mkEq (mkApp3 (mkConst chk) sE pE gsE) (mkConst ``Bool.true))
  let t0 ← IO.monoMsNow
  proveBy hc.mvarId! (← `(tactic| native_decide))
  let t1 ← IO.monoMsNow
  let hg ← hypsProof env gs
  let ba ← mkAppM ``HSub.hSub #[b, a]
  let he ← mkFreshExprMVar (← mkEq (mkApp2 (mkConst ``PExpr.eval) env pE) ba)
  proveBy he.mvarId! (← evalTacE)
  let t2 ← IO.monoMsNow
  if cfg.timing then
    let symStr := match symNote with | some s => s!", {s}" | none => ""
    logInfo m!"realfp_sos: {(← Term.getDeclName?).getD .anonymous}: solve {solveMs} ms, \
      Gram check {t1 - t0} ms, polynomial identities {t2 - t1} ms{symStr}"
  let pf ← mkAppOptM (if strict then ``lt_of_gcert else ``le_of_gcert)
    #[sE, pE, gsE, env, hc, hg, a, b, he]
  goal.assign pf
  replaceMainGoal []

def sosCore (cfg : SCfg) (hyps : Option (Array Term)) (stx? : Option Syntax := none) :
    TacticM Unit := do
  evalTactic (← `(tactic| intros))
  evalTactic (← `(tactic| try simp only [Set.mem_Icc, Set.mem_Ioo, Set.mem_Ico, Set.mem_Ioc,
    Set.mem_Ici, Set.mem_Iic, Set.mem_Ioi, Set.mem_Iio] at *))
  liftGoalToReal
  let goal ← getMainGoal
  goal.withContext do
  let tgt ← instantiateMVars (← whnfR (← goal.getType))
  let (a, b, strict) ← match tgt.getAppFnArgs with
    | (``LE.le, #[_, _, a, b]) => pure (a, b, false)
    | (``LT.lt, #[_, _, a, b]) => pure (a, b, true)
    | (``GE.ge, #[_, _, a, b]) => pure (b, a, false)
    | (``GT.gt, #[_, _, a, b]) => pure (b, a, true)
    | _ => throwError "realfp_sos: the goal must be `a ≤ b`, `a < b`, `a ≥ b` or `a > b` over ℝ, ℚ, ℤ, or ℕ"
  unless ← isReal a do
    throwError "realfp_sos: the goal is not over ℝ, ℚ, ℤ, or ℕ"
  let atoms ← IO.mkRef (#[] : Array Expr)
  let pa ← reify atoms a
  let pb ← reify atoms b
  let p := PExpr.sub pb pa
  let nGoal := (← atoms.get).size
  -- constraints from hypotheses
  let mut cands : List (Expr × Expr) := []
  match hyps with
  | some hs =>
    for h in hs do
      let e ← Term.elabTerm h none
      cands := cands ++ (← constraintsOf e (← inferType e))
  | none =>
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      cands := cands ++ (← constraintsOf d.toExpr d.type)
  let mut gs : Array (PExpr × Expr × Expr) := #[]
  for (t, pf) in cands do
    let saved ← atoms.get
    let g ← reify atoms t
    if hyps.isNone && (← atoms.get).size > nGoal then
      atoms.set saved  -- a hypothesis about other quantities: skip it
      continue
    if g.vars.isEmpty then continue
    gs := gs.push (g, t, pf)
  -- Automatic nonnegativity constraints for ℕ atoms: (n : ℝ) ≥ 0
  let curAtoms ← atoms.get
  for i in [0:curAtoms.size] do
    let atExpr := curAtoms[i]!
    match atExpr.getAppFnArgs with
    | (``Nat.cast, #[_, _, inner]) =>
      let pf ← pure (mkApp (mkConst ``nat_cast_nonneg_real) inner)
      gs := gs.push (.var i, atExpr, pf)
    | _ => pure ()
  let n := (← atoms.get).size
  let gsP := gs.toList.map (·.1)
  let pPoly := p.toPoly
  let gsPoly := gsP.map PExpr.toPoly
  let probTxt := problemText n strict pPoly gsPoly
  if let some f := cfg.export? then
    IO.FS.writeFile (← relPath f) probTxt
    throwError "realfp_sos: problem written to {f} ({n} variables, {gs.size} constraints)"
  -- obtain certificate (inline/file, in-Lean solver, or external tool)
  let toolArgs := if cfg.float && !cfg.args.contains "--gram" then cfg.args.push "--gram"
    else cfg.args
  let runInLean : MetaM (Except String (String × Nat × String)) := do
    let sCfg : Solve.SolveConfig := {
      useSymmetry := cfg.symmetry
      multDeg := cfg.mult
      wantGram := cfg.float
    }
    let ts0 ← IO.monoMsNow
    let out := Solve.solveSOS pPoly gsPoly n strict sCfg
    let ts1 ← IO.monoMsNow
    match out with
    | .exact cert sym iters =>
      let txt := Solve.certToText cert
      let note := s!"in-Lean ({iters} iters, sym={sym.desc} {sym.origSizes}→{sym.reducedSizes})"
      return .ok (txt, ts1 - ts0, note)
    | .gram gcert sym iters =>
      let txt := Solve.gcertToText gcert
      let note := s!"in-Lean Gram ({iters} iters, sym={sym.desc} {sym.origSizes}→{sym.reducedSizes})"
      return .ok (txt, ts1 - ts0, note)
    | .failed msg => return .error msg

  let solveSearch : MetaM (String × Bool × Nat × Option String) := do
    if cfg.tool == some true || !cfg.args.isEmpty then
      let t ← runTool probTxt toolArgs
      return (t, true, 0, some "external tool")
    match ← runInLean with
    | .ok (txt, ms, note) => return (txt, false, ms, some note)
    | .error leanErr =>
      if cfg.tool == some false then
        throwError "realfp_sos: in-Lean solver failed: {leanErr}"
      match ← findTool with
      | some _ =>
        let t ← runTool probTxt toolArgs
        return (t, true, 0, some "external tool fallback")
      | none =>
        throwError "realfp_sos: in-Lean solver failed ({leanErr}), and no external realfp-sos tool was found"

  let (certTxt, fromTool, solveMs, symNote) ← match cfg.cert with
    | some s =>
      if (s.splitOn "realfp-sos-cert").length > 1 || (s.splitOn "realfp-sos-gram").length > 1 then
        pure (s, false, 0, none)
      else do
        let f ← relPath s
        if ← f.pathExists then pure (← IO.FS.readFile f, false, 0, none)
        else
          let (t, _, ms, note) ← solveSearch
          IO.FS.writeFile f t
          logInfo m!"realfp_sos: certificate written to {s}"
          pure (t, false, ms, note)
    | none => solveSearch

  if (certTxt.splitOn "realfp-sos-gram").length > 1 then
    gramCore cfg stx? hyps goal a b strict atoms p gs certTxt fromTool solveMs symNote
    return
  let cert ← match parseCert certTxt with
    | .ok c => pure c
    | .error e => throwError "realfp_sos: bad certificate: {e}"
  if strict && !(decide (0 < cert.eps)) then
    throwError "realfp_sos: the goal is strict but the certificate has eps = {cert.eps} (need > 0)"
  -- quick evaluation before the kernel check
  unless cert.check p gsP do
    throwError "realfp_sos: the certificate does not check (q·p ≠ eps + Σ g σ, or a sign is wrong)"
  if let some stx := stx? then
    let sugg ← formatSuggestion cfg hyps certTxt
    Lean.Meta.Tactic.TryThis.addSuggestion stx { suggestion := .string sugg }
  else if fromTool then
    let squares := cert.qsq.length + (cert.blocks.map (·.2.length)).sum
    let txt := (certTxt.splitOn "\n").filter (· ≠ "")
    logInfo m!"realfp_sos: certificate from realfp-sos ({squares} squares). \
      To check it without the tool:\n  realfp_sos (cert := \"{"\n".intercalate txt}\")"
  -- proof
  let env := mkApp (mkConst ``envOf) (listE (mkConst ``Real) (← atoms.get).toList)
  let pE := p.toE
  let gsE := listE (mkConst ``PExpr) (gs.toList.map (·.1.toE))
  let cE := certE cert
  let checkTy ← mkEq (mkApp3 (mkConst ``Cert.check) cE pE gsE) (mkConst ``Bool.true)
  let hc ← mkFreshExprMVar checkTy
  let t0 ← IO.monoMsNow
  if cfg.native then proveBy hc.mvarId! (← `(tactic| native_decide))
  else proveBy hc.mvarId! (← `(tactic| decide +kernel))
  let t1 ← IO.monoMsNow
  let evalTac ← evalTacE
  -- hypotheses
  let mut hg := mkApp (mkConst ``all_nil) env
  for (g, t, pf) in gs.reverse do
    let heTy ← mkEq (mkApp2 (mkConst ``PExpr.eval) env g.toE) t
    let he ← mkFreshExprMVar heTy
    proveBy he.mvarId! evalTac
    hg ← mkAppM ``all_cons #[he, pf, hg]
  let ba ← mkAppM ``HSub.hSub #[b, a]
  let he ← mkFreshExprMVar (← mkEq (mkApp2 (mkConst ``PExpr.eval) env pE) ba)
  proveBy he.mvarId! evalTac
  let t2 ← IO.monoMsNow
  if cfg.timing then
    let symStr := match symNote with | some s => s!", {s}" | none => ""
    logInfo m!"realfp_sos: {(← Term.getDeclName?).getD .anonymous}: solve {solveMs} ms, \
      check {t1 - t0} ms, polynomial identities {t2 - t1} ms{symStr}"
  let pf ← if strict then do
      let hepsTy ← mkEq (← mkDecide (← mkAppM ``LT.lt #[toExpr (0 : ℚ), toExpr cert.eps]))
        (mkConst ``Bool.true)
      let heps ← mkFreshExprMVar hepsTy
      proveBy heps.mvarId! (← `(tactic| decide +kernel))
      mkAppOptM ``lt_of_cert #[cE, pE, gsE, env, hc, heps, hg, a, b, he]
    else
      mkAppOptM ``le_of_cert #[cE, pE, gsE, env, hc, hg, a, b, he]
  goal.assign pf
  replaceMainGoal []

/-- Prove a polynomial inequality over `ℝ`, `ℚ`, `ℤ`, or `ℕ` with an exact sum-of-squares
certificate (see the module docstring and `docs/SOS.md`). -/
syntax (name := realfpSos) "realfp_sos" (ppSpace sosOpt)* (" [" term,* "]")? (ppSpace sosOpt)* :
  tactic

/-- Like `realfp_sos`, and emits a `Try this: realfp_sos (cert := "...")` suggestion so future
builds check the certificate directly without re-running numerical search. -/
syntax (name := realfpSos?) "realfp_sos?" (ppSpace sosOpt)* (" [" term,* "]")? (ppSpace sosOpt)* :
  tactic

@[tactic realfpSos] def evalRealfpSos : Tactic := fun stx => do
  match stx with
  | `(tactic| realfp_sos $opts:sosOpt* $[[$hs,*]]? $opts':sosOpt*) =>
    let cfg ← parseOpts (opts ++ opts')
    sosCore cfg (hs.map (·.getElems)) none
  | _ => throwUnsupportedSyntax

@[tactic realfpSos?] def evalRealfpSos? : Tactic := fun stx => do
  match stx with
  | `(tactic| realfp_sos? $opts:sosOpt* $[[$hs,*]]? $opts':sosOpt*) =>
    let cfg ← parseOpts (opts ++ opts')
    sosCore cfg (hs.map (·.getElems)) (some stx)
  | _ => throwUnsupportedSyntax

end Tac
end RealFP.SOS
