/-
`realfp_lp`: linear inequalities over `ℝ` by exact LP (Farkas / weak-duality) certificates
(`docs/LP.md`).

```
example (x y : ℝ) (h₁ : x ≤ 2) (h₂ : y ≤ 3) (h₃ : x + 2 * y ≤ 7) : x + y ≤ 9 / 2 := by
  realfp_lp
example (x y : ℝ) (h₁ : x + y ≤ 1) (h₂ : 1 ≤ x) (h₃ : 1 ≤ y) : False := by realfp_lp
```

Goal shapes (after `intros`): `a ≤ b`, `a < b`, `a ≥ b`, `a > b`, `a = b` (two certificates),
`False`, and negations (`¬ P`, `a ≠ b`: the negated statement becomes a hypothesis), over `ℝ`,
with `a`, `b` linear: `+`, `-`, rational numerals, multiplication by and division by a rational
numeral. Any other subterm (`x * y`, `Real.sqrt 2`, `f x`) is treated as a variable.
Hypotheses `a ≤ b`, `a < b`, `a = b`, `a ≥ b`, `a > b`, `x ∈ Set.Icc a b` (and the other
intervals) and conjunctions of these are the constraints; `realfp_lp [h₁, h₂]` uses exactly
the listed proofs instead.

The certificate (multipliers `y`, untrusted) comes from
* `(cert := "realfp-lp-cert 1\ny 1/2 0 1/2")` (or just `"y 1/2 0 1/2"`): inline text, or
  `(cert := "file")` (path relative to the current file; if the file is missing, the tool is run
  and the file written);
* otherwise the `realfp-lp` tool (`lp/realfp_lp.py`, Python standard library only): `$REALFP_LP`,
  then `realfp-lp` on `PATH`, then `python3 lp/realfp_lp.py` in the realfp checkout.
  `(problem := "file")` writes the problem file and stops.

The certificate is checked by `decide +kernel` (`RealFP.LP.checkL`, sound by
`RealFP.LP.checkL_sound`): only Lean's kernel is trusted; no `native_decide`.
-/
import RealFPMathlib.LP.Basic
import RealFPMathlib.LP.FloatRows
import RealFPMathlib.SOS.Tactic
import RealFPMathlib.Trust

open Lean Meta Elab Tactic

namespace RealFP.LP

/-- The point given by a list of atoms. -/
def envOf (l : List ℝ) (i : ℕ) : ℝ := l.getD i 0

/-! ### Proof-producing reification lemmas -/

section
variable {x : ℕ → ℝ}

theorem eval_const_eq {q : ℚ} {a : ℝ} (h : (q : ℝ) = a) : (LExpr.const q).eval x = a := h
theorem eval_var_eq {i : ℕ} {a : ℝ} (h : x i = a) : (LExpr.var i).eval x = a := h
theorem eval_add_eq {A B : LExpr} {a b : ℝ} (ha : A.eval x = a) (hb : B.eval x = b) :
    (LExpr.add A B).eval x = a + b := by simp only [LExpr.eval, ha, hb]
theorem eval_sub_eq {A B : LExpr} {a b : ℝ} (ha : A.eval x = a) (hb : B.eval x = b) :
    (LExpr.sub A B).eval x = a - b := by simp only [LExpr.eval, ha, hb]
theorem eval_neg_eq {A : LExpr} {a : ℝ} (ha : A.eval x = a) :
    (LExpr.neg A).eval x = -a := by simp only [LExpr.eval, ha]
theorem eval_smul_left {q : ℚ} {A : LExpr} {c a : ℝ} (hq : (q : ℝ) = c) (ha : A.eval x = a) :
    (LExpr.smul q A).eval x = c * a := by simp only [LExpr.eval, ha, hq]
theorem eval_smul_right {q : ℚ} {A : LExpr} {c a : ℝ} (hq : (q : ℝ) = c) (ha : A.eval x = a) :
    (LExpr.smul q A).eval x = a * c := by simp only [LExpr.eval, ha, hq, mul_comm]
theorem eval_div_eq {q : ℚ} {A : LExpr} {c a : ℝ} (hq : (q : ℝ) = c⁻¹) (ha : A.eval x = a) :
    (LExpr.smul q A).eval x = a / c := by simp only [LExpr.eval, ha, hq, div_eq_mul_inv, mul_comm]

theorem holds_le {A B : LExpr} {a b : ℝ} (ha : A.eval x = a) (hb : B.eval x = b) (h : a ≤ b) :
    (LCons.mk A B .le).holds x := by unfold LCons.holds; rw [ha, hb]; exact h
theorem holds_lt {A B : LExpr} {a b : ℝ} (ha : A.eval x = a) (hb : B.eval x = b) (h : a < b) :
    (LCons.mk A B .lt).holds x := by unfold LCons.holds; rw [ha, hb]; exact h
theorem holds_eq {A B : LExpr} {a b : ℝ} (ha : A.eval x = a) (hb : B.eval x = b) (h : a = b) :
    (LCons.mk A B .eq).holds x := by unfold LCons.holds; rw [ha, hb]; exact h

theorem all_nil : ∀ c ∈ ([] : List LCons), c.holds x := by simp
theorem all_cons {c : LCons} {cs : List LCons} (h : c.holds x) (hs : ∀ c ∈ cs, c.holds x) :
    ∀ d ∈ c :: cs, d.holds x := by
  intro d hd
  rcases List.mem_cons.1 hd with rfl | hd
  · exact h
  · exact hs d hd

theorem le_of_checkL {hs : List LCons} {A B : LExpr} {ys : List ℚ} {a b : ℝ}
    (h : checkL hs ⟨A, B, .le⟩ ys = true) (hx : ∀ c ∈ hs, c.holds x)
    (ha : A.eval x = a) (hb : B.eval x = b) : a ≤ b := by
  have := checkL_sound h x hx
  unfold LCons.holds at this; rw [ha, hb] at this; exact this

theorem lt_of_checkL {hs : List LCons} {A B : LExpr} {ys : List ℚ} {a b : ℝ}
    (h : checkL hs ⟨A, B, .lt⟩ ys = true) (hx : ∀ c ∈ hs, c.holds x)
    (ha : A.eval x = a) (hb : B.eval x = b) : a < b := by
  have := checkL_sound h x hx
  unfold LCons.holds at this; rw [ha, hb] at this; exact this

theorem false_of_checkL {hs : List LCons} {ys : List ℚ}
    (h : checkL hs ⟨.const 0, .const 0, .lt⟩ ys = true) (hx : ∀ c ∈ hs, c.holds x) : False := by
  have := checkL_sound h x hx
  simp [LCons.holds, LExpr.eval] at this

end

namespace Tac

open RealFP.SOS.Tac (ratOf? relPath parseRat listE isReal)

/-! ### Reification (two passes: atoms, then proofs against the final point) -/

/-- Reified tree of a linear real expression, remembering how each node matched. -/
inductive Node where
  | const (q : ℚ) (e : Expr)
  | atom (i : ℕ) (e : Expr)
  | add (a b : Node) | sub (a b : Node) | neg (a : Node)
  | smulL (q : ℚ) (c : Expr) (a : Node)   -- c * a
  | smulR (q : ℚ) (c : Expr) (a : Node)   -- a * c
  | div (q : ℚ) (c : Expr) (a : Node)     -- a / c, q = 1 / c
  deriving Inhabited

partial def reify (atoms : IO.Ref (Array Expr)) (e : Expr) : MetaM Node := do
  let e ← instantiateMVars e
  if let some q ← ratOf? e then return .const q e
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => return .add (← reify atoms a) (← reify atoms b)
  | (``HSub.hSub, #[_, _, _, _, a, b]) => return .sub (← reify atoms a) (← reify atoms b)
  | (``Neg.neg, #[_, _, a]) => return .neg (← reify atoms a)
  | (``HMul.hMul, #[_, _, _, _, a, b]) =>
    if let some q ← ratOf? a then return .smulL q a (← reify atoms b)
    if let some q ← ratOf? b then return .smulR q b (← reify atoms a)
    atom e
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) =>
    if let some q ← ratOf? b then
      if q ≠ 0 then return .div q⁻¹ b (← reify atoms a)
    atom e
  | _ => atom e
where
  atom (e : Expr) : MetaM Node := do
    let as ← atoms.get
    -- syntactic match first (fast), then up to reducible defeq
    if let some i := as.findIdx? (· == e) then return .atom i e
    for i in [0:as.size] do
      if ← withReducible (isDefEq e as[i]!) then return .atom i e
    atoms.set (as.push e)
    return .atom as.size e

def Node.toL : Node → LExpr
  | .const q _ => .const q
  | .atom i _ => .var i
  | .add a b => .add a.toL b.toL
  | .sub a b => .sub a.toL b.toL
  | .neg a => .neg a.toL
  | .smulL q _ a | .smulR q _ a | .div q _ a => .smul q a.toL

partial def _root_.RealFP.LP.LExpr.toE : LExpr → Expr
  | .const q => mkApp (mkConst ``LExpr.const) (toExpr q)
  | .var i => mkApp (mkConst ``LExpr.var) (toExpr i)
  | .add a b => mkApp2 (mkConst ``LExpr.add) a.toE b.toE
  | .sub a b => mkApp2 (mkConst ``LExpr.sub) a.toE b.toE
  | .neg a => mkApp (mkConst ``LExpr.neg) a.toE
  | .smul q a => mkApp2 (mkConst ``LExpr.smul) (toExpr q) a.toE

def kindE : Kind → Expr
  | .le => mkConst ``Kind.le
  | .lt => mkConst ``Kind.lt
  | .eq => mkConst ``Kind.eq

def _root_.RealFP.LP.LCons.toE (c : LCons) : Expr :=
  mkApp3 (mkConst ``LCons.mk) c.lhs.toE c.rhs.toE (kindE c.kind)

/-- Proof of `((q : ℚ) : ℝ) = c` (by `norm_num`, cached). -/
def castEq (cache : IO.Ref (Std.HashMap (ℚ × Expr) Expr)) (q : ℚ) (c : Expr) : TacticM Expr := do
  if let some p := (← cache.get)[(q, c)]? then return p
  let ty ← mkEq (← mkAppOptM ``Rat.cast #[mkConst ``Real, none, toExpr q]) c
  let m ← mkFreshExprMVar ty
  let gs ← Tactic.run m.mvarId! (evalTactic (← `(tactic| norm_num)))
  unless gs.isEmpty do throwError "realfp_lp: could not prove {ty}"
  let p ← instantiateMVars m
  cache.modify (·.insert (q, c) p)
  return p

/-- Proof of `n.toL.eval x = e` (built node by node; linear in the size of `e`). -/
partial def evalPf (x : Expr) (cache : IO.Ref (Std.HashMap (ℚ × Expr) Expr)) :
    Node → TacticM Expr
  | .const q e => do mkAppOptM ``eval_const_eq #[x, toExpr q, e, ← castEq cache q e]
  | .atom i e => do
    mkAppOptM ``eval_var_eq #[x, toExpr i, e,
      ← mkExpectedTypeHint (← mkEqRefl e) (← mkEq (mkApp x (toExpr i)) e)]
  | .add a b => do mkAppM ``eval_add_eq #[← evalPf x cache a, ← evalPf x cache b]
  | .sub a b => do mkAppM ``eval_sub_eq #[← evalPf x cache a, ← evalPf x cache b]
  | .neg a => do mkAppM ``eval_neg_eq #[← evalPf x cache a]
  | .smulL q c a => do mkAppM ``eval_smul_left #[← castEq cache q c, ← evalPf x cache a]
  | .smulR q c a => do mkAppM ``eval_smul_right #[← castEq cache q c, ← evalPf x cache a]
  | .div q c a => do
    mkAppM ``eval_div_eq #[← castEq cache q (← mkAppM ``Inv.inv #[c]), ← evalPf x cache a]

/-! ### Problem and certificate text -/

def ratStr (q : ℚ) : String := if q.den == 1 then s!"{q.num}" else s!"{q.num}/{q.den}"

def kindStr : Kind → String
  | .le => "le" | .lt => "lt" | .eq => "eq"

def rowStr (r : Row) : String :=
  let ts := (r.coef.zipIdx.filter (·.1 ≠ 0)).map fun (c, j) => s!" {j}:{ratStr c}"
  s!"{kindStr r.kind} {ratStr r.rhs}{String.join ts}"

def problemText (n : ℕ) (hs : List LCons) (g : LCons) (names : List String := []) : String :=
  s!"realfp-lp-problem 1\nvars {n}\n" ++
    String.join (names.zipIdx.map fun (s, j) => s!"name {j} {s}\n") ++ String.join (hs.map fun c => s!"row {rowStr c.toRow}\n") ++
    s!"goal {rowStr g.toRow}\n"

/-- The certificates in a text: one `y …` line each (an `=` goal needs two: `≤`, then `≥`). -/
def parseCert (txt : String) : Except String (List (List ℚ)) := do
  let mut out : Array (List ℚ) := #[]
  for ln in txt.splitOn "\n" do
    let ln := ((ln.splitOn "#").headD "").trimAscii.toString
    if ln.isEmpty then continue
    let ws := (ln.splitOn " ").filter (· ≠ "")
    match ws with
    | "realfp-lp-cert" :: _ => pure ()
    | "y" :: qs => out := out.push (← qs.mapM parseRat)
    | _ => throw s!"bad certificate line: {ln}"
  return out.toList

/-! ### The tool -/

def findTool : IO (Option (String × Array String)) := do
  let py := (← IO.getEnv "REALFP_LP_PYTHON").getD "python3"
  if let some p ← IO.getEnv "REALFP_LP" then
    if ← System.FilePath.pathExists p then
      return some (if p.endsWith ".py" then (py, #[p]) else (p, #[]))
  if let some path ← IO.getEnv "PATH" then
    for d in path.splitOn ":" do
      let p := System.FilePath.mk d / "realfp-lp"
      if ← p.pathExists then return some (p.toString, #[])
  let sp ← Lean.searchPathRef.get
  for d in sp do
    for up in [["..", "..", "..", "..", ".."], ["..", "..", "..", "..", "..", "..", "..", ".."]] do
      let p := up.foldl (· / ·) d / "lp" / "realfp_lp.py"
      if ← p.pathExists then return some (py, #[p.toString])
  return none

/-- Run a search tool; friendly errors when the program cannot start or a Python module is
missing. `who` is the tactic name, `toolEnv`/`pyEnv` the environment variables that select the
tool and its Python (named in the messages). -/
def runProc (who _toolEnv pyEnv : String) (cmd : String) (args : Array String) : MetaM String := do
  let out ← try IO.Process.output { cmd := cmd, args := args }
    catch e => throwError "{who}: could not run `{cmd}` ({e.toMessageData}). Set {pyEnv} to a Python 3 \
      that can run the tool (default `python3`), or give (cert := …)"
  if out.exitCode != 0 then
    let msg := out.stderr.trimAscii.toString
    let pre := who.replace "realfp_" "realfp-" ++ ": "
    let msg := if msg.startsWith pre then (msg.drop pre.length).toString else msg
    let hint := if (msg.splitOn "No module named").length > 1 then
        s!" (install the missing package, or set {pyEnv} to a Python that has it)"
      else if (msg.splitOn "could not execute").length > 1 then
        s!" (the program `{cmd}` could not be started: set {pyEnv} to a Python 3 that can run the \
          tool, default `python3`; or give (cert := …))"
      else ""
    throwError "{who}: {msg}{hint}"
  return out.stdout

def toolMissing (who toolEnv pyEnv tool script : String) : MetaM Unit :=
  throwError "{who}: no certificate given and the {tool} tool was not found. Set {toolEnv} to \
    {script} (and {pyEnv} to the Python 3 that runs it, default `python3`), or put `{tool}` on \
    PATH, or give (cert := …); see docs/{if who == "realfp_sdp" then "SDP" else "LP"}.md"

def runTool (problem : String) (args : Array String := #[]) : MetaM String := do
  let some (cmd, pre) ← findTool | do
    toolMissing "realfp_lp" "REALFP_LP" "REALFP_LP_PYTHON" "realfp-lp" "lp/realfp_lp.py"
    return ""
  let (h, path) ← IO.FS.createTempFile
  h.putStr problem; h.flush
  try runProc "realfp_lp" "REALFP_LP" "REALFP_LP_PYTHON" cmd (pre ++ #[path.toString] ++ args)
  finally IO.FS.removeFile path

/-! ### The tactic -/

declare_syntax_cat lpOpt
syntax "(" ident " := " str ")" : lpOpt
syntax "(" ident " := " ident ")" : lpOpt

structure LCfg where
  cert : Option String := none
  export? : Option String := none
  timing : Bool := false
  quiet : Bool := false
  /-- Log the checked interval bound of each float/interval certificate (`(bound := true)`). -/
  showBound : Bool := false
  /-- `some true`: float mode; `some false`: exact only; `none`: automatic. -/
  float : Option Bool := none

def parseOpts (opts : Array (TSyntax `lpOpt)) : TacticM LCfg := do
  let mut c : LCfg := {}
  for o in opts do
    match o with
    | `(lpOpt| (cert := $s:str)) => c := { c with cert := some s.getString }
    | `(lpOpt| (problem := $s:str)) => c := { c with export? := some s.getString }
    | `(lpOpt| (timing := true)) => c := { c with timing := true }
    | `(lpOpt| (quiet := true)) => c := { c with quiet := true }
    | `(lpOpt| (bound := true)) => c := { c with showBound := true }
    | `(lpOpt| (float := true)) => c := { c with float := some true }
    | `(lpOpt| (float := false)) => c := { c with float := some false }
    | _ => throwErrorAt o "realfp_lp: unknown option"
  return c

/-- Constraints `(lhs, rhs, kind, proof of lhs kind rhs)` from a proof `h : ty`. -/
partial def constraintsOf (h ty : Expr) : MetaM (List (Expr × Expr × Kind × Expr)) := do
  let ty ← instantiateMVars (← whnfR ty)
  match ty.getAppFnArgs with
  | (``And, #[a, b]) =>
    return (← constraintsOf (← mkAppM ``And.left #[h]) a) ++
      (← constraintsOf (← mkAppM ``And.right #[h]) b)
  | (``LE.le, #[_, _, a, b]) => if ← isReal a then return [(a, b, .le, h)] else return []
  | (``LT.lt, #[_, _, a, b]) => if ← isReal a then return [(a, b, .lt, h)] else return []
  | (``GE.ge, #[_, _, a, b]) => if ← isReal a then return [(b, a, .le, h)] else return []
  | (``GT.gt, #[_, _, a, b]) => if ← isReal a then return [(b, a, .lt, h)] else return []
  | (``Eq, #[t, a, b]) =>
    if (← instantiateMVars t).isConstOf ``Real then return [(a, b, .eq, h)] else return []
  | _ => return []

/-- `realfp_lp` switches to float mode automatically when (hypotheses × variables) reaches
    this (exact mode stays the default below it; when some variable has no finite box and the
    float certificate fails, it falls back to exact mode). -/
def floatThreshold : ℕ := 20000

/-- Reification proofs `∀ c ∈ hs, c.holds x` for the kept hypotheses. -/
def holdsPf (x : Expr) (hsN : Array (Node × Node × Kind × Expr)) : TacticM Expr := do
  let cache ← IO.mkRef ({} : Std.HashMap (ℚ × Expr) Expr)
  let mut hx := mkApp (mkConst ``all_nil) x
  for (a, b, k, pf) in hsN.reverse do
    let ea ← evalPf x cache a
    let eb ← evalPf x cache b
    let hk ← match k with
      | .le => mkAppM ``holds_le #[ea, eb, pf]
      | .lt => mkAppM ``holds_lt #[ea, eb, pf]
      | .eq => mkAppM ``holds_eq #[ea, eb, pf]
    hx ← mkAppM ``all_cons #[hk, hx]
  return hx

def hex16 (f : Float) : String :=
  let s := String.ofList (Nat.toDigits 16 f.toBits.toNat)
  "".pushn '0' (16 - s.length) ++ s

/-- Float mode: Neumaier–Shcherbina bound from a binary64 dual, checked by `native_decide`
    (`RealFP.LP.F.le_of_checkLF`, `lt_of_checkLF`, `false_of_checkLFInf`). -/
def floatCore (cfg : LCfg) (goal : MVarId) (hsN : Array (Node × Node × Kind × Expr))
    (hsL : List LCons) (gL : LCons) (gN : Option (Node × Node × Kind)) (atoms : IO.Ref (Array Expr))
    (n : ℕ) (certTxt? : Option String) (t0 : ℕ) : TacticM Unit := goal.withContext do
  let rowsL := hsL.map LCons.toRow
  let inf := gN.isNone
  let D := if inf then F.ofRows n rowsL ⟨[], 0, .le⟩ else F.ofRows n rowsL gL.toRow
  let sense := if inf then "inf" else "le"
  if let some f := cfg.export? then
    IO.FS.writeFile (← relPath f) D.toText
    throwError "realfp_lp: float problem written to {f} ({n} variables, {hsL.length} constraints; `lp/realfp_lp.py --sense {sense} {f}`)"
  let (certTxt, fromTool) ← match certTxt? with
    | some c => pure (c, false)
    | none => do
      let t ← runTool D.toText #["--sense", sense]
      if let some f := cfg.cert then
        IO.FS.writeFile (← relPath f) t
        logInfo m!"realfp_lp: float certificate written to {f}"
        pure (t, false)
      else pure (t, true)
  let some Y := F.certY? certTxt | throwError "realfp_lp: bad float certificate (no `y` line)"
  RealFP.requireNative   -- the check below calls the C kernels (a clear message under plain `lean`)
  let ok := if inf then F.checkLFInf n hsL Y else F.checkLF n hsL gL Y
  unless ok do
    let hi := if inf then F.boundHi D.zeroObj Y else F.boundHi D Y
    throwError "realfp_lp: the float certificate does not check (sign, size or bound: it gives about {if inf then "infeasibility margin " else "≤ "}{hi}; the goal needs {if inf then "< 0" else toString gL.toRow.rhs})"
  if fromTool && !cfg.quiet then
    let msg := if Y.size ≤ 12 then
      m!"  realfp_lp (float := true) (cert := \"y {" ".intercalate ((List.range Y.size).map (hex16 <| Y.get! ·))}\")"
      else m!"  use (cert := \"file.cert\") to store it"
    logInfo m!"realfp_lp: float certificate from realfp-lp ({hsL.length} constraints, {n} variable(s)).\n{msg}"
  let t1 ← IO.monoMsNow
  -- keep the rows with a nonzero multiplier and the single-variable rows (the box)
  let keep := (List.range hsL.length).filter fun i =>
    Y.get! i != 0 || (F.sparse (rowsL.getD i default).coef 0).length == 1
  let hsN := keep.toArray.map (hsN[·]!)
  let hsL := keep.map (hsL[·]!)
  let Y := FloatArray.mk (keep.toArray.map (Y.get! ·))
  let ok := if inf then F.checkLFInf n hsL Y else F.checkLF n hsL gL Y
  unless ok do throwError "realfp_lp: internal error (pruned float certificate)"
  let hsE := listE (mkConst ``LCons) (hsL.map LCons.toE)
  let YE := mkApp (mkConst ``F.parseFloats)
    (mkStrLit (" ".intercalate ((List.range Y.size).map (hex16 <| Y.get! ·))))
  let chk := if inf then mkApp3 (mkConst ``F.checkLFInf) (toExpr n) hsE YE
    else mkApp4 (mkConst ``F.checkLF) (toExpr n) hsE (LCons.toE gL) YE
  let hc ← mkFreshExprMVar (← mkEq chk (mkConst ``Bool.true))
  let gs ← Tactic.run hc.mvarId! (evalTactic (← `(tactic| native_decide)))
  unless gs.isEmpty do throwError "realfp_lp: native_decide check failed"
  let t2 ← IO.monoMsNow
  let x := mkApp (mkConst ``envOf) (listE (mkConst ``Real) (← atoms.get).toList)
  let hx ← holdsPf x hsN
  let pf ← match gN with
    | some (a, b, k) =>
      let cache ← IO.mkRef ({} : Std.HashMap (ℚ × Expr) Expr)
      let ea ← evalPf x cache a
      let eb ← evalPf x cache b
      if k == .lt then mkAppM ``F.lt_of_checkLF #[hc, hx, ea, eb]
      else mkAppM ``F.le_of_checkLF #[hc, hx, ea, eb]
    | none => mkAppM ``F.false_of_checkLFInf #[hc, hx]
  let t3 ← IO.monoMsNow
  if cfg.timing then
    logInfo m!"realfp_lp (float): {hsL.length} constraints kept, {n} variables: certificate {t1 - t0} ms, native_decide check {t2 - t1} ms, reification proofs {t3 - t2} ms"
  goal.assign pf
  replaceMainGoal []

/-- Prove the main goal `a k b` (`k` = `.le` / `.lt`; `none` for `False`). -/
def lpCore (cfg : LCfg) (hyps : Option (Array Term)) (part : ℕ := 0) : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
  let tgt ← instantiateMVars (← whnfR (← goal.getType))
  let gl? : Option (Expr × Expr × Kind) ← match tgt.getAppFnArgs with
    | (``LE.le, #[_, _, a, b]) => pure (some (a, b, .le))
    | (``LT.lt, #[_, _, a, b]) => pure (some (a, b, .lt))
    | (``GE.ge, #[_, _, a, b]) => pure (some (b, a, .le))
    | (``GT.gt, #[_, _, a, b]) => pure (some (b, a, .lt))
    | (``False, #[]) => pure none
    | _ => throwError "realfp_lp: the goal must be `a ≤ b`, `a < b`, `a ≥ b`, `a > b`, `a = b` \
        or `False` over ℝ (or a negation of one of these)"
  if let some (a, _, _) := gl? then
    unless ← isReal a do throwError "realfp_lp: the goal is not over ℝ"
  let t0 ← IO.monoMsNow
  let atoms ← IO.mkRef (#[] : Array Expr)
  let gN : Option (Node × Node × Kind) ← match gl? with
    | some (a, b, k) => pure (some (← reify atoms a, ← reify atoms b, k))
    | none => pure none
  let mut cands : List (Expr × Expr × Kind × Expr) := []
  match hyps with
  | some hs =>
    for h in hs do
      let e ← Term.elabTerm h none
      cands := cands ++ (← constraintsOf e (← inferType e))
  | none =>
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      cands := cands ++ (← constraintsOf d.toExpr d.type)
  let mut hsN : Array (Node × Node × Kind × Expr) := #[]
  for (a, b, k, pf) in cands do
    hsN := hsN.push (← reify atoms a, ← reify atoms b, k, pf)
  let n := (← atoms.get).size
  let hsL : List LCons := hsN.toList.map fun (a, b, k, _) => ⟨a.toL, b.toL, k⟩
  let gL : LCons := match gN with
    | some (a, b, k) => ⟨a.toL, b.toL, k⟩
    | none => ⟨.const 0, .const 0, .lt⟩
  let names ← (← atoms.get).toList.mapM fun e => do
    let s := toString (← ppExpr e)
    pure (" ".intercalate ((s.splitOn "\n").map (·.trimAscii.toString)))
  -- float mode (phase 2): explicit, a float certificate, or a large problem with a box
  let rowsL := hsL.map LCons.toRow
  let certTxt? : Option String ← match cfg.cert with
    | some c =>
      if (c.splitOn "realfp-lp").length > 1 || c.trimAscii.toString.startsWith "y " then
        pure (some c)
      else do
        let f ← relPath c
        if ← f.pathExists then pure (some (← IO.FS.readFile f)) else pure none
    | none => pure none
  let floatCert := match certTxt? with
    | some c => (c.splitOn "realfp-lpf-cert").length > 1 ||
        (c.trimAscii.toString.startsWith "y " && (F.certY? c).isSome)
    | none => false
  let exactCert := certTxt?.isSome && !floatCert
  let wantFloat := match cfg.float with
    | some b => b
    | none => floatCert || (!exactCert && hsL.length * n ≥ floatThreshold)
  -- backward compatible: `(float := true)` with an exact certificate and no complete box
  -- used to fall back to exact mode, and still does
  let exactFallback := wantFloat && exactCert && !F.boxOk n rowsL
  if exactFallback && !cfg.quiet then
    logInfo m!"realfp_lp: an exact certificate and some variables have no finite box; using exact mode"
  if wantFloat && !exactFallback then
    if exactCert then
      throwError "realfp_lp: (float := true) but the certificate is not a float one (`realfp-lpf-cert 1`, or `y` and 16 hex digits per float)"
    -- variables without a finite box need the sign condition on their reduced costs; when the
    -- float certificate cannot meet it (automatic mode only), fall back to exact mode
    if F.boxOk n rowsL || floatCert || cfg.float == some true then
      floatCore cfg goal hsN hsL gL gN atoms n certTxt? t0
      return
    let st ← saveState
    try
      floatCore cfg goal hsN hsL gL gN atoms n certTxt? t0
      return
    catch e =>
      st.restore
      let (lo, hi) := F.boxOf n rowsL
      let miss := (List.range n).filter fun j => (lo.getD j none).isNone || (hi.getD j none).isNone
      let nm := (miss.take 5).map fun j => names.getD j s!"x{j}"
      unless cfg.quiet do
        logInfo m!"realfp_lp: float mode failed ({e.toMessageData}); some variables have no finite box ({nm}{if miss.length > 5 then " …" else ""}); using exact mode"
  let probTxt := problemText n hsL gL names
  if let some f := cfg.export? then
    IO.FS.writeFile (← relPath f) probTxt
    throwError "realfp_lp: problem written to {f} ({n} variables, {hsL.length} constraints)"
  -- certificate
  let (certTxt, fromTool) ← match cfg.cert with
    | some s =>
      if (s.splitOn "realfp-lp-cert").length > 1 || s.trimAscii.toString.startsWith "y " then
        pure (s, false)
      else do
        let f ← relPath s
        let old ← if ← f.pathExists then IO.FS.readFile f else pure ""
        let have_ := match parseCert old with | .ok cs => cs.length | .error _ => 0
        if have_ > part then pure (old, false)
        else
          -- missing (or missing this half of an `=` goal): run the tool, append its line
          let t ← runTool probTxt
          let yl := ((t.splitOn "\n").filter (·.startsWith "y ")).headD ""
          let new := (if old.isEmpty then "realfp-lp-cert 1\n" else old) ++ yl ++ "\n"
          IO.FS.writeFile f new
          logInfo m!"realfp_lp: certificate written to {s}"
          pure (new, false)
    | none => pure (← runTool probTxt, true)
  let ys ← match parseCert certTxt with
    | .ok cs =>
      -- an `=` goal: the tool is run per half; a given text has one line per half
      match (if fromTool || cfg.cert.isNone then cs[0]? else cs[part]?) with
      | some c => pure c
      | none => throwError "realfp_lp: the certificate has no `y` line for this goal{
          if part > 0 then " (an `=` goal needs two lines: `≤`, then `≥`)" else ""}"
    | .error e => throwError "realfp_lp: bad certificate: {e}"
  unless checkL hsL gL ys do
    throwError "realfp_lp: the certificate does not check (wrong combination, bound or sign)"
  if fromTool && !cfg.quiet then
    logInfo m!"realfp_lp: certificate from realfp-lp ({hsL.length} constraints, {n} variable(s)). \
      To check it without the tool:\n  realfp_lp (cert := \"y {" ".intercalate (ys.map ratStr)}\")\
      {if part > 0 then " (second line of the `=` goal's certificate)" else ""}"
  -- keep only the rows with a nonzero multiplier (the others add nothing to the combination)
  let keep := (List.range hsL.length).filter fun i => (ys.getD i 0) ≠ 0
  hsN := keep.toArray.map (hsN[·]!)
  let hsL := keep.map (hsL[·]!)
  let ys := keep.map (ys.getD · 0)
  unless checkL hsL gL ys do throwError "realfp_lp: internal error (pruned certificate)"
  let t1 ← IO.monoMsNow
  -- the kernel check
  let hsE := listE (mkConst ``LCons) (hsL.map LCons.toE)
  let ysE := listE (mkConst ``Rat) (ys.map toExpr)
  let gE := LCons.toE gL
  let checkTy ← mkEq (mkApp3 (mkConst ``checkL) hsE gE ysE) (mkConst ``Bool.true)
  let hc ← mkFreshExprMVar checkTy
  let gs ← Tactic.run hc.mvarId! (evalTactic (← `(tactic| decide +kernel)))
  unless gs.isEmpty do throwError "realfp_lp: kernel check failed"
  let t2 ← IO.monoMsNow
  -- reification proofs
  let x := mkApp (mkConst ``envOf) (listE (mkConst ``Real) (← atoms.get).toList)
  let cache ← IO.mkRef ({} : Std.HashMap (ℚ × Expr) Expr)
  let mut hx := mkApp (mkConst ``all_nil) x
  for (a, b, k, pf) in hsN.reverse do
    let ea ← evalPf x cache a
    let eb ← evalPf x cache b
    let hk ← match k with
      | .le => mkAppM ``holds_le #[ea, eb, pf]
      | .lt => mkAppM ``holds_lt #[ea, eb, pf]
      | .eq => mkAppM ``holds_eq #[ea, eb, pf]
    hx ← mkAppM ``all_cons #[hk, hx]
  let pf ← match gN with
    | some (a, b, k) =>
      let ea ← evalPf x cache a
      let eb ← evalPf x cache b
      if k == .lt then mkAppM ``lt_of_checkL #[hc, hx, ea, eb]
      else mkAppM ``le_of_checkL #[hc, hx, ea, eb]
    | none => mkAppM ``false_of_checkL #[hc, hx]
  let t3 ← IO.monoMsNow
  if cfg.timing then
    logInfo m!"realfp_lp: {hsL.length} constraints, {n} variables: certificate {t1 - t0} ms, \
      kernel check {t2 - t1} ms, reification proofs {t3 - t2} ms"
  goal.assign pf
  replaceMainGoal []


/-! ### `∃` goals: a rational point (lp2) -/

/-- Number of leading `∃ _ : ℝ` binders. -/
partial def countExists : Expr → ℕ
  | .app (.app (.const ``Exists _) ty) (.lam _ _ b _) => if ty.isConstOf ``Real then countExists b + 1 else 0
  | .mdata _ e => countExists e
  | _ => 0

/-- Open `k` leading `∃` binders as local variables. -/
partial def withExists {α : Type} (e : Expr) (k : ℕ) (xs : Array Expr)
    (f : Array Expr → Expr → TacticM α) : TacticM α :=
  if k == 0 then f xs e else
  match e with
  | .app (.app (.const ``Exists _) ty) (.lam n _ b _) =>
    withLocalDeclD n ty fun x => withExists (b.instantiate1 x) (k - 1) (xs.push x) f
  | .mdata _ e => withExists e k xs f
  | _ => f xs e

/-- `∃ x₁ … xₖ : ℝ, P` with `P` a conjunction of linear (in)equalities in the `xᵢ` (rational
    coefficients): the tool finds a rational point (strict rows strictly, exact simplex), the
    tactic supplies it and `norm_num` checks `P` there. -/
def existsCore (cfg : LCfg) : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
  let tgt ← instantiateMVars (← goal.getType)
  let k := countExists tgt
  if k == 0 then throwError "realfp_lp: not an `∃ x : ℝ, …` goal"
  let (rows, names) ← withExists tgt k #[] fun xs body => do
    let atoms ← IO.mkRef xs
    let cs ← withLocalDeclD `h body fun h => constraintsOf h body
    if cs.isEmpty then throwError "realfp_lp: the `∃` body has no linear (in)equalities over ℝ"
    let mut rows : Array Row := #[]
    for (a, b, kd, _) in cs do
      let na ← reify atoms a
      let nb ← reify atoms b
      let as ← atoms.get
      if as.size > k then
        throwError "realfp_lp: in an `∃` goal only the bound variables may vary; the body \
          mentions {as[k]!} (move such facts into hypotheses and state the point explicitly)"
      rows := rows.push (LCons.toRow ⟨na.toL, nb.toL, kd⟩)
    let names ← xs.toList.mapM fun e => do pure (toString (← ppExpr e))
    pure (rows, names)
  let probTxt := s!"realfp-lp-problem 1\nvars {k}\n" ++
    String.join (names.zipIdx.map fun (s, j) => s!"name {j} {s}\n") ++
    String.join (rows.toList.map fun r => s!"row {rowStr r}\n")
  if let some f := cfg.export? then
    IO.FS.writeFile (← relPath f) probTxt
    throwError "realfp_lp: problem written to {f} ({k} variables, {rows.size} constraints; \
      `lp/realfp_lp.py --sense point {f}`)"
  let isText (c : String) := (c.splitOn "realfp-lp-point").length > 1 || c.trimAscii.toString.startsWith "x "
  let (txt, fromTool) ← match cfg.cert with
    | some c =>
      if isText c then pure (c, false) else do
        let f ← relPath c
        if ← f.pathExists then pure (← IO.FS.readFile f, false) else
          let t ← runTool probTxt #["--sense", "point"]
          IO.FS.writeFile f t
          logInfo m!"realfp_lp: point written to {c}"
          pure (t, false)
    | none => pure (← runTool probTxt #["--sense", "point"], true)
  let some ln := (txt.splitOn "\n").find? (fun l => l.trimAscii.toString.startsWith "x ")
    | throwError "realfp_lp: bad point certificate (no `x …` line)"
  let ws := ((ln.trimAscii.toString.drop 2).toString.splitOn " ").filter (· ≠ "")
  let vals ← match ws.mapM parseRat with
    | .ok v => pure v
    | .error e => throwError "realfp_lp: bad point: {e} (rationals only; no inf/nan)"
  if vals.length != k then throwError "realfp_lp: the point has {vals.length} coordinates; the goal binds {k}"
  -- supply the witnesses
  let mut g := goal
  for q in vals do
    let t ← instantiateMVars (← g.getType)
    let t := t.consumeMData
    let .app (.app (.const ``Exists us) ty) p := t | throwError "realfp_lp: internal error (∃)"
    let w ← mkAppOptM ``Rat.cast #[mkConst ``Real, none, toExpr q]
    let ng ← mkFreshExprSyntheticOpaqueMVar (p.beta #[w]).headBeta
    g.assign (mkApp4 (mkConst ``Exists.intro us) ty p w ng)
    g := ng.mvarId!
  let gs ← Tactic.run g (evalTactic (← `(tactic| norm_num)))
  unless gs.isEmpty do
    throwError "realfp_lp: `norm_num` could not check the point {vals.map ratStr} (goal: {← gs[0]!.getType})"
  if fromTool && !cfg.quiet then
    logInfo m!"realfp_lp: point from realfp-lp. To check it without the tool:\n  \
      realfp_lp (cert := \"x {" ".intercalate (vals.map ratStr)}\")"
  replaceMainGoal []

/-- Prove a linear inequality over `ℝ` from linear hypotheses with an exact LP certificate
(see the module docstring and `docs/LP.md`). -/
syntax (name := realfpLp) "realfp_lp" (ppSpace lpOpt)* (" [" term,* "]")? (ppSpace lpOpt)* :
  tactic

@[tactic realfpLp] def evalRealfpLp : Tactic := fun stx => do
  match stx with
  | `(tactic| realfp_lp $opts:lpOpt* $[[$hs,*]]? $opts':lpOpt*) =>
    -- goals about `RealFP.LP.F.RatLP` belong to the float path (`LP/FloatTactic.lean`)
    if ((← instantiateMVars (← getMainTarget)).find? fun e =>
        e.isConstOf `RealFP.LP.F.RatLP.inBox || e.isConstOf `RealFP.LP.F.RatLP.optVal).isSome then throwUnsupportedSyntax
    let cfg ← parseOpts (opts ++ opts')
    if countExists (← instantiateMVars (← getMainTarget)) > 0 then
      evalTactic (← `(tactic| try simp only [Set.mem_Icc, Set.mem_Ioo, Set.mem_Ico, Set.mem_Ioc,
        Set.mem_Ici, Set.mem_Iic, Set.mem_Ioi, Set.mem_Iio]))
      existsCore cfg
      return
    let hs := hs.map (·.getElems)
    evalTactic (← `(tactic| intros))
    evalTactic (← `(tactic| try simp only [Set.mem_Icc, Set.mem_Ioo, Set.mem_Ico, Set.mem_Ioc,
      Set.mem_Ici, Set.mem_Iic, Set.mem_Ioi, Set.mem_Iio] at *))
    -- negations: move the negated statement into the context
    let tgt ← whnfR (← instantiateMVars (← getMainTarget))
    if tgt.isAppOfArity ``Not 1 || tgt.isAppOfArity ``Ne 3 then
      evalTactic (← `(tactic| intro))
    let tgt ← whnfR (← instantiateMVars (← getMainTarget))
    if tgt.isAppOfArity ``Eq 3 then
      if cfg.float == some true then
        throwError "realfp_lp: float mode does not handle `=` goals (prove `≤` and `≥` separately)"
      let cfg := { cfg with float := some false }
      evalTactic (← `(tactic| apply le_antisymm))
      let gs ← getGoals
      for g in gs, i in [0:gs.length] do
        setGoals [g]
        lpCore cfg hs i
      setGoals []
    else lpCore cfg hs
  | _ => throwUnsupportedSyntax

end Tac
end RealFP.LP
