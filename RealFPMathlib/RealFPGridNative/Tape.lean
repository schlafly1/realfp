import RealFPGridNative.Basic
import RealFPGridNative.Persist
import Std.Data.HashMap

/-! # RealFP.Grid: the C batch checker and split certificates (Mathlib-free, precompiled)

`checkGrid fe upper c d l0 hex env` is, by definition, `checkC3` on `decodeGrid d l0 hex env`
(`checkGrid_eq`, `rfl`). Natively it is `@[implemented_by checkGridImpl]`: the expression is
compiled once to a flat tape and the whole tree walk (decode + interval evaluation of every leaf
+ goal test) runs in C (`c/grid_tape.c`, extern `rfg_check`, multithreaded with pthreads),
calling realfp's own directed-rounding kernels `iv64_dir_*`. The elementary functions of
`IExpr` (exp, log, sin, cos, atan, sinh, cosh, tanh, log2, log10, tan, asin, acos, matan, abs, inv, π,
atan2) are on the tape too: exp, log and atan are evaluated directly in C with the CORE-MATH
kernels `iv64_dir_*` (as `Interval64.exp` / `KF.logI` / `Interval64.atan`), sin and cos with a
fast C test for the critical points (falling back to the Lean `Interval64.sin` / `cos` when it is
undecided or `|x| > 2^20`), and the rest by calling realfp's own compiled `evalI` functions
(`Tape.unaryFns`, `Tape.atan2Fn`) from C. Expressions with other nodes (`ext`) fall back to the
compiled Lean specification (correct, about 100× slower).

Trust: under `native_decide`, `rfg_check` is trusted to compute the specification.

Split certificates: a big certificate is a small top tree (`Top`, explicit split points) whose
leaves are sub-checks (`Job`); `Top.sound` / `Top.soundP` glue `native_decide` proofs of the
sub-checks into `checkC2` on the whole box. `TopC` does the same one level up (leaves are any
certificates), for proofs spread over many files. -/

open Interval64 Interval64.KF

namespace RealFP.Grid

/-- The longest tape (instructions) the exporters emit and the C checkers accept
(`RFG_MAXREG` in `c/grid_tape.c`, `RFG_MAXT` in `grid/src/grid.hpp`). Second-order (Hessian)
tapes of large Flyspeck expressions need several thousand instructions. -/
def maxTapeLen : Nat := 65536

/-- Tape opcodes: 0 var, 1 const, 2 add, 3 sub, 4 mul, 5 neg, 6 pow, 7 div, 8 sqrt,
9 elementary function `b` of `Interval64.KF.Tape.unaryFns` (0 exp, 1 log, 2 sin, 3 cos, 4 atan,
5 sinh, 6 cosh, 7 tanh, 8 log2, 9 log10, 10 tan, 11 asin, 12 acos, 13 matan), 10 abs, 11 inv, 12 atan2.
Ops 9–12 come from `.other e` nodes (`compile` leaves them to `evalI`): the argument is compiled
and its register is `evalFE env (compile a) = evalI env a` (`evalFE_compile`), so the op computes
exactly `evalI env e`.
State: instructions, constants, and the register of every subexpression already emitted
(common subexpressions are computed once; the key spells constants by their bit patterns). -/
abbrev TapeSt := Array UInt32 × Array Float × Std.HashMap String Nat

def emit (key : String) (op a b : Nat) : StateT TapeSt Option Nat := do
  let (code, ks, memo) ← get
  if a < 2 ^ 32 ∧ b < 2 ^ 32 then
    let r := code.size / 3
    set (code.push op.toUInt32 |>.push a.toUInt32 |>.push b.toUInt32, ks, memo.insert key r)
    return r
  else failure

/-- Emit `fe` (or reuse its register); returns the register and the subexpression's key. -/
partial def tapeAux : FExpr → StateT TapeSt Option (Nat × String)
  | .var i => leaf s!"v{i}" (emit s!"v{i}" 0 i 0)
  | .const I => do
      let key := s!"k{I.lo.toBits}:{I.hi.toBits}"
      leaf key do
        let (code, ks, memo) ← get
        set (code, ks.push I.lo |>.push I.hi, memo)
        emit key 1 (ks.size / 2) 0
  | .add a b => bin "+" 2 a b
  | .sub a b => bin "-" 3 a b
  | .mul a b => bin "*" 4 a b
  | .div a b => bin "/" 7 a b
  | .neg a => do
      let (x, ka) ← tapeAux a
      let key := s!"(n{ka})"
      leaf key (emit key 5 x 0)
  | .pow a n => do
      let (x, ka) ← tapeAux a
      let key := s!"(^{ka} {n})"
      leaf key (emit key 6 x n)
  | .sqrt a => do
      let (x, ka) ← tapeAux a
      let key := s!"(r{ka})"
      leaf key (emit key 8 x 0)
  | .other e => match e with
    | .exp a => fn 0 a | .log a => fn 1 a | .sin a => fn 2 a | .cos a => fn 3 a
    | .atan a => fn 4 a | .sinh a => fn 5 a | .cosh a => fn 6 a | .tanh a => fn 7 a
    | .log2 a => fn 8 a | .log10 a => fn 9 a | .tan a => fn 10 a | .asin a => fn 11 a
    | .acos a => fn 12 a | .matan a => fn 13 a
    | .abs a => un "a" 10 a
    | .inv a => un "i" 11 a
    | .pi => tapeAux (.const Interval64.pi)
    | .atan2 y x => bin "t" 12 (compile y) (compile x)
    | _ => failure
where
  /-- `evalI` applied to an elementary function of `a` (`Tape.unaryFns[k]`). -/
  fn (k : Nat) (a : IExpr) : StateT TapeSt Option (Nat × String) := do
    let (x, ka) ← tapeAux (compile a)
    let key := s!"(f{k} {ka})"
    leaf key (emit key 9 x k)
  un (s : String) (op : Nat) (a : IExpr) : StateT TapeSt Option (Nat × String) := do
    let (x, ka) ← tapeAux (compile a)
    let key := s!"({s}{ka})"
    leaf key (emit key op x 0)
  leaf (key : String) (mk : StateT TapeSt Option Nat) : StateT TapeSt Option (Nat × String) := do
    let (_, _, memo) ← get
    match memo[key]? with
    | some r => return (r, key)
    | none => return (← mk, key)
  bin (s : String) (op : Nat) (a b : FExpr) : StateT TapeSt Option (Nat × String) := do
    let (x, ka) ← tapeAux a
    let (y, kb) ← tapeAux b
    let key := s!"({s}{ka} {kb})"
    leaf key (emit key op x y)

def u32le (b : ByteArray) (x : UInt32) : ByteArray :=
  b.push x.toUInt8 |>.push (x >>> 8).toUInt8 |>.push (x >>> 16).toUInt8 |>.push (x >>> 24).toUInt8

/-- The instructions `(op, a, b)` and the constant pool (lo, hi pairs), or `none` if the
expression has an operation the C checker does not implement (or more than `maxTapeLen` nodes). -/
def tapeOf (fe : FExpr) : Option (Array UInt32 × Array Float) :=
  match (tapeAux fe).run (#[], #[], {}) with
  | some ((r, _), (code, ks, _)) =>
    -- the value is the last register (it is: a fresh root is emitted last, and a root equal to an
    -- earlier subexpression is impossible since it contains every subexpression)
    if code.size ≤ 3 * maxTapeLen && r + 1 == code.size / 3 then some (code, ks) else none
  | none => none

/-- Flat tape (12 bytes per instruction, little-endian) and constant pool. -/
def toTape (fe : FExpr) : Option (ByteArray × FloatArray) :=
  (tapeOf fe).map fun (code, ks) => (code.foldl u32le ByteArray.empty, ⟨ks⟩)

def boxFA (env : List Interval64) : FloatArray :=
  ⟨(env.flatMap fun X => [X.lo, X.hi]).toArray⟩

/-- A 64-bit pattern as 16 hex digits. -/
def hex16 (n : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 (n % 2 ^ 64))
  "".pushn '0' (16 - s.length) ++ s

/-- The problem file read by the `realfp-grid` tool (`grid/src/problem.cpp`): the box, the goal
`f ≤ c` (`upper`) or `c ≤ f` with `c` given by its bits, and the tape. `none` if the expression
has no tape (an operation the tool and the C checker do not implement). -/
def problemText (fe : FExpr) (upper : Bool) (c : Nat) (env : List Interval64) : Option String :=
  (tapeOf fe).map fun (code, ks) => Id.run do
    let mut s := "realfp-grid-problem 1\n"
    s := s ++ s!"d {env.length}\n"
    for X in env do
      s := s ++ s!"box {hex16 X.lo.toBits.toNat} {hex16 X.hi.toBits.toNat}\n"
    s := s ++ s!"goal {if upper then "le" else "ge"} {hex16 c}\n"
    s := s ++ s!"consts {ks.size / 2}\n"
    for i in [0:ks.size / 2] do
      s := s ++ s!"{hex16 ks[2 * i]!.toBits.toNat} {hex16 ks[2 * i + 1]!.toBits.toNat}\n"
    s := s ++ s!"tape {code.size / 3}\n"
    for i in [0:code.size / 3] do
      s := s ++ s!"{code[3 * i]!} {code[3 * i + 1]!} {code[3 * i + 2]!}\n"
    return s

/-- The C runtime (`c/grid_tape.c`). -/
@[extern "rfg_check"]
opaque checkTapeExt (code : @& ByteArray) (ks : @& FloatArray) (upper : UInt8) (c : UInt64)
  (d : UInt32) (l0 : UInt32) (hex : @& String) (box : @& FloatArray)
  (fns : @& Array (Interval64 → Interval64)) (atan2 : @& (Interval64 → Interval64 → Interval64)) :
  Bool

def checkGridSpec [ExtTbl] (fe : FExpr) (upper : Bool) (c d l0 : Nat) (hex : String)
    (env : List Interval64) : Bool :=
  checkC3 fe (if upper then gLe c else gGe c) (decodeGrid d l0 hex env) env

def checkGridImpl [ExtTbl] (fe : FExpr) (upper : Bool) (c d l0 : Nat) (hex : String)
    (env : List Interval64) : Bool :=
  match toTape fe with
  | some (code, ks) =>
      if env.length == d && 0 < d && d ≤ gridMaxD && c < 2 ^ 64 && l0 < 2 ^ 20 then
        checkTapeExt code ks (if upper then 1 else 0) c.toUInt64 d.toUInt32 l0.toUInt32 hex
          (boxFA env) Tape.unaryFns Tape.atan2Fn
      else checkGridSpec fe upper c d l0 hex env
  | none => checkGridSpec fe upper c d l0 hex env

/-- Certificate check of the (sub)tree `hex` rooted at depth `l0` on the box `env`:
`upper`: `f ≤ c` (`gLe`), else `c ≤ f` (`gGe`); `c` = bits of the bound. -/
@[implemented_by checkGridImpl]
def checkGrid [ExtTbl] (fe : FExpr) (upper : Bool) (c d l0 : Nat) (hex : String)
    (env : List Interval64) : Bool :=
  checkGridSpec fe upper c d l0 hex env

theorem checkGrid_eq [ExtTbl] (fe : FExpr) (upper : Bool) (c d l0 : Nat) (hex : String)
    (env : List Interval64) :
    checkGrid fe upper c d l0 hex env =
      checkC3 fe (if upper then gLe c else gGe c) (decodeGrid d l0 hex env) env := rfl

/-! ### Split certificates -/

/-- `P` holds for every element (by recursion, so an explicit list unfolds to `∧`s). -/
def AllP {α : Type} (P : α → Prop) : List α → Prop
  | [] => True
  | x :: xs => P x ∧ AllP P xs

theorem AllP_append {α : Type} (P : α → Prop) :
    ∀ (a b : List α), AllP P (a ++ b) ↔ AllP P a ∧ AllP P b
  | [], b => by simp [AllP]
  | x :: a, b => by simp only [List.cons_append, AllP, AllP_append P a b, and_assoc]

/-- One sub-check: subtree start depth, its hex, its box (bit patterns). -/
structure Job where
  l0 : Nat
  hex : String
  env : List KI

/-- The top of a split certificate: explicit splits (`m` = binary64 bits of the split point),
with sub-checks at the leaves (a box proved directly is a sub-check with `hex = "0"`). -/
inductive Top where
  | sub (l0 : Nat) (hex : String)
  | split (i m : Nat) (l r : Top)

def Top.toCert (d : Nat) : Top → List KI → Cert
  | .sub l0 hex, env => decodeGrid d l0 hex (env.map toIC)
  | .split i m l r, env =>
    .split i m (l.toCert d (env.set i ⟨(env.getD i zeroK).lo, m⟩))
      (r.toCert d (env.set i ⟨m, (env.getD i zeroK).hi⟩))

/-- The split-point tests of `checkK` at the top (pure `Nat`; the kernel evaluates this). -/
def Top.midsOK : Top → Bool
  | .sub _ _ => true
  | .split _ m l r => !isNaN m && Nat.blt m (2 ^ 64) && l.midsOK && r.midsOK

/-- The sub-checks with their boxes, in order (pure `Nat`; the kernel evaluates this). -/
def Top.jobs : Top → List KI → List Job
  | .sub l0 hex, env => [⟨l0, hex, env⟩]
  | .split i m l r, env =>
    l.jobs (env.set i ⟨(env.getD i zeroK).lo, m⟩) ++ r.jobs (env.set i ⟨m, (env.getD i zeroK).hi⟩)

def Job.check [ExtTbl] (fe : FExpr) (upper : Bool) (c d : Nat) (j : Job) : Bool :=
  checkGrid fe upper c d j.l0 j.hex (j.env.map toIC)

theorem Top.soundP [ExtTbl] (fe : FExpr) (upper : Bool) (c d : Nat) :
    ∀ (t : Top) (env : List KI), t.midsOK = true →
      AllP (fun j => Job.check fe upper c d j = true) (t.jobs env) →
      checkC2 fe (if upper then gLe c else gGe c) (t.toCert d env) env = true := by
  intro t
  induction t with
  | sub l0 hex =>
    intro env _ h
    have h1 := h.1
    simp only [Job.check, checkGrid_eq] at h1
    simpa only [Top.toCert, ← checkC3_map] using h1
  | split i m l r ihl ihr =>
    intro env hm h
    simp only [Top.midsOK, Bool.and_eq_true] at hm
    simp only [Top.jobs] at h
    rw [AllP_append] at h
    simp only [Top.toCert, checkC2, hm.1.1.1, hm.1.1.2, ihl _ hm.1.2 h.1, ihr _ hm.2 h.2,
      Bool.and_self]

theorem AllP_of_all {α : Type} (p : α → Bool) : ∀ (l : List α), l.all p = true → AllP (fun x => p x = true) l
  | [], _ => trivial
  | x :: xs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact ⟨h.1, AllP_of_all p xs h.2⟩

/-- `Top.soundP` with the sub-checks as one `List.all` (one `native_decide` per file). -/
theorem Top.sound [ExtTbl] (fe : FExpr) (upper : Bool) (c d : Nat) (t : Top) (env : List KI)
    (hm : t.midsOK = true) (hj : (t.jobs env).all (Job.check fe upper c d) = true) :
    checkC2 fe (if upper then gLe c else gGe c) (t.toCert d env) env = true :=
  Top.soundP fe upper c d t env hm (AllP_of_all _ _ hj)

/-- Two-level split: a top tree whose leaves are arbitrary certificates. -/
inductive TopC where
  | leaf (c : Cert)
  | split (i m : Nat) (l r : TopC)

def TopC.toCert : TopC → Cert
  | .leaf c => c
  | .split i m l r => .split i m l.toCert r.toCert

def TopC.midsOK : TopC → Bool
  | .leaf _ => true
  | .split _ m l r => !isNaN m && Nat.blt m (2 ^ 64) && l.midsOK && r.midsOK

def TopC.leaves : TopC → List KI → List (Cert × List KI)
  | .leaf c, env => [(c, env)]
  | .split i m l r, env =>
    l.leaves (env.set i ⟨(env.getD i zeroK).lo, m⟩) ++ r.leaves (env.set i ⟨m, (env.getD i zeroK).hi⟩)

theorem TopC.sound [ExtTbl] (fe : FExpr) (g : KI → Bool) :
    ∀ (t : TopC) (env : List KI), t.midsOK = true →
      AllP (fun p => checkC2 fe g p.1 p.2 = true) (t.leaves env) →
      checkC2 fe g t.toCert env = true := by
  intro t
  induction t with
  | leaf c => intro env _ h; exact h.1
  | split i m l r ihl ihr =>
    intro env hm h
    simp only [TopC.midsOK, Bool.and_eq_true] at hm
    simp only [TopC.leaves] at h
    rw [AllP_append] at h
    simp only [TopC.toCert, checkC2, hm.1.1.1, hm.1.1.2, ihl _ hm.1.2 h.1, ihr _ hm.2 h.2,
      Bool.and_self]

open Lean Elab Term in
/-- `grid_hex% "file"`: the hex line of a certificate file (the first line that is not empty and
does not start with `#`), as a string literal; the path is relative to the current file. -/
elab "grid_hex% " p:str : term => do
  let dir := (← getFileName) |> System.FilePath.mk |>.parent |>.getD "."
  let txt ← IO.FS.readFile (dir / p.getString)
  if sealStatus txt == some false then
    throwError "grid_hex%: {p.getString}: sha256 trailer mismatch (corrupt or truncated file)"
  let line := (txt.splitOn "\n").filter (fun l => !l.startsWith "#" && !l.isEmpty) |>.headD ""
  unless line.all (fun ch => ('0' ≤ ch && ch ≤ '9') || ('a' ≤ ch && ch ≤ 'f')) do
    throwError "grid_hex%: {p.getString}: not a single certificate (a campaign chunk file? \
      see docs/Campaign.md)"
  return mkStrLit line

end RealFP.Grid
