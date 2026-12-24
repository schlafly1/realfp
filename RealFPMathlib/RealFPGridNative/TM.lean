import RealFPGridNative.Tape

/-! # RealFP.Grid: centred-form (first-order Taylor model) leaves

A *format 2* certificate is the preorder bit string of a bisection tree in which a leaf says how
its box is enclosed: bits `1` = split (as in format 1), `00` = natural interval enclosure,
`01` = nested mean-value (centred) form

  `f(X) ⊆ f(X[x₀ := m₀][x₁ := m₁]…) + Σⱼ ∂ⱼf(X[x₀ := m₀]…[xⱼ₋₁ := mⱼ₋₁]) · (Xⱼ − mⱼ)`

over the variables with `lo < hi`, centred at `mⱼ = midF loⱼ hiⱼ` (`cenOf`). This is realfp's
`KF.encK` (`RealFPMathlib/Opt.lean`) on `Float` boxes: `encF` here, with every interval evaluated
by `evalFE` on compiled expressions (`compile e`, `compile (e.deriv j)`). The side conditions of
`KF.domOK` are the list `domConds e`.

Soundness (`RealFPGrid/TMSound.lean`): `checkT3` on `env.map toIC` implies realfp's `checkM` on
`env`, so `RealFP.proveM_le` / `proveM_ge` (proved with Mathlib's mean value theorem) give the
real-number theorem. The C runtime `rfg_check_tm` (`c/grid_tape.c`) is trusted, under
`native_decide`, to compute `checkGridTSpec`. -/

open Interval64 Interval64.KF

namespace RealFP.Grid

/-- A side condition of `KF.domOK`: `posK` / `nzK` of the enclosure of a subexpression, or a
node with no derivative rule here (`atan2`, `ext`). -/
inductive DCond where
  | pos (a : IExpr)
  | nz (a : IExpr)
  | never
  deriving Inhabited

/-- The side conditions of `KF.domOK e` as a list (`domOK env e` holds when all of them do). -/
def domConds : IExpr → List DCond
  | .var _ => []
  | .rat _ => []
  | .pi => []
  | .add a b => domConds a ++ domConds b
  | .sub a b => domConds a ++ domConds b
  | .mul a b => domConds a ++ domConds b
  | .div a b => domConds a ++ domConds b ++ [.nz b]
  | .neg a => domConds a
  | .inv a => domConds a ++ [.nz a]
  | .sqrt a => domConds a ++ [.pos a]
  | .abs a => domConds a ++ [.nz a]
  | .pow a _ => domConds a
  | .exp a => domConds a
  | .log a => domConds a ++ [.pos a]
  | .sin a => domConds a
  | .cos a => domConds a
  | .atan a => domConds a
  | .atan2 _ _ => [.never]
  | .sinh a => domConds a
  | .cosh a => domConds a
  | .tanh a => domConds a
  | .log2 a => domConds a ++ [.pos a]
  | .log10 a => domConds a ++ [.pos a]
  | .tan a => domConds a ++ [.nz (.cos a)]
  | .asin a => domConds a ++ [.pos (.sub (.rat 1) (.pow a 2))]
  | .acos a => domConds a ++ [.pos (.sub (.rat 1) (.pow a 2))]
  | .matan _ => [.never]
  | .ext _ _ _ => [.never]
  | .extN _ _ _ => [.never]

def condF [ExtTbl] (env : List Interval64) : DCond → Bool
  | .pos a => posK (bitsOf (evalFE env (compile a)))
  | .nz a => nzK (bitsOf (evalFE env (compile a)))
  | .never => false

/-- Nested centring (the `Float`-box mirror of `KF.ECert`): `cen i m k` centres variable `i` at
the float with bits `m`, then encloses the rest by `k`. -/
inductive CenF where
  | nat
  | cen (i m : Nat) (k : CenF)
  deriving Inhabited, Repr

/-- `KF.cenOK` on a `Float` box. -/
def cenOKF [ExtTbl] (env : List Interval64) (e : IExpr) (i m : Nat) : Bool :=
  Nat.blt i env.length && (domConds e).all (condF env) && finK m &&
    !isNaN (env.getD i (toIC zeroK)).lo.toBits.toNat &&
    !isNaN (env.getD i (toIC zeroK)).hi.toBits.toNat &&
    le (env.getD i (toIC zeroK)).lo.toBits.toNat m && le m (env.getD i (toIC zeroK)).hi.toBits.toNat

/-- `KF.encK` on a `Float` box (nested centred form; a failed side condition falls back to the
natural enclosure). -/
def encF [ExtTbl] (e : IExpr) : CenF → List Interval64 → Interval64
  | .nat, env => evalFE env (compile e)
  | .cen i m k, env =>
    if cenOKF env e i m then
      encF e k (env.set i ⟨toFlC m, toFlC m⟩) +
        evalFE env (compile (e.deriv i)) * (env.getD i (toIC zeroK) - ⟨toFlC m, toFlC m⟩)
    else evalFE env (compile e)

/-- The centring of a format-2 centred leaf: variables `0, 1, …` with `lo < hi`, in that order
(outermost first), each at `midF lo hi`. -/
def cenOf (env : List Interval64) : CenF :=
  (List.range env.length).foldr (fun i k =>
    let X := env.getD i zeroI
    if X.lo < X.hi then .cen i (midF X.lo X.hi).toBits.toNat k else k) .nat

/-- Bisection tree with natural / centred leaves. -/
inductive TCert where
  | leaf (k : CenF)
  | split (i m : Nat) (l r : TCert)
  deriving Inhabited

/-- `checkC3` with format-2 leaves. -/
def checkT3 [ExtTbl] (e : IExpr) (g : KI → Bool) : TCert → List Interval64 → Bool
  | .leaf k, env => g (bitsOf (encF e k env))
  | .split i m l r, env =>
    !isNaN m && Nat.blt m (2 ^ 64) &&
      checkT3 e g l (env.set i ⟨(env.getD i (toIC zeroK)).lo, toFlC m⟩) &&
      checkT3 e g r (env.set i ⟨toFlC m, (env.getD i (toIC zeroK)).hi⟩)

/-- Format-2 preorder decoding (`1` split, `00` natural leaf, `01` centred leaf). -/
partial def decT (d : Nat) (s : ByteArray) (l : Nat) (env : Array Interval64) (pos : Nat) :
    TCert × Nat :=
  if !bitAtC s pos then
    (.leaf (if bitAtC s (pos + 1) then cenOf env.toList else .nat), pos + 2)
  else
    let i := l % d
    let X := env.getD i zeroI
    let m := midF X.lo X.hi
    let (L, p1) := decT d s (l + 1) (env.set! i ⟨X.lo, m⟩) (pos + 1)
    let (R, p2) := decT d s (l + 1) (env.set! i ⟨m, X.hi⟩) p1
    (.split i m.toBits.toNat L R, p2)

def decodeGridT (d l0 : Nat) (hex : String) (env : List Interval64) : TCert :=
  (decT d hex.toUTF8 l0 env.toArray 0).1

def checkGridTSpec [ExtTbl] (e : IExpr) (upper : Bool) (c d l0 : Nat) (hex : String)
    (env : List Interval64) : Bool :=
  checkT3 e (if upper then gLe c else gGe c) (decodeGridT d l0 hex env) env

/-- A side condition on the tape: kind (0 `pos`, 1 `nz`, 2 `never`) and register. -/
def condTape : DCond → StateT TapeSt Option (Nat × Nat)
  | .pos a => do let (r, _) ← tapeAux (compile a); return (0, r)
  | .nz a => do let (r, _) ← tapeAux (compile a); return (1, r)
  | .never => return (2, 0)

/-- Combined tape for format 2: instructions, constants, the output registers of `compile e`,
`compile (e.deriv 0)`, …, `compile (e.deriv (d - 1))` (in that order; `f` is emitted first, so
every register of its value is `≤ outs[0]`), and the side conditions `domConds e`. -/
def tapeTOf (e : IExpr) (d : Nat) :
    Option (Array UInt32 × Array Float × Array UInt32 × Array UInt32) :=
  let act : StateT TapeSt Option (Array UInt32 × Array UInt32) := do
    let (r0, _) ← tapeAux (compile e)
    let mut outs : Array UInt32 := #[r0.toUInt32]
    for i in [0:d] do
      let (r, _) ← tapeAux (compile (e.deriv i))
      outs := outs.push r.toUInt32
    let mut cs : Array UInt32 := #[]
    for c in domConds e do
      let (k, r) ← condTape c
      cs := cs.push k.toUInt32 |>.push r.toUInt32
    return (outs, cs)
  match act.run (#[], #[], {}) with
  | some ((outs, cs), (code, ks, _)) =>
    if 0 < code.size && code.size ≤ 3 * maxTapeLen then some (code, ks, outs, cs) else none
  | none => none

/-- The format-2 problem file read by `realfp-grid` (`grid/src/problem.cpp`, version 2): as
`problemText`, plus the output registers (`f`, `∂₀f`, …) and the side conditions. -/
def problemTextT (e : IExpr) (upper : Bool) (c : Nat) (env : List Interval64) : Option String :=
  (tapeTOf e env.length).map fun (code, ks, outs, cs) => Id.run do
    let mut s := "realfp-grid-problem 2\n"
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
    s := s ++ s!"outs {outs.size}\n"
    s := s ++ " ".intercalate (outs.toList.map toString) ++ "\n"
    s := s ++ s!"conds {cs.size / 2}\n"
    for i in [0:cs.size / 2] do
      s := s ++ s!"{cs[2 * i]!} {cs[2 * i + 1]!}\n"
    return s

def u32Bytes (a : Array UInt32) : ByteArray := a.foldl u32le ByteArray.empty

/-- The C runtime for format 2 (`c/grid_tape.c`). -/
@[extern "rfg_check_tm"]
opaque checkTapeTExt (code : @& ByteArray) (ks : @& FloatArray) (outs : @& ByteArray)
  (conds : @& ByteArray) (upper : UInt8) (c : UInt64) (d : UInt32) (l0 : UInt32) (hex : @& String)
  (box : @& FloatArray) (fns : @& Array (Interval64 → Interval64))
  (atan2 : @& (Interval64 → Interval64 → Interval64)) : Bool

def checkGridTImpl [ExtTbl] (e : IExpr) (upper : Bool) (c d l0 : Nat) (hex : String)
    (env : List Interval64) : Bool :=
  match tapeTOf e d with
  | some (code, ks, outs, cs) =>
      if env.length == d && 0 < d && d ≤ gridMaxD && c < 2 ^ 64 && l0 < 2 ^ 20 then
        checkTapeTExt (u32Bytes code) ⟨ks⟩ (u32Bytes outs) (u32Bytes cs) (if upper then 1 else 0)
          c.toUInt64 d.toUInt32 l0.toUInt32 hex (boxFA env) Tape.unaryFns Tape.atan2Fn
      else checkGridTSpec e upper c d l0 hex env
  | none => checkGridTSpec e upper c d l0 hex env

/-- Format-2 certificate check of the (sub)tree `hex` rooted at depth `l0` on the box `env`. -/
@[implemented_by checkGridTImpl]
def checkGridT [ExtTbl] (e : IExpr) (upper : Bool) (c d l0 : Nat) (hex : String)
    (env : List Interval64) : Bool :=
  checkGridTSpec e upper c d l0 hex env

theorem checkGridT_eq [ExtTbl] (e : IExpr) (upper : Bool) (c d l0 : Nat) (hex : String)
    (env : List Interval64) :
    checkGridT e upper c d l0 hex env =
      checkT3 e (if upper then gLe c else gGe c) (decodeGridT d l0 hex env) env := rfl

/-! ### Split format-2 certificates (same `Top` trees as format 1) -/

def Top.toCertT (d : Nat) : Top → List KI → TCert
  | .sub l0 hex, env => decodeGridT d l0 hex (env.map toIC)
  | .split i m l r, env =>
    .split i m (l.toCertT d (env.set i ⟨(env.getD i zeroK).lo, m⟩))
      (r.toCertT d (env.set i ⟨m, (env.getD i zeroK).hi⟩))

def Job.checkT [ExtTbl] (e : IExpr) (upper : Bool) (c d : Nat) (j : Job) : Bool :=
  checkGridT e upper c d j.l0 j.hex (j.env.map toIC)

theorem checkT3_split_map [ExtTbl] (e : IExpr) (g : KI → Bool) (i m : Nat) (l r : TCert)
    (env : List KI) :
    checkT3 e g (.split i m l r) (env.map toIC) =
      (!isNaN m && Nat.blt m (2 ^ 64) &&
        checkT3 e g l ((env.set i ⟨(env.getD i zeroK).lo, m⟩).map toIC) &&
        checkT3 e g r ((env.set i ⟨m, (env.getD i zeroK).hi⟩).map toIC)) := by
  simp only [checkT3, getD_map_toIC, List.map_set]
  rfl

theorem Top.soundTP [ExtTbl] (e : IExpr) (upper : Bool) (c d : Nat) :
    ∀ (t : Top) (env : List KI), t.midsOK = true →
      AllP (fun j => Job.checkT e upper c d j = true) (t.jobs env) →
      checkT3 e (if upper then gLe c else gGe c) (t.toCertT d env) (env.map toIC) = true := by
  intro t
  induction t with
  | sub l0 hex =>
    intro env _ h
    exact h.1
  | split i m l r ihl ihr =>
    intro env hm h
    simp only [Top.midsOK, Bool.and_eq_true] at hm
    simp only [Top.jobs] at h
    rw [AllP_append] at h
    simp only [Top.toCertT, checkT3_split_map, hm.1.1.1, hm.1.1.2, ihl _ hm.1.2 h.1, ihr _ hm.2 h.2,
      Bool.and_self]

theorem Top.soundT [ExtTbl] (e : IExpr) (upper : Bool) (c d : Nat) (t : Top) (env : List KI)
    (hm : t.midsOK = true) (hj : (t.jobs env).all (Job.checkT e upper c d) = true) :
    checkT3 e (if upper then gLe c else gGe c) (t.toCertT d env) (env.map toIC) = true :=
  Top.soundTP e upper c d t env hm (AllP_of_all _ _ hj)

/-- Two-level split for format 2: a top tree whose leaves are format-2 certificates (e.g. from
`Top.soundT` in other files). -/
inductive TopT where
  | leaf (c : TCert)
  | split (i m : Nat) (l r : TopT)

def TopT.toCert : TopT → TCert
  | .leaf c => c
  | .split i m l r => .split i m l.toCert r.toCert

def TopT.midsOK : TopT → Bool
  | .leaf _ => true
  | .split _ m l r => !isNaN m && Nat.blt m (2 ^ 64) && l.midsOK && r.midsOK

def TopT.leaves : TopT → List KI → List (TCert × List KI)
  | .leaf c, env => [(c, env)]
  | .split i m l r, env =>
    l.leaves (env.set i ⟨(env.getD i zeroK).lo, m⟩) ++ r.leaves (env.set i ⟨m, (env.getD i zeroK).hi⟩)

theorem TopT.sound [ExtTbl] (e : IExpr) (g : KI → Bool) :
    ∀ (t : TopT) (env : List KI), t.midsOK = true →
      AllP (fun p => checkT3 e g p.1 (p.2.map toIC) = true) (t.leaves env) →
      checkT3 e g t.toCert (env.map toIC) = true := by
  intro t
  induction t with
  | leaf c => intro env _ h; exact h.1
  | split i m l r ihl ihr =>
    intro env hm h
    simp only [TopT.midsOK, Bool.and_eq_true] at hm
    simp only [TopT.leaves] at h
    rw [AllP_append] at h
    simp only [TopT.toCert, checkT3_split_map, hm.1.1.1, hm.1.1.2, ihl _ hm.1.2 h.1, ihr _ hm.2 h.2,
      Bool.and_self]

end RealFP.Grid
