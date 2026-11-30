import RealFPGridNative.TM

/-! # RealFP.Grid: second-order (Taylor model of order 2) leaves

A *format 3* certificate is the preorder bit string of a bisection tree whose leaves take two
bits: `1` = split (as before), `000` = natural enclosure, `001` = nested centred form (the format-2
leaf, `encF` with `cenOf`), `010` = **second-order leaf**. Code `011` is invalid.

Second-order leaf on the box `X` (`q2F`): let `p` be the centre (`centreBits`: the binary64
midpoint of every non-degenerate `Xₖ`, else `Xₖ.lo`) and `u = x − p`. By Taylor's theorem
(`RealFP.touch_expand_gen`, coordinate by coordinate)

  `f(x) = f(p) + Σₖ ∂ₖf(p)·uₖ + ½ uᵀ S u`,   `Sₖⱼ ∈ ∂ₖ∂ⱼf(X)` (interval Hessian on the box),

and by Gershgorin `s·uᵀSu ≥ Σₖ aₖ uₖ²` with `aₖ = s·Sₖₖ − Σ_{j≠k} |Sₖⱼ|` (`s = 1` for a lower
bound, `s = −1` for an upper bound). So `s·(f(x) − f(p)) ≥ Σₖ tₖ` with

  `tₖ = −gₖ² / (2aₖ)`               if the enclosure of `aₖ` is positive (`posK`),
  `tₖ = (s·gₖ)·uₖ + ½·aₖ·uₖ²`        otherwise,

`gₖ = ∂ₖf(p)`. The leaf checks the goal on the enclosure of `f(p) + s·Σₖ tₖ` (`bE`), every
interval computed by `evalFE` on compiled expressions, so the C checker can mirror it exactly.
Side conditions: `domConds` of `f` and of every `∂ₖf` on the box (`f` is `C²` there), and the
centre lies in the box (`cenOKF`).

Soundness: `RealFPGrid/TM2Sound.lean`. The C runtime `rfg_check_q2` (`c/grid_tape.c`) is
trusted, under `native_decide`, to compute `checkGridQSpec`. -/

open Interval64 Interval64.KF

namespace RealFP.Grid

/-- Sum of expressions (`.rat 0` for the empty list). -/
def sumQ : List IExpr → IExpr
  | [] => .rat 0
  | a :: t => .add a (sumQ t)

/-- Second partial `∂_{min}∂_{max} e` (as `Touch.hessE`). -/
def hessQ (e : IExpr) (k j : Nat) : IExpr := (e.deriv (max k j)).deriv (min k j)

/-- Gershgorin row `s·Hₖₖ − Σ_{j≠k} |Hₖⱼ|` in the Hessian variables `var (k * n + j)`. -/
def rowA (n k : Nat) (upper : Bool) : IExpr :=
  .sub (if upper then .neg (.var (k * n + k)) else .var (k * n + k))
    (sumQ ((List.range n).map fun j => if j = k then .rat 0 else .abs (.var (k * n + j))))

/-- Variables of the leaf expression: `0` = `f(p)`, `1 + k` = `∂ₖf(p)`, `1 + n + k` = `pₖ`,
`1 + 2n + k` = `xₖ`, `1 + 3n + k` = `aₖ`. -/
def termE (n k : Nat) (upper flag : Bool) : IExpr :=
  let G : IExpr := .var (1 + k)
  let U : IExpr := .sub (.var (1 + 2 * n + k)) (.var (1 + n + k))
  let A : IExpr := .var (1 + 3 * n + k)
  if flag then .neg (.div (.pow G 2) (.mul (.rat 2) A))
  else .add (.mul (if upper then .neg G else G) U) (.mul (.mul (.rat (1 / 2)) A) (.pow U 2))

def bE (n : Nat) (upper : Bool) (fl : List Bool) : IExpr :=
  let t := sumQ ((List.range n).map fun k => termE n k upper (fl.getD k false))
  if upper then .sub (.var 0) t else .add (.var 0) t

/-- The centre of a box side: the midpoint if `lo < hi`, else `lo` (bits). -/
def centreBits (X : Interval64) : Nat :=
  (if X.lo < X.hi then midF X.lo X.hi else X.lo).toBits.toNat

/-- Hessian enclosures on the box, row-major `n × n`. -/
def hessF [ExtTbl] (e : IExpr) (n : Nat) (env : List Interval64) : List Interval64 :=
  (List.range (n * n)).map fun t => evalFE env (compile (hessQ e (t / n) (t % n)))

/-- The second-order leaf check (see the module docstring). -/
def q2F [ExtTbl] (e : IExpr) (upper : Bool) (g : KI → Bool) (env : List Interval64) : Bool :=
  let n := env.length
  let ms := env.map centreBits
  (domConds e).all (condF env) &&
  (List.range n).all (fun k => cenOKF env e k (ms.getD k 0)) &&
  (List.range n).all (fun k => (domConds (e.deriv k)).all (condF env)) &&
  let P : List Interval64 := ms.map fun m => ⟨toFlC m, toFlC m⟩
  let H := hessF e n env
  let R := (List.range n).map fun k => evalFE H (compile (rowA n k upper))
  let fl := R.map fun r => posK (bitsOf r)
  let B := evalFE P (compile e) ::
    ((List.range n).map (fun k => evalFE P (compile (e.deriv k))) ++ (P ++ (env ++ R)))
  g (bitsOf (evalFE B (compile (bE n upper fl))))

/-- Format-3 tree: natural / centred leaves (`CenF`), second-order leaves, splits. -/
inductive QCert where
  | leaf (k : CenF)
  | q2
  | split (i m : Nat) (l r : QCert)
  deriving Inhabited

def checkQ [ExtTbl] (e : IExpr) (upper : Bool) (g : KI → Bool) : QCert → List Interval64 → Bool
  | .leaf k, env => g (bitsOf (encF e k env))
  | .q2, env => q2F e upper g env
  | .split i m l r, env =>
    !isNaN m && Nat.blt m (2 ^ 64) &&
      checkQ e upper g l (env.set i ⟨(env.getD i (toIC zeroK)).lo, toFlC m⟩) &&
      checkQ e upper g r (env.set i ⟨toFlC m, (env.getD i (toIC zeroK)).hi⟩)

/-- Format-3 preorder decoding (`1` split; leaves `000` natural, `001` centred, `010` second
order; the invalid code `011` decodes to a split at a NaN point, which fails). -/
partial def decQ (d : Nat) (s : ByteArray) (l : Nat) (env : Array Interval64) (pos : Nat) :
    QCert × Nat :=
  if !bitAtC s pos then
    let b1 := bitAtC s (pos + 1)
    let b2 := bitAtC s (pos + 2)
    (if b1 then (if b2 then .split 0 KF.qNaN default default else .q2)
     else .leaf (if b2 then cenOf env.toList else .nat), pos + 3)
  else
    let i := l % d
    let X := env.getD i zeroI
    let m := midF X.lo X.hi
    let (L, p1) := decQ d s (l + 1) (env.set! i ⟨X.lo, m⟩) (pos + 1)
    let (R, p2) := decQ d s (l + 1) (env.set! i ⟨m, X.hi⟩) p1
    (.split i m.toBits.toNat L R, p2)

def decodeGridQ (d l0 : Nat) (hex : String) (env : List Interval64) : QCert :=
  (decQ d hex.toUTF8 l0 env.toArray 0).1

def checkGridQSpec [ExtTbl] (e : IExpr) (upper : Bool) (c d l0 : Nat) (hex : String)
    (env : List Interval64) : Bool :=
  checkQ e upper (if upper then gLe c else gGe c) (decodeGridQ d l0 hex env) env

theorem checkQ_split_map [ExtTbl] (e : IExpr) (upper : Bool) (g : KI → Bool) (i m : Nat)
    (l r : QCert) (env : List KI) :
    checkQ e upper g (.split i m l r) (env.map toIC) =
      (!isNaN m && Nat.blt m (2 ^ 64) &&
        checkQ e upper g l ((env.set i ⟨(env.getD i zeroK).lo, m⟩).map toIC) &&
        checkQ e upper g r ((env.set i ⟨m, (env.getD i zeroK).hi⟩).map toIC)) := by
  simp only [checkQ, getD_map_toIC, List.map_set]
  rfl

/-! ### Native checker -/

/-- Combined tape for format 3: as `tapeTOf`, with output registers `compile e`,
`compile (e.deriv k)` (`k < d`), `compile (hessQ e k j)` (row-major `d × d`), and the side
conditions `domConds e` (their number is returned) followed by `domConds (e.deriv k)`, `k < d`. -/
def tapeQOf (e : IExpr) (d : Nat) :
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
    for c in domConds e do
      let (k, r) ← condTape c
      cs := cs.push k.toUInt32 |>.push r.toUInt32
    let ne := cs.size / 2
    for i in [0:d] do
      for c in domConds (e.deriv i) do
        let (k, r) ← condTape c
        cs := cs.push k.toUInt32 |>.push r.toUInt32
    return (outs, cs, ne)
  match act.run (#[], #[], {}) with
  | some ((outs, cs, ne), (code, ks, _)) =>
    if 0 < code.size && code.size ≤ 3 * 4096 then some (code, ks, outs, cs, ne) else none
  | none => none

/-- The constants `ofRat 0`, `ofRat 2`, `ofRat (1/2)` of the second-order leaf. -/
def q2Consts : FloatArray :=
  let f (q : Rat) : List Float := match compile (.rat q) with
    | .const I => [I.lo, I.hi]
    | _ => [0, 0]
  ⟨(f 0 ++ f 2 ++ f (1 / 2)).toArray⟩

/-- The format-3 problem file read by `realfp-grid` (`grid/src/problem.cpp`, version 3): as
`problemTextT`, with the Hessian registers after the gradient in `outs` (`1 + d + d²` entries),
`econds` (the number of side conditions of `f` itself; the rest are those of `∂ₖf`, `k < d`) and
the leaf constants `q2consts` (`ofRat 0`, `ofRat 2`, `ofRat (1/2)`). -/
def problemTextQ (e : IExpr) (upper : Bool) (c : Nat) (env : List Interval64) : Option String :=
  (tapeQOf e env.length).map fun (code, ks, outs, cs, ne) => Id.run do
    let mut s := "realfp-grid-problem 3\n"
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
    s := s ++ s!"econds {ne}\n"
    s := s ++ s!"conds {cs.size / 2}\n"
    for i in [0:cs.size / 2] do
      s := s ++ s!"{cs[2 * i]!} {cs[2 * i + 1]!}\n"
    s := s ++ "q2consts " ++ " ".intercalate (q2Consts.data.toList.map fun x => hex16 x.toBits.toNat) ++ "\n"
    return s

/-- The C runtime for format 3 (`c/grid_tape.c`). -/
@[extern "rfg_check_q2"]
opaque checkTapeQExt (code : @& ByteArray) (ks : @& FloatArray) (outs : @& ByteArray)
  (conds : @& ByteArray) (necond : UInt32) (qk : @& FloatArray) (upper : UInt8) (c : UInt64)
  (d : UInt32) (l0 : UInt32) (hex : @& String) (box : @& FloatArray)
  (fns : @& Array (Interval64 → Interval64))
  (atan2 : @& (Interval64 → Interval64 → Interval64)) : Bool

def checkGridQImpl [ExtTbl] (e : IExpr) (upper : Bool) (c d l0 : Nat) (hex : String)
    (env : List Interval64) : Bool :=
  match tapeQOf e d with
  | some (code, ks, outs, cs, ne) =>
      if env.length == d && 0 < d && d ≤ 16 && c < 2 ^ 64 && l0 < 2 ^ 20 && ne < 2 ^ 32 then
        checkTapeQExt (u32Bytes code) ⟨ks⟩ (u32Bytes outs) (u32Bytes cs) ne.toUInt32 q2Consts
          (if upper then 1 else 0) c.toUInt64 d.toUInt32 l0.toUInt32 hex (boxFA env)
          Tape.unaryFns Tape.atan2Fn
      else checkGridQSpec e upper c d l0 hex env
  | none => checkGridQSpec e upper c d l0 hex env

/-- Format-3 certificate check of the (sub)tree `hex` rooted at depth `l0` on the box `env`. -/
@[implemented_by checkGridQImpl]
def checkGridQ [ExtTbl] (e : IExpr) (upper : Bool) (c d l0 : Nat) (hex : String)
    (env : List Interval64) : Bool :=
  checkGridQSpec e upper c d l0 hex env

theorem checkGridQ_eq [ExtTbl] (e : IExpr) (upper : Bool) (c d l0 : Nat) (hex : String)
    (env : List Interval64) :
    checkGridQ e upper c d l0 hex env =
      checkQ e upper (if upper then gLe c else gGe c) (decodeGridQ d l0 hex env) env := rfl


/-! ### Split format-3 certificates (same `Top` trees as formats 1 and 2) -/

def Top.toCertQ (d : Nat) : Top → List KI → QCert
  | .sub l0 hex, env => decodeGridQ d l0 hex (env.map toIC)
  | .split i m l r, env =>
    .split i m (l.toCertQ d (env.set i ⟨(env.getD i zeroK).lo, m⟩))
      (r.toCertQ d (env.set i ⟨m, (env.getD i zeroK).hi⟩))

def Job.checkQ [ExtTbl] (e : IExpr) (upper : Bool) (c d : Nat) (j : Job) : Bool :=
  checkGridQ e upper c d j.l0 j.hex (j.env.map toIC)

theorem Top.soundQP [ExtTbl] (e : IExpr) (upper : Bool) (c d : Nat) :
    ∀ (t : Top) (env : List KI), t.midsOK = true →
      AllP (fun j => Job.checkQ e upper c d j = true) (t.jobs env) →
      checkQ e upper (if upper then gLe c else gGe c) (t.toCertQ d env) (env.map toIC) = true := by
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
    simp only [Top.toCertQ, checkQ_split_map, hm.1.1.1, hm.1.1.2, ihl _ hm.1.2 h.1, ihr _ hm.2 h.2,
      Bool.and_self]

theorem Top.soundQ [ExtTbl] (e : IExpr) (upper : Bool) (c d : Nat) (t : Top) (env : List KI)
    (hm : t.midsOK = true) (hj : (t.jobs env).all (Job.checkQ e upper c d) = true) :
    checkQ e upper (if upper then gLe c else gGe c) (t.toCertQ d env) (env.map toIC) = true :=
  Top.soundQP e upper c d t env hm (AllP_of_all _ _ hj)

/-- Two-level split for format 3: a top tree whose leaves are format-3 certificates (e.g. from
`Top.soundQ` in other files). -/
inductive TopQ where
  | leaf (c : QCert)
  | split (i m : Nat) (l r : TopQ)

def TopQ.toCert : TopQ → QCert
  | .leaf c => c
  | .split i m l r => .split i m l.toCert r.toCert

def TopQ.midsOK : TopQ → Bool
  | .leaf _ => true
  | .split _ m l r => !isNaN m && Nat.blt m (2 ^ 64) && l.midsOK && r.midsOK

def TopQ.leaves : TopQ → List KI → List (QCert × List KI)
  | .leaf c, env => [(c, env)]
  | .split i m l r, env =>
    l.leaves (env.set i ⟨(env.getD i zeroK).lo, m⟩) ++ r.leaves (env.set i ⟨m, (env.getD i zeroK).hi⟩)

theorem TopQ.sound [ExtTbl] (e : IExpr) (upper : Bool) (g : KI → Bool) :
    ∀ (t : TopQ) (env : List KI), t.midsOK = true →
      AllP (fun p => checkQ e upper g p.1 (p.2.map toIC) = true) (t.leaves env) →
      checkQ e upper g t.toCert (env.map toIC) = true := by
  intro t
  induction t with
  | leaf c => intro env _ h; exact h.1
  | split i m l r ihl ihr =>
    intro env hm h
    simp only [TopQ.midsOK, Bool.and_eq_true] at hm
    simp only [TopQ.leaves] at h
    rw [AllP_append] at h
    simp only [TopQ.toCert, checkQ_split_map, hm.1.1.1, hm.1.1.2, ihl _ hm.1.2 h.1, ihr _ hm.2 h.2,
      Bool.and_self]

end RealFP.Grid
