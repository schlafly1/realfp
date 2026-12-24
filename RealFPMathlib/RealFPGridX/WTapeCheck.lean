import RealFPGridX.WPureTape

/-! # A proved validator for the prebuilt tapes (wip-purecheck)

The tapes of `WData` come from an untrusted builder (`WD.tapeQD`/`tapeTD`). This file checks a tape against its
expression without trusting the builder: an untrusted generator (below) proposes a node table (a DAG of the expression,
its derivatives and Hessian entries), tables of simplified forms (`dsimp`) and derivatives per node, the register of every
node, and witnesses for the side conditions; the validator checks each entry **locally** (one node, its children and the
tape instruction of its register). Nothing is unfolded into trees, so the cost is linear in the size of the DAG.
`tapeValid_sound`: an accepted tape has the facts `TapeFull` the pure checker needs. -/

open Interval64 Interval64.KF RealFP.Grid RealFP.Grid.WPure

namespace RealFP.Grid.WV

/-- A DAG node: an `IExpr` constructor whose children are node ids (smaller than the node's own id). `un f a` is
the elementary function with tape code `f` (0 exp … 13 matan). (`ext` has no tape and is not represented.) -/
inductive VN where
  | var (i : Nat)
  | rat (q : Rat)
  | pi
  | add (a b : Nat)
  | sub (a b : Nat)
  | mul (a b : Nat)
  | div (a b : Nat)
  | atan2 (a b : Nat)
  | neg (a : Nat)
  | inv (a : Nat)
  | sqrt (a : Nat)
  | abs (a : Nat)
  | pow (a n : Nat)
  | un (f a : Nat)
  deriving DecidableEq, Inhabited

def VN.hsh : VN → UInt64
  | .var i => mixHash 1 (hash i)
  | .rat q => mixHash 2 (mixHash (hash q.num) (hash q.den))
  | .pi => 3
  | .add a b => mixHash 4 (mixHash (hash a) (hash b))
  | .sub a b => mixHash 5 (mixHash (hash a) (hash b))
  | .mul a b => mixHash 6 (mixHash (hash a) (hash b))
  | .div a b => mixHash 7 (mixHash (hash a) (hash b))
  | .atan2 a b => mixHash 8 (mixHash (hash a) (hash b))
  | .neg a => mixHash 9 (hash a)
  | .inv a => mixHash 10 (hash a)
  | .sqrt a => mixHash 11 (hash a)
  | .abs a => mixHash 12 (hash a)
  | .pow a n => mixHash 13 (mixHash (hash a) (hash n))
  | .un f a => mixHash 14 (mixHash (hash f) (hash a))

instance : Hashable VN := ⟨VN.hsh⟩

/-- The elementary function with tape code `f`. -/
def ufE (f : Nat) (x : IExpr) : IExpr :=
  match f with
  | 0 => .exp x | 1 => .log x | 2 => .sin x | 3 => .cos x | 4 => .atan x | 5 => .sinh x | 6 => .cosh x
  | 7 => .tanh x | 8 => .log2 x | 9 => .log10 x | 10 => .tan x | 11 => .asin x | 12 => .acos x | _ => .matan x

def VN.kids : VN → List Nat
  | .add a b | .sub a b | .mul a b | .div a b | .atan2 a b => [a, b]
  | .neg a | .inv a | .sqrt a | .abs a | .pow a _ | .un _ a => [a]
  | _ => []

def VN.toE (v : VN) (d : Nat → IExpr) : IExpr :=
  match v with
  | .var i => .var i
  | .rat q => .rat q
  | .pi => .pi
  | .add a b => .add (d a) (d b)
  | .sub a b => .sub (d a) (d b)
  | .mul a b => .mul (d a) (d b)
  | .div a b => .div (d a) (d b)
  | .atan2 a b => .atan2 (d a) (d b)
  | .neg a => .neg (d a)
  | .inv a => .inv (d a)
  | .sqrt a => .sqrt (d a)
  | .abs a => .abs (d a)
  | .pow a n => .pow (d a) n
  | .un f a => ufE f (d a)

theorem VN.toE_congr (v : VN) (d d' : Nat → IExpr) (h : ∀ c ∈ v.kids, d c = d' c) : v.toE d = v.toE d' := by
  cases v <;> simp_all [VN.toE, VN.kids]

/-- The tree of node `i` (proofs only; never computed). -/
def den (G : Array VN) (i : Nat) : IExpr :=
  match G[i]? with
  | none => .rat 0
  | some v => v.toE (fun c => if h : c < i then den G c else .rat 0)
termination_by i
decreasing_by exact h

def VN.okL (i : Nat) (v : VN) : Bool :=
  v.kids.all (· < i) && (match v with | .un f _ => f < 14 | _ => true)

/-- Well-formed: children before parents, elementary codes in range. -/
def wfV (G : Array VN) : Bool := (List.range G.size).all fun i => (G[i]?.map (VN.okL i)).getD true

theorem wfV_at {G : Array VN} (hw : wfV G = true) {i : Nat} {v : VN} (hi : G[i]? = some v) : v.okL i = true := by
  have hlt : i < G.size := (Array.getElem?_eq_some_iff.1 hi).1
  have := List.all_eq_true.1 hw i (List.mem_range.2 hlt)
  simpa [hi] using this

theorem kids_lt {G : Array VN} (hw : wfV G = true) {i : Nat} {v : VN} (hi : G[i]? = some v) :
    ∀ c ∈ v.kids, c < i := by
  have := wfV_at hw hi
  simp only [VN.okL, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
  exact this.1

theorem den_eq {G : Array VN} (hw : wfV G = true) {i : Nat} {v : VN} (hi : G[i]? = some v) :
    den G i = v.toE (den G) := by
  rw [den, hi]
  simp only
  apply VN.toE_congr
  intro c hc
  simp [kids_lt hw hi c hc]

/-! ### The simplifier's constructors, by the shape of their arguments -/

def rq : IExpr → Option Rat
  | .rat q => some q
  | _ => none

def nq : IExpr → Option IExpr
  | .neg a => some a
  | _ => none

/-- `.mul (.rat q) c` -/
def mq : IExpr → Option (Rat × IExpr)
  | .mul (.rat q) c => some (q, c)
  | _ => none

theorem mkAdd_eq (a b : IExpr) : mkAdd a b = match rq a, rq b with
    | some p, some q => .rat (p + q)
    | some p, none => bif p == 0 then b else .add a b
    | none, some q => bif q == 0 then a else .add a b
    | none, none => .add a b := by
  cases a <;> cases b <;> rfl

theorem mkNeg_eq (a : IExpr) : mkNeg a = match rq a, nq a with
    | some p, _ => .rat (-p)
    | none, some x => x
    | none, none => .neg a := by
  cases a <;> rfl

theorem mkSub_eq (a b : IExpr) : mkSub a b = match rq a, rq b with
    | some p, some q => .rat (p - q)
    | some p, none => bif p == 0 then mkNeg b else .sub a b
    | none, some q => bif q == 0 then a else .sub a b
    | none, none => .sub a b := by
  cases a <;> cases b <;> rfl

theorem mkMulC_eq (p : Rat) (b : IExpr) : mkMulC p b = match rq b, mq b with
    | some q, _ => .rat (p * q)
    | none, some (q, c) => bif p * q == 0 then .rat 0 else bif p * q == 1 then c else .mul (.rat (p * q)) c
    | none, none => bif p == 0 then .rat 0 else bif p == 1 then b else .mul (.rat p) b := by
  cases b <;> try rfl
  rename_i x c
  cases x <;> rfl

theorem mkMul_eq (a b : IExpr) : mkMul a b = match rq a, rq b with
    | some p, _ => mkMulC p b
    | none, some q => mkMulC q a
    | none, none => .mul a b := by
  cases a <;> cases b <;> rfl

theorem mkDiv_eq (a b : IExpr) : mkDiv a b = match rq b with
    | some q => bif q == 0 then .rat 0 else mkMulC (1 / q) a
    | none => .div a b := by
  cases b <;> rfl

theorem mkPow_eq (a : IExpr) (n : Nat) : mkPow a n = match rq a with
    | some p => .rat (p ^ n)
    | none => bif Nat.beq n 0 then .rat 1 else bif Nat.beq n 1 then a else .pow a n := by
  cases a <;> rfl

/-! ### Lookups in the node table -/

/-- The node table and an (untrusted) index; every lookup is re-checked against the table. -/
structure VC where
  G : Array VN
  idx : Std.HashMap VN Nat

def VC.find (c : VC) (v : VN) : Option Nat :=
  match c.idx[v]? with
  | some i => if c.G[i]? = some v then some i else none
  | none => none

theorem VC.find_some {c : VC} {v : VN} {i : Nat} (h : c.find v = some i) : c.G[i]? = some v := by
  unfold VC.find at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h

/-- Rational node? (`none` also out of range.) -/
def VC.rqV (c : VC) (x : Nat) : Option Rat :=
  match c.G[x]? with
  | some (.rat q) => some q
  | _ => none

def VC.nqV (c : VC) (x : Nat) : Option Nat :=
  match c.G[x]? with
  | some (.neg a) => some a
  | _ => none

def VC.mqV (c : VC) (x : Nat) : Option (Rat × Nat) :=
  match c.G[x]? with
  | some (.mul y z) => (c.rqV y).map (fun q => (q, z))
  | _ => none

theorem ufE_rq (f : Nat) (x : IExpr) : rq (ufE f x) = none := by
  unfold ufE; split <;> rfl
theorem ufE_nq (f : Nat) (x : IExpr) : nq (ufE f x) = none := by
  unfold ufE; split <;> rfl
theorem ufE_mq (f : Nat) (x : IExpr) : mq (ufE f x) = none := by
  unfold ufE; split <;> rfl


theorem den_find {c : VC} (hw : wfV c.G = true) {v : VN} {i : Nat} (h : c.find v = some i) : den c.G i = v.toE (den c.G) :=
  den_eq hw (VC.find_some h)

theorem den_rq {c : VC} (hw : wfV c.G = true) {x : Nat} (hx : x < c.G.size) : rq (den c.G x) = c.rqV x := by
  obtain ⟨v, hv⟩ : ∃ v, c.G[x]? = some v := ⟨_, Array.getElem?_eq_getElem hx⟩
  rw [den_eq hw hv, VC.rqV, hv]
  cases v <;> simp only [VN.toE] <;> first | rfl | exact ufE_rq _ _

theorem den_nq {c : VC} (hw : wfV c.G = true) {x : Nat} (hx : x < c.G.size) : nq (den c.G x) = (c.nqV x).map (den c.G) := by
  obtain ⟨v, hv⟩ : ∃ v, c.G[x]? = some v := ⟨_, Array.getElem?_eq_getElem hx⟩
  rw [den_eq hw hv, VC.nqV, hv]
  cases v <;> simp only [VN.toE, Option.map] <;> first | rfl | exact ufE_nq _ _

theorem mq_mul (X C : IExpr) : mq (.mul X C) = (rq X).map (fun q => (q, C)) := by
  cases X <;> rfl

theorem den_mq {c : VC} (hw : wfV c.G = true) {x : Nat} (hx : x < c.G.size) : mq (den c.G x) = (c.mqV x).map (fun p => (p.1, den c.G p.2)) := by
  obtain ⟨v, hv⟩ : ∃ v, c.G[x]? = some v := ⟨_, Array.getElem?_eq_getElem hx⟩
  rw [den_eq hw hv, VC.mqV, hv]
  cases v <;> simp only [VN.toE, Option.map] <;> try first | rfl | exact ufE_mq _ _
  rename_i y z
  have hy : y < c.G.size := by
    have := kids_lt hw hv y (by simp [VN.kids])
    have := (Array.getElem?_eq_some_iff.1 hv).1
    omega
  rw [mq_mul, den_rq hw hy]
  cases c.rqV y <;> rfl

/-! ### The simplifier on node ids -/

theorem fin {c : VC} (hw : wfV c.G = true) {v : VN} {z : Nat} (h : c.find v = some z) :
    den c.G z = v.toE (den c.G) ∧ z < c.G.size :=
  ⟨den_find hw h, (Array.getElem?_eq_some_iff.1 (VC.find_some h)).1⟩

theorem lt_of_rqV {c : VC} {x : Nat} {q : Rat} (h : c.rqV x = some q) : x < c.G.size := by
  unfold VC.rqV at h
  split at h
  · rename_i h'; exact (Array.getElem?_eq_some_iff.1 h').1
  · cases h

theorem lt_of_nqV {c : VC} (hw : wfV c.G = true) {x a : Nat} (h : c.nqV x = some a) : a < c.G.size := by
  unfold VC.nqV at h
  split at h
  · rename_i a' h'
    cases h
    have := kids_lt hw h' _ (List.mem_singleton_self _)
    have := (Array.getElem?_eq_some_iff.1 h').1
    omega
  · cases h

theorem lt_of_mqV {c : VC} (hw : wfV c.G = true) {x d : Nat} {q : Rat} (h : c.mqV x = some (q, d)) : d < c.G.size := by
  unfold VC.mqV at h
  split at h
  · rename_i y z h'
    cases hr : c.rqV y <;> simp [hr] at h
    obtain ⟨-, rfl⟩ := h
    have := kids_lt hw h' _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    have := (Array.getElem?_eq_some_iff.1 h').1
    omega
  · cases h

def VC.mkNegV (c : VC) (x : Nat) : Option Nat :=
  if x < c.G.size then
    match c.rqV x, c.nqV x with
    | some p, _ => c.find (.rat (-p))
    | none, some a => some a
    | none, none => c.find (.neg x)
  else none

def VC.mkAddV (c : VC) (x y : Nat) : Option Nat :=
  if x < c.G.size ∧ y < c.G.size then
    match c.rqV x, c.rqV y with
    | some p, some q => c.find (.rat (p + q))
    | some p, none => bif p == 0 then some y else c.find (.add x y)
    | none, some q => bif q == 0 then some x else c.find (.add x y)
    | none, none => c.find (.add x y)
  else none

def VC.mkSubV (c : VC) (x y : Nat) : Option Nat :=
  if x < c.G.size ∧ y < c.G.size then
    match c.rqV x, c.rqV y with
    | some p, some q => c.find (.rat (p - q))
    | some p, none => bif p == 0 then c.mkNegV y else c.find (.sub x y)
    | none, some q => bif q == 0 then some x else c.find (.sub x y)
    | none, none => c.find (.sub x y)
  else none

def VC.mkMulCV (c : VC) (p : Rat) (y : Nat) : Option Nat :=
  if y < c.G.size then
    match c.rqV y, c.mqV y with
    | some q, _ => c.find (.rat (p * q))
    | none, some (q, d) =>
      bif p * q == 0 then c.find (.rat 0) else bif p * q == 1 then some d else
        (c.find (.rat (p * q))).bind fun r => c.find (.mul r d)
    | none, none =>
      bif p == 0 then c.find (.rat 0) else bif p == 1 then some y else
        (c.find (.rat p)).bind fun r => c.find (.mul r y)
  else none

def VC.mkMulV (c : VC) (x y : Nat) : Option Nat :=
  if x < c.G.size ∧ y < c.G.size then
    match c.rqV x, c.rqV y with
    | some p, _ => c.mkMulCV p y
    | none, some q => c.mkMulCV q x
    | none, none => c.find (.mul x y)
  else none

def VC.mkDivV (c : VC) (x y : Nat) : Option Nat :=
  if x < c.G.size ∧ y < c.G.size then
    match c.rqV y with
    | some q => bif q == 0 then c.find (.rat 0) else c.mkMulCV (1 / q) x
    | none => c.find (.div x y)
  else none

def VC.mkPowV (c : VC) (x n : Nat) : Option Nat :=
  if x < c.G.size then
    match c.rqV x with
    | some p => c.find (.rat (p ^ n))
    | none => bif Nat.beq n 0 then c.find (.rat 1) else bif Nat.beq n 1 then some x else c.find (.pow x n)
  else none

/-- A result: its tree and that it is in range. -/
def Res (c : VC) (z : Nat) (e : IExpr) : Prop := den c.G z = e ∧ z < c.G.size

theorem res_find {c : VC} (hw : wfV c.G = true) {v : VN} {z : Nat} {e : IExpr} (h : c.find v = some z)
    (he : v.toE (den c.G) = e) : Res c z e := by
  obtain ⟨h1, h2⟩ := fin hw h; exact ⟨h1.trans he, h2⟩

theorem mkNegV_den {c : VC} (hw : wfV c.G = true) {x z : Nat} (h : c.mkNegV x = some z) :
    Res c z (mkNeg (den c.G x)) := by
  unfold VC.mkNegV at h
  split at h
  · rename_i hx
    rw [mkNeg_eq, den_rq hw hx, den_nq hw hx]
    cases hp : c.rqV x <;> cases hn : c.nqV x <;> simp only [hp, hn] at h ⊢
    · exact res_find hw h rfl
    · cases h; exact ⟨rfl, lt_of_nqV hw hn⟩
    · exact res_find hw h rfl
    · exact res_find hw h rfl
  · cases h

theorem mkAddV_den {c : VC} (hw : wfV c.G = true) {x y z : Nat} (h : c.mkAddV x y = some z) :
    Res c z (mkAdd (den c.G x) (den c.G y)) := by
  unfold VC.mkAddV at h
  split at h
  · rename_i hxy
    rw [mkAdd_eq, den_rq hw hxy.1, den_rq hw hxy.2]
    cases hp : c.rqV x <;> cases hq : c.rqV y <;> simp only [hp, hq] at h ⊢
    · exact res_find hw h rfl
    · rename_i q
      cases hb : (q == 0) <;> simp only [hb, Bool.cond_true, Bool.cond_false] at h ⊢
      · exact res_find hw h rfl
      · cases h; exact ⟨rfl, hxy.1⟩
    · rename_i p
      cases hb : (p == 0) <;> simp only [hb, Bool.cond_true, Bool.cond_false] at h ⊢
      · exact res_find hw h rfl
      · cases h; exact ⟨rfl, hxy.2⟩
    · exact res_find hw h rfl
  · cases h

theorem mkSubV_den {c : VC} (hw : wfV c.G = true) {x y z : Nat} (h : c.mkSubV x y = some z) :
    Res c z (mkSub (den c.G x) (den c.G y)) := by
  unfold VC.mkSubV at h
  split at h
  · rename_i hxy
    rw [mkSub_eq, den_rq hw hxy.1, den_rq hw hxy.2]
    cases hp : c.rqV x <;> cases hq : c.rqV y <;> simp only [hp, hq] at h ⊢
    · exact res_find hw h rfl
    · rename_i q
      cases hb : (q == 0) <;> simp only [hb, Bool.cond_true, Bool.cond_false] at h ⊢
      · exact res_find hw h rfl
      · cases h; exact ⟨rfl, hxy.1⟩
    · rename_i p
      cases hb : (p == 0) <;> simp only [hb, Bool.cond_true, Bool.cond_false] at h ⊢
      · exact res_find hw h rfl
      · exact mkNegV_den hw h
    · exact res_find hw h rfl
  · cases h

theorem mkMulCV_den {c : VC} (hw : wfV c.G = true) {p : Rat} {y z : Nat} (h : c.mkMulCV p y = some z) :
    Res c z (mkMulC p (den c.G y)) := by
  unfold VC.mkMulCV at h
  split at h
  · rename_i hy
    rw [mkMulC_eq, den_rq hw hy, den_mq hw hy]
    cases hq : c.rqV y <;> cases hm : c.mqV y <;> simp only [hq, hm, Option.map] at h ⊢
    · cases hb : (p == 0) <;> simp only [hb, Bool.cond_true, Bool.cond_false] at h ⊢
      · cases hb1 : (p == 1) <;> simp only [hb1, Bool.cond_true, Bool.cond_false] at h ⊢
        · simp only [Option.bind_eq_some_iff] at h
          obtain ⟨r, hr, hz⟩ := h
          obtain ⟨hr1, -⟩ := fin hw hr
          exact res_find hw hz (by simp [VN.toE, hr1])
        · cases h; exact ⟨rfl, hy⟩
      · exact res_find hw h rfl
    · rename_i qd
      obtain ⟨q, d⟩ := qd
      simp only at h ⊢
      cases hb : (p * q == 0) <;> simp only [hb, Bool.cond_true, Bool.cond_false] at h ⊢
      · cases hb1 : (p * q == 1) <;> simp only [hb1, Bool.cond_true, Bool.cond_false] at h ⊢
        · simp only [Option.bind_eq_some_iff] at h
          obtain ⟨r, hr, hz⟩ := h
          obtain ⟨hr1, -⟩ := fin hw hr
          exact res_find hw hz (by simp [VN.toE, hr1])
        · cases h; exact ⟨rfl, lt_of_mqV hw hm⟩
      · exact res_find hw h rfl
    · exact res_find hw h rfl
    · exact res_find hw h rfl
  · cases h

theorem mkMulV_den {c : VC} (hw : wfV c.G = true) {x y z : Nat} (h : c.mkMulV x y = some z) :
    Res c z (mkMul (den c.G x) (den c.G y)) := by
  unfold VC.mkMulV at h
  split at h
  · rename_i hxy
    rw [mkMul_eq, den_rq hw hxy.1, den_rq hw hxy.2]
    cases hp : c.rqV x <;> cases hq : c.rqV y <;> simp only [hp, hq] at h ⊢
    · exact res_find hw h rfl
    · exact mkMulCV_den hw h
    · exact mkMulCV_den hw h
    · exact mkMulCV_den hw h
  · cases h

theorem mkDivV_den {c : VC} (hw : wfV c.G = true) {x y z : Nat} (h : c.mkDivV x y = some z) :
    Res c z (mkDiv (den c.G x) (den c.G y)) := by
  unfold VC.mkDivV at h
  split at h
  · rename_i hxy
    rw [mkDiv_eq, den_rq hw hxy.2]
    cases hq : c.rqV y <;> simp only [hq] at h ⊢
    · exact res_find hw h rfl
    · rename_i q
      cases hb : (q == 0) <;> simp only [hb, Bool.cond_true, Bool.cond_false] at h ⊢
      · exact mkMulCV_den hw h
      · exact res_find hw h rfl
  · cases h

theorem mkPowV_den {c : VC} (hw : wfV c.G = true) {x n z : Nat} (h : c.mkPowV x n = some z) :
    Res c z (mkPow (den c.G x) n) := by
  unfold VC.mkPowV at h
  split at h
  · rename_i hx
    rw [mkPow_eq, den_rq hw hx]
    cases hp : c.rqV x <;> simp only [hp] at h ⊢
    · cases hb : Nat.beq n 0 <;> simp only [hb, Bool.cond_true, Bool.cond_false] at h ⊢
      · cases hb1 : Nat.beq n 1 <;> simp only [hb1, Bool.cond_true, Bool.cond_false] at h ⊢
        · exact res_find hw h rfl
        · cases h; exact ⟨rfl, hx⟩
      · exact res_find hw h rfl
    · exact res_find hw h rfl
  · cases h

/-! ### Combined forms -/

section
variable {c : VC} (hw : wfV c.G = true)
include hw

theorem res_mkNeg {u z : Nat} {U : IExpr} (hu : Res c u U) (h : c.mkNegV u = some z) : Res c z (mkNeg U) := by
  have := mkNegV_den hw h; rw [hu.1] at this; exact this
theorem res_mkAdd {u v z : Nat} {U V : IExpr} (hu : Res c u U) (hv : Res c v V) (h : c.mkAddV u v = some z) :
    Res c z (mkAdd U V) := by
  have := mkAddV_den hw h; rw [hu.1, hv.1] at this; exact this
theorem res_mkSub {u v z : Nat} {U V : IExpr} (hu : Res c u U) (hv : Res c v V) (h : c.mkSubV u v = some z) :
    Res c z (mkSub U V) := by
  have := mkSubV_den hw h; rw [hu.1, hv.1] at this; exact this
theorem res_mkMul {u v z : Nat} {U V : IExpr} (hu : Res c u U) (hv : Res c v V) (h : c.mkMulV u v = some z) :
    Res c z (mkMul U V) := by
  have := mkMulV_den hw h; rw [hu.1, hv.1] at this; exact this
theorem res_mkDiv {u v z : Nat} {U V : IExpr} (hu : Res c u U) (hv : Res c v V) (h : c.mkDivV u v = some z) :
    Res c z (mkDiv U V) := by
  have := mkDivV_den hw h; rw [hu.1, hv.1] at this; exact this
theorem res_mkPow {u n z : Nat} {U : IExpr} (hu : Res c u U) (h : c.mkPowV u n = some z) : Res c z (mkPow U n) := by
  have := mkPowV_den hw h; rw [hu.1] at this; exact this
theorem res_node1 {u z : Nat} {U : IExpr} (hu : Res c u U) {mk : Nat → VN} {E : IExpr → IExpr}
    (hmk : ∀ d : Nat → IExpr, (mk u).toE d = E (d u)) (h : c.find (mk u) = some z) : Res c z (E U) :=
  res_find hw h (by rw [hmk, hu.1])
theorem res_rat {q : Rat} {z : Nat} (h : c.find (.rat q) = some z) : Res c z (.rat q) := res_find hw h rfl
end

theorem ufE_dsimp (f : Nat) (A : IExpr) : (ufE f A).dsimp = ufE f A.dsimp := by
  unfold ufE; split <;> rfl

theorem res_lt_size {c : VC} {x : Nat} {v : VN} (h : c.G[x]? = some v) : x < c.G.size :=
  (Array.getElem?_eq_some_iff.1 h).1

/-! ### Simplified forms: one table entry per node, checked locally -/

def tab (S : Array (Option Nat)) (x : Nat) : Option Nat := S.getD x none

/-- `dsimp` of node `x` from the entries of its children. -/
def dsimpRule (c : VC) (S : Array (Option Nat)) (x : Nat) : Option Nat :=
  match c.G[x]? with
  | some (.add a b) => (tab S a).bind fun u => (tab S b).bind fun v => c.mkAddV u v
  | some (.sub a b) => (tab S a).bind fun u => (tab S b).bind fun v => c.mkSubV u v
  | some (.mul a b) => (tab S a).bind fun u => (tab S b).bind fun v => c.mkMulV u v
  | some (.div a b) => (tab S a).bind fun u => (tab S b).bind fun v => c.mkDivV u v
  | some (.neg a) => (tab S a).bind fun u => c.mkNegV u
  | some (.pow a n) => (tab S a).bind fun u => c.mkPowV u n
  | some (.inv a) => (tab S a).bind fun u => c.find (.inv u)
  | some (.sqrt a) => (tab S a).bind fun u => c.find (.sqrt u)
  | some (.abs a) => (tab S a).bind fun u => c.find (.abs u)
  | some (.un f a) => (tab S a).bind fun u => c.find (.un f u)
  | some _ => some x
  | none => none

def tabOKw (S : Array (Option Nat)) (rule : Nat → Option Nat) : Bool :=
  (List.range S.size).all fun x => match S[x]? with
    | some (some z) => rule x == some z
    | _ => true

theorem tabOKw_at {S : Array (Option Nat)} {rule : Nat → Option Nat} (h : tabOKw S rule = true) {x z : Nat}
    (hx : tab S x = some z) : rule x = some z := by
  have hlt : x < S.size := by
    unfold tab at hx
    rcases Nat.lt_or_ge x S.size with h1 | h1
    · exact h1
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h1] at hx; cases hx
  have := List.all_eq_true.1 h x (List.mem_range.2 hlt)
  unfold tab at hx
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt] at hx
  simp only [Option.getD_some] at hx
  rw [Array.getElem?_eq_getElem hlt, hx] at this
  simpa using this

/-- Strong induction below a bound. -/
theorem strong {P : Nat → Prop} (h : ∀ x, (∀ y, y < x → P y) → P x) : ∀ x, P x := by
  intro x
  have : ∀ N, ∀ y, y < N → P y := by
    intro N
    induction N with
    | zero => intro y hy; omega
    | succ N ih => intro y hy; exact h y (fun w hw => ih w (by omega))
  exact this (x + 1) x (by omega)

theorem kid_lt {G : Array VN} (hw : wfV G = true) {x : Nat} {v : VN} (hv : G[x]? = some v) {a : Nat}
    (ha : a ∈ v.kids) : a < x := kids_lt hw hv a ha

theorem S_den {c : VC} (hw : wfV c.G = true) {S : Array (Option Nat)} (hS : tabOKw S (dsimpRule c S) = true) :
    ∀ x z, tab S x = some z → Res c z (den c.G x).dsimp := by
  refine strong fun x ih z hz => ?_
  have h := tabOKw_at hS hz
  unfold dsimpRule at h
  cases hv : c.G[x]? with
  | none => simp [hv] at h
  | some v =>
    simp only [hv] at h
    rw [den_eq hw hv]
    have hk : ∀ a ∈ v.kids, a < x := kids_lt hw hv
    cases v with
    | add a b =>
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, w, hw', hz'⟩ := h
      exact res_mkAdd hw (ih a (hk _ (by simp [VN.kids])) u hu) (ih b (hk _ (by simp [VN.kids])) w hw') hz'
    | sub a b =>
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, w, hw', hz'⟩ := h
      exact res_mkSub hw (ih a (hk _ (by simp [VN.kids])) u hu) (ih b (hk _ (by simp [VN.kids])) w hw') hz'
    | mul a b =>
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, w, hw', hz'⟩ := h
      exact res_mkMul hw (ih a (hk _ (by simp [VN.kids])) u hu) (ih b (hk _ (by simp [VN.kids])) w hw') hz'
    | div a b =>
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, w, hw', hz'⟩ := h
      exact res_mkDiv hw (ih a (hk _ (by simp [VN.kids])) u hu) (ih b (hk _ (by simp [VN.kids])) w hw') hz'
    | neg a =>
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, hz'⟩ := h
      exact res_mkNeg hw (ih a (hk _ (by simp [VN.kids])) u hu) hz'
    | pow a n =>
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, hz'⟩ := h
      exact res_mkPow hw (ih a (hk _ (by simp [VN.kids])) u hu) hz'
    | inv a =>
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, hz'⟩ := h
      exact res_node1 hw (ih a (hk _ (by simp [VN.kids])) u hu) (fun _ => rfl) hz'
    | sqrt a =>
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, hz'⟩ := h
      exact res_node1 hw (ih a (hk _ (by simp [VN.kids])) u hu) (fun _ => rfl) hz'
    | abs a =>
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, hz'⟩ := h
      exact res_node1 hw (ih a (hk _ (by simp [VN.kids])) u hu) (fun _ => rfl) hz'
    | un f a =>
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, hz'⟩ := h
      simp only [VN.toE, ufE_dsimp]
      exact res_node1 hw (ih a (hk _ (by simp [VN.kids])) u hu) (E := ufE f) (fun _ => rfl) hz'
    | var i => cases h; exact ⟨by rw [den_eq hw hv]; rfl, res_lt_size hv⟩
    | rat q => cases h; exact ⟨by rw [den_eq hw hv]; rfl, res_lt_size hv⟩
    | pi => cases h; exact ⟨by rw [den_eq hw hv]; rfl, res_lt_size hv⟩
    | atan2 a b => cases h; exact ⟨by rw [den_eq hw hv]; rfl, res_lt_size hv⟩

/-! ### Derivatives: one table entry per node, checked locally (`IExpr.deriv i = dsimp ∘ diff i`) -/

/-- The derivative of `ufE f a` from the derivative `da` and the simplified form `sa` of `a`. -/
def unRule (c : VC) (f da sa : Nat) : Option Nat :=
  match f with
  | 0 => (c.find (.un 0 sa)).bind fun e => c.mkMulV e da
  | 1 => c.mkDivV da sa
  | 2 => (c.find (.un 3 sa)).bind fun e => c.mkMulV e da
  | 3 => (c.find (.un 2 sa)).bind fun e => (c.mkMulV e da).bind c.mkNegV
  | 4 => (c.find (.rat 1)).bind fun o => (c.mkPowV sa 2).bind fun p => (c.mkAddV o p).bind fun q => c.mkDivV da q
  | 5 => (c.find (.un 6 sa)).bind fun e => c.mkMulV e da
  | 6 => (c.find (.un 5 sa)).bind fun e => c.mkMulV e da
  | 7 => (c.find (.un 6 sa)).bind fun e => (c.mkPowV e 2).bind fun p => c.mkDivV da p
  | 8 => (c.mkDivV da sa).bind fun q => (c.find (.rat 2)).bind fun t => (c.find (.un 1 t)).bind fun l => c.mkDivV q l
  | 9 => (c.mkDivV da sa).bind fun q => (c.find (.rat 10)).bind fun t => (c.find (.un 1 t)).bind fun l => c.mkDivV q l
  | 10 => (c.find (.un 3 sa)).bind fun e => (c.mkPowV e 2).bind fun p => c.mkDivV da p
  | 11 => (c.find (.rat 1)).bind fun o => (c.mkPowV sa 2).bind fun p => (c.mkSubV o p).bind fun s =>
      (c.find (.sqrt s)).bind fun r => c.mkDivV da r
  | 12 => (c.find (.rat 1)).bind fun o => (c.mkPowV sa 2).bind fun p => (c.mkSubV o p).bind fun s =>
      (c.find (.sqrt s)).bind fun r => (c.mkDivV da r).bind c.mkNegV
  | 13 => c.find (.rat 0)
  | _ => none

theorem unRule_den {c : VC} (hw : wfV c.G = true) {i f da sa z : Nat} {A : IExpr}
    (hda : Res c da (A.diff i).dsimp) (hsa : Res c sa A.dsimp) (h : unRule c f da sa = some z) :
    Res c z ((ufE f A).diff i).dsimp := by
  match f, h with
  | 0, h =>
    simp only [unRule, Option.bind_eq_some_iff] at h
    obtain ⟨e, he, hz⟩ := h
    exact res_mkMul hw (res_node1 hw hsa (E := .exp) (fun _ => rfl) he) hda hz
  | 1, h => exact res_mkDiv hw hda hsa h
  | 2, h =>
    simp only [unRule, Option.bind_eq_some_iff] at h
    obtain ⟨e, he, hz⟩ := h
    exact res_mkMul hw (res_node1 hw hsa (E := .cos) (fun _ => rfl) he) hda hz
  | 3, h =>
    simp only [unRule, Option.bind_eq_some_iff] at h
    obtain ⟨e, he, m, hm, hz⟩ := h
    exact res_mkNeg hw (res_mkMul hw (res_node1 hw hsa (E := .sin) (fun _ => rfl) he) hda hm) hz
  | 4, h =>
    simp only [unRule, Option.bind_eq_some_iff] at h
    obtain ⟨o, ho, p, hp, q, hq, hz⟩ := h
    exact res_mkDiv hw hda (res_mkAdd hw (res_rat hw ho) (res_mkPow hw hsa hp) hq) hz
  | 5, h =>
    simp only [unRule, Option.bind_eq_some_iff] at h
    obtain ⟨e, he, hz⟩ := h
    exact res_mkMul hw (res_node1 hw hsa (E := .cosh) (fun _ => rfl) he) hda hz
  | 6, h =>
    simp only [unRule, Option.bind_eq_some_iff] at h
    obtain ⟨e, he, hz⟩ := h
    exact res_mkMul hw (res_node1 hw hsa (E := .sinh) (fun _ => rfl) he) hda hz
  | 7, h =>
    simp only [unRule, Option.bind_eq_some_iff] at h
    obtain ⟨e, he, p, hp, hz⟩ := h
    exact res_mkDiv hw hda (res_mkPow hw (res_node1 hw hsa (E := .cosh) (fun _ => rfl) he) hp) hz
  | 8, h =>
    simp only [unRule, Option.bind_eq_some_iff] at h
    obtain ⟨q, hq, t, ht, l, hl, hz⟩ := h
    exact res_mkDiv hw (res_mkDiv hw hda hsa hq) (res_node1 hw (res_rat hw ht) (E := .log) (fun _ => rfl) hl) hz
  | 9, h =>
    simp only [unRule, Option.bind_eq_some_iff] at h
    obtain ⟨q, hq, t, ht, l, hl, hz⟩ := h
    exact res_mkDiv hw (res_mkDiv hw hda hsa hq) (res_node1 hw (res_rat hw ht) (E := .log) (fun _ => rfl) hl) hz
  | 10, h =>
    simp only [unRule, Option.bind_eq_some_iff] at h
    obtain ⟨e, he, p, hp, hz⟩ := h
    exact res_mkDiv hw hda (res_mkPow hw (res_node1 hw hsa (E := .cos) (fun _ => rfl) he) hp) hz
  | 11, h =>
    simp only [unRule, Option.bind_eq_some_iff] at h
    obtain ⟨o, ho, p, hp, s, hs, r, hr, hz⟩ := h
    exact res_mkDiv hw hda (res_node1 hw (res_mkSub hw (res_rat hw ho) (res_mkPow hw hsa hp) hs)
      (E := .sqrt) (fun _ => rfl) hr) hz
  | 12, h =>
    simp only [unRule, Option.bind_eq_some_iff] at h
    obtain ⟨o, ho, p, hp, s, hs, r, hr, m, hm, hz⟩ := h
    exact res_mkNeg hw (res_mkDiv hw hda (res_node1 hw (res_mkSub hw (res_rat hw ho) (res_mkPow hw hsa hp) hs)
      (E := .sqrt) (fun _ => rfl) hr) hm) hz
  | 13, h => exact res_rat hw h
  | _ + 14, h => simp [unRule] at h

/-- The base and exponent - 1 of a `pow b (m + 1)` node. -/
def VC.powKid (c : VC) (b0 : Nat) : Option (Nat × Nat) :=
  match c.G[b0]? with
  | some (.pow b (m + 1)) => some (b, m)
  | _ => none

def derivRule (c : VC) (S D : Array (Option Nat)) (i x : Nat) : Option Nat :=
  match c.G[x]? with
  | some (.var j) => c.find (.rat (bif Nat.beq j i then 1 else 0))
  | some (.rat _) | some .pi | some (.atan2 _ _) => c.find (.rat 0)
  | some (.add a b) => (tab D a).bind fun u => (tab D b).bind fun v => c.mkAddV u v
  | some (.sub a b) => (tab D a).bind fun u => (tab D b).bind fun v => c.mkSubV u v
  | some (.mul a b) => (tab D a).bind fun da => (tab D b).bind fun db => (tab S a).bind fun sa =>
      (tab S b).bind fun sb => (c.mkMulV da sb).bind fun u => (c.mkMulV sa db).bind fun v => c.mkAddV u v
  | some (.div a b0) =>
    match c.powKid b0 with
    | some (b, m) => (tab D a).bind fun da => (tab D b).bind fun db => (tab S a).bind fun sa =>
        (tab S b).bind fun sb => (c.mkMulV da sb).bind fun n1 => (c.find (.rat ((m + 1 : Nat) : Rat))).bind fun r =>
        (c.mkMulV r sa).bind fun t => (c.mkMulV t db).bind fun n2 => (c.mkSubV n1 n2).bind fun nm =>
        (c.mkPowV sb (m + 2)).bind fun p => c.mkDivV nm p
    | none => (tab D a).bind fun da => (tab D b0).bind fun db => (tab S a).bind fun sa =>
        (tab S b0).bind fun sb => (c.mkMulV da sb).bind fun n1 => (c.mkMulV sa db).bind fun n2 =>
        (c.mkSubV n1 n2).bind fun nm => (c.mkPowV sb 2).bind fun p => c.mkDivV nm p
  | some (.neg a) => (tab D a).bind c.mkNegV
  | some (.inv a) => (tab D a).bind fun da => (tab S a).bind fun sa => (c.mkPowV sa 2).bind fun p =>
      (c.mkDivV da p).bind c.mkNegV
  | some (.sqrt a) => (tab D a).bind fun da => (tab S a).bind fun sa => (c.find (.rat 2)).bind fun r =>
      (c.find (.sqrt sa)).bind fun q => (c.mkMulV r q).bind fun m => c.mkDivV da m
  | some (.abs a) => (tab D a).bind fun da => (tab S a).bind fun sa => (c.find (.abs sa)).bind fun ab =>
      (c.mkDivV sa ab).bind fun q => c.mkMulV q da
  | some (.pow a n) => (tab D a).bind fun da => (tab S a).bind fun sa => (c.find (.rat (n : Rat))).bind fun r =>
      (c.mkPowV sa (n - 1)).bind fun p => (c.mkMulV r p).bind fun m => c.mkMulV m da
  | some (.un f a) => (tab D a).bind fun da => (tab S a).bind fun sa => unRule c f da sa
  | none => none

theorem diff_div_gen (i : Nat) (A B : IExpr) (hB : ∀ b n, B ≠ .pow b (n + 1)) :
    (IExpr.div A B).diff i = .div (.sub (.mul (A.diff i) B) (.mul A (B.diff i))) (.pow B 2) := by
  cases B with
  | pow b k =>
    cases k with
    | zero => rfl
    | succ m => exact absurd rfl (hB b m)
  | _ => rfl

theorem den_not_pow {c : VC} (hw : wfV c.G = true) {b0 : Nat} (hb0 : b0 < c.G.size) (hp : c.powKid b0 = none) :
    ∀ b n, den c.G b0 ≠ .pow b (n + 1) := by
  intro b n he
  obtain ⟨v, hv⟩ : ∃ v, c.G[b0]? = some v := ⟨_, Array.getElem?_eq_getElem hb0⟩
  rw [den_eq hw hv] at he
  unfold VC.powKid at hp
  rw [hv] at hp
  cases v with
  | pow a k =>
    simp only [VN.toE, IExpr.pow.injEq] at he
    rw [he.2] at hp
    simp at hp
  | un f a =>
    simp only [VN.toE] at he
    revert he; unfold ufE; split <;> intro he <;> cases he
  | _ => simp [VN.toE] at he

theorem D_den {c : VC} (hw : wfV c.G = true) {S D : Array (Option Nat)} {i : Nat}
    (hS : tabOKw S (dsimpRule c S) = true) (hD : tabOKw D (derivRule c S D i) = true) :
    ∀ x z, tab D x = some z → Res c z ((den c.G x).diff i).dsimp := by
  refine strong fun x ih z hz => ?_
  have h := tabOKw_at hD hz
  have SD := S_den hw hS
  unfold derivRule at h
  cases hv : c.G[x]? with
  | none => simp [hv] at h
  | some v =>
    simp only [hv] at h
    rw [den_eq hw hv]
    have hk : ∀ a ∈ v.kids, a < x := kids_lt hw hv
    cases v with
    | var j => exact res_rat hw h
    | rat q => exact res_rat hw h
    | pi => exact res_rat hw h
    | atan2 a b => exact res_rat hw h
    | add a b =>
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, w, hw', hz'⟩ := h
      exact res_mkAdd hw (ih a (hk _ (by simp [VN.kids])) u hu) (ih b (hk _ (by simp [VN.kids])) w hw') hz'
    | sub a b =>
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, w, hw', hz'⟩ := h
      exact res_mkSub hw (ih a (hk _ (by simp [VN.kids])) u hu) (ih b (hk _ (by simp [VN.kids])) w hw') hz'
    | mul a b =>
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨da, hda, db, hdb, sa, hsa, sb, hsb, u, hu, w, hw', hz'⟩ := h
      have Da := ih a (hk _ (by simp [VN.kids])) da hda
      have Db := ih b (hk _ (by simp [VN.kids])) db hdb
      exact res_mkAdd hw (res_mkMul hw Da (SD b sb hsb) hu) (res_mkMul hw (SD a sa hsa) Db hw') hz'
    | div a b0 =>
      have ha := hk a (by simp [VN.kids])
      have hb0 := hk b0 (by simp [VN.kids])
      cases hp : c.powKid b0 with
      | some bm =>
        obtain ⟨b, m⟩ := bm
        have hpow : c.G[b0]? = some (.pow b (m + 1)) := by
          unfold VC.powKid at hp
          split at hp
          · rename_i b' m' h'
            simp only [Option.some.injEq, Prod.mk.injEq] at hp
            rw [← hp.1, ← hp.2]; exact h'
          · cases hp
        have hbb : b < b0 := kids_lt hw hpow b (by simp [VN.kids])
        simp only [hp, Option.bind_eq_some_iff] at h
        obtain ⟨da, hda, db, hdb, sa, hsa, sb, hsb, n1, hn1, r, hr, t, ht, n2, hn2, nm, hnm, p, hpp, hz'⟩ := h
        have Da := ih a ha da hda
        have Db := ih b (by omega) db hdb
        rw [show (VN.div a b0).toE (den c.G) = .div (den c.G a) (.pow (den c.G b) (m + 1)) by
          simp only [VN.toE]; rw [den_eq hw hpow]; rfl]
        simp only [IExpr.diff, IExpr.dsimp]
        exact res_mkDiv hw (res_mkSub hw (res_mkMul hw Da (SD b sb hsb) hn1)
          (res_mkMul hw (res_mkMul hw (res_rat hw hr) (SD a sa hsa) ht) Db hn2) hnm)
          (res_mkPow hw (SD b sb hsb) hpp) hz'
      | none =>
        simp only [hp, Option.bind_eq_some_iff] at h
        obtain ⟨da, hda, db, hdb, sa, hsa, sb, hsb, n1, hn1, n2, hn2, nm, hnm, p, hpp, hz'⟩ := h
        have Da := ih a ha da hda
        have Db := ih b0 hb0 db hdb
        have hsz : b0 < c.G.size := by have := res_lt_size hv; omega
        simp only [VN.toE]
        rw [diff_div_gen i _ _ (den_not_pow hw hsz hp)]
        simp only [IExpr.dsimp]
        exact res_mkDiv hw (res_mkSub hw (res_mkMul hw Da (SD b0 sb hsb) hn1)
          (res_mkMul hw (SD a sa hsa) Db hn2) hnm) (res_mkPow hw (SD b0 sb hsb) hpp) hz'
    | neg a =>
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨da, hda, hz'⟩ := h
      exact res_mkNeg hw (ih a (hk _ (by simp [VN.kids])) da hda) hz'
    | inv a =>
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨da, hda, sa, hsa, p, hp, q, hq, hz'⟩ := h
      exact res_mkNeg hw (res_mkDiv hw (ih a (hk _ (by simp [VN.kids])) da hda) (res_mkPow hw (SD a sa hsa) hp) hq) hz'
    | sqrt a =>
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨da, hda, sa, hsa, r, hr, q, hq, m, hm, hz'⟩ := h
      exact res_mkDiv hw (ih a (hk _ (by simp [VN.kids])) da hda)
        (res_mkMul hw (res_rat hw hr) (res_node1 hw (SD a sa hsa) (E := .sqrt) (fun _ => rfl) hq) hm) hz'
    | abs a =>
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨da, hda, sa, hsa, ab, hab, q, hq, hz'⟩ := h
      exact res_mkMul hw (res_mkDiv hw (SD a sa hsa) (res_node1 hw (SD a sa hsa) (E := .abs) (fun _ => rfl) hab) hq)
        (ih a (hk _ (by simp [VN.kids])) da hda) hz'
    | pow a n =>
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨da, hda, sa, hsa, r, hr, p, hp, m, hm, hz'⟩ := h
      exact res_mkMul hw (res_mkMul hw (res_rat hw hr) (res_mkPow hw (SD a sa hsa) hp) hm)
        (ih a (hk _ (by simp [VN.kids])) da hda) hz'
    | un f a =>
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨da, hda, sa, hsa, hz'⟩ := h
      exact unRule_den hw (ih a (hk _ (by simp [VN.kids])) da hda) (SD a sa hsa) hz'

/-! ### Registers: each register of the tape is mapped to a node, checked locally -/

theorem fl_eq {x y : Float} (h : x.toBits = y.toBits) : x = y := by
  cases x with
  | ofModel mx =>
    cases y with
    | ofModel my =>
      cases mx; cases my
      simp only [Float.toBits] at h
      subst h; rfl

theorem iv_eq {I : Interval64} {x y : Float} (h1 : x.toBits = I.lo.toBits) (h2 : y.toBits = I.hi.toBits) :
    (⟨x, y⟩ : Interval64) = I := by
  cases I; simp only at h1 h2; rw [fl_eq h1, fl_eq h2]

/-- One step of `evalTo` (the value of register `k` given registers `R = 0 … k-1`). -/
def stepV [ExtTbl] (T : AT) (env : Array Interval64) (R : Array Interval64) (k : Nat) : Interval64 :=
  let op := (T.code.getD (3 * k) 0).toNat
  let a := (T.code.getD (3 * k + 1) 0).toNat
  let b := (T.code.getD (3 * k + 2) 0).toNat
  match op with
  | 0 => env.getD a zeroI
  | 1 => ⟨T.ks.get! (2 * a), T.ks.get! (2 * a + 1)⟩
  | 2 => R.getD a zeroI + R.getD b zeroI
  | 3 => R.getD a zeroI - R.getD b zeroI
  | 4 => R.getD a zeroI * R.getD b zeroI
  | 5 => -R.getD a zeroI
  | 6 => pown (R.getD a zeroI) b
  | 7 => R.getD a zeroI * invTotal (R.getD b zeroI)
  | 8 => sqrtI (R.getD a zeroI)
  | 9 => match Tape.unaryFns[b]? with
    | some f => f (R.getD a zeroI)
    | none => Interval64.invalid
  | 10 => Interval64.abs (R.getD a zeroI)
  | 11 => invTotal (R.getD a zeroI)
  | 12 => Tape.atan2Fn (R.getD a zeroI) (R.getD b zeroI)
  | _ => Interval64.invalid

def regsF [ExtTbl] (T : AT) (env : Array Interval64) (m : Nat) : Array Interval64 :=
  (List.range m).foldl (fun R k => R.push (stepV T env R k)) #[]

theorem evalTo_eq [ExtTbl] (T : AT) (env : Array Interval64) (u : Nat) : evalTo T env u = regsF T env (u + 1) := by
  simp [evalTo, regsF, stepV, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range_eq_range']
  rfl

theorem regsF_succ [ExtTbl] (T : AT) (env : Array Interval64) (m : Nat) :
    regsF T env (m + 1) = (regsF T env m).push (stepV T env (regsF T env m) m) := by
  simp [regsF, List.range_succ, List.foldl_append]

theorem regsF_size [ExtTbl] (T : AT) (env : Array Interval64) (m : Nat) : (regsF T env m).size = m := by
  induction m with
  | zero => simp [regsF]
  | succ m ih => rw [regsF_succ]; simp [ih]

theorem regsF_get [ExtTbl] (T : AT) (env : Array Interval64) :
    ∀ m k, k < m → (regsF T env m).getD k zeroI = stepV T env (regsF T env k) k := by
  intro m
  induction m with
  | zero => intro k h; omega
  | succ m ih =>
    intro k hk
    rw [regsF_succ, Array.getD_eq_getD_getElem?, Array.getElem?_push, regsF_size]
    split
    · rename_i h; subst h; simp
    · rw [← Array.getD_eq_getD_getElem?]; exact ih k (by omega)

theorem evalTo_getD [ExtTbl] (T : AT) (env : Array Interval64) {u k : Nat} (hk : k ≤ u) :
    (evalTo T env u).getD k zeroI = stepV T env (regsF T env k) k := by
  rw [evalTo_eq]; exact regsF_get T env _ _ (by omega)

theorem unaryFns_ufE [ExtTbl] (f : Nat) (hf : f < 14) :
    ∃ g, Tape.unaryFns[f]? = some g ∧ ∀ env X, evalI env (ufE f X) = g (evalI env X) := by
  match f, hf with
  | 0, _ => exact ⟨_, rfl, fun _ _ => rfl⟩
  | 1, _ => exact ⟨_, rfl, fun _ _ => rfl⟩
  | 2, _ => exact ⟨_, rfl, fun _ _ => rfl⟩
  | 3, _ => exact ⟨_, rfl, fun _ _ => rfl⟩
  | 4, _ => exact ⟨_, rfl, fun _ _ => rfl⟩
  | 5, _ => exact ⟨_, rfl, fun _ _ => rfl⟩
  | 6, _ => exact ⟨_, rfl, fun _ _ => rfl⟩
  | 7, _ => exact ⟨_, rfl, fun _ _ => rfl⟩
  | 8, _ => exact ⟨_, rfl, fun _ _ => rfl⟩
  | 9, _ => exact ⟨_, rfl, fun _ _ => rfl⟩
  | 10, _ => exact ⟨_, rfl, fun _ _ => rfl⟩
  | 11, _ => exact ⟨_, rfl, fun _ _ => rfl⟩
  | 12, _ => exact ⟨_, rfl, fun _ _ => rfl⟩
  | 13, _ => exact ⟨_, rfl, fun _ _ => rfl⟩
  | _ + 14, h => omega

/-- A constant register (`ks[2a]`, `ks[2a+1]`) holds the bits of `ofRat q` / `pi`. -/
def constOK (T : AT) (a : Nat) : Option VN → Bool
  | some (.rat q) => (T.ks.get! (2 * a)).toBits == (ofRat q).lo.toBits &&
      (T.ks.get! (2 * a + 1)).toBits == (ofRat q).hi.toBits
  | some .pi => (T.ks.get! (2 * a)).toBits == Interval64.pi.lo.toBits &&
      (T.ks.get! (2 * a + 1)).toBits == Interval64.pi.hi.toBits
  | _ => false

/-- Register `k` computes node `rg[k]`: its opcode and operands match the node's constructor and the nodes of
its operand registers (which come before it); a constant's float bits are those of `ofRat q` / `pi`. -/
def regRule (c : VC) (T : AT) (rg : Array Nat) (k : Nat) : Bool :=
  let op := (T.code.getD (3 * k) 0).toNat
  let a := (T.code.getD (3 * k + 1) 0).toNat
  let b := (T.code.getD (3 * k + 2) 0).toNat
  let z := rg.getD k 0
  let ra := rg.getD a 0
  let rb := rg.getD b 0
  match op with
  | 0 => decide (c.G[z]? = some (.var a))
  | 1 => constOK T a c.G[z]?
  | 2 => decide (a < k ∧ b < k ∧ c.G[z]? = some (.add ra rb))
  | 3 => decide (a < k ∧ b < k ∧ c.G[z]? = some (.sub ra rb))
  | 4 => decide (a < k ∧ b < k ∧ c.G[z]? = some (.mul ra rb))
  | 7 => decide (a < k ∧ b < k ∧ c.G[z]? = some (.div ra rb))
  | 12 => decide (a < k ∧ b < k ∧ c.G[z]? = some (.atan2 ra rb))
  | 5 => decide (a < k ∧ c.G[z]? = some (.neg ra))
  | 8 => decide (a < k ∧ c.G[z]? = some (.sqrt ra))
  | 10 => decide (a < k ∧ c.G[z]? = some (.abs ra))
  | 11 => decide (a < k ∧ c.G[z]? = some (.inv ra))
  | 6 => decide (a < k ∧ c.G[z]? = some (.pow ra b))
  | 9 => decide (a < k ∧ b < 14 ∧ c.G[z]? = some (.un b ra))
  | _ => false

def regsOK (c : VC) (T : AT) (rg : Array Nat) : Bool := (List.range rg.size).all (regRule c T rg)

theorem regs_val [ExtTbl] {c : VC} (hw : wfV c.G = true) {T : AT} {rg : Array Nat} (hR : regsOK c T rg = true)
    (env : Array Interval64) :
    ∀ k, k < rg.size → stepV T env (regsF T env k) k = evalI env.toList (den c.G (rg.getD k 0)) := by
  refine strong fun k ih hk => ?_
  have h := List.all_eq_true.1 hR k (List.mem_range.2 hk)
  have get : ∀ a, a < k → (regsF T env k).getD a zeroI = evalI env.toList (den c.G (rg.getD a 0)) :=
    fun a ha => by rw [regsF_get T env _ _ ha]; exact ih a ha (by omega)
  unfold regRule at h
  unfold stepV
  dsimp only at h ⊢
  generalize (T.code.getD (3 * k) 0).toNat = op at h ⊢
  generalize (T.code.getD (3 * k + 1) 0).toNat = a at h get ⊢
  generalize (T.code.getD (3 * k + 2) 0).toNat = b at h ⊢
  match op, h with
  | 0, h =>
    rw [den_eq hw (of_decide_eq_true h)]
    simp [VN.toE, evalI, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  | 1, h =>
    have h1 : constOK T a c.G[rg.getD k 0]? = true := h
    cases hv : c.G[rg.getD k 0]? with
    | none => rw [hv] at h1; simp [constOK] at h1
    | some v =>
      rw [hv] at h1
      rw [den_eq hw hv]
      cases v with
      | rat q =>
        simp only [constOK, Bool.and_eq_true, beq_iff_eq] at h1
        exact iv_eq h1.1 h1.2
      | pi =>
        simp only [constOK, Bool.and_eq_true, beq_iff_eq] at h1
        exact iv_eq h1.1 h1.2
      | _ => simp [constOK] at h1
  | 2, h =>
    obtain ⟨ha, hb, hv⟩ := of_decide_eq_true h
    rw [den_eq hw hv]
    simp only [VN.toE, evalI, get a ha, get b hb]
    try rfl
  | 3, h =>
    obtain ⟨ha, hb, hv⟩ := of_decide_eq_true h
    rw [den_eq hw hv]
    simp only [VN.toE, evalI, Tape.atan2Fn, get a ha, get b hb]
  | 4, h =>
    obtain ⟨ha, hb, hv⟩ := of_decide_eq_true h
    rw [den_eq hw hv]
    simp only [VN.toE, evalI, Tape.atan2Fn, get a ha, get b hb]
  | 7, h =>
    obtain ⟨ha, hb, hv⟩ := of_decide_eq_true h
    rw [den_eq hw hv]
    simp only [VN.toE, evalI, Tape.atan2Fn, get a ha, get b hb]
  | 12, h =>
    obtain ⟨ha, hb, hv⟩ := of_decide_eq_true h
    rw [den_eq hw hv]
    simp only [VN.toE, evalI, Tape.atan2Fn, get a ha, get b hb]
  | 5, h =>
    obtain ⟨ha, hv⟩ := of_decide_eq_true h
    rw [den_eq hw hv]
    simp only [VN.toE, evalI, get a ha]
  | 8, h =>
    obtain ⟨ha, hv⟩ := of_decide_eq_true h
    rw [den_eq hw hv]
    simp only [VN.toE, evalI, get a ha]
  | 10, h =>
    obtain ⟨ha, hv⟩ := of_decide_eq_true h
    rw [den_eq hw hv]
    simp only [VN.toE, evalI, get a ha]
  | 11, h =>
    obtain ⟨ha, hv⟩ := of_decide_eq_true h
    rw [den_eq hw hv]
    simp only [VN.toE, evalI, get a ha]
  | 6, h =>
    obtain ⟨ha, hv⟩ := of_decide_eq_true h
    rw [den_eq hw hv]
    simp only [VN.toE, evalI, get a ha]
  | 9, h =>
    obtain ⟨ha, hb, hv⟩ := of_decide_eq_true h
    obtain ⟨g, hg, hge⟩ := unaryFns_ufE b hb
    rw [den_eq hw hv]
    simp only [VN.toE, hg, get a ha]
    exact (hge _ _).symm
  | _ + 13, h => simp at h

/-- The value of register `k` (for `k ≤ u` and `k` a checked register). -/
theorem reg_val [ExtTbl] {c : VC} (hw : wfV c.G = true) {T : AT} {rg : Array Nat} (hR : regsOK c T rg = true)
    (env : Array Interval64) {u k : Nat} (hk : k ≤ u) (hkr : k < rg.size) :
    (evalTo T env u).getD k zeroI = evalI env.toList (den c.G (rg.getD k 0)) := by
  rw [evalTo_getD T env hk]; exact regs_val hw hR env k hkr

/-! ### The root: the atom's expression against a node (one pass over `e` itself; derivatives are never unfolded) -/

def matchE (G : Array VN) : IExpr → Nat → Bool
  | .var i, x => decide (G[x]? = some (.var i))
  | .rat q, x => decide (G[x]? = some (.rat q))
  | .pi, x => decide (G[x]? = some .pi)
  | .add a b, x => match G[x]? with
    | some (.add p q) => matchE G a p && matchE G b q
    | _ => false
  | .sub a b, x => match G[x]? with
    | some (.sub p q) => matchE G a p && matchE G b q
    | _ => false
  | .mul a b, x => match G[x]? with
    | some (.mul p q) => matchE G a p && matchE G b q
    | _ => false
  | .div a b, x => match G[x]? with
    | some (.div p q) => matchE G a p && matchE G b q
    | _ => false
  | .atan2 a b, x => match G[x]? with
    | some (.atan2 p q) => matchE G a p && matchE G b q
    | _ => false
  | .neg a, x => match G[x]? with
    | some (.neg p) => matchE G a p
    | _ => false
  | .inv a, x => match G[x]? with
    | some (.inv p) => matchE G a p
    | _ => false
  | .sqrt a, x => match G[x]? with
    | some (.sqrt p) => matchE G a p
    | _ => false
  | .abs a, x => match G[x]? with
    | some (.abs p) => matchE G a p
    | _ => false
  | .pow a n, x => match G[x]? with
    | some (.pow p m) => n == m && matchE G a p
    | _ => false
  | .exp a, x => match G[x]? with
    | some (.un f p) => f == 0 && matchE G a p
    | _ => false
  | .log a, x => match G[x]? with
    | some (.un f p) => f == 1 && matchE G a p
    | _ => false
  | .sin a, x => match G[x]? with
    | some (.un f p) => f == 2 && matchE G a p
    | _ => false
  | .cos a, x => match G[x]? with
    | some (.un f p) => f == 3 && matchE G a p
    | _ => false
  | .atan a, x => match G[x]? with
    | some (.un f p) => f == 4 && matchE G a p
    | _ => false
  | .sinh a, x => match G[x]? with
    | some (.un f p) => f == 5 && matchE G a p
    | _ => false
  | .cosh a, x => match G[x]? with
    | some (.un f p) => f == 6 && matchE G a p
    | _ => false
  | .tanh a, x => match G[x]? with
    | some (.un f p) => f == 7 && matchE G a p
    | _ => false
  | .log2 a, x => match G[x]? with
    | some (.un f p) => f == 8 && matchE G a p
    | _ => false
  | .log10 a, x => match G[x]? with
    | some (.un f p) => f == 9 && matchE G a p
    | _ => false
  | .tan a, x => match G[x]? with
    | some (.un f p) => f == 10 && matchE G a p
    | _ => false
  | .asin a, x => match G[x]? with
    | some (.un f p) => f == 11 && matchE G a p
    | _ => false
  | .acos a, x => match G[x]? with
    | some (.un f p) => f == 12 && matchE G a p
    | _ => false
  | .matan a, x => match G[x]? with
    | some (.un f p) => f == 13 && matchE G a p
    | _ => false
  | .ext _ _ _, _ | .extN _ _ _, _ => false

theorem matchE_den {G : Array VN} (hw : wfV G = true) : ∀ (e : IExpr) (x : Nat), matchE G e x = true → den G x = e := by
  intro e
  induction e with
  | var i => intro x h; rw [den_eq hw (of_decide_eq_true h)]; rfl
  | rat q => intro x h; rw [den_eq hw (of_decide_eq_true h)]; rfl
  | pi => intro x h; rw [den_eq hw (of_decide_eq_true h)]; rfl
  | ext k f a ih => intro x h; simp [matchE] at h
  | extN k ds args _ ih => intro x h; simp [matchE] at h
  | add a b iha ihb =>
    intro x h
    simp only [matchE] at h
    split at h
    · next p q hv =>
      simp only [Bool.and_eq_true] at h
      rw [den_eq hw hv]; simp only [VN.toE]; rw [iha p h.1, ihb q h.2]
    · simp at h
  | sub a b iha ihb =>
    intro x h
    simp only [matchE] at h
    split at h
    · next p q hv =>
      simp only [Bool.and_eq_true] at h
      rw [den_eq hw hv]; simp only [VN.toE]; rw [iha p h.1, ihb q h.2]
    · simp at h
  | mul a b iha ihb =>
    intro x h
    simp only [matchE] at h
    split at h
    · next p q hv =>
      simp only [Bool.and_eq_true] at h
      rw [den_eq hw hv]; simp only [VN.toE]; rw [iha p h.1, ihb q h.2]
    · simp at h
  | div a b iha ihb =>
    intro x h
    simp only [matchE] at h
    split at h
    · next p q hv =>
      simp only [Bool.and_eq_true] at h
      rw [den_eq hw hv]; simp only [VN.toE]; rw [iha p h.1, ihb q h.2]
    · simp at h
  | atan2 a b iha ihb =>
    intro x h
    simp only [matchE] at h
    split at h
    · next p q hv =>
      simp only [Bool.and_eq_true] at h
      rw [den_eq hw hv]; simp only [VN.toE]; rw [iha p h.1, ihb q h.2]
    · simp at h
  | neg a ih =>
    intro x h
    simp only [matchE] at h
    split at h
    · next p hv => rw [den_eq hw hv]; simp only [VN.toE]; rw [ih p h]
    · simp at h
  | inv a ih =>
    intro x h
    simp only [matchE] at h
    split at h
    · next p hv => rw [den_eq hw hv]; simp only [VN.toE]; rw [ih p h]
    · simp at h
  | sqrt a ih =>
    intro x h
    simp only [matchE] at h
    split at h
    · next p hv => rw [den_eq hw hv]; simp only [VN.toE]; rw [ih p h]
    · simp at h
  | abs a ih =>
    intro x h
    simp only [matchE] at h
    split at h
    · next p hv => rw [den_eq hw hv]; simp only [VN.toE]; rw [ih p h]
    · simp at h
  | pow a n ih =>
    intro x h
    simp only [matchE] at h
    split at h
    · next p m hv =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h2⟩ := h
      rw [den_eq hw hv]; simp only [VN.toE]; rw [ih p h2]
    · simp at h
  | exp a ih =>
    intro x h
    simp only [matchE] at h
    split at h
    · next f p hv =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h2⟩ := h
      rw [den_eq hw hv]; simp only [VN.toE, ufE]; rw [ih p h2]
    · simp at h
  | log a ih =>
    intro x h
    simp only [matchE] at h
    split at h
    · next f p hv =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h2⟩ := h
      rw [den_eq hw hv]; simp only [VN.toE, ufE]; rw [ih p h2]
    · simp at h
  | sin a ih =>
    intro x h
    simp only [matchE] at h
    split at h
    · next f p hv =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h2⟩ := h
      rw [den_eq hw hv]; simp only [VN.toE, ufE]; rw [ih p h2]
    · simp at h
  | cos a ih =>
    intro x h
    simp only [matchE] at h
    split at h
    · next f p hv =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h2⟩ := h
      rw [den_eq hw hv]; simp only [VN.toE, ufE]; rw [ih p h2]
    · simp at h
  | atan a ih =>
    intro x h
    simp only [matchE] at h
    split at h
    · next f p hv =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h2⟩ := h
      rw [den_eq hw hv]; simp only [VN.toE, ufE]; rw [ih p h2]
    · simp at h
  | sinh a ih =>
    intro x h
    simp only [matchE] at h
    split at h
    · next f p hv =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h2⟩ := h
      rw [den_eq hw hv]; simp only [VN.toE, ufE]; rw [ih p h2]
    · simp at h
  | cosh a ih =>
    intro x h
    simp only [matchE] at h
    split at h
    · next f p hv =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h2⟩ := h
      rw [den_eq hw hv]; simp only [VN.toE, ufE]; rw [ih p h2]
    · simp at h
  | tanh a ih =>
    intro x h
    simp only [matchE] at h
    split at h
    · next f p hv =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h2⟩ := h
      rw [den_eq hw hv]; simp only [VN.toE, ufE]; rw [ih p h2]
    · simp at h
  | log2 a ih =>
    intro x h
    simp only [matchE] at h
    split at h
    · next f p hv =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h2⟩ := h
      rw [den_eq hw hv]; simp only [VN.toE, ufE]; rw [ih p h2]
    · simp at h
  | log10 a ih =>
    intro x h
    simp only [matchE] at h
    split at h
    · next f p hv =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h2⟩ := h
      rw [den_eq hw hv]; simp only [VN.toE, ufE]; rw [ih p h2]
    · simp at h
  | tan a ih =>
    intro x h
    simp only [matchE] at h
    split at h
    · next f p hv =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h2⟩ := h
      rw [den_eq hw hv]; simp only [VN.toE, ufE]; rw [ih p h2]
    · simp at h
  | asin a ih =>
    intro x h
    simp only [matchE] at h
    split at h
    · next f p hv =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h2⟩ := h
      rw [den_eq hw hv]; simp only [VN.toE, ufE]; rw [ih p h2]
    · simp at h
  | acos a ih =>
    intro x h
    simp only [matchE] at h
    split at h
    · next f p hv =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h2⟩ := h
      rw [den_eq hw hv]; simp only [VN.toE, ufE]; rw [ih p h2]
    · simp at h
  | matan a ih =>
    intro x h
    simp only [matchE] at h
    split at h
    · next f p hv =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h2⟩ := h
      rw [den_eq hw hv]; simp only [VN.toE, ufE]; rw [ih p h2]
    · simp at h

/-! ### Output registers -/

/-- The derivative tables `Ds[i]` (`i < n`) are all checked. -/
def dsOK (c : VC) (S : Array (Option Nat)) (Ds : Array (Array (Option Nat))) (n : Nat) : Bool :=
  (List.range n).all fun i => tabOKw (Ds.getD i #[]) (derivRule c S (Ds.getD i #[]) i)

theorem ds_den {c : VC} (hw : wfV c.G = true) {S : Array (Option Nat)} {Ds : Array (Array (Option Nat))} {n : Nat}
    (hS : tabOKw S (dsimpRule c S) = true) (hD : dsOK c S Ds n = true) {i x z : Nat} (hi : i < n)
    (hz : tab (Ds.getD i #[]) x = some z) : Res c z ((den c.G x).deriv i) :=
  D_den hw hS (List.all_eq_true.1 hD i (List.mem_range.2 hi)) x z hz

/-- Output `j` of the tape is a checked register holding node `z`. -/
def outOK (T : AT) (rg : Array Nat) (j z : Nat) : Bool :=
  Nat.blt (T.outs.getD j 0) rg.size && rg.getD (T.outs.getD j 0) 0 == z

theorem out_val [ExtTbl] {c : VC} (hw : wfV c.G = true) {T : AT} {rg : Array Nat} (hR : regsOK c T rg = true)
    {j z : Nat} (ho : outOK T rg j z = true) (env : Array Interval64) {u : Nat} (hu : T.outs.getD j 0 ≤ u) :
    regAt T (evalTo T env u) j = evalI env.toList (den c.G z) := by
  simp only [outOK, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at ho
  unfold regAt
  rw [reg_val hw hR env hu ho.1, ho.2]

/-- Value, gradient and (for `ord ≥ 2`) Hessian outputs, from the root node `r`. -/
def outsOK (c : VC) (T : AT) (rg : Array Nat) (Ds : Array (Array (Option Nat))) (n : Nat) (r : Nat) (two : Bool) : Bool :=
  outOK T rg 0 r &&
  (List.range n).all (fun i => match tab (Ds.getD i #[]) r with
    | some z => outOK T rg (1 + i) z
    | none => false) &&
  (!two || (List.range (n * n)).all (fun t =>
    match tab (Ds.getD (max (t / n) (t % n)) #[]) r with
    | some z1 => match tab (Ds.getD (min (t / n) (t % n)) #[]) z1 with
      | some z2 => outOK T rg (1 + n + t) z2
      | none => false
    | none => false))

/-! ### Conditions -/

def condT (T : AT) (R : Array Interval64) (j : Nat) : Bool :=
  match T.conds[j]? with
  | some (k, r) => if k == 0 then posK (bitsOf (R.getD r zeroI)) else if k == 1 then nzK (bitsOf (R.getD r zeroI)) else false
  | none => false

theorem forIn_all (p : Nat → Bool) (l : List Nat) (f : Nat → Option Bool × PUnit → Id (ForInStep (Option Bool × PUnit)))
    (hf : ∀ j s, f j s = if p j then pure (ForInStep.yield (none, ())) else pure (ForInStep.done (some false, ()))) :
    (forIn l ((none : Option Bool), ()) f).run.fst = if l.all p then none else some false := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.forIn_cons, hf, List.all_cons]
    by_cases hpj : p j = true
    · rw [if_pos hpj]; simp [hpj, ih]
    · simp [hpj]

theorem condsOKR_eq (T : AT) (R : Array Interval64) (lo hi : Nat) :
    condsOKR T R lo hi = (List.range' lo (hi - lo)).all (condT T R) := by
  unfold condsOKR
  simp [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  rw [forIn_all (condT T R)]
  · cases (List.range' lo (hi - lo)).all (condT T R) <;> rfl
  intro j s
  unfold condT
  rcases hc : T.conds[j]? with _ | ⟨k, r⟩
  · rfl
  · simp only
    by_cases h0 : k = 0
    · subst h0; cases hp : posK (bitsOf (R[r]?.getD zeroI)) <;> simp [hp]
    · by_cases h1 : k = 1
      · subst h1; cases hp : nzK (bitsOf (R[r]?.getD zeroI)) <;> simp [hp]
      · simp [h0, h1]

/-! #### Each node's own side condition -/

def asinNode (c : VC) (a : Nat) : Option Nat :=
  (c.find (.rat 1)).bind fun o => (c.find (.pow a 2)).bind fun p => c.find (.sub o p)

/-- `(kind, node)`: 0 `pos`, 1 `nz` of the node, 2 `never`, 3 no condition, 4 failure (a node is missing). -/
def unOwn (c : VC) (f a : Nat) : Nat × Nat :=
  match f with
  | 1 | 8 | 9 => (0, a)
  | 10 => match c.find (.un 3 a) with
    | some z => (1, z)
    | none => (4, 0)
  | 11 | 12 => match asinNode c a with
    | some z => (0, z)
    | none => (4, 0)
  | 13 => (2, 0)
  | _ => (3, 0)

def ownC (c : VC) (y : Nat) : Nat × Nat :=
  match c.G[y]? with
  | some (.div _ b) => (1, b)
  | some (.inv a) => (1, a)
  | some (.abs a) => (1, a)
  | some (.sqrt a) => (0, a)
  | some (.atan2 _ _) => (2, 0)
  | some (.un f a) => unOwn c f a
  | some _ => (3, 0)
  | none => (4, 0)

def ownD (G : Array VN) (o : Nat × Nat) : List DCond :=
  match o.1 with
  | 0 => [.pos (den G o.2)]
  | 1 => [.nz (den G o.2)]
  | 2 => [.never]
  | _ => []

/-- The children `domConds` descends into (none below `atan2` / `matan`). -/
def ckids : VN → List Nat
  | .atan2 _ _ => []
  | .un f a => if f == 13 then [] else [a]
  | v => v.kids

theorem ckids_sub (v : VN) : ∀ k ∈ ckids v, k ∈ v.kids := by
  cases v <;> simp [ckids, VN.kids]

theorem unOwn_dom {c : VC} (hw : wfV c.G = true) {f a : Nat} (hf : f < 14) (hp : (unOwn c f a).1 ≠ 4) :
    domConds (ufE f (den c.G a)) = (if f == 13 then [] else domConds (den c.G a)) ++ ownD c.G (unOwn c f a) := by
  match f, hf, hp with
  | 0, _, _ => simp [ufE, domConds, unOwn, ownD]
  | 1, _, _ => simp [ufE, domConds, unOwn, ownD]
  | 2, _, _ => simp [ufE, domConds, unOwn, ownD]
  | 3, _, _ => simp [ufE, domConds, unOwn, ownD]
  | 4, _, _ => simp [ufE, domConds, unOwn, ownD]
  | 5, _, _ => simp [ufE, domConds, unOwn, ownD]
  | 6, _, _ => simp [ufE, domConds, unOwn, ownD]
  | 7, _, _ => simp [ufE, domConds, unOwn, ownD]
  | 8, _, _ => simp [ufE, domConds, unOwn, ownD]
  | 9, _, _ => simp [ufE, domConds, unOwn, ownD]
  | 10, _, hp =>
    cases hz : c.find (.un 3 a) with
    | none => simp [unOwn, hz] at hp
    | some z => simp [ufE, domConds, unOwn, ownD, hz, den_find hw hz, VN.toE]
  | 11, _, hp =>
    cases hz : asinNode c a with
    | none => simp [unOwn, hz] at hp
    | some z =>
      simp only [asinNode, Option.bind_eq_some_iff] at hz
      obtain ⟨o, ho, p, hp', hs⟩ := hz
      have hz' : asinNode c a = some z := by simp only [asinNode, ho, hp', Option.bind_some, hs]
      simp [ufE, domConds, unOwn, ownD, hz', den_find hw hs, den_find hw ho, den_find hw hp', VN.toE]
  | 12, _, hp =>
    cases hz : asinNode c a with
    | none => simp [unOwn, hz] at hp
    | some z =>
      simp only [asinNode, Option.bind_eq_some_iff] at hz
      obtain ⟨o, ho, p, hp', hs⟩ := hz
      have hz' : asinNode c a = some z := by simp only [asinNode, ho, hp', Option.bind_some, hs]
      simp [ufE, domConds, unOwn, ownD, hz', den_find hw hs, den_find hw ho, den_find hw hp', VN.toE]
  | 13, _, _ => simp [ufE, domConds, unOwn, ownD]
  | _ + 14, h, _ => omega

theorem dom_node {c : VC} (hw : wfV c.G = true) {y : Nat} {v : VN} (hv : c.G[y]? = some v) (hp : (ownC c y).1 ≠ 4) :
    domConds (den c.G y) = (ckids v).flatMap (fun k => domConds (den c.G k)) ++ ownD c.G (ownC c y) := by
  rw [den_eq hw hv]
  unfold ownC at hp ⊢
  rw [hv] at hp ⊢
  cases v with
  | un f a =>
    have hf : f < 14 := by
      have := wfV_at hw hv
      simp only [VN.okL, Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.2
    simp only [VN.toE, ckids]
    rw [unOwn_dom hw hf hp]
    by_cases h13 : f = 13
    · subst h13; simp
    · simp [h13]
  | _ => simp [VN.toE, ckids, VN.kids, domConds, ownD]

/-! #### The tape's condition list against the conditions of the marked nodes -/

/-- Untrusted witnesses: marks `M` (the nodes below the roots, as `domConds` descends), a marked parent for each
marked node (or none for a root), and the tape condition of each marked node's own condition and vice versa. -/
structure CW where
  M : Array Bool
  P : Array (Option Nat)
  YW : Array Nat
  TW : Array Nat
  deriving Inhabited

def condMatch (rg : Array Nat) (kr : Nat × Nat) (o : Nat × Nat) : Bool :=
  if o.1 == 2 then Nat.ble 2 kr.1 else kr.1 == o.1 && Nat.blt kr.2 rg.size && rg.getD kr.2 0 == o.2

theorem condMatch_ne {rg : Array Nat} {k r o1 o2 : Nat} (h : condMatch rg (k, r) (o1, o2) = true) (hne : o1 ≠ 2) :
    k = o1 ∧ r < rg.size ∧ rg.getD r 0 = o2 := by
  unfold condMatch at h
  have : ((o1, o2).1 == 2) = false := by simp; exact hne
  rw [this] at h
  simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem condMatch_two {rg : Array Nat} {k r o2 : Nat} (h : condMatch rg (k, r) (2, o2) = true) : 2 ≤ k := by
  unfold condMatch at h
  simpa using h

def cwNode (c : VC) (T : AT) (rg : Array Nat) (roots : List Nat) (lo hi : Nat) (W : CW) (y : Nat) : Bool :=
  Nat.blt y c.G.size &&
  (match c.G[y]? with
    | some v => (ckids v).all (fun k => W.M.getD k false)
    | none => false) &&
  (match W.P.getD y none with
    | none => roots.contains y
    | some p => W.M.getD p false && (match c.G[p]? with
      | some v => (ckids v).contains y
      | none => false)) &&
  ((ownC c y).1 != 4 && (Nat.ble 3 (ownC c y).1 ||
    (Nat.ble lo (W.YW.getD y 0) && Nat.blt (W.YW.getD y 0) hi &&
      condMatch rg (T.conds.getD (W.YW.getD y 0) (0, 0)) (ownC c y))))

def cwOK (c : VC) (T : AT) (rg : Array Nat) (roots : List Nat) (lo hi : Nat) (W : CW) : Bool :=
  Nat.ble hi T.conds.size &&
  roots.all (fun r => W.M.getD r false) &&
  (List.range W.M.size).all (fun y => !W.M.getD y false || cwNode c T rg roots lo hi W y) &&
  (List.range (hi - lo)).all (fun i =>
    W.M.getD (W.TW.getD i 0) false && Nat.blt (ownC c (W.TW.getD i 0)).1 3 &&
      condMatch rg (T.conds.getD (lo + i) (0, 0)) (ownC c (W.TW.getD i 0)))

theorem cw_node {c : VC} {T : AT} {rg : Array Nat} {roots : List Nat} {lo hi : Nat} {W : CW}
    (h : cwOK c T rg roots lo hi W = true) {y : Nat} (hy : W.M.getD y false = true) :
    cwNode c T rg roots lo hi W y = true := by
  simp only [cwOK, Bool.and_eq_true] at h
  have hlt : y < W.M.size := by
    rcases Nat.lt_or_ge y W.M.size with h1 | h1
    · exact h1
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h1] at hy; cases hy
  have := List.all_eq_true.1 h.1.2 y (List.mem_range.2 hlt)
  simpa [hy] using this

theorem ownD_lt {G : Array VN} {o : Nat × Nat} {d : DCond} (hd : d ∈ ownD G o) : o.1 < 3 := by
  obtain ⟨o1, o2⟩ := o
  unfold ownD at hd
  simp only at hd ⊢
  match o1, hd with
  | 0, _ => omega
  | 1, _ => omega
  | 2, _ => omega
  | _ + 3, hd => simp at hd

theorem ownD_ne {G : Array VN} {o : Nat × Nat} (h : o.1 < 3) : ∃ d, d ∈ ownD G o := by
  obtain ⟨o1, o2⟩ := o
  unfold ownD
  simp only at h ⊢
  match o1, h with
  | 0, _ => exact ⟨_, List.mem_singleton_self _⟩
  | 1, _ => exact ⟨_, List.mem_singleton_self _⟩
  | 2, _ => exact ⟨_, List.mem_singleton_self _⟩
  | _ + 3, h => omega

/-- Every condition below a marked node is some marked node's own condition. -/
theorem cw_down {c : VC} (hw : wfV c.G = true) {T : AT} {rg : Array Nat} {roots : List Nat} {lo hi : Nat} {W : CW}
    (h : cwOK c T rg roots lo hi W = true) :
    ∀ x, W.M.getD x false = true → ∀ d ∈ domConds (den c.G x), ∃ y, W.M.getD y false = true ∧ d ∈ ownD c.G (ownC c y) := by
  refine strong fun x ih hx d hd => ?_
  have hn := cw_node h hx
  simp only [cwNode, Bool.and_eq_true, bne_iff_ne, ne_eq] at hn
  obtain ⟨⟨⟨_, hk⟩, _⟩, h4, _⟩ := hn
  cases hv : c.G[x]? with
  | none => simp [hv] at hk
  | some v =>
    simp only [hv, List.all_eq_true] at hk
    rw [dom_node hw hv h4] at hd
    rcases List.mem_append.1 hd with hd | hd
    · obtain ⟨k, hkm, hdk⟩ := List.mem_flatMap.1 hd
      exact ih k (kids_lt hw hv k (ckids_sub v k hkm)) (hk k hkm) d hdk
    · exact ⟨x, hx, hd⟩

/-- Every marked node's conditions are among some root's conditions. -/
theorem cw_up {c : VC} (hw : wfV c.G = true) {T : AT} {rg : Array Nat} {roots : List Nat} {lo hi : Nat} {W : CW}
    (h : cwOK c T rg roots lo hi W = true) :
    ∀ m y, c.G.size - y = m → W.M.getD y false = true →
      ∃ r ∈ roots, ∀ d ∈ domConds (den c.G y), d ∈ domConds (den c.G r) := by
  refine strong fun m ih y hm hy => ?_
  have hn := cw_node h hy
  simp only [cwNode, Bool.and_eq_true, Nat.blt_eq] at hn
  obtain ⟨⟨⟨hys, _⟩, hp⟩, _⟩ := hn
  cases hP : W.P.getD y none with
  | none =>
    simp only [hP, List.contains_iff_mem] at hp
    exact ⟨y, hp, fun d hd => hd⟩
  | some p =>
    simp only [hP, Bool.and_eq_true] at hp
    obtain ⟨hpm, hpv⟩ := hp
    cases hv : c.G[p]? with
    | none => simp [hv] at hpv
    | some v =>
      simp only [hv, List.contains_iff_mem] at hpv
      have hyp : y < p := kids_lt hw hv y (ckids_sub v y hpv)
      have hps : p < c.G.size := res_lt_size hv
      obtain ⟨r, hr, hsub⟩ := ih (c.G.size - p) (by omega) p rfl hpm
      have hn' := cw_node h hpm
      simp only [cwNode, Bool.and_eq_true, bne_iff_ne, ne_eq] at hn'
      refine ⟨r, hr, fun d hd => hsub d ?_⟩
      rw [dom_node hw hv hn'.2.1]
      exact List.mem_append_left _ (List.mem_flatMap.2 ⟨y, hpv, hd⟩)

theorem match_val [ExtTbl] {c : VC} (hw : wfV c.G = true) {T : AT} {rg : Array Nat} (hR : regsOK c T rg = true)
    {j : Nat} {o : Nat × Nat} (hj : j < T.conds.size) (hm : condMatch rg (T.conds.getD j (0, 0)) o = true)
    (env : Array Interval64) {u : Nat} (hu : (T.conds.getD j (0, 0)).2 ≤ u) {d : DCond} (hd : d ∈ ownD c.G o) :
    condT T (evalTo T env u) j = condF env.toList d := by
  have hj' : T.conds[j]? = some (T.conds.getD j (0, 0)) := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj]; rfl
  unfold condT
  rw [hj']
  generalize T.conds.getD j (0, 0) = kr at hm hu
  obtain ⟨k, r⟩ := kr
  obtain ⟨o1, o2⟩ := o
  unfold ownD at hd
  simp only at hu hd ⊢
  match o1, hm, hd with
  | 0, hm, hd =>
    simp only [List.mem_singleton] at hd; subst hd
    obtain ⟨rfl, hr, hz⟩ := condMatch_ne hm (by omega)
    rw [reg_val hw hR env hu hr, hz]
    simp [condF, evalFE_compile]
  | 1, hm, hd =>
    simp only [List.mem_singleton] at hd; subst hd
    obtain ⟨rfl, hr, hz⟩ := condMatch_ne hm (by omega)
    rw [reg_val hw hR env hu hr, hz]
    simp [condF, evalFE_compile]
  | 2, hm, hd =>
    simp only [List.mem_singleton] at hd; subst hd
    have hk := condMatch_two hm
    have h0 : (k == 0) = false := by simp; omega
    have h1 : (k == 1) = false := by simp; omega
    simp [h0, h1, condF]
  | _ + 3, _, hd => simp at hd

/-- The tape's conditions `lo … hi-1` test exactly the side conditions below the roots. -/
theorem conds_eq [ExtTbl] {c : VC} (hw : wfV c.G = true) {T : AT} {rg : Array Nat} (hR : regsOK c T rg = true)
    {roots : List Nat} {lo hi : Nat} {W : CW} (h : cwOK c T rg roots lo hi W = true)
    (env : Array Interval64) {u : Nat} (hu : condTop T lo hi ≤ u) :
    condsOKR T (evalTo T env u) lo hi = (roots.flatMap (fun r => domConds (den c.G r))).all (condF env.toList) := by
  have h0 := h
  simp only [cwOK, Bool.and_eq_true, Nat.ble_eq] at h0
  obtain ⟨⟨⟨hhi, hroots⟩, _⟩, htw⟩ := h0
  have hcu := (condTop_le_iff T lo hi u).1 hu
  rw [condsOKR_eq]
  apply Bool.eq_iff_iff.2
  simp only [List.all_eq_true, List.mem_range', List.mem_flatMap, Nat.one_mul]
  constructor
  · rintro hall d ⟨r, hr, hd⟩
    obtain ⟨y, hy, hdy⟩ := cw_down hw h r (List.all_eq_true.1 hroots r hr) d hd
    have hn := cw_node h hy
    simp only [cwNode, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq] at hn
    obtain ⟨_, _, hj⟩ := hn
    have h3 := ownD_lt hdy
    rcases hj with hj | ⟨⟨hlo, hjhi⟩, hm⟩
    · omega
    · rw [← match_val hw hR (by omega) hm env (hcu _ hlo hjhi) hdy]
      exact hall _ ⟨W.YW.getD y 0 - lo, by omega, by omega⟩
  · rintro hall j ⟨i, hi, rfl⟩
    have := List.all_eq_true.1 htw i (List.mem_range.2 hi)
    simp only [Bool.and_eq_true, Nat.blt_eq] at this
    obtain ⟨⟨hy, h3⟩, hm⟩ := this
    obtain ⟨d, hd⟩ := ownD_ne (G := c.G) h3
    rw [match_val hw hR (by omega) hm env (hcu _ (by omega) (by omega)) hd]
    obtain ⟨r, hr, hsub⟩ := cw_up hw h _ _ rfl hy
    have hn := cw_node h hy
    simp only [cwNode, Bool.and_eq_true, bne_iff_ne, ne_eq, Nat.blt_eq] at hn
    obtain ⟨⟨⟨hys, _⟩, _⟩, h4, _⟩ := hn
    obtain ⟨v, hv⟩ : ∃ v, c.G[W.TW.getD i 0]? = some v := ⟨_, Array.getElem?_eq_getElem hys⟩
    have hdy : d ∈ domConds (den c.G (W.TW.getD i 0)) := by
      rw [dom_node hw hv h4]; exact List.mem_append_right _ hd
    exact hall d ⟨r, hr, hsub d hdy⟩

/-! ### The validator -/

instance : Inhabited VC := ⟨⟨#[], {}⟩⟩

/-- Untrusted witness for one tape: the node table, the dsimp and derivative tables, the node of each register,
the root node, and the condition witnesses (first order; derivatives). -/
structure TWit where
  c : VC
  S : Array (Option Nat)
  Ds : Array (Array (Option Nat))
  rg : Array Nat
  r : Nat
  W0 : CW
  W1 : CW
  deriving Inhabited

def rootsD (Ds : Array (Array (Option Nat))) (n r : Nat) : List Nat :=
  (List.range n).map fun i => (tab (Ds.getD i #[]) r).getD 0

/-- **The tape validator**: `true` only if the tape `T` computes `e`, its derivatives (and for `two` its
Hessian) and their side conditions, as `TapeOK` / `TapeOK2` state (`tapeValid_ok`). Linear in the
witness size; the derivative DAG is never unfolded into trees. -/
def tapeValid (n : Nat) (T : AT) (e : IExpr) (two : Bool) (w : TWit) : Bool :=
  wfV w.c.G && tabOKw w.S (dsimpRule w.c w.S) && dsOK w.c w.S w.Ds n && regsOK w.c T w.rg &&
  matchE w.c.G e w.r && outsOK w.c T w.rg w.Ds n w.r two &&
  Nat.ble T.ne T.conds.size &&
  cwOK w.c T w.rg [w.r] 0 T.ne w.W0 &&
  (!two || cwOK w.c T w.rg (rootsD w.Ds n w.r) T.ne T.conds.size w.W1)

theorem condsOKR_split (T : AT) (R : Array Interval64) {lo mid hi : Nat} (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    condsOKR T R lo hi = (condsOKR T R lo mid && condsOKR T R mid hi) := by
  rw [condsOKR_eq, condsOKR_eq, condsOKR_eq, ← List.all_append]
  congr 1
  obtain ⟨a, rfl⟩ : ∃ a, mid = lo + a := ⟨mid - lo, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, hi = lo + a + b := ⟨hi - (lo + a), by omega⟩
  have e1 : lo + a + b - lo = a + b := by omega
  have e2 : lo + a - lo = a := by omega
  have e3 : lo + a + b - (lo + a) = b := by omega
  rw [e1, e2, e3]
  have := @List.range'_append lo a b 1
  simp only [Nat.one_mul] at this
  exact this.symm

theorem tapeValid_ok [ExtTbl] {n : Nat} {T : AT} {e : IExpr} {two : Bool} {w : TWit}
    (h : tapeValid n T e two w = true) : TapeOK n T e ∧ (two = true → TapeOK2 n T e) := by
  simp only [tapeValid, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hw, hS⟩, hD⟩, hR⟩, hm⟩, ho⟩, hne⟩, hc0⟩, hc1⟩ := h
  have hr := matchE_den hw e w.r hm
  simp only [outsOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at ho
  obtain ⟨⟨ho0, hog⟩, hoh⟩ := ho
  -- the derivative roots
  have hg : ∀ i, i < n → ∃ z, tab (w.Ds.getD i #[]) w.r = some z ∧ outOK T w.rg (1 + i) z = true := by
    intro i hi
    have := hog i hi
    split at this
    · next z hz => exact ⟨z, hz, this⟩
    · cases this
  have hgd : ∀ i z, i < n → tab (w.Ds.getD i #[]) w.r = some z → den w.c.G z = e.deriv i := by
    intro i z hi hz
    have := (ds_den hw hS hD hi hz).1
    rw [this, hr]
  have ok1 : TapeOK n T e := by
    refine ⟨hne, ?_, ?_, ?_⟩
    · intro env _ u hu
      rw [out_val hw hR ho0 env hu, hr, evalFE_compile]
    · intro env _ i hi u hu
      obtain ⟨z, hz, hoz⟩ := hg i hi
      rw [out_val hw hR hoz env hu, hgd i z hi hz, evalFE_compile]
    · intro env _ u hu
      rw [conds_eq hw hR hc0 env hu]
      simp [hr]
  refine ⟨ok1, fun h2 => ?_⟩
  subst h2
  simp only [Bool.not_true, Bool.false_or] at hoh hc1
  simp only [List.all_eq_true, List.mem_range] at hoh
  have hc1' : ∀ (env : Array Interval64), env.size = n → ∀ u, condTop T T.ne T.conds.size ≤ u →
      condsOKR T (evalTo T env u) T.ne T.conds.size =
        (List.range n).all (fun k => (domConds (e.deriv k)).all (condF env.toList)) := by
    intro env _ u hu
    rw [conds_eq hw hR hc1 env hu, rootsD, List.flatMap_map, List.all_flatMap]
    have key : ∀ i, i < n → domConds (den w.c.G ((tab (w.Ds.getD i #[]) w.r).getD 0)) = domConds (e.deriv i) := by
      intro i hi
      obtain ⟨z, hz, _⟩ := hg i hi
      rw [hz, Option.getD_some, hgd i z hi hz]
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, List.mem_range]
    constructor
    · intro H i hi; rw [← key i hi]; exact H i hi
    · intro H i hi; rw [key i hi]; exact H i hi
  refine ⟨?_, hc1', ?_⟩
  · intro env _ t ht u hu
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp at ht
      · exact h0
    have hq : t / n < n := Nat.div_lt_of_lt_mul ht
    have hrm : t % n < n := Nat.mod_lt _ hn
    have := hoh t ht
    split at this
    · next z1 hz1 =>
      split at this
      · next z2 hz2 =>
        rw [out_val hw hR this env hu, evalFE_compile]
        have hmax : max (t / n) (t % n) < n := by omega
        have hmin : min (t / n) (t % n) < n := by omega
        have e1 := hgd _ _ hmax hz1
        have e2 := (ds_den hw hS hD hmin hz2).1
        rw [e2, e1]
        rfl
      · cases this
    · cases this
  · intro env henv u hu
    rw [condsOKR_split T _ (Nat.zero_le _) hne, ok1.conds0 env henv u
      (Nat.le_trans (condTop_mono T (Nat.le_refl _) hne) hu),
      hc1' env henv u (Nat.le_trans (condTop_mono T (Nat.zero_le _) (Nat.le_refl _)) hu)]

/-- A tape whose validator accepts is `TapeFull`. -/
theorem tapeFull_of_valid [ExtTbl] {n : Nat} {T : AT} {a : GAtom} {w : TWit}
    (h : tapeValid n T a.e (Nat.ble 2 a.ord) w = true) : TapeFull n T a := by
  obtain ⟨h1, h2⟩ := tapeValid_ok h
  exact ⟨h1, fun ho => h2 (by simp [ho])⟩

/-- **Checkable builder obligation**: every atom's prebuilt tape in `ctxOf D` is accepted by `tapeValid` with
the witness `ws[idx]`. -/
def builderValid [ExtTbl] {P : WProb} {Ts : List XTab} (D : WData P Ts) (ws : Array TWit) : Bool :=
  match ctxOf D with
  | some C => (List.range P.cAtoms.length).all fun idx =>
      match P.cAtoms[idx]? with
      | some a => tapeValid P.d (C.ats.getD idx default) a.e (Nat.ble 2 a.ord) (ws.getD idx default)
      | none => true
  | none => true

theorem builderOK_of_valid [ExtTbl] {P : WProb} {Ts : List XTab} (D : WData P Ts) (ws : Array TWit)
    (h : builderValid D ws = true) : BuilderOK D := by
  intro C hC idx a ha
  unfold builderValid at h
  rw [hC] at h
  have hi : idx < P.cAtoms.length := (List.getElem?_eq_some_iff.1 ha).1
  have := List.all_eq_true.1 h idx (List.mem_range.2 hi)
  rw [ha] at this
  exact tapeFull_of_valid this
end RealFP.Grid.WV
