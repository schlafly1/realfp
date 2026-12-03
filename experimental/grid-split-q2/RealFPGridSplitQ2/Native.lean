import RealFPGridNative

/-! # RealFPGridSplitQ2.Native (experimental): split format-3 certificates

Moved here from `RealFPGridNative/TM2.lean` (see `experimental/grid-split-q2/README.md`).
A format-3 (second-order, `interval_grid (taylor := 2)`) certificate cut by a top tree `Top`
(the same trees as formats 1 and 2) into sub-certificates that are checked in separate Lean
modules: `Top.toCertQ` glues the sub-certificates, `Job.checkQ` is one sub-check (the C checker
`checkGridQ`, by `native_decide`), `Top.soundQ` says that accepted sub-checks give an accepted
glued certificate (kernel proof, no `native_decide` inside), and `TopQ` is the two-level glue
over certificates from other modules. Nothing here changes `checkGridQ`, `checkQ` or `q2F`. -/

open Interval64 Interval64.KF

namespace RealFP.Grid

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
