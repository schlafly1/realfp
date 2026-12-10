import RealFPGrid.DisjSound

/-! # RealFP.Grid: kernel-checked format-4 trees (`interval_grid (kernel := true)`)

`checkVK` is the format-4 checker `checkV` (`RealFPGridNative/Disj.lean`) on realfp's kernel
intervals `KI` (binary64 bit patterns as `Nat`, `Interval64/Kernel/`): natural leaves are
`evalK`, centred leaves `encK` (`RealFPMathlib/Opt.lean`), monotonicity nodes test `evalK` of the
derivative and `domOK`. It is a structural recursion on an explicit `VCert` tree, so
`decide +kernel` evaluates it with the kernel's GMP-accelerated `Nat` arithmetic and no
`native_decide`: theorems proved this way use **only** `propext`, `Classical.choice` and
`Quot.sound`.

What it does not do:

* no second-order leaves (`.q2` is rejected): use per-disjunct orders `≤ 1`;
* no bit-string decoding in the kernel: the tactic decodes the (unchanged) format-4 / 4c
  certificate natively (`decodeGridV`, untrusted) and puts the decoded tree into the proof term,
  so the term grows with the tree (about a few dozen bytes per node). Meant for small trees, or
  for the top levels of a split proof.

The certificate format is unchanged: the same hex certificate is accepted by `checkGridV`
(`native_decide`) and, decoded, by `checkVK` (`decide +kernel`).

Soundness: `checkVK_sound`, entry point `proveVK`. -/

open Interval64 Interval64.Spec Interval64.KF RealFP.IntervalTactic
open Interval64Proofs.FloatBits

namespace RealFP.Grid

set_option linter.concreteInstances false

/-- The centring of a centred leaf as realfp's kernel `ECert`. -/
def CenF.toE : CenF → ECert
  | .nat => .nat
  | .cen i m k => .cen i m k.toE

/-- The face point of a `mono` node on a kernel box (`monoPt` on `KI`). -/
def monoPtK (upper inc : Bool) (env : List KI) (i : Nat) : Nat :=
  if inc == upper then (env.getD i zeroK).hi else (env.getD i zeroK).lo

/-- The sign test of a `mono` node on a kernel box (`monoOK` on `KI`). -/
def monoOKK (e : IExpr) (upper inc : Bool) (i : Nat) (env : List KI) : Bool :=
  Nat.blt i env.length && domOK env e &&
    (if inc then gGe zeroHi (evalK env (e.deriv i)) else gLe zeroLo (evalK env (e.deriv i))) &&
    finK (monoPtK upper inc env i)

/-- **The kernel format-4 checker.** Same tree, same tests as `checkV`, on `List KI`; no
second-order leaves. -/
def checkVK (as : List GAtom) : Option Nat → VCert → List KI → Bool
  | act, .leaf j k, env => actOK act j &&
      (match as[j]? with
       | some a => a.g (encK a.e k.toE env)
       | none => false)
  | _, .q2 _, _ => false
  | act, .mono j i inc c, env => actOK act j &&
      (match as[j]? with
       | some a => monoOKK a.e a.upper inc i env &&
           checkVK as (some j) c
             (env.set i ⟨monoPtK a.upper inc env i, monoPtK a.upper inc env i⟩)
       | none => false)
  | act, .split i m l r, env =>
      !isNaN m && Nat.blt m (2 ^ 64) &&
        checkVK as act l (env.set i ⟨(env.getD i zeroK).lo, m⟩) &&
        checkVK as act r (env.set i ⟨m, (env.getD i zeroK).hi⟩)
  | _, .bad, _ => false

/-- **Soundness of the kernel format-4 checker.** -/
theorem checkVK_sound (as : List GAtom) :
    ∀ (t : VCert) (act : Option Nat) (env : List KI) (xs : List ℝ), (∀ X ∈ env, WF X) →
      List.Forall₂ (fun x X => x ∈ (toI X).toSet) xs env →
      checkVK as act t env = true →
      ∃ j a, as[j]? = some a ∧ actOK act j = true ∧ a.Holds xs := by
  intro t
  induction t with
  | leaf j k =>
    intro act env xs hw hxs h
    simp only [checkVK, Bool.and_eq_true] at h
    obtain ⟨hact, h⟩ := h
    cases hj : as[j]? with
    | none => simp [hj] at h
    | some a =>
      simp only [hj] at h
      have m := RealFP.encK_mem a.e k.toE env xs hw hxs
      exact ⟨j, a, hj, hact, a.g_sound _ m.2 h _ m.1⟩
  | q2 j => intro act env xs _ _ h; simp [checkVK] at h
  | mono j i inc c ih =>
    intro act env xs hw hxs h
    simp only [checkVK, Bool.and_eq_true] at h
    obtain ⟨hact, h⟩ := h
    cases hj : as[j]? with
    | none => simp [hj] at h
    | some a =>
      simp only [hj, Bool.and_eq_true] at h
      obtain ⟨hmo, hc⟩ := h
      simp only [monoOKK, Bool.and_eq_true] at hmo
      obtain ⟨⟨⟨hil, hdom⟩, hsg⟩, hfin⟩ := hmo
      have hlen := hxs.length_eq
      have hi : i < xs.length := by rw [hlen]; exact Nat.blt_eq ▸ hil
      have hwi := getD_wf hw i
      refine ⟨j, a, hj, hact, ?_⟩
      refine mono_face (upper := a.upper) (inc := inc) a.P_mono hw hxs hi hdom ?_ hfin ?_
      · intro zs hzs
        have hK := (evalK_toI hw (a.e.deriv i)).2
        have hm := memK hw hzs (a.e.deriv i)
        cases inc
        · simp only [Bool.false_eq_true, ↓reduceIte] at hsg ⊢
          have := RealFP.gLe_sound 0 _ hK hsg _ hm.1
          simpa using this
        · simp only [↓reduceIte] at hsg ⊢
          have := RealFP.gGe_sound 0 _ hK hsg _ hm.1
          simpa using this
      · intro ys hys
        have hwp : WF (⟨monoPtK a.upper inc env i, monoPtK a.upper inc env i⟩ : KI) := by
          unfold monoPtK; split
          · exact ⟨hwi.2, hwi.2⟩
          · exact ⟨hwi.1, hwi.1⟩
        obtain ⟨j', a', hj', hact', hh⟩ := ih (some j) _ ys (set_wf hw i hwp) hys hc
        simp only [actOK, beq_iff_eq] at hact'
        subst hact'
        rw [hj] at hj'
        cases hj'
        exact hh
  | split i m l r ihl ihr =>
    intro act env xs hw hxs h
    simp only [checkVK, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨hn, hm⟩, hcl⟩, hcr⟩ := h
    have hm' : m < 2 ^ 64 := Nat.blt_eq ▸ hm
    have hwi := getD_wf hw i
    have hx := RealFP.getD_mem_toI hxs i
    generalize env.getD i zeroK = X at hx hwi hcl hcr
    rcases RealFP.split_mem (lo := X.lo) (hi := X.hi) hm' hn hx with h1 | h1
    · exact ihl act (env.set i ⟨X.lo, m⟩) xs (set_wf hw i (Y := ⟨X.lo, m⟩) ⟨hwi.1, hm'⟩)
        (RealFP.forall2_set hxs i (Y := ⟨X.lo, m⟩) h1) hcl
    · exact ihr act (env.set i ⟨m, X.hi⟩) xs (set_wf hw i (Y := ⟨m, X.hi⟩) ⟨hm', hwi.2⟩)
        (RealFP.forall2_set hxs i (Y := ⟨m, X.hi⟩) h1) hcr
  | bad => intro act env xs _ _ h; simp [checkVK] at h

/-- **Disjunction on the boxes `bs` from a kernel-checked tree** (`decide +kernel` on `checkVK`;
standard axioms only). `t` is a decoded format-4 / 4c certificate (`decodeGridV`), or any tree. -/
theorem proveVK (as : List GAtom) (bs : List (ℚ × ℚ)) (t : VCert)
    (h : checkVK as none t (boxes bs) = true)
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : AnyHolds as xs := by
  obtain ⟨j, a, hj, -, hh⟩ := checkVK_sound as t none _ xs (boxes_wf bs) (RealFP.boxes_mem hxs) h
  exact anyHolds_of_mem hj hh

/-! ### Trees as terms (for the tactic) -/

/-- `CenF` as an expression. -/
def cenFToExpr : CenF → Lean.Expr
  | .nat => Lean.mkConst ``CenF.nat
  | .cen i m k => Lean.mkApp3 (Lean.mkConst ``CenF.cen) (Lean.mkRawNatLit i) (Lean.mkRawNatLit m)
      (cenFToExpr k)

/-- `VCert` as an expression (raw `Nat` literals: the kernel reads them as GMP numbers). -/
def vcertToExpr : VCert → Lean.Expr
  | .leaf j k => Lean.mkApp2 (Lean.mkConst ``VCert.leaf) (Lean.mkRawNatLit j) (cenFToExpr k)
  | .q2 j => Lean.mkApp (Lean.mkConst ``VCert.q2) (Lean.mkRawNatLit j)
  | .mono j i inc c => Lean.mkApp4 (Lean.mkConst ``VCert.mono) (Lean.mkRawNatLit j)
      (Lean.mkRawNatLit i) (Lean.toExpr inc) (vcertToExpr c)
  | .split i m l r => Lean.mkApp4 (Lean.mkConst ``VCert.split) (Lean.mkRawNatLit i)
      (Lean.mkRawNatLit m) (vcertToExpr l) (vcertToExpr r)
  | .bad => Lean.mkConst ``VCert.bad

/-- Nodes of a tree, and whether it has a second-order leaf. -/
def VCert.stats : VCert → Nat × Bool
  | .leaf _ _ => (1, false)
  | .q2 _ => (1, true)
  | .mono _ _ _ c => let (n, q) := c.stats; (n + 1, q)
  | .split _ _ l r => let (a, p) := l.stats; let (b, q) := r.stats; (a + b + 1, p || q)
  | .bad => (1, false)

end RealFP.Grid
