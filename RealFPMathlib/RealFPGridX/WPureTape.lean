import RealFPGridX.WPureProof

/-! # From tape facts to the leaf rules (wip-purecheck)

\`TapeOK n T e\` is what the prebuilt tape \`T\` of the expression \`e\` (on \`n\` variables) must satisfy: the registers
named by the output table hold the interval values of \`e\`, of its partial derivatives and of its Hessian entries
as \`evalFE\` computes them on the expression trees, and its side-condition list passes exactly when
\`domConds\` does. Everything here is **proved from \`TapeOK\`**; \`TapeOK\` itself is the correctness statement of the
shared-graph builder (RealFPGridX/WTape.lean), which is not proved. -/

open Interval64 Interval64.KF

namespace RealFP.Grid.WPure

/-- The facts the pure leaf rules need from a tape. -/
structure TapeOK [ExtTbl] (n : Nat) (T : AT) (e : IExpr) : Prop where
  val : ∀ (env : Array Interval64), env.size = n → ∀ u, T.outs.getD 0 0 ≤ u →
    regAt T (evalTo T env u) 0 = evalFE env.toList (compile e)
  grad : ∀ (env : Array Interval64), env.size = n → ∀ i, i < n → ∀ u, T.outs.getD (1 + i) 0 ≤ u →
    regAt T (evalTo T env u) (1 + i) = evalFE env.toList (compile (e.deriv i))
  hess : ∀ (env : Array Interval64), env.size = n → ∀ t, t < n * n → ∀ u, T.outs.getD (1 + n + t) 0 ≤ u →
    regAt T (evalTo T env u) (1 + n + t) = evalFE env.toList (compile (hessQ e (t / n) (t % n)))
  conds0 : ∀ (env : Array Interval64), env.size = n → ∀ u, condTop T 0 T.ne ≤ u →
    condsOKR T (evalTo T env u) 0 T.ne = (domConds e).all (condF env.toList)
  conds1 : ∀ (env : Array Interval64), env.size = n → ∀ u, condTop T T.ne T.conds.size ≤ u →
    condsOKR T (evalTo T env u) T.ne T.conds.size =
      (List.range n).all (fun k => (domConds (e.deriv k)).all (condF env.toList))
  conds2 : ∀ (env : Array Interval64), env.size = n → ∀ u, condTop T 0 T.conds.size ≤ u →
    condsOKR T (evalTo T env u) 0 T.conds.size =
      ((domConds e).all (condF env.toList) && (List.range n).all (fun k => (domConds (e.deriv k)).all (condF env.toList)))

/-! ### Conditions' top register -/

theorem condTop_eq (T : AT) (lo hi : Nat) :
    condTop T lo hi = (List.range' lo (hi - lo)).foldl (fun t j => max t (T.conds.getD j (0, 0)).2) 0 := by
  unfold condTop; simp

theorem foldl_max_le_iff (f : Nat → Nat) (l : List Nat) (a u : Nat) :
    l.foldl (fun t j => max t (f j)) a ≤ u ↔ a ≤ u ∧ ∀ j ∈ l, f j ≤ u := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, ih, Nat.max_le, List.mem_cons, forall_eq_or_imp]
    exact and_assoc

theorem condTop_le_iff (T : AT) (lo hi u : Nat) :
    condTop T lo hi ≤ u ↔ ∀ j, lo ≤ j → j < hi → (T.conds.getD j (0, 0)).2 ≤ u := by
  rw [condTop_eq, foldl_max_le_iff]
  simp only [List.mem_range', Nat.zero_le, true_and]
  constructor
  · intro h j h1 h2; exact h j ⟨j - lo, by omega, by omega⟩
  · rintro h j ⟨i, hi', rfl⟩; exact h _ (by omega) (by omega)

theorem condTop_mono (T : AT) {lo hi lo' hi' : Nat} (h1 : lo ≤ lo') (h2 : hi' ≤ hi) :
    condTop T lo' hi' ≤ condTop T lo hi := by
  rw [condTop_le_iff]
  intro j hj hj'
  exact (condTop_le_iff T lo hi _).1 (Nat.le_refl _) j (by omega) (by omega)



theorem cenOKP_eq [ExtTbl] (e : IExpr) (env : Array Interval64) (i m : Nat) :
    cenOKP ((domConds e).all (condF env.toList)) env i m = cenOKF env.toList e i m := by
  simp [cenOKP, cenOKF, Array.length_toList, arr_getD env]

theorem lt_of_cenOKF [ExtTbl] {env : List Interval64} {e : IExpr} {i m : Nat} (h : cenOKF env e i m = true) :
    i < env.length := by
  simp only [cenOKF, Bool.and_eq_true] at h
  have := h.1.1.1.1.1.1
  simpa [Nat.blt_eq] using this

theorem encP_eq [ExtTbl] {n : Nat} {T : AT} {e : IExpr} (hT : TapeOK n T e) :
    ∀ (k : CenF) (env : Array Interval64), env.size = n → encP T k env = encF e k env.toList := by
  intro k
  induction k with
  | nat =>
    intro env hs
    simp only [encP, encF, natVal]
    exact hT.val env hs _ (Nat.le_refl _)
  | cen i m k ih =>
    intro env hs
    simp only [encP, encF]
    have hc := hT.conds0 env hs (max (max (T.outs.getD 0 0) (T.outs.getD (1 + i) 0)) (condTop T 0 T.ne)) (by omega)
    rw [hc, cenOKP_eq]
    by_cases hk : cenOKF env.toList e i m = true
    · have hi : i < n := by have := lt_of_cenOKF hk; simpa [hs] using this
      simp only [hk, ite_true]
      rw [ih (env.set! i ⟨toFlC m, toFlC m⟩) (by simp [hs]), arr_set,
        hT.grad env hs i hi _ (by omega), arr_getD env i (toIC zeroK)]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      exact hT.val env hs _ (by omega)

theorem monoP_eq [ExtTbl] {n : Nat} {T : AT} {e : IExpr} (hT : TapeOK n T e) (a : GAtom) (hae : a.e = e)
    (inc : Bool) (i : Nat) (env : Array Interval64) (hs : env.size = n) :
    monoP a T inc i env = monoOK a.e a.upper inc i env.toList := by
  unfold monoP monoOK
  by_cases hi : Nat.blt i env.size = true
  · have hi' : i < n := by simpa [Nat.blt_eq, hs] using hi
    have hc := hT.conds0 env hs (max (T.outs.getD (1 + i) 0) (condTop T 0 T.ne)) (by omega)
    have hg := hT.grad env hs i hi' (max (T.outs.getD (1 + i) 0) (condTop T 0 T.ne)) (by omega)
    have hX := arr_getD env i (toIC zeroK)
    simp only [hi, hc, hg, hae, hX, Array.length_toList, monoPt, Bool.and_assoc]
  · have hf : Nat.blt i env.size = false := Bool.eq_false_iff.mpr hi
    have hf' : Nat.blt i env.toList.length = false := by simpa only [Array.length_toList] using hf
    simp only [hf, hf', Bool.false_and]


theorem le_foldl_max (f : Nat → Nat) (l : List Nat) (a x : Nat) (hx : x ∈ l) :
    f x ≤ l.foldl (fun t j => max t (f j)) a :=
  ((foldl_max_le_iff f l a _).1 (Nat.le_refl _)).2 x hx

theorem outs_le_top (T : AT) (k : Nat) : T.outs.getD k 0 ≤ T.outs.foldl max 0 := by
  rw [← Array.foldl_toList]
  by_cases hk : k < T.outs.size
  · have h := le_foldl_max id T.outs.toList 0 (T.outs.getD k 0) (by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk])
    simpa using h
  · have : T.outs.getD k 0 = 0 := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl
    omega

theorem q2P_eq [ExtTbl] {n : Nat} {T : AT} {e : IExpr} (hT : TapeOK n T e) (a : GAtom) (hae : a.e = e)
    (env : Array Interval64) (hs : env.size = n) :
    q2P a T env = (Nat.ble 2 a.ord && q2F a.e a.upper a.g env.toList) := by
  subst hae hs
  unfold q2P q2F
  cases hb : Nat.ble 2 a.ord
  · simp
  · simp only [Bool.true_and, Array.length_toList]
    have hc2 := hT.conds2 env rfl (max (Array.foldl max 0 T.outs) (condTop T 0 T.conds.size)) (Nat.le_max_right _ _)
    rw [hc2]
    by_cases hA : (domConds a.e).all (condF env.toList) = true
    · have hCall : ((List.range env.size).all fun k => cenOKF env.toList a.e k ((List.map centreBits env.toList).getD k 0)) =
          ((List.range env.size).all fun k => cenOKP true env k ((List.map centreBits env.toList).getD k 0)) := by
        simp only [← cenOKP_eq, hA]
      rw [hCall]
      have hH : (List.map (fun t => regAt T (evalTo T env (max (Array.foldl max 0 T.outs) (condTop T 0 T.conds.size)))
            (1 + env.size + t)) (List.range (env.size * env.size))) = hessF a.e env.size env.toList := by
        unfold hessF
        apply List.map_congr_left
        intro t ht
        rw [List.mem_range] at ht
        exact hT.hess env rfl t ht _ (Nat.le_trans (outs_le_top T _) (Nat.le_max_left _ _))
      rw [hH]
      have htop0 : T.outs.getD 0 0 ≤ List.foldl (fun t k => max t (T.outs.getD k 0)) 0 (List.range (env.size + 1)) :=
        le_foldl_max (fun k => T.outs.getD k 0) (List.range (env.size + 1)) 0 0 (by simp)
      have htopk : ∀ k, k < env.size → T.outs.getD (1 + k) 0 ≤ List.foldl (fun t k => max t (T.outs.getD k 0)) 0 (List.range (env.size + 1)) :=
        fun k hk => le_foldl_max (fun k => T.outs.getD k 0) (List.range (env.size + 1)) 0 (1 + k) (by simp; omega)
      generalize hPl : List.map (fun m => (⟨toFlC m, toFlC m⟩ : Interval64)) (List.map centreBits env.toList) = Pl
      generalize htop : List.foldl (fun t k => max t (T.outs.getD k 0)) 0 (List.range (env.size + 1)) = topP at htop0 htopk
      have hPlsz : Pl.toArray.size = env.size := by rw [← hPl]; simp
      have hv0 : regAt T (evalTo T Pl.toArray topP) 0 = evalFE Pl (compile a.e) := by
        have := hT.val Pl.toArray hPlsz topP htop0
        simpa only [List.toList_toArray] using this
      have hgr : (List.map (fun k => regAt T (evalTo T Pl.toArray topP) (1 + k)) (List.range env.size)) =
          (List.map (fun k => evalFE Pl (compile (IExpr.deriv k a.e))) (List.range env.size)) := by
        apply List.map_congr_left
        intro k hk
        rw [List.mem_range] at hk
        have := hT.grad Pl.toArray hPlsz k hk topP (htopk k hk)
        simpa only [List.toList_toArray] using this
      rw [hv0, hgr]
      congr 1
      cases hD : (List.range env.size).all (fun k => (domConds (IExpr.deriv k a.e)).all (condF env.toList)) <;>
        cases hC : (List.range env.size).all (fun k => cenOKP true env k ((List.map centreBits env.toList).getD k 0)) <;>
        simp [hA]
    · simp [hA]

end RealFP.Grid.WPure
