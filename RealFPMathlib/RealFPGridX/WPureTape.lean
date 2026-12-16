import RealFPGridX.WPureProof

/-! # From tape facts to the leaf rules (wip-purecheck)

\`TapeOK n T e\` is what the prebuilt tape \`T\` of the expression \`e\` (on \`n\` variables) must satisfy: the registers
named by the output table hold the interval values of \`e\`, of its partial derivatives and of its Hessian entries
as \`evalFE\` computes them on the expression trees, and its side-condition list passes exactly when
\`domConds\` does. Everything here is **proved from \`TapeOK\`**; \`TapeOK\` itself is the correctness statement of the
shared-graph builder (RealFPGridX/WTape.lean), which is not proved. -/

open Interval64 Interval64.KF

namespace RealFP.Grid.WPure

/-- The facts the pure leaf rules need from a tape, first-order part (every atom's tape has them). -/
structure TapeOK [ExtTbl] (n : Nat) (T : AT) (e : IExpr) : Prop where
  ne_le : T.ne ≤ T.conds.size
  val : ∀ (env : Array Interval64), env.size = n → ∀ u, T.outs.getD 0 0 ≤ u →
    regAt T (evalTo T env u) 0 = evalFE env.toList (compile e)
  grad : ∀ (env : Array Interval64), env.size = n → ∀ i, i < n → ∀ u, T.outs.getD (1 + i) 0 ≤ u →
    regAt T (evalTo T env u) (1 + i) = evalFE env.toList (compile (e.deriv i))
  conds0 : ∀ (env : Array Interval64), env.size = n → ∀ u, condTop T 0 T.ne ≤ u →
    condsOKR T (evalTo T env u) 0 T.ne = (domConds e).all (condF env.toList)

/-- Second-order part: the Hessian registers and the derivatives' side conditions (the builder only emits them
for atoms of `ord ≥ 2`, `WD.tapeQD`). -/
structure TapeOK2 [ExtTbl] (n : Nat) (T : AT) (e : IExpr) : Prop where
  hess : ∀ (env : Array Interval64), env.size = n → ∀ t, t < n * n → ∀ u, T.outs.getD (1 + n + t) 0 ≤ u →
    regAt T (evalTo T env u) (1 + n + t) = evalFE env.toList (compile (hessQ e (t / n) (t % n)))
  conds1 : ∀ (env : Array Interval64), env.size = n → ∀ u, condTop T T.ne T.conds.size ≤ u →
    condsOKR T (evalTo T env u) T.ne T.conds.size =
      (List.range n).all (fun k => (domConds (e.deriv k)).all (condF env.toList))
  conds2 : ∀ (env : Array Interval64), env.size = n → ∀ u, condTop T 0 T.conds.size ≤ u →
    condsOKR T (evalTo T env u) 0 T.conds.size =
      ((domConds e).all (condF env.toList) && (List.range n).all (fun k => (domConds (e.deriv k)).all (condF env.toList)))

/-- What the builder must deliver for the tape `T` of the atom `a` on `n` variables. -/
abbrev TapeFull [ExtTbl] (n : Nat) (T : AT) (a : GAtom) : Prop :=
  TapeOK n T a.e ∧ (2 ≤ a.ord → TapeOK2 n T a.e)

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
    (h2 : 2 ≤ a.ord → TapeOK2 n T e) (env : Array Interval64) (hs : env.size = n) :
    q2P a T env = (Nat.ble 2 a.ord && q2F a.e a.upper a.g env.toList) := by
  subst hae hs
  unfold q2P q2F
  cases hb : Nat.ble 2 a.ord
  · simp
  · simp only [Bool.true_and, Array.length_toList]
    have h2' := h2 (Nat.le_of_ble_eq_true hb)
    have hc2 := h2'.conds2 env rfl (max (Array.foldl max 0 T.outs) (condTop T 0 T.conds.size)) (Nat.le_max_right _ _)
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
        exact h2'.hess env rfl t ht _ (Nat.le_trans (outs_le_top T _) (Nat.le_max_left _ _))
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


theorem compOKP_eq [ExtTbl] {n : Nat} {T : AT} {a : GAtom} (hT : TapeOK n T a.e) (h2 : 2 ≤ a.ord → TapeOK2 n T a.e) (k : Nat)
    (env : Array Interval64) (hs : env.size = n) :
    compOKP a T k env = compOK a k env.toList := by
  unfold compOKP compOK
  by_cases h0 : (k == 0) = true
  · simp only [h0, ite_true]
    have := encP_eq hT .nat env hs
    simp only [encP, encF] at this
    simp only [checkV, actOK, List.getElem?_cons_zero, Bool.true_and]
    rw [this]; rfl
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : (k == 1) = true
    · simp only [h1, ite_true]
      have := encP_eq hT (cenOf env.toList) env hs
      simp only [checkV, actOK, List.getElem?_cons_zero, Bool.true_and]
      rw [this]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      rw [q2P_eq hT a rfl h2 env hs]
      simp only [checkV, actOK, List.getElem?_cons_zero, Bool.true_and]

theorem all_range_getD {α : Type} [Inhabited α] (g : α → Bool) (l : List α) :
    (List.range l.length).all (fun i => g (l.getD i default)) = l.all g := by
  apply Bool.eq_iff_iff.2
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := h i hi
    simpa [List.getD_eq_getElem?_getD, hi] using this
  · intro h i hi
    apply h
    simp [List.getD_eq_getElem?_getD, hi]


/-! ### The context, with a closed form for the tape index of a component -/

theorem cAtoms_eq (P : WProb) : P.cAtoms = P.xas.map XAtom.slot ++ P.xas.flatMap convs := rfl

/-- The tape of component `c` of slot `j` is at `firstIdxF P j + c`. -/
theorem cAtoms_comp (P : WProb) (j : Nat) (xa : XAtom) (hj : P.xas[j]? = some xa) (c : Nat)
    (hc : c < xa.comps.length) : P.cAtoms[firstIdxF P j + c]? = xa.comps[c]? := by
  rw [cAtoms_eq]
  have hjl : j < P.xas.length := (List.getElem?_eq_some_iff.1 hj).1
  cases xa with
  | one a =>
    have hc0 : c = 0 := by simp [XAtom.comps] at hc; omega
    subst hc0
    simp only [firstIdxF, hj, Nat.add_zero]
    rw [List.getElem?_append_left (by simpa using hjl)]
    simp [List.getElem?_map, hj, XAtom.slot, XAtom.comps]
  | conj cs =>
    simp only [firstIdxF, hj]
    have hlen : P.xas.length + ((P.xas.take j).flatMap convs).length + c ≥ (P.xas.map XAtom.slot).length := by simp; omega
    rw [List.getElem?_append_right (by simpa using hlen)]
    have hsplit : P.xas = P.xas.take j ++ XAtom.conj cs :: P.xas.drop (j + 1) := by
      have h1 := List.take_append_drop j P.xas
      have h2 : P.xas.drop j = XAtom.conj cs :: P.xas.drop (j + 1) := by
        rw [List.drop_eq_getElem_cons hjl]
        have : P.xas[j] = XAtom.conj cs := by simpa [List.getElem?_eq_getElem hjl] using hj
        rw [this]
      rw [h2] at h1; exact h1.symm
    have e : P.xas.flatMap convs = (P.xas.take j).flatMap convs ++ (cs ++ (P.xas.drop (j+1)).flatMap convs) := by
      have := congrArg (List.flatMap convs) hsplit
      rw [List.flatMap_append, List.flatMap_cons] at this
      exact this
    have hns : (P.xas.map XAtom.slot).length = P.xas.length := by simp
    rw [hns, Nat.add_assoc, Nat.add_sub_cancel_left, e,
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    simp only [XAtom.comps] at hc ⊢
    rw [List.getElem?_append_left hc]


/-! ### Conjunctive and automatic leaves -/

/-- What the pure rules need of the context: the component indices, the slots, and a correct tape for every
(slot or component) atom of `P.cAtoms`. -/
structure CtxGood [ExtTbl] (P : WProb) (C : Ctx) : Prop where
  fi : ∀ j, j < P.xas.length → C.firstIdx.getD j 0 = firstIdxF P j
  sl : C.sl.toList = P.toX.as
  tp : ∀ idx a, P.cAtoms[idx]? = some a → TapeFull P.d (C.ats.getD idx default) a

theorem mkCtxF_fi (P : WProb) (cs : Array ByteArray) (ks : Array FloatArray) (os ds : Array ByteArray)
    (mt : ByteArray) : ∀ j, j < P.xas.length → (mkCtxF P cs ks os ds mt).firstIdx.getD j 0 = firstIdxF P j := by
  intro j hj
  simp [mkCtxF, Array.getD_eq_getD_getElem?, hj]

theorem mkCtxF_sl (P : WProb) (cs : Array ByteArray) (ks : Array FloatArray) (os ds : Array ByteArray)
    (mt : ByteArray) : (mkCtxF P cs ks os ds mt).sl.toList = P.toX.as := by
  simp [mkCtxF, WProb.toX]

theorem conjP_eq [ExtTbl] {P : WProb} {C : Ctx} (hG : CtxGood P C) (j k : Nat)
    (env : Array Interval64) (hs : env.size = P.d) : conjP P C j k env = conjOK P j k env.toList := by
  unfold conjP conjOK
  cases hj : P.xas[j]? with
  | none => rfl
  | some xa =>
    cases xa with
    | one a => rfl
    | conj cs =>
      have hjl : j < P.xas.length := (List.getElem?_eq_some_iff.1 hj).1
      have hfi := hG.fi j hjl
      have key : ∀ i ∈ List.range cs.length,
          compOKP (cs.getD i default) (C.ats.getD (C.firstIdx.getD j 0 + i) default) k env
            = compOK (cs.getD i default) k env.toList := by
        intro i hi
        have hi' : i < cs.length := List.mem_range.1 hi
        have hc := cAtoms_comp P j (.conj cs) hj i hi'
        rw [hfi]
        have hcs : P.cAtoms[firstIdxF P j + i]? = some (cs.getD i default) := by
          rw [hc]; simp [XAtom.comps, List.getD_eq_getElem?_getD, hi']
        exact compOKP_eq (hG.tp _ _ hcs).1 (hG.tp _ _ hcs).2 k env hs
      have : (List.range cs.length).all (fun i => compOKP (cs.getD i default) (C.ats.getD (C.firstIdx.getD j 0 + i) default) k env)
          = (List.range cs.length).all (fun i => compOK (cs.getD i default) k env.toList) := by
        apply Bool.eq_iff_iff.2
        simp only [List.all_eq_true]
        constructor
        · intro h i hi; rw [← key i hi]; exact h i hi
        · intro h i hi; rw [key i hi]; exact h i hi
      dsimp only
      rw [this]
      exact all_range_getD (fun c => compOK c k env.toList) cs

theorem autoP_eq [ExtTbl] {P : WProb} {Ts : List XTab} {C : Ctx} (hG : CtxGood P C)
    (env : Array Interval64) (hs : env.size = P.d) : autoP P Ts C env = autoOKW P Ts env.toList := by
  unfold autoP autoOKW
  have hany : (List.range P.xas.length).any (fun j => match P.xas[j]? with
    | some (.conj cs) => (List.range cs.length).all fun i =>
        compOKP (cs.getD i default) (C.ats.getD (C.firstIdx.getD j 0 + i) default) 0 env
    | _ => match C.sl[j]? with
      | some a => a.g (bitsOf (natVal (C.ats.getD j default) env))
      | none => false)
    = (List.range P.xas.length).any (fun j => match P.xas[j]? with
    | some (.conj cs) => cs.all fun c => compOK c 0 env.toList
    | _ => checkV P.toX.as none (.leaf j .nat) env.toList) := by
    apply Bool.eq_iff_iff.2
    simp only [List.any_eq_true]
    have per : ∀ j, j < P.xas.length → (match P.xas[j]? with
      | some (.conj cs) => (List.range cs.length).all fun i =>
          compOKP (cs.getD i default) (C.ats.getD (C.firstIdx.getD j 0 + i) default) 0 env
      | _ => match C.sl[j]? with
        | some a => a.g (bitsOf (natVal (C.ats.getD j default) env))
        | none => false)
      = (match P.xas[j]? with
      | some (.conj cs) => cs.all fun c => compOK c 0 env.toList
      | _ => checkV P.toX.as none (.leaf j .nat) env.toList) := by
      intro j hj
      have hcj := conjP_eq hG j 0 env hs
      unfold conjP conjOK at hcj
      cases hxj : P.xas[j]? with
      | none => exact absurd hxj (by simp [List.getElem?_eq_getElem hj])
      | some xa =>
        cases xa with
        | conj cs => rw [hxj] at hcj; exact hcj
        | one a =>
          have hsl : C.sl[j]? = P.toX.as[j]? := by
            rw [← hG.sl]; simp
          have hxs : P.toX.as[j]? = some a := by
            simp [WProb.toX, List.getElem?_map, hxj, XAtom.slot]
          have hca : P.cAtoms[j]? = some a := by
            rw [cAtoms_eq, List.getElem?_append_left (by simpa using hj)]
            simpa [List.getElem?_map, hxj, XAtom.slot]
          have hT := (hG.tp j a hca).1
          rw [hsl, hxs]
          have := encP_eq hT .nat env hs
          simp only [encP, encF] at this
          simp only [checkV, actOK, List.getElem?_cons_zero, hxs, Bool.true_and]
          rw [this]; rfl
    constructor
    · rintro ⟨j, hj, h⟩; exact ⟨j, hj, by rw [← per j (List.mem_range.1 hj)]; exact h⟩
    · rintro ⟨j, hj, h⟩; exact ⟨j, hj, by rw [per j (List.mem_range.1 hj)]; exact h⟩
  exact congrArg (fun x => x || (List.range P.tabs.length).any fun t => tabOK P.toX Ts t env.toList) hany


/-! ### The weighted leaf -/

theorem tops_ge (T : AT) (lo hi k : Nat) (h1 : lo ≤ k) (h2 : k < hi) :
    T.outs.getD k 0 ≤ (List.range' lo (hi - lo)).foldl (fun t k => max t (T.outs.getD k 0)) 0 :=
  le_foldl_max (fun k => T.outs.getD k 0) (List.range' lo (hi - lo)) 0 k
    (List.mem_range'.2 ⟨k - lo, by omega, by omega⟩)

theorem wSlackP_eq [ExtTbl] {n : Nat} {T : AT} {a : GAtom} (hT : TapeOK n T a.e) (h2 : 2 ≤ a.ord → TapeOK2 n T a.e) (o : Bool)
    (env : Array Interval64) (hs : env.size = n) :
    wSlackP o a T env = wSlackOK o a env.toList := by
  have hne := hT.ne_le
  unfold wSlackP wSlackOK
  cases o
  · have h0 := hT.conds0 env hs (condTop T 0 T.ne) (Nat.le_refl _)
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_or, Bool.and_true]
    rw [h0]
  · cases hb : Nat.ble 2 a.ord
    · simp [hb]
    have h2' := h2 (Nat.le_of_ble_eq_true hb)
    have h0 := hT.conds0 env hs (condTop T 0 T.conds.size) (condTop_mono T (Nat.le_refl 0) hne)
    have h1 := h2'.conds1 env hs (condTop T 0 T.conds.size) (condTop_mono T (Nat.zero_le _) (Nat.le_refl _))
    simp only [↓reduceIte, Bool.not_true, Bool.false_or, Array.length_toList, hs]
    rw [h0, h1]
    simp only [Bool.and_assoc]


theorem zip_map_self_map {α β γ : Type} (ws : List α) (f : α → β) (g : α × β → γ) :
    (ws.zip (ws.map f)).map g = ws.map (fun p => g (p, f p)) := by
  induction ws with
  | nil => rfl
  | cons x l ih => simp [ih]

theorem wFinEnvP_eq [ExtTbl] {n : Nat} (o : Bool) (ws : List (GAtom × Rat × AT))
    (hws : ∀ p ∈ ws, TapeOK n p.2.2 p.1.e) (h2 : o = true → ∀ p ∈ ws, TapeOK2 n p.2.2 p.1.e)
    (env : Array Interval64) (hs : env.size = n) :
    wFinEnvP o ws env = wFinEnv o (ws.map fun p => (p.1, p.2.1)) env.toList := by
  have hPtSz : (List.map (fun m => (⟨toFlC m, toFlC m⟩ : Interval64)) (List.map centreBits env.toList)).toArray.size = n := by
    simp [hs]
  unfold wFinEnvP wFinEnv
  cases o
  · simp only [Array.length_toList, hs, Bool.false_eq_true, ↓reduceIte]
    congr 1

    · -- V
      congr 2
      · rw [zip_map_self_map]
        simp only [List.map_map]
        apply List.map_congr_left
        intro p hp
        have h := (hws p hp).val _ hPtSz _ (Nat.le_refl _)
        simpa only [List.toList_toArray, List.map_map, Function.comp_def] using h
      · simp [List.map_map]
    · congr 1
      · -- G
        apply List.map_congr_left
        intro k hk
        have hk' := List.mem_range.1 hk
        congr 1
        rw [zip_map_self_map]
        simp only [List.map_map]
        apply List.map_congr_left
        intro p hp
        have h := (hws p hp).grad env hs k hk' _ (tops_ge _ 1 (1+n) (1+k) (by omega) (by omega))
        simpa only [List.toList_toArray, List.map_map, Function.comp_def] using h
        simp [List.map_map, Function.comp_def]

  · simp only [Array.length_toList, hs, eq_self, ↓reduceIte]
    congr 1

    · -- V
      congr 2
      · rw [zip_map_self_map]
        simp only [List.map_map]
        apply List.map_congr_left
        intro p hp
        have h := (hws p hp).val _ hPtSz _ (by exact tops_ge _ 0 (n+1) 0 (Nat.le_refl _) (by omega))
        simpa only [List.toList_toArray, List.map_map, Function.comp_def] using h
      · simp [List.map_map]
    · congr 1
      · -- G
        apply List.map_congr_left
        intro k hk
        have hk' := List.mem_range.1 hk
        congr 1
        rw [zip_map_self_map]
        simp only [List.map_map]
        apply List.map_congr_left
        intro p hp
        have h := (hws p hp).grad _ hPtSz k hk' _ (tops_ge _ 0 (n+1) (1+k) (by omega) (by omega))
        simpa only [List.toList_toArray, List.map_map, Function.comp_def] using h
        simp [List.map_map, Function.comp_def]
      · -- H
        congr 2
        apply List.map_congr_left
        intro t ht
        have ht' := List.mem_range.1 ht
        congr 1
        rw [zip_map_self_map]
        simp only [List.map_map]
        apply List.map_congr_left
        intro p hp
        have h := (h2 rfl p hp).hess env hs t ht' _ (tops_ge _ (1+n) (1+n+n*n) (1+n+t) (by omega) (by omega))
        simpa only [List.map_map, Function.comp_def] using h
        simp [List.map_map, Function.comp_def]



theorem wCoreP_eq [ExtTbl] {n : Nat} (o : Bool) (ws : List (GAtom × Rat × AT))
    (hws : ∀ p ∈ ws, TapeOK n p.2.2 p.1.e) (h2 : ∀ p ∈ ws, 2 ≤ p.1.ord → TapeOK2 n p.2.2 p.1.e)
    (env : Array Interval64) (hs : env.size = n) :
    wCoreP o ws env = wCore o (ws.map fun p => (p.1, p.2.1)) env.toList := by
  have h1 : ws.all (fun p => wSlackP o p.1 p.2.2 env)
      = (ws.map fun p => (p.1, p.2.1)).all (fun p => wSlackOK o p.1 env.toList) := by
    rw [List.all_map]
    apply Bool.eq_iff_iff.2
    simp only [List.all_eq_true, Function.comp]
    constructor
    · intro h p hp; rw [← wSlackP_eq (hws p hp) (h2 p hp) o env hs]; exact h p hp
    · intro h p hp; rw [wSlackP_eq (hws p hp) (h2 p hp) o env hs]; exact h p hp
  unfold wCoreP wCore
  rw [h1]
  cases hall : (ws.map fun p => (p.1, p.2.1)).all (fun p => wSlackOK o p.1 env.toList)
  · simp
  · have hall' : ws.all (fun p => wSlackP o p.1 p.2.2 env) = true := by rw [h1]; exact hall
    have hord : o = true → ∀ p ∈ ws, 2 ≤ p.1.ord := by
      intro ho p hp
      have := List.all_eq_true.1 hall' p hp
      unfold wSlackP at this
      simp only [Bool.and_eq_true] at this
      have hb := this.1.1.1
      subst ho
      exact Nat.le_of_ble_eq_true hb
    rw [wFinEnvP_eq o ws hws (fun ho p hp => h2 p hp (hord ho p hp)) env hs]
    simp only [Array.length_toList]

theorem guardP_eq [ExtTbl] {n : Nat} {T : AT} {a : GAtom} (hT : TapeOK n T a.e) (h2 : 2 ≤ a.ord → TapeOK2 n T a.e)
    (env : Array Interval64) (hs : env.size = n) : guardP a T env = guardOK a env.toList := by
  unfold guardP guardOK
  rw [compOKP_eq hT h2 0 env hs, compOKP_eq hT h2 1 env hs, compOKP_eq hT h2 2 env hs]

theorem map_getD_range {α : Type} [Inhabited α] (L : List α) :
    (List.range L.length).map (fun i => L.getD i default) = L := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem eraseIdx_range {α : Type} [Inhabited α] (L : List α) (s : Nat) :
    L.eraseIdx s = ((List.range L.length).filter (· != s)).map (fun i => L.getD i default) := by
  induction L generalizing s with
  | nil => simp
  | cons x L ih =>
    cases s with
    | zero =>
      rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
      simp only [List.eraseIdx_cons_zero]
      simp [Function.comp_def, List.map_map]
      rw [List.filter_eq_self.2 (fun _ _ => rfl)]
      simpa [List.getD_eq_getElem?_getD] using (map_getD_range L).symm
    | succ s =>
      rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
      simp only [List.eraseIdx_cons_succ]
      simp [Function.comp_def, List.map_map, ih]


theorem termPart_data {P : WProb} {t : WTerm} {a : GAtom} {gs : List GAtom} {w : Rat}
    (h : termPart P t = some (a, gs, w)) :
    ∃ xa, P.xas[t.j]? = some xa ∧ xa.comps[t.s]? = some a ∧ gs = xa.comps.eraseIdx t.s := by
  unfold termPart at h
  by_cases hm : t.m = 0
  · simp [hm] at h
  · simp only [hm, ↓reduceIte] at h
    cases hx : P.xas[t.j]? with
    | none => simp [hx] at h
    | some xa =>
      cases hc : xa.comps[t.s]? with
      | none => simp [hx, hc] at h
      | some a' =>
        simp only [hx, hc, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, -⟩ := h
        exact ⟨xa, rfl, hc, rfl⟩

theorem tapeAt [ExtTbl] {P : WProb} {C : Ctx} (hG : CtxGood P C) {j : Nat} {xa : XAtom}
    (hj : P.xas[j]? = some xa) {c : Nat} {a : GAtom} (hc : xa.comps[c]? = some a) :
    TapeFull P.d (C.ats.getD (C.firstIdx.getD j 0 + c) default) a := by
  have hjl : j < P.xas.length := (List.getElem?_eq_some_iff.1 hj).1
  have hclt : c < xa.comps.length := (List.getElem?_eq_some_iff.1 hc).1
  rw [hG.fi j hjl]
  exact hG.tp _ _ (by rw [cAtoms_comp P j xa hj c hclt]; exact hc)

theorem termGuards_eq [ExtTbl] {P : WProb} {C : Ctx} (hG : CtxGood P C) (env : Array Interval64)
    (hs : env.size = P.d) {t : WTerm} {a : GAtom} {gs : List GAtom} {w : Rat}
    (h : termPart P t = some (a, gs, w)) :
    (gs.zip (((List.range (match P.xas[t.j]? with | some xa => xa.comps.length | none => 0)).filter (· != t.s)).map
        (C.firstIdx.getD t.j 0 + ·))).all (fun (g, ix) => guardP g (C.ats.getD ix default) env)
      = gs.all (fun g => guardOK g env.toList) := by
  obtain ⟨xa, hx, ha, rfl⟩ := termPart_data h
  simp only [hx]
  rw [eraseIdx_range xa.comps t.s, List.zip_map', List.all_map, List.all_map]
  apply Bool.eq_iff_iff.2
  simp only [List.all_eq_true, Function.comp, List.mem_filter, List.mem_range]
  constructor
  · intro h' i hi
    have := h' i hi
    have hta := tapeAt hG hx (c := i) (a := xa.comps.getD i default)
      (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi.1])
    rw [guardP_eq hta.1 hta.2 env hs] at this
    exact this
  · intro h' i hi
    have hta := tapeAt hG hx (c := i) (a := xa.comps.getD i default)
      (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi.1])
    rw [guardP_eq hta.1 hta.2 env hs]
    exact h' i hi

theorem termParts_cons {P : WProb} {t : WTerm} {ts : List WTerm} {ps : List (GAtom × List GAtom × Rat)}
    (h : termParts P (t :: ts) = some ps) :
    ∃ q r, termPart P t = some q ∧ termParts P ts = some r ∧ ps = q :: r := by
  simp only [termParts] at h
  cases h1 : termPart P t <;> cases h2 : termParts P ts <;> simp [h1, h2] at h
  exact ⟨_, _, rfl, rfl, h.symm⟩


theorem wleafP_eq [ExtTbl] {P : WProb} {C : Ctx} (hG : CtxGood P C) (o : Bool) (ts : List WTerm)
    (env : Array Interval64) (hs : env.size = P.d) :
    wleafP P C o ts env = wleafOK P o ts env.toList := by
  have L : ∀ (ts : List WTerm) (ps : List (GAtom × List GAtom × Rat)), termParts P ts = some ps →
      (ps.zip (ts.map fun t => ((List.range (match P.xas[t.j]? with | some xa => xa.comps.length | none => 0)).filter
          (· != t.s)).map (C.firstIdx.getD t.j 0 + ·))).all
        (fun (q, gi) => (q.2.1.zip gi).all fun (g, ix) => guardP g (C.ats.getD ix default) env)
        = ps.all (fun q => q.2.1.all fun g => guardOK g env.toList)
      ∧ (∀ p ∈ (ps.zip (ts.map fun t => C.firstIdx.getD t.j 0 + t.s)).map
            (fun (q, ix) => (q.1, q.2.2, C.ats.getD ix default)), TapeFull P.d p.2.2 p.1)
      ∧ ((ps.zip (ts.map fun t => C.firstIdx.getD t.j 0 + t.s)).map
            (fun (q, ix) => (q.1, q.2.2, C.ats.getD ix default))).map (fun p => (p.1, p.2.1))
          = ps.map (fun q => (q.1, q.2.2)) := by
    intro ts
    induction ts with
    | nil =>
      intro ps h
      simp only [termParts, Option.some.injEq] at h
      subst h
      simp
    | cons t ts ih =>
      intro ps h
      obtain ⟨q, r, hq, hr, rfl⟩ := termParts_cons h
      obtain ⟨i1, i2, i3⟩ := ih r hr
      obtain ⟨a, gs, w⟩ := q
      obtain ⟨xa, hx, ha, rfl⟩ := termPart_data hq
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.map_cons, List.zip_cons_cons, List.all_cons]
        rw [i1]
        have := termGuards_eq hG env hs hq
        simp only [] at this ⊢
        rw [this]
      · intro p hp
        simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact tapeAt hG hx ha
        · exact i2 p hp
      · simp only [List.map_cons, List.zip_cons_cons]
        rw [i3]
  unfold wleafP wleafOK
  cases hp : termParts P ts with
  | none => rfl
  | some ps =>
    obtain ⟨l1, l2, l3⟩ := L ts ps hp
    have e2 := wCoreP_eq o _ (fun p hp => (l2 p hp).1) (fun p hp => (l2 p hp).2) env hs
    rw [l3] at e2
    simp only [] at l1 e2 ⊢
    congr 1
    congr 1


/-! ### LeafFaith from the tape facts -/

theorem leafFaith_of_good [ExtTbl] {P : WProb} {Ts : List XTab} {C : Ctx} (hG : CtxGood P C) :
    LeafFaith P Ts C := by
  have slotT : ∀ j a, C.sl[j]? = some a → TapeFull P.d (C.ats.getD j default) a := by
    intro j a hja
    have hxs : P.toX.as[j]? = some a := by
      rw [← hG.sl]; simpa [Array.getElem?_toList] using hja
    have hj : j < P.xas.length := by
      have := (List.getElem?_eq_some_iff.1 hxs).1
      simpa [WProb.toX] using this
    apply hG.tp j a
    rw [cAtoms_eq, List.getElem?_append_left (by simpa using hj)]
    simpa [WProb.toX] using hxs
  exact
    { sl := hG.sl
      enc := fun j a k env hs hja => by rw [encP_eq (slotT j a hja).1 k env hs]
      q2 := fun j a env hs hja => q2P_eq (slotT j a hja).1 a rfl (slotT j a hja).2 env hs
      mono := fun j a inc i env hs hja => monoP_eq (slotT j a hja).1 a rfl inc i env hs
      conj := fun j k env hs => conjP_eq hG j k env hs
      auto := fun env hs => autoP_eq hG env hs
      wl := fun o ts env hs => wleafP_eq hG o ts env hs }

theorem mkCtxF_good [ExtTbl] (P : WProb) (cs : Array ByteArray) (ks : Array FloatArray) (os ds : Array ByteArray)
    (mt : ByteArray)
    (htp : ∀ idx a, P.cAtoms[idx]? = some a → TapeFull P.d ((mkCtxF P cs ks os ds mt).ats.getD idx default) a) :
    CtxGood P (mkCtxF P cs ks os ds mt) :=
  ⟨mkCtxF_fi P cs ks os ds mt, mkCtxF_sl P cs ks os ds mt, htp⟩


/-! ### The remaining obligation, and the theorem that uses it -/

theorem ctxOf_good [ExtTbl] {P : WProb} {Ts : List XTab} (D : WData P Ts) {C : Ctx} (hc : ctxOf D = some C)
    (htp : ∀ idx a, P.cAtoms[idx]? = some a → TapeFull P.d (C.ats.getD idx default) a) : CtxGood P C := by
  unfold ctxOf at hc
  split at hc
  · split at hc
    · cases hc
      exact mkCtxF_good P _ _ _ _ _ htp
    · cases hc
  · cases hc

/-- **The builder obligation** for the data `D`: every (slot or component) atom's tape, as decoded from the C
data, has the facts `TapeFull`. This is the correctness of `WD.tapeQD`/`WD.tapeTD` (RealFPGridX/WTape.lean)
and the serialisation; it is the one thing not proved. -/
def BuilderOK [ExtTbl] {P : WProb} {Ts : List XTab} (D : WData P Ts) : Prop :=
  ∀ C, ctxOf D = some C → ∀ idx a, P.cAtoms[idx]? = some a → TapeFull P.d (C.ats.getD idx default) a

theorem leafFaith_of_builder [ExtTbl] {P : WProb} {Ts : List XTab} {D : WData P Ts} (hB : BuilderOK D) :
    ∀ C, ctxOf D = some C → LeafFaith P Ts C :=
  fun C hc => leafFaith_of_good (ctxOf_good D hc (hB C hc))

end RealFP.Grid.WPure
