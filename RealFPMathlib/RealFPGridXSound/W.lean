import RealFPGridXSound.X
import RealFPGridX.W
import Mathlib.Data.List.GetD

/-! # Soundness of the extended format-5 checker (wip-wleaf, docs/wleaf.md)

* `XAtom.Holds`: every component holds; `WHolds P Ts xs`: some plain (single or conjunctive) atom
  holds, or a tab atom, or a family (as `XHolds`); `wholds_ofX`: for a format-5 problem
  `WHolds (WProb.ofX P) ↔ XHolds P`.
* `conjOK_sound`: a conjunctive leaf proves its atom.
* `wCore_sound`: the combined enclosure gives `Σ_m w_m (e_m(x) − r_m) ≤ 0` on the box, `r_m` the value
  of the goal pattern `cb_m` (so `r_m ≤ c_m` for `le`, `≥` for `ge`) (first-order
  coordinatewise mean-value expansion `first_expand` for `o = 0`, `touch_expand_gen` for `o = 1`).
* `wleafOK_sound`: an accepted weighted leaf proves the atom of one of its terms (the guards hold,
  so if no slack held every term `w_m (e_m − c_m)` would be positive).
* `checkW_sound`, `proveWSpec`, `proveW` (the C checker `checkGridWT`). -/

open Interval64 Interval64.Spec Interval64.KF RealFP.Grid Finset

namespace RealFP.Grid

set_option linter.concreteInstances false

/-- A plain atom holds: every component holds. -/
def XAtom.Holds (xa : XAtom) (xs : List ℝ) : Prop := ∀ a ∈ xa.comps, a.Holds xs

/-- What an extended format-5 certificate proves at a point. -/
def WHolds (P : WProb) (Ts : List XTab) (xs : List ℝ) : Prop :=
  (∃ xa ∈ P.xas, xa.Holds xs) ∨ (∃ ta ∈ P.tabs, ∃ T, Ts[ta.tab]? = some T ∧ TabAtomHolds ta T xs) ∨
    ∃ F ∈ P.fams, FamHolds F xs

theorem anyHolds_iff (xs : List ℝ) : ∀ as : List GAtom, AnyHolds as xs ↔ ∃ a ∈ as, a.Holds xs
  | [] => by simp [AnyHolds]
  | [a] => by simp [AnyHolds]
  | a :: b :: t => by
    rw [show AnyHolds (a :: b :: t) xs = (a.Holds xs ∨ AnyHolds (b :: t) xs) from rfl,
      anyHolds_iff xs (b :: t)]
    simp

/-- **Compatibility**: for a format-5 problem the statement is that of format 5. -/
theorem wholds_ofX (P : XProb) (Ts : List XTab) (xs : List ℝ) :
    WHolds (WProb.ofX P) Ts xs ↔ XHolds P Ts xs := by
  unfold WHolds XHolds
  rw [anyHolds_iff]
  have : (∃ xa ∈ (WProb.ofX P).xas, xa.Holds xs) ↔ ∃ a ∈ P.as, a.Holds xs := by
    simp [WProb.ofX, XAtom.Holds, XAtom.comps]
  rw [this]; rfl

/-! ### Leaves on single atoms -/

theorem compOK_sound {a : GAtom} {k : Nat} {env : List KI} {xs : List ℝ} (hw : ∀ X ∈ env, WF X)
    (hxs : List.Forall₂ (fun x X => x ∈ (toI X).toSet) xs env)
    (h : compOK a k (env.map toIC) = true) : a.Holds xs := by
  have one : ∀ t, checkV [a] none t (env.map toIC) = true → a.Holds xs := by
    intro t ht
    obtain ⟨j, b, hj, -, hh⟩ := checkV_sound [a] t none env xs hw hxs ht
    cases j with
    | zero => simp at hj; subst hj; exact hh
    | succ j => simp at hj
  unfold compOK at h
  split_ifs at h
  · exact one _ h
  · simp only [Bool.and_eq_true] at h; exact one _ h.2
  · exact one _ h

theorem guardOK_sound {a : GAtom} {env : List KI} {xs : List ℝ} (hw : ∀ X ∈ env, WF X)
    (hxs : List.Forall₂ (fun x X => x ∈ (toI X).toSet) xs env)
    (h : guardOK a (env.map toIC) = true) : a.Holds xs := by
  simp only [guardOK, Bool.or_eq_true] at h
  rcases h with (h | h) | h <;> exact compOK_sound hw hxs h

/-- **The conjunctive leaf**: every component passes, so the conjunctive atom holds. -/
theorem conjOK_sound {P : WProb} {j k : Nat} {env : List KI} {xs : List ℝ} (hw : ∀ X ∈ env, WF X)
    (hxs : List.Forall₂ (fun x X => x ∈ (toI X).toSet) xs env)
    (h : conjOK P j k (env.map toIC) = true) : ∃ xa, P.xas[j]? = some xa ∧ xa.Holds xs := by
  unfold conjOK at h
  split at h
  · rename_i cs hj
    exact ⟨.conj cs, hj, fun a ha => compOK_sound hw hxs (List.all_eq_true.1 h a ha)⟩
  · simp at h

/-- A format-4 leaf on the slot list: a single atom (a conjunctive slot never holds). -/
theorem slot_holds {P : WProb} {j : Nat} {a : GAtom} {xs : List ℝ}
    (hj : P.toX.as[j]? = some a) (h : a.Holds xs) : ∃ xa ∈ P.xas, xa.Holds xs := by
  simp only [WProb.toX, List.getElem?_map] at hj
  cases hx : P.xas[j]? with
  | none => simp [hx] at hj
  | some xa =>
    simp only [hx, Option.map_some, Option.some.injEq] at hj
    refine ⟨xa, List.mem_of_getElem? hx, ?_⟩
    cases xa with
    | one b =>
      simp only [XAtom.slot] at hj; subst hj
      intro c hc; simp [XAtom.comps] at hc; subst hc; exact h
    | conj cs =>
      simp only [XAtom.slot] at hj; subst hj
      exfalso
      simp [GAtom.Holds, GAtom.P, slotDummy, IExpr.denote] at h
      norm_num at h

/-! ### The weighted leaf: real expansions -/

/-- First-order expansion on a box: coordinatewise mean values `g_k ∈ ∂_k e(X)`. -/
theorem first_expand {e : IExpr} {env : List KI} (hw : ∀ X ∈ env, WF X) {xs ps : List ℝ}
    (hxs : List.Forall₂ (fun x X => x ∈ (toI X).toSet) xs env)
    (hps : List.Forall₂ (fun x X => x ∈ (toI X).toSet) ps env) (hd : domOK env e = true) :
    ∃ g : ℕ → ℝ, (∀ k < env.length, g k ∈ (toI (evalK env (e.deriv k))).toSet) ∧
      e.denote xs - e.denote ps = ∑ k ∈ range env.length, g k * (xs.getD k 0 - ps.getD k 0) := by
  set n := env.length with hn
  have hM := mixL_mem hxs hps
  have hlenM : ∀ k, (mixL n k xs ps).length = n := fun k => mixL_length _ _ _ _
  have step : ∀ k, ∃ b : ℝ, k < n → b ∈ (toI (evalK env (e.deriv k))).toSet ∧
      e.denote (mixL n (k + 1) xs ps) - e.denote (mixL n k xs ps) =
        b * (xs.getD k 0 - ps.getD k 0) := by
    intro k
    by_cases hk : k < n
    · obtain ⟨d, hd', hmv⟩ := mvt_uIcc
          (S := fun d => d ∈ (toI (evalK env (e.deriv k))).toSet)
          (φ := fun s => e.denote ((mixL n k xs ps).set k s))
          (a := ps.getD k 0) (b := xs.getD k 0) (fun t ht => by
            have htX := seg_mem (getD_mem_toI hps k) (getD_mem_toI hxs k) ht
            exact ⟨_, (memK hw (forall2_setx (hM k) k htX) _).1,
              hasDerivAt_box hw (hM k) (by rw [hlenM]; exact hk) hd htX⟩)
      refine ⟨d, fun _ => ⟨hd', ?_⟩⟩
      rw [mixL_set_succ, mixL_set_self hk] at hmv
      exact hmv
    · exact ⟨0, fun h => absurd h hk⟩
  choose g hg using step
  refine ⟨g, fun k hk => (hg k hk).1, ?_⟩
  have hx : xs.length = n := hxs.length_eq
  have hp : ps.length = n := hps.length_eq
  have tele := (Finset.sum_range_sub (fun k => e.denote (mixL n k xs ps)) n).symm
  rw [mixL_full hx, mixL_zero hp] at tele
  rw [tele]
  exact sum_congr rfl fun k hk => (hg k (mem_range.1 hk)).2

/-- The weighted sum of the per-term expansions. -/
theorem wsum_expand {β : Type} (L : List β) (n : ℕ) (c : ℝ) (u : ℕ → ℝ) (w A B : β → ℝ)
    (g : β → ℕ → ℝ) (S : β → ℕ → ℕ → ℝ)
    (h : ∀ p ∈ L, w p * (A p - B p) = ∑ k ∈ range n, w p * g p k * u k +
      c * (1 / 2) * ∑ k ∈ range n, ∑ l ∈ range n, w p * S p k l * u k * u l) :
    (L.map fun p => w p * A p).sum - (L.map fun p => w p * B p).sum =
      ∑ k ∈ range n, (L.map fun p => w p * g p k).sum * u k +
        c * (1 / 2) * ∑ k ∈ range n, ∑ l ∈ range n, (L.map fun p => w p * S p k l).sum * u k * u l := by
  induction L with
  | nil => simp
  | cons q L ih =>
    have hq := h q (by simp)
    have ih' := ih fun p hp => h p (by simp [hp])
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
    linear_combination hq + ih'

theorem wSumE_denote (ws : List (GAtom × Rat)) (f : GAtom × Rat → ℝ) :
    (wSumE (ws.map (·.2))).denote (ws.map f) = (ws.map fun p => (p.2 : ℝ) * f p).sum := by
  unfold wSumE
  rw [sumQ_denote, List.map_map]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have hi : i < ws.length := by simpa using h1
  simp [IExpr.denote, List.getD_eq_getElem?_getD, hi]

theorem wValE_denote (ws : List (GAtom × Rat)) (f g : GAtom × Rat → ℝ) :
    (wValE ws).denote (ws.map f ++ ws.map g) = (ws.map fun p => (p.2 : ℝ) * (f p - g p)).sum := by
  unfold wValE
  rw [sumQ_denote, List.map_map]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have hi : i < ws.length := by simpa using h1
  have e1 : (ws.map f ++ ws.map g).getD i 0 = f ws[i] := by
    rw [List.getD_append _ _ _ _ (by simpa using hi)]
    simp [List.getD_eq_getElem?_getD, hi]
  have e2 : (ws.map f ++ ws.map g).getD (ws.length + i) 0 = g ws[i] := by
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp [List.getD_eq_getElem?_getD, hi]
  simp only [List.getElem_map, List.getElem_range, Function.comp_apply, IExpr.denote, e1, e2]
  simp [List.getD_eq_getElem?_getD, hi]

theorem getD_five {a : ℝ} {G X Q H : List ℝ} {n : ℕ} (hG : G.length = n) (hX : X.length = n)
    (hQ : Q.length = n) (k : ℕ) :
    (a :: (G ++ (X ++ (Q ++ H)))).getD 0 0 = a ∧
    (k < n → (a :: (G ++ (X ++ (Q ++ H)))).getD (1 + k) 0 = G.getD k 0) ∧
    (k < n → (a :: (G ++ (X ++ (Q ++ H)))).getD (1 + n + k) 0 = X.getD k 0) ∧
    (k < n → (a :: (G ++ (X ++ (Q ++ H)))).getD (1 + 2 * n + k) 0 = Q.getD k 0) ∧
    (a :: (G ++ (X ++ (Q ++ H)))).getD (1 + 3 * n + k) 0 = H.getD k 0 := by
  subst hG
  refine ⟨rfl, fun hk => ?_, fun hk => ?_, fun hk => ?_, ?_⟩
  · rw [Nat.add_comm, List.getD_cons_succ, List.getD_append _ _ _ _ hk]
  · rw [show 1 + G.length + k = (G.length + k) + 1 by omega, List.getD_cons_succ,
      List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
      List.getD_append _ _ _ _ (by omega)]
  · rw [show 1 + 2 * G.length + k = (G.length + (X.length + k)) + 1 by omega, List.getD_cons_succ,
      List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
      List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
      List.getD_append _ _ _ _ (by omega)]
  · rw [show 1 + 3 * G.length + k = (G.length + (X.length + (Q.length + k))) + 1 by omega,
      List.getD_cons_succ, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
      List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
      List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]

/-- The centre point of the box (as in `q2F_sound`). -/
theorem centre_pts {env : List KI} (hw : ∀ X ∈ env, WF X)
    (hcen : ∀ k < env.length,
      cenOKF (env.map toIC) (.rat 0) k (((env.map toIC).map centreBits).getD k 0) = true) :
    ∃ (ps : List ℝ) (PK : List KI), List.Forall₂ (fun x X => x ∈ (toI X).toSet) ps env ∧
      List.Forall₂ (fun x X => x ∈ (toI X).toSet) ps PK ∧ (∀ X ∈ PK, WF X) ∧
      (((env.map toIC).map centreBits).map fun m => (⟨toFlC m, toFlC m⟩ : Interval64)) =
        PK.map toIC := by
  set n := env.length with hn
  set ms := (env.map toIC).map centreBits with hms
  have hmsl : ms.length = n := by simp [ms, n]
  have hpt : ∀ k, ∃ r : ℝ, k < n → (r ∈ (toI (⟨ms.getD k 0, ms.getD k 0⟩ : KI)).toSet ∧
      r ∈ (toI (env.getD k zeroK)).toSet ∧ WF (⟨ms.getD k 0, ms.getD k 0⟩ : KI)) := by
    intro k
    by_cases hk : k < n
    · obtain ⟨r, h1, h2, h3⟩ := cen_pt hw (cenOKF_sound hw (hcen k hk))
      exact ⟨r, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose r hr using hpt
  set ps : List ℝ := (List.range n).map r with hps_def
  set PK : List KI := ms.map fun m => (⟨m, m⟩ : KI) with hPK
  have hpsl : ps.length = n := by simp [ps]
  have hPKl : PK.length = n := by simp [PK, hmsl]
  have hps_get : ∀ i < n, ps.getD i 0 = r i := by
    intro i hi; simp [ps, List.getD_eq_getElem?_getD, hi]
  have hPK_get : ∀ i < n, PK.getD i zeroK = ⟨ms.getD i 0, ms.getD i 0⟩ := by
    intro i hi
    simp [PK, List.getD_eq_getElem?_getD, hi, hmsl]
  refine ⟨ps, PK, ?_, ?_, ?_, ?_⟩
  · exact forall2_of_getD (by rw [hpsl]) fun i hi => by rw [hps_get i hi]; exact (hr i hi).2.1
  · exact forall2_of_getD (by rw [hpsl, hPKl]) fun i hi => by
      rw [hPKl] at hi; rw [hps_get i hi, hPK_get i hi]; exact (hr i hi).1
  · intro X hX
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hX
    have hi' : i < n := by rw [← hPKl]; exact hi
    have := hPK_get i hi'
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this
    rw [this]; exact (hr i hi').2.2
  · simp [PK, List.map_map, Function.comp_def, toIC]

/-- **The combined enclosure of the weighted leaf**: `Σ_m w_m (e_m(x) − r_m) ≤ 0` on the box, where
`r_m` (the value of the goal pattern `cb`) satisfies the slack's goal predicate. -/
theorem wCore_sound {o : Bool} {ws : List (GAtom × Rat)} {env : List KI} {xs : List ℝ}
    (hw : ∀ X ∈ env, WF X) (hxs : List.Forall₂ (fun x X => x ∈ (toI X).toSet) xs env)
    (h : wCore o ws (env.map toIC) = true) :
    ∃ r : GAtom × Rat → ℝ, (∀ p ∈ ws, p.1.P (r p)) ∧
      (ws.map fun p => (p.2 : ℝ) * (p.1.e.denote xs - r p)).sum ≤ 0 := by
  simp only [wCore, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.length_map] at h
  obtain ⟨⟨hsl, hcen⟩, hgoal⟩ := h
  obtain ⟨ps, PK, hps, hpP, hPw, hP_eq⟩ := centre_pts hw hcen
  set n := env.length with hn
  have hxl : xs.length = n := hxs.length_eq
  have hpl : ps.length = n := hps.length_eq
  set u : ℕ → ℝ := fun k => xs.getD k 0 - ps.getD k 0 with hu
  set c : ℝ := if o then 1 else 0 with hc
  -- per-term expansions
  have hexp : ∀ p ∈ ws, ∃ (g : ℕ → ℝ) (S : ℕ → ℕ → ℝ),
      (∀ k < n, g k ∈ (toI (evalK (if o then PK else env) (p.1.e.deriv k))).toSet) ∧
      (o = true → ∀ k < n, ∀ j < n, S k j ∈ (toI (evalK env (hessQ p.1.e k j))).toSet) ∧
      (p.2 : ℝ) * (p.1.e.denote xs - p.1.e.denote ps) = ∑ k ∈ range n, (p.2 : ℝ) * g k * u k +
        c * (1 / 2) * ∑ k ∈ range n, ∑ l ∈ range n, (p.2 : ℝ) * S k l * u k * u l := by
    intro p hp
    have hs := hsl p hp
    simp only [wSlackOK, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      List.all_eq_true, List.mem_range, List.length_map] at hs
    obtain ⟨⟨⟨⟨-, hd0⟩, hd1⟩, -⟩, -⟩ := hs
    have hd0' : domOK env p.1.e = true := domConds_sound hw p.1.e (List.all_eq_true.2 hd0)
    cases o with
    | false =>
      obtain ⟨g, hg, he⟩ := first_expand hw hxs hps hd0'
      refine ⟨g, fun _ _ => 0, fun k hk => by simpa using hg k hk, fun h => by simp at h, ?_⟩
      rw [he, Finset.mul_sum]
      simp only [hc, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero]
      exact sum_congr rfl fun k _ => by ring
    | true =>
      have hd1' : ∀ k < env.length, domOK env (p.1.e.deriv k) = true := fun k hk =>
        domConds_sound hw _ (List.all_eq_true.2 (by
          rcases hd1 with h | h
          · simp at h
          · exact h k hk))
      obtain ⟨S, -, hSm, he⟩ := touch_expand_gen hw hxs hps hd0' hd1'
      refine ⟨fun k => (p.1.e.deriv k).denote ps, S, fun k _ => by simpa using (memK hPw hpP _).1,
        fun _ k hk j hj => hSm k hk j hj, ?_⟩
      have e1 : ∑ k ∈ range n, (p.2 : ℝ) * (p.1.e.deriv k).denote ps * u k =
          (p.2 : ℝ) * ∑ k ∈ range n, (p.1.e.deriv k).denote ps * (xs.getD k 0 - ps.getD k 0) := by
        rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ => by simp only [hu]; ring
      have e2 : ∑ k ∈ range n, ∑ l ∈ range n, (p.2 : ℝ) * S k l * u k * u l =
          (p.2 : ℝ) * ∑ k ∈ range n, ∑ l ∈ range n,
            (xs.getD k 0 - ps.getD k 0) * S k l * (xs.getD l 0 - ps.getD l 0) := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun _ _ => ?_
        rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ => by simp only [hu]; ring
      rw [e1, e2]
      simp only [hc, ↓reduceIte]
      linear_combination ((p.2 : ℝ) / 2) * he
  choose! g S hg hS hgS using hexp
  -- the goal points: a real `r ∈ [cb, cb]` with `a.P r`
  have hcb : ∀ p ∈ ws, ∃ r : ℝ, r ∈ (toI (⟨p.1.cb, p.1.cb⟩ : KI)).toSet ∧
      WF (⟨p.1.cb, p.1.cb⟩ : KI) ∧ p.1.P r := by
    intro p hp
    have hs := hsl p hp
    simp only [wSlackOK, Bool.and_eq_true] at hs
    obtain ⟨⟨-, hg⟩, hc⟩ := hs
    have hlt : p.1.cb < 2 ^ 64 := by
      unfold GAtom.cb; split
      · exact (ofRat_toI p.1.c).2.1
      · exact (ofRat_toI p.1.c).2.2
    have hW : WF (⟨p.1.cb, p.1.cb⟩ : KI) := ⟨hlt, hlt⟩
    have hw1 : ∀ X ∈ [(⟨p.1.cb, p.1.cb⟩ : KI)], WF X := by simpa using hW
    obtain ⟨r, hr, -, -⟩ := cen_pt hw1 (cenOKF_sound hw1 (e := .rat 0) (i := 0) (m := p.1.cb) hc)
    exact ⟨r, hr, hW, p.1.g_sound _ hW hg r hr⟩
  choose! rr hrr hrW hrP using hcb
  -- the value, gradient and Hessian stages
  have hYw : ∀ X ∈ (if o then PK else env), WF X := by
    cases o
    · exact hw
    · exact hPw
  set VK : List KI := ws.map (fun p => evalK PK p.1.e) ++ ws.map (fun p => (⟨p.1.cb, p.1.cb⟩ : KI))
    with hVK
  have hVKw : ∀ X ∈ VK, WF X := by
    intro X hX
    rcases List.mem_append.1 hX with hX | hX
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hX; exact (evalK_toI hPw _).2
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hX; exact hrW p hp
  set GK : ℕ → List KI := fun k => ws.map fun p => evalK (if o then PK else env) (p.1.e.deriv k)
    with hGK
  have hGKw : ∀ k, ∀ X ∈ GK k, WF X := by
    intro k X hX; obtain ⟨p, -, rfl⟩ := List.mem_map.1 hX; exact (evalK_toI hYw _).2
  set HK : ℕ → List KI := fun t => ws.map fun p => evalK env (hessQ p.1.e (t / n) (t % n))
    with hHK
  have hHKw : ∀ t, ∀ X ∈ HK t, WF X := by
    intro t X hX; obtain ⟨p, -, rfl⟩ := List.mem_map.1 hX; exact (evalK_toI hw _).2
  have hVf : evalFE (ws.map (fun p => evalFE (PK.map toIC) (compile p.1.e)) ++ ws.map (fun p => cbPt p.1))
      (compile (wValE ws)) = toIC (evalK VK (wValE ws)) := by
    have : ws.map (fun p => evalFE (PK.map toIC) (compile p.1.e)) ++ ws.map (fun p => cbPt p.1) =
        VK.map toIC := by
      simp only [hVK, List.map_append, List.map_map]
      congr 1
      exact List.map_congr_left fun p _ => evalFE_map hPw _
    rw [this]; exact evalFE_map hVKw _
  have hGf : ∀ k, evalFE (ws.map fun p => evalFE (if o = true then PK.map toIC else env.map toIC)
      (compile (p.1.e.deriv k))) (compile (wSumE (ws.map (·.2)))) =
      toIC (evalK (GK k) (wSumE (ws.map (·.2)))) := by
    intro k
    have : (ws.map fun p => evalFE (if o = true then PK.map toIC else env.map toIC)
        (compile (p.1.e.deriv k))) = (GK k).map toIC := by
      simp only [hGK, List.map_map]
      refine List.map_congr_left fun p _ => ?_
      cases o
      · exact evalFE_map hw _
      · exact evalFE_map hPw _
    rw [this]; exact evalFE_map (hGKw k) _
  have hHf : ∀ t, evalFE (ws.map fun p => evalFE (env.map toIC) (compile (hessQ p.1.e (t / n) (t % n))))
      (compile (wSumE (ws.map (·.2)))) = toIC (evalK (HK t) (wSumE (ws.map (·.2)))) := by
    intro t
    have : (ws.map fun p => evalFE (env.map toIC) (compile (hessQ p.1.e (t / n) (t % n)))) =
        (HK t).map toIC := by
      simp only [hHK, List.map_map]
      exact List.map_congr_left fun p _ => evalFE_map hw _
    rw [this]; exact evalFE_map (hHKw t) _
  -- real values
  set Vr : ℝ := (ws.map fun p => (p.2 : ℝ) * (p.1.e.denote ps - rr p)).sum with hVr
  set Gr : ℕ → ℝ := fun k => (ws.map fun p => (p.2 : ℝ) * g p k).sum with hGr
  set Hr : ℕ → ℝ := fun t => (ws.map fun p => (p.2 : ℝ) * S p (t / n) (t % n)).sum with hHr
  have hVm : Vr ∈ (toI (evalK VK (wValE ws))).toSet := by
    have := (memK hVKw (xs := ws.map (fun p => p.1.e.denote ps) ++ ws.map rr) (by
      rw [hVK]
      refine List.rel_append ?_ ?_
      · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
        exact fun p _ => (memK hPw hpP _).1
      · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
        exact fun p hp => hrr p hp) (wValE ws)).1
    rwa [wValE_denote] at this
  have hGm : ∀ k < n, Gr k ∈ (toI (evalK (GK k) (wSumE (ws.map (·.2))))).toSet := by
    intro k hk
    have := (memK (hGKw k) (xs := ws.map fun p => g p k) (by
      rw [hGK]; simp only
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      exact fun p hp => hg p hp k hk) (wSumE (ws.map (·.2)))).1
    rwa [wSumE_denote] at this
  have hHm : o = true → ∀ t < n * n, Hr t ∈ (toI (evalK (HK t) (wSumE (ws.map (·.2))))).toSet := by
    intro ho t ht
    have hn0 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0] at ht; simp at ht
      · exact h0
    have hid : t / n < n := (Nat.div_lt_iff_lt_mul hn0).2 ht
    have him : t % n < n := Nat.mod_lt _ hn0
    have := (memK (hHKw t) (xs := ws.map fun p => S p (t / n) (t % n)) (by
      rw [hHK]; simp only
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      exact fun p hp => hS p hp ho _ hid _ him) (wSumE (ws.map (·.2)))).1
    rwa [wSumE_denote] at this
  -- the final environment
  set Hb : List KI := if o then (List.range (n * n)).map fun t => evalK (HK t) (wSumE (ws.map (·.2)))
    else [] with hHb
  set Hv : List ℝ := if o then (List.range (n * n)).map Hr else [] with hHv
  set FK : List KI := evalK VK (wValE ws) ::
    ((List.range n).map (fun k => evalK (GK k) (wSumE (ws.map (·.2)))) ++ (env ++ (PK ++ Hb)))
    with hFK
  set vals : List ℝ := Vr :: ((List.range n).map Gr ++ (xs ++ (ps ++ Hv))) with hvals
  have hFw : ∀ X ∈ FK, WF X := by
    intro X hX
    simp only [hFK, hHb, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hX
    rcases hX with rfl | ⟨k, _, rfl⟩ | hX | hX | hX
    · exact (evalK_toI hVKw _).2
    · exact (evalK_toI (hGKw k) _).2
    · exact hw X hX
    · exact hPw X hX
    · cases o
      · simp at hX
      · simp only [↓reduceIte, List.mem_map, List.mem_range] at hX
        obtain ⟨t, -, rfl⟩ := hX
        exact (evalK_toI (hHKw t) _).2
  have hvm : List.Forall₂ (fun x X => x ∈ (toI X).toSet) vals FK := by
    refine .cons hVm (List.rel_append ?_ (List.rel_append hxs (List.rel_append hpP ?_)))
    · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_same.2 fun k hk => hGm k (List.mem_range.1 hk)
    · cases o
      · simp [hHv, hHb]
      · simp only [hHv, hHb, ↓reduceIte]
        rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        exact List.forall₂_same.2 fun t ht => hHm rfl t (List.mem_range.1 ht)
  have hFin : wFinEnv o ws (env.map toIC) = FK.map toIC := by
    simp only [wFinEnv, List.length_map]
    rw [hP_eq, ← hn]
    simp only [hVf, hGf, hFK, hHb, List.map_cons, List.map_append, List.map_map]
    cases o
    · simp only [Bool.false_eq_true, ↓reduceIte, List.map_nil]; rfl
    · simp only [↓reduceIte, hHf, List.map_map]; rfl
  rw [hFin, evalFE_map hFw] at hgoal
  have hYw' := (evalK_toI hFw (wFinE o n)).2
  rw [bitsOf_toI hYw'] at hgoal
  have hP0 := zeroAtom.g_sound _ hYw' (zeroAtom.g_canon _ _ hgoal) _ (memK hFw hvm (wFinE o n)).1
  simp only [zeroAtom, GAtom.P, ↓reduceIte, Rat.cast_zero] at hP0
  -- the real identity
  have hgl : ((List.range n).map Gr).length = n := by simp
  have hv := fun k => getD_five (a := Vr) (H := Hv) hgl hxl hpl k
  have hlin : (wLinE n).denote vals = ∑ k ∈ range n, Gr k * u k := by
    rw [wLinE, sumQ_denote, List.map_map, lsumR]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.1 hk
    simp only [Function.comp_apply, IExpr.denote, wDel]
    rw [(hv k).2.1 hk', (hv k).2.2.1 hk', (hv k).2.2.2.1 hk']
    simp [List.getD_eq_getElem?_getD, hk', hu]
  have hval : vals.getD 0 0 = Vr := (hv 0).1
  have hsum := wsum_expand ws n c u (fun p => (p.2 : ℝ)) (fun p => p.1.e.denote xs - rr p)
    (fun p => p.1.e.denote ps - rr p) g S (fun p hp => by
      simp only [sub_sub_sub_cancel_right]; exact hgS p hp)
  have hgoalR : (wFinE o n).denote vals =
      (ws.map fun p => (p.2 : ℝ) * (p.1.e.denote xs - rr p)).sum := by
    rw [sub_eq_iff_eq_add] at hsum
    rw [hsum]
    cases o with
    | false =>
      simp only [wFinE, Bool.false_eq_true, ↓reduceIte, IExpr.denote, hlin, hval, hc, zero_mul,
        add_zero]
      ring
    | true =>
      have hquad : (wQuadE n).denote vals =
          ∑ k ∈ range n, ∑ l ∈ range n, Hr (k * n + l) * u k * u l := by
        rw [wQuadE, sumQ_denote, List.map_map, lsumR]
        refine sum_congr rfl fun k hk => ?_
        have hk' := mem_range.1 hk
        simp only [Function.comp_apply]
        rw [sumQ_denote, List.map_map, lsumR]
        refine sum_congr rfl fun l hl => ?_
        have hl' := mem_range.1 hl
        have hkl : k * n + l < n * n := by nlinarith
        have hH : vals.getD (1 + 3 * n + k * n + l) 0 = Hr (k * n + l) := by
          rw [show 1 + 3 * n + k * n + l = 1 + 3 * n + (k * n + l) by omega, (hv _).2.2.2.2]
          simp [hHv, List.getD_eq_getElem?_getD, hkl]
        have hdk : vals.getD (1 + n + k) 0 - vals.getD (1 + 2 * n + k) 0 = u k := by
          rw [(hv k).2.2.1 hk', (hv k).2.2.2.1 hk']
        have hdl : vals.getD (1 + n + l) 0 - vals.getD (1 + 2 * n + l) 0 = u l := by
          rw [(hv l).2.2.1 hl', (hv l).2.2.2.1 hl']
        simp only [Function.comp_apply, wQuadT]
        split_ifs with hkl'
        · subst hkl'
          simp only [IExpr.denote, wDel, hH, hdk]
          ring
        · simp only [IExpr.denote, wDel, hH, hdk, hdl]
      have hHrw : ∀ k < n, ∀ l < n, Hr (k * n + l) = (ws.map fun p => (p.2 : ℝ) * S p k l).sum := by
        intro k hk l hl
        have hd : (k * n + l) / n = k := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < n), Nat.div_eq_of_lt hl,
            zero_add]
        have hm : (k * n + l) % n = l := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]
        simp only [hHr, hd, hm]
      simp only [wFinE, ↓reduceIte, IExpr.denote, hlin, hval, hquad, hc]
      have : ∑ k ∈ range n, ∑ l ∈ range n, Hr (k * n + l) * u k * u l =
          ∑ k ∈ range n, ∑ l ∈ range n, (ws.map fun p => (p.2 : ℝ) * S p k l).sum * u k * u l :=
        sum_congr rfl fun k hk => sum_congr rfl fun l hl => by
          rw [hHrw k (mem_range.1 hk) l (mem_range.1 hl)]
      rw [this]
      push_cast
      ring
  exact ⟨rr, hrP, by rw [← hgoalR]; exact hP0⟩

/-! ### The weighted leaf -/

theorem termParts_mem {P : WProb} : ∀ {ts : List WTerm} {ps : List (GAtom × List GAtom × Rat)},
    termParts P ts = some ps → ∀ q ∈ ps, ∃ t ∈ ts, termPart P t = some q
  | [], ps, h => by simp [termParts] at h; subst h; simp
  | t :: ts, ps, h => by
    simp only [termParts] at h
    split at h
    · rename_i q r hq hr
      simp only [Option.some.injEq] at h; subst h
      intro q' hq'
      rcases List.mem_cons.1 hq' with rfl | hq'
      · exact ⟨t, by simp, hq⟩
      · obtain ⟨t', ht', h'⟩ := termParts_mem hr q' hq'
        exact ⟨t', by simp [ht'], h'⟩
    · simp at h

theorem termPart_spec {P : WProb} {t : WTerm} {a : GAtom} {gs : List GAtom} {w : Rat}
    (h : termPart P t = some (a, gs, w)) :
    ∃ xa, P.xas[t.j]? = some xa ∧ xa.comps[t.s]? = some a ∧ gs = xa.comps.eraseIdx t.s ∧
      0 < t.w ∧ w = if a.upper then t.w else -t.w := by
  unfold termPart at h
  split_ifs at h with hm
  cases hx : P.xas[t.j]? with
  | none => simp [hx] at h
  | some xa =>
    simp only [hx] at h
    cases ha : xa.comps[t.s]? with
    | none => simp [ha] at h
    | some b =>
      simp only [ha, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨xa, rfl, ha, rfl, ?_, rfl⟩
      unfold WTerm.w
      have : (0 : ℚ) < t.m := by exact_mod_cast Nat.pos_of_ne_zero hm
      positivity

/-- **Soundness of the weighted-combination leaf**: an accepted leaf on a box proves, at every
point of the box, the plain atom of one of its terms. -/
theorem wleafOK_sound {P : WProb} {o : Bool} {ts : List WTerm} {env : List KI} {xs : List ℝ}
    (hw : ∀ X ∈ env, WF X) (hxs : List.Forall₂ (fun x X => x ∈ (toI X).toSet) xs env)
    (h : wleafOK P o ts (env.map toIC) = true) :
    ∃ t ∈ ts, ∃ xa, P.xas[t.j]? = some xa ∧ xa.Holds xs := by
  unfold wleafOK at h
  split at h
  · simp at h
  · rename_i ps hps
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true] at h
    obtain ⟨⟨hne, hgd⟩, hcore⟩ := h
    obtain ⟨rr, hrr, hle⟩ := wCore_sound hw hxs hcore
    by_contra hno
    push Not at hno
    have hpos : ∀ y ∈ ((ps.map fun q => (q.1, q.2.2)).map
        fun p => (p.2 : ℝ) * (p.1.e.denote xs - rr p)), 0 < y := by
      intro y hy
      simp only [List.map_map, List.mem_map, Function.comp_apply] at hy
      obtain ⟨⟨a, gs, w⟩, hq, rfl⟩ := hy
      obtain ⟨t, ht, htp⟩ := termParts_mem hps _ hq
      obtain ⟨xa, hxa, ha, rfl, hwp, rfl⟩ := termPart_spec htp
      have hg : ∀ g ∈ xa.comps.eraseIdx t.s, g.Holds xs := fun g hg =>
        guardOK_sound hw hxs (hgd _ hq g hg)
      have hna : ¬ a.Holds xs := by
        intro hah
        refine hno t ht xa hxa fun c hc => ?_
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hc
        by_cases his : i = t.s
        · subst his; rw [ha] at hi; cases hi; exact hah
        · exact hg c (List.mem_eraseIdx_iff_getElem?.2 ⟨i, his, hi⟩)
      have hwr : (0 : ℝ) < (t.w : ℝ) := by exact_mod_cast hwp
      have hrp := hrr (a, if a.upper then t.w else -t.w) (List.mem_map.2 ⟨_, hq, rfl⟩)
      simp only [GAtom.Holds, GAtom.P] at hna hrp
      cases hu : a.upper <;> simp only [hu, Bool.false_eq_true, ↓reduceIte, not_le] at hna hrp ⊢
      · push_cast; nlinarith
      · nlinarith
    have hne' : ((ps.map fun q => (q.1, q.2.2)).map
        fun p => (p.2 : ℝ) * (p.1.e.denote xs - rr p)) ≠ [] := by simpa using hne
    have := List.sum_pos _ hpos hne'
    linarith

/-! ### The checker -/

theorem checkW_split_map [ExtTbl] (P : WProb) (Ts : List XTab) (i m : Nat) (l r : WCert) (env : List KI) :
    checkW P Ts (.split i m l r) (env.map toIC) =
      (!isNaN m && Nat.blt m (2 ^ 64) &&
        checkW P Ts l ((env.set i ⟨(env.getD i zeroK).lo, m⟩).map toIC) &&
        checkW P Ts r ((env.set i ⟨m, (env.getD i zeroK).hi⟩).map toIC)) := by
  simp only [checkW, getD_map_toIC, List.map_set]
  rfl

/-- **Soundness of the extended format-5 checker.** -/
theorem checkW_sound (P : WProb) (Ts : List XTab)
    (hT : ∀ T ∈ Ts, T.hdr.ok = true ∧ TabCert T.qs T.hdr T.L) (hR : ∀ T ∈ Ts, RefCertO T) :
    ∀ (c : WCert) (env : List KI) (xs : List ℝ), (∀ X ∈ env, WF X) →
      List.Forall₂ (fun x X => x ∈ (toI X).toSet) xs env →
      checkW P Ts c (env.map toIC) = true → WHolds P Ts xs := by
  intro c
  induction c with
  | plain v =>
    intro env xs hw hxs h
    obtain ⟨j, a, hj, -, hh⟩ := checkV_sound P.toX.as v none env xs hw hxs h
    exact Or.inl (slot_holds hj hh)
  | split i m l r ihl ihr =>
    intro env xs hw hxs h
    rw [checkW_split_map] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨hn, hm⟩, hcl⟩, hcr⟩ := h
    have hm' : m < 2 ^ 64 := Nat.blt_eq ▸ hm
    have hwi := getD_wf hw i
    have hx := RealFP.getD_mem_toI hxs i
    generalize env.getD i zeroK = X at hx hwi hcl hcr
    rcases RealFP.split_mem (lo := X.lo) (hi := X.hi) hm' hn hx with h1 | h1
    · exact ihl (env.set i ⟨X.lo, m⟩) xs (set_wf hw i (Y := ⟨X.lo, m⟩) ⟨hwi.1, hm'⟩)
        (RealFP.forall2_set hxs i (Y := ⟨X.lo, m⟩) h1) hcl
    · exact ihr (env.set i ⟨m, X.hi⟩) xs (set_wf hw i (Y := ⟨m, X.hi⟩) ⟨hm', hwi.2⟩)
        (RealFP.forall2_set hxs i (Y := ⟨m, X.hi⟩) h1) hcr
  | tab t =>
    intro env xs hw hxs h
    exact Or.inr (Or.inl (tabOK_sound (P := P.toX) hT hw hxs h))
  | fine t =>
    intro env xs hw hxs h
    exact Or.inr (Or.inl (fineOK_sound (P := P.toX) hT hR hw hxs h))
  | fam f r =>
    intro env xs hw hxs h
    exact Or.inr (Or.inr (famOK_sound (P := P.toX) hw hxs h))
  | auto =>
    intro env xs hw hxs h
    simp only [checkW, autoOKW, Bool.or_eq_true, List.any_eq_true] at h
    rcases h with ⟨j, -, hj⟩ | ⟨t, -, ht⟩
    · split at hj
      · rename_i cs hcs
        exact Or.inl ⟨.conj cs, List.mem_of_getElem? hcs,
          fun a ha => compOK_sound hw hxs (List.all_eq_true.1 hj a ha)⟩
      · obtain ⟨j', a, hj', -, hh⟩ := checkV_sound P.toX.as (.leaf j .nat) none env xs hw hxs hj
        exact Or.inl (slot_holds hj' hh)
    · exact Or.inr (Or.inl (tabOK_sound (P := P.toX) hT hw hxs ht))
  | conj j k =>
    intro env xs hw hxs h
    obtain ⟨xa, hxa, hh⟩ := conjOK_sound hw hxs h
    exact Or.inl ⟨xa, List.mem_of_getElem? hxa, hh⟩
  | wl o ts =>
    intro env xs hw hxs h
    obtain ⟨t, -, xa, hxa, hh⟩ := wleafOK_sound hw hxs h
    exact Or.inl ⟨xa, List.mem_of_getElem? hxa, hh⟩
  | bad => intro env xs _ _ h; simp [checkW] at h

/-- **Extended format 5 on rational boxes**: an accepted `checkGridW` (the specification) and
certified tables give `WHolds` at every point of the box. -/
theorem proveWSpec (P : WProb) (Ts : List XTab) (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L)
    (hR : ∀ T ∈ Ts, RefCertO T) (bs : List (ℚ × ℚ)) (l0 : Nat) (hex : String)
    (h : checkGridW P Ts l0 hex ((boxes bs).map toIC) = true)
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : WHolds P Ts xs := by
  simp only [checkGridW, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hok, -⟩, -⟩, hc⟩ := h
  refine checkW_sound P Ts (fun T hTm => ⟨XTab.ok_hdr (hok T hTm), hT T hTm⟩) hR _ _ xs
    (boxes_wf bs) (RealFP.boxes_mem hxs) hc

/-- **Extended format 5 from the C checker** (`checkGridWT`, `native_decide`). -/
theorem proveW {P : WProb} {Ts : List XTab} (D : WData P Ts) (hT : ∀ T ∈ Ts, TabCert T.qs T.hdr T.L)
    (hR : ∀ T ∈ Ts, RefCertO T) (bs : List (ℚ × ℚ)) (l0 : Nat) (hex : String)
    (h : checkGridWT D l0 hex ((boxes bs).map toIC) = true)
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : WHolds P Ts xs :=
  proveWSpec P Ts hT hR bs l0 hex h xs hxs

end RealFP.Grid
