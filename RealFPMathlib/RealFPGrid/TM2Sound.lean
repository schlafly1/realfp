import RealFPMathlib.Touch
import RealFPGrid.TMSound
import RealFPGridNative.TM2

/-! # RealFP.Grid: soundness of second-order (format 3) certificates

`q2F_sound`: an accepted second-order leaf (`RealFPGridNative/TM2.lean`) proves the goal on its
box. The expansion `f(x) = f(p) + ∇f(p)·u + ½ uᵀSu` with `S` in the interval Hessian is
`RealFP.touch_expand_gen` (coordinate-by-coordinate Taylor / mean-value steps with Mathlib's
Cauchy mean value theorem); `gersh` bounds `uᵀSu` below by `Σₖ (Sₖₖ − Σ_{j≠k} |Sₖⱼ|) uₖ²`, and
`term_le` completes the square. `checkQ_sound` glues the leaves of a format-3 tree; entry points
`proveQ_le` / `proveQ_ge`. -/

open Interval64 Interval64.Spec Interval64.KF RealFP.IntervalTactic
open Interval64Proofs.FloatBits
open Finset

namespace RealFP.Grid

set_option linter.concreteInstances false

theorem sumQ_denote (xs : List ℝ) (l : List IExpr) :
    (sumQ l).denote xs = (l.map (IExpr.denote xs)).sum := by
  induction l with
  | nil => simp [sumQ, IExpr.denote]
  | cons a l ih => simp [sumQ, IExpr.denote, ih]

/-- Gershgorin-type lower bound of a symmetric quadratic form. -/
theorem gersh (n : ℕ) (S : ℕ → ℕ → ℝ) (hS : ∀ k j, S k j = S j k) (u : ℕ → ℝ) :
    ∑ k ∈ range n, (S k k - ∑ j ∈ range n, (if j = k then 0 else |S k j|)) * u k ^ 2 ≤
    ∑ k ∈ range n, ∑ j ∈ range n, u k * S k j * u j := by
  set R : ℕ → ℝ := fun k => ∑ j ∈ range n, (if j = k then 0 else |S k j|) with hR
  have h1 : ∀ k j, (if j = k then S k k * u k ^ 2 else -(|S k j| * (u k ^ 2 + u j ^ 2) / 2)) ≤
      u k * S k j * u j := by
    intro k j
    split_ifs with h
    · subst h; nlinarith
    · have ha := abs_nonneg (S k j)
      have h3 : |u k * u j| ≤ (u k ^ 2 + u j ^ 2) / 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (u k + u j), sq_nonneg (u k - u j)]
      have h4 : -(|S k j| * |u k * u j|) ≤ S k j * (u k * u j) := by
        have := neg_abs_le (S k j * (u k * u j)); rw [abs_mul] at this; linarith
      nlinarith [mul_le_mul_of_nonneg_left h3 ha]
  have hA : ∀ k ∈ range n, ∑ j ∈ range n,
      (if j = k then S k k * u k ^ 2 else -(|S k j| * (u k ^ 2 + u j ^ 2) / 2)) =
      (if k ∈ range n then S k k * u k ^ 2 else 0) - u k ^ 2 * R k / 2 -
        (∑ j ∈ range n, (if j = k then 0 else |S k j| * u j ^ 2)) / 2 := by
    intro k _
    have : ∀ j ∈ range n, (if j = k then S k k * u k ^ 2 else -(|S k j| * (u k ^ 2 + u j ^ 2) / 2)) =
        (if j = k then S k k * u k ^ 2 else 0) - u k ^ 2 * (if j = k then 0 else |S k j|) / 2 -
          (if j = k then 0 else |S k j| * u j ^ 2) / 2 := by
      intro j _; split_ifs <;> ring
    rw [sum_congr rfl this, sum_sub_distrib, sum_sub_distrib, sum_ite_eq', ← sum_div, ← sum_div,
      ← mul_sum]
  have hB : ∑ k ∈ range n, ∑ j ∈ range n, (if j = k then 0 else |S k j| * u j ^ 2) =
      ∑ k ∈ range n, u k ^ 2 * R k := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [hR, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    by_cases h : k = j
    · subst h; simp
    · simp [h, Ne.symm h, hS k j, mul_comm]
  calc ∑ k ∈ range n, (S k k - R k) * u k ^ 2
      = ∑ k ∈ range n, ∑ j ∈ range n,
          (if j = k then S k k * u k ^ 2 else -(|S k j| * (u k ^ 2 + u j ^ 2) / 2)) := by
        rw [sum_congr rfl hA, sum_sub_distrib, sum_sub_distrib]
        simp only [← sum_div]
        rw [hB]
        have : ∀ k ∈ range n, (if k ∈ range n then S k k * u k ^ 2 else 0) = S k k * u k ^ 2 :=
          fun k hk => by simp [hk]
        rw [sum_congr rfl this]
        have e2 : ∑ k ∈ range n, (S k k - R k) * u k ^ 2 =
            ∑ k ∈ range n, S k k * u k ^ 2 - ∑ k ∈ range n, u k ^ 2 * R k := by
          rw [← sum_sub_distrib]; exact sum_congr rfl fun k _ => by ring
        rw [e2]; ring
    _ ≤ _ := sum_le_sum fun k _ => sum_le_sum fun j _ => h1 k j

/-- Completing the square: `γu + ½au² ≥ −g²/(2a)` for `a > 0`, `γ² = g²`. -/
theorem term_le {g γ a u : ℝ} (hγ : γ ^ 2 = g ^ 2) (ha : 0 < a) :
    -(g ^ 2 / (2 * a)) ≤ γ * u + 1 / 2 * a * u ^ 2 := by
  rw [← hγ]
  have h0 : 0 ≤ (a * u + γ) ^ 2 / (2 * a) := div_nonneg (sq_nonneg _) (by linarith)
  have e : (a * u + γ) ^ 2 / (2 * a) = γ * u + 1 / 2 * a * u ^ 2 + γ ^ 2 / (2 * a) := by
    field_simp; ring
  linarith

/-- The centre of a checked centring step is a real point of the box. -/
theorem cen_pt {env : List KI} (hw : ∀ X ∈ env, WF X) {e : IExpr} {i m : Nat}
    (hc : cenOK env e i m = true) :
    ∃ r : ℝ, r ∈ (toI (⟨m, m⟩ : KI)).toSet ∧ r ∈ (toI (env.getD i zeroK)).toSet ∧
      WF (⟨m, m⟩ : KI) := by
  simp only [cenOK, Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, hfin⟩, hln⟩, hhn⟩, hlm⟩, hmh⟩ := hc
  have hwi := getD_wf hw i
  obtain ⟨r, hre, hrm, hwp⟩ := finK_point hfin
  have hmw : m < 2 ^ 64 := hwp.1
  refine ⟨r, hrm, ?_, hwp⟩
  have hl' : (toF (env.getD i zeroK).lo).isNaN = false := by rw [isNaN_toF hwi.1]; exact hln
  have hh' : (toF (env.getD i zeroK).hi).isNaN = false := by rw [isNaN_toF hwi.2]; exact hhn
  have hmn : (toF m).isNaN = false := (mem_toSet_iff_toE.1 hrm).1.1
  have h1 : toF (env.getD i zeroK).lo ≤ toF m := by
    have := le_toF hwi.1 hmw; rw [hlm] at this; exact of_decide_eq_true this
  have h2 : toF m ≤ toF (env.getD i zeroK).hi := by
    have := le_toF hmw hwi.2; rw [hmh] at this; exact of_decide_eq_true this
  rw [float_le_iff_toE hl' hmn, hre] at h1
  rw [float_le_iff_toE hmn hh', hre] at h2
  exact mem_toSet_of_toE hl' hh' h1 h2

theorem toI_eq_toIC (X : KI) : toI X = toIC X := rfl

/-- Real values matching the leaf environment `B` of `q2F`. -/
noncomputable def q2Vals (e : IExpr) (n : ℕ) (ps xs as : List ℝ) : List ℝ :=
  e.denote ps :: ((List.range n).map (fun k => (e.deriv k).denote ps) ++ (ps ++ (xs ++ as)))

theorem q2Vals_get (e : IExpr) {n : ℕ} {ps xs as : List ℝ} (hp : ps.length = n)
    (hx : xs.length = n) (k : ℕ) (hk : k < n) :
    (q2Vals e n ps xs as).getD 0 0 = e.denote ps ∧
    (q2Vals e n ps xs as).getD (1 + k) 0 = (e.deriv k).denote ps ∧
    (q2Vals e n ps xs as).getD (1 + n + k) 0 = ps.getD k 0 ∧
    (q2Vals e n ps xs as).getD (1 + 2 * n + k) 0 = xs.getD k 0 ∧
    (q2Vals e n ps xs as).getD (1 + 3 * n + k) 0 = as.getD k 0 := by
  simp only [q2Vals, List.getD_eq_getElem?_getD]
  set D := (List.range n).map (fun k => (e.deriv k).denote ps) with hD
  have hl : D.length = n := by simp [D]
  refine ⟨by simp, ?_, ?_, ?_, ?_⟩
  · rw [show 1 + k = k + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_left (by omega)]; simp [D, hk]
  · rw [show 1 + n + k = (n + k) + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_right (by omega), hl, List.getElem?_append_left (by omega)]
    congr 2; omega
  · rw [show 1 + 2 * n + k = (n + n + k) + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_right (by omega), hl, List.getElem?_append_right (by omega), hp,
      List.getElem?_append_left (by omega)]
    congr 2; omega
  · rw [show 1 + 3 * n + k = (n + n + n + k) + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_right (by omega), hl, List.getElem?_append_right (by omega), hp,
      List.getElem?_append_right (by omega), hx]
    congr 2; omega

/-- An accepted second-order leaf proves the goal on its box. -/
theorem q2F_sound (e : IExpr) (upper : Bool) (g : KI → Bool) (hg : CanonOK g) (P : ℝ → Prop)
    (hgP : ∀ F, WF F → g F = true → ∀ y ∈ (toI F).toSet, P y)
    (hP : ∀ y z, (if upper then z ≤ y else y ≤ z) → P y → P z)
    (env : List KI) (xs : List ℝ) (hw : ∀ X ∈ env, WF X)
    (hxs : List.Forall₂ (fun x X => x ∈ (toI X).toSet) xs env)
    (h : q2F e upper g (env.map toIC) = true) : P (e.denote xs) := by
  simp only [q2F, List.length_map, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨hd0, hcen⟩, hdom⟩, hgoal⟩ := h
  set n := env.length with hn
  set ms := (env.map toIC).map centreBits with hms
  have hmsl : ms.length = n := by simp [ms, n]
  have hxl : xs.length = n := hxs.length_eq
  -- the centre `p`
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
  have hps : List.Forall₂ (fun x X => x ∈ (toI X).toSet) ps env :=
    forall2_of_getD (by rw [hpsl]) fun i hi => by rw [hps_get i hi]; exact (hr i hi).2.1
  have hpP : List.Forall₂ (fun x X => x ∈ (toI X).toSet) ps PK :=
    forall2_of_getD (by rw [hpsl, hPKl]) fun i hi => by
      rw [hPKl] at hi; rw [hps_get i hi, hPK_get i hi]; exact (hr i hi).1
  have hPw : ∀ X ∈ PK, WF X := by
    intro X hX
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hX
    have hi' : i < n := by rw [← hPKl]; exact hi
    have := hPK_get i hi'
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this
    rw [this]; exact (hr i hi').2.2
  have hP_eq : (ms.map fun m => (⟨toFlC m, toFlC m⟩ : Interval64)) = PK.map toIC := by
    simp [PK, List.map_map, Function.comp_def, toIC]
  -- domains
  have hd0' : domOK env e = true := domConds_sound hw e (List.all_eq_true.2 hd0)
  have hd1' : ∀ k < env.length, domOK env (e.deriv k) = true :=
    fun k hk => domConds_sound hw (e.deriv k) (List.all_eq_true.2 (hdom k hk))
  obtain ⟨S, hS, hSm, hex⟩ := touch_expand_gen hw hxs hps hd0' hd1'
  -- Hessian values
  have hH : ∀ X ∈ hessK e n env, WF X := by
    intro X hX
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hX
    exact (evalK_toI hw _).2
  have hH_eq : hessF e n (env.map toIC) = (hessK e n env).map toIC := by
    simp only [hessF, hessK, List.map_map]
    refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp_apply]
    exact evalFE_map hw _
  set vH : List ℝ := (List.range (n * n)).map fun i => S (i / n) (i % n) with hvH
  have hvH_mem : List.Forall₂ (fun x X => x ∈ (toI X).toSet) vH (hessK e n env) := by
    apply forall2_of_getD (by simp [vH, hessK])
    intro i hi
    have hi' : i < n * n := by simpa [hessK] using hi
    have hn0 : 0 < n := by nlinarith
    have hid : i / n < n := (Nat.div_lt_iff_lt_mul hn0).2 hi'
    have him : i % n < n := Nat.mod_lt _ hn0
    simpa [vH, hessK, List.getD_eq_getElem?_getD, hi'] using hSm (i / n) hid (i % n) him
  have hvH_get : ∀ k < n, ∀ j < n, vH.getD (k * n + j) 0 = S k j := by
    intro k hk j hj
    have hi : k * n + j < n * n := by nlinarith
    have hd : (k * n + j) / n = k := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < n), Nat.div_eq_of_lt hj,
        zero_add]
    simp [vH, List.getD_eq_getElem?_getD, hi, hd, Nat.add_mod, Nat.mod_eq_of_lt hj]
  -- Gershgorin rows
  set a : ℕ → ℝ := fun k => (if upper then -S k k else S k k) -
    ∑ j ∈ range n, (if j = k then 0 else |S k j|) with ha_def
  set RK : List KI := (List.range n).map fun k => evalK (hessK e n env) (rowA n k upper) with hRK
  have hRKw : ∀ X ∈ RK, WF X := by
    intro X hX
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hX
    exact (evalK_toI hH _).2
  have hrow : ∀ k < n, (rowA n k upper).denote vH = a k := by
    intro k hk
    rw [rowA, IExpr.denote, sumQ_denote, List.map_map, lsumR]
    congr 1
    · have := hvH_get k hk k hk
      rw [List.getD_eq_getElem?_getD] at this
      cases upper <;> simp [IExpr.denote, this]
    · refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.1 hj
      by_cases hjk : j = k
      · simp [hjk, IExpr.denote]
      · have := hvH_get k hk j hj'
        rw [List.getD_eq_getElem?_getD] at this
        simp [hjk, IExpr.denote, this]
  set as : List ℝ := (List.range n).map a with has_def
  have has_get : ∀ k < n, as.getD k 0 = a k := by
    intro k hk; simp [as, List.getD_eq_getElem?_getD, hk]
  have has : List.Forall₂ (fun x X => x ∈ (toI X).toSet) as RK := by
    apply forall2_of_getD (by simp [as, RK])
    intro k hk
    have hk' : k < n := by simpa [RK] using hk
    have m := memK hH hvH_mem (rowA n k upper)
    rw [hrow k hk'] at m
    simpa [as, RK, List.getD_eq_getElem?_getD, hk'] using m.1
  have hR_eq : ((List.range n).map fun k =>
      evalFE ((hessK e n env).map toIC) (compile (rowA n k upper))) = RK.map toIC := by
    simp only [RK, List.map_map]
    refine List.map_congr_left fun k _ => ?_
    simp only [Function.comp_apply]
    exact evalFE_map hH _
  -- the leaf environment
  set BK : List KI := evalK PK e ::
    ((List.range n).map (fun k => evalK PK (e.deriv k)) ++ (PK ++ (env ++ RK))) with hBK
  have hBw : ∀ X ∈ BK, WF X := by
    intro X hX
    simp only [BK, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hX
    rcases hX with rfl | ⟨k, _, rfl⟩ | hX | hX | hX
    · exact (evalK_toI hPw e).2
    · exact (evalK_toI hPw _).2
    · exact hPw X hX
    · exact hw X hX
    · exact hRKw X hX
  have hB_eq : (evalFE (PK.map toIC) (compile e) ::
      ((List.range n).map (fun k => evalFE (PK.map toIC) (compile (e.deriv k))) ++
        (PK.map toIC ++ (env.map toIC ++ RK.map toIC)))) = BK.map toIC := by
    simp only [BK, List.map_cons, List.map_append, List.map_map, evalFE_map hPw]
    rfl
  set vals := q2Vals e n ps xs as with hvals_def
  have hvals : List.Forall₂ (fun x X => x ∈ (toI X).toSet) vals BK := by
    refine .cons (memK hPw hpP e).1 (List.rel_append ?_ (List.rel_append hpP
      (List.rel_append hxs has)))
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun k _ => (memK hPw hpP (e.deriv k)).1
  -- flags
  set fl := RK.map fun X => posK (bitsOf (toIC X)) with hfl
  have hfl_pos : ∀ k < n, fl.getD k false = true → 0 < a k := by
    intro k hk hf
    have hk' : k < RK.length := by simp [RK, hk]
    have hX : RK.getD k zeroK = evalK (hessK e n env) (rowA n k upper) := by
      simp [RK, List.getD_eq_getElem?_getD, hk]
    have hwX := hRKw _ (List.getElem_mem hk')
    simp only [fl, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk',
      Option.map_some, Option.getD_some] at hf
    rw [← toI_eq_toIC, bitsOf_toI hwX] at hf
    have hp := posK_canon hf
    have hmem := getD_mem_toI has k
    rw [has_get k hk] at hmem
    have hXe : RK[k] = RK.getD k zeroK := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
    rw [hXe] at hp hwX
    exact pos_of_posK hwX hp hmem
  -- the goal check
  rw [hP_eq, hH_eq, hR_eq, hB_eq, evalFE_map hBw, List.map_map] at hgoal
  have hfl_eq : List.map ((fun r => posK (bitsOf r)) ∘ toIC) RK = fl := rfl
  rw [hfl_eq] at hgoal
  have hYw := (evalK_toI hBw (bE n upper fl)).2
  rw [bitsOf_toI hYw] at hgoal
  have hgY := hg _ _ hgoal
  have hmY := memK hBw hvals (bE n upper fl)
  have hPY := hgP _ hmY.2 hgY _ hmY.1
  apply hP _ _ ?_ hPY
  -- the real inequality
  set u : ℕ → ℝ := fun k => xs.getD k 0 - ps.getD k 0 with hu
  set gk : ℕ → ℝ := fun k => (e.deriv k).denote ps with hgk
  have hterm : ∀ k < n, (termE n k upper (fl.getD k false)).denote vals ≤
      (if upper then -gk k else gk k) * u k + 1 / 2 * a k * u k ^ 2 := by
    intro k hk
    obtain ⟨-, h1, h2, h3, h4⟩ := q2Vals_get e (as := as) hpsl hxl k hk
    rw [has_get k hk] at h4
    rw [← hvals_def] at h1 h2 h3 h4
    rw [List.getD_eq_getElem?_getD] at h1 h2 h3 h4
    cases hf : fl.getD k false
    · simp only [termE, Bool.false_eq_true, ↓reduceIte]
      apply le_of_eq
      cases upper <;> simp only [IExpr.denote, Bool.false_eq_true, ↓reduceIte] <;>
        simp [u, gk, List.getD_eq_getElem?_getD, h1, h2, h3, h4]
    · have ha := hfl_pos k hk hf
      simp only [termE, ↓reduceIte]
      have := term_le (g := gk k) (γ := if upper then -gk k else gk k) (u := u k)
        (by cases upper <;> simp) ha
      simp only [IExpr.denote]
      have e2 : (((2 : ℚ) : ℝ)) = 2 := by norm_num
      rw [e2]
      calc _ = -(gk k ^ 2 / (2 * a k)) := by simp [gk, h1, h4]
        _ ≤ _ := this
  have hsum : (sumQ ((List.range n).map fun k => termE n k upper (fl.getD k false))).denote vals =
      ∑ k ∈ range n, (termE n k upper (fl.getD k false)).denote vals := by
    rw [sumQ_denote, List.map_map, lsumR]; rfl
  have hle := sum_le_sum fun k hk => hterm k (mem_range.1 hk)
  have hv0 : vals.getD 0 0 = e.denote ps := by
    simp [vals, q2Vals]
  set S' : ℕ → ℕ → ℝ := fun k j => if upper then -S k j else S k j with hS'
  have hS's : ∀ k j, S' k j = S' j k := by intro k j; simp [S', hS k j]
  have hG := gersh n S' hS's u
  have ha' : ∀ k, a k = S' k k - ∑ j ∈ range n, (if j = k then 0 else |S' k j|) := by
    intro k; cases upper <;> simp [a, S']
  simp only [← ha'] at hG
  cases upper
  · simp only [Bool.false_eq_true, ↓reduceIte] at hex hle hG ⊢
    simp only [bE, Bool.false_eq_true, ↓reduceIte, IExpr.denote, hsum]
    rw [show vals.getD 0 0 = e.denote ps from hv0]
    have e1 : ∑ k ∈ range n, (gk k * u k + 1 / 2 * a k * u k ^ 2) =
        ∑ k ∈ range n, gk k * u k + 1 / 2 * ∑ k ∈ range n, a k * u k ^ 2 := by
      rw [sum_add_distrib, mul_sum]; congr 1; exact sum_congr rfl fun k _ => by ring
    simp only [S', Bool.false_eq_true, ↓reduceIte] at hG
    have : ∑ k ∈ range n, (e.deriv k).denote ps * (xs.getD k 0 - ps.getD k 0) =
        ∑ k ∈ range n, gk k * u k := rfl
    linarith
  · simp only [↓reduceIte] at hex hle hG ⊢
    simp only [bE, ↓reduceIte, IExpr.denote, hsum]
    rw [show vals.getD 0 0 = e.denote ps from hv0]
    have e1 : ∑ k ∈ range n, (-gk k * u k + 1 / 2 * a k * u k ^ 2) =
        -∑ k ∈ range n, gk k * u k + 1 / 2 * ∑ k ∈ range n, a k * u k ^ 2 := by
      rw [sum_add_distrib, mul_sum, ← sum_neg_distrib]; congr 1
      · exact sum_congr rfl fun k _ => by ring
      · exact sum_congr rfl fun k _ => by ring
    have hneg : ∑ k ∈ range n, ∑ j ∈ range n, u k * S' k j * u j =
        -∑ k ∈ range n, ∑ j ∈ range n, u k * S k j * u j := by
      simp only [S', ↓reduceIte, mul_neg, neg_mul, sum_neg_distrib]
    have : ∑ k ∈ range n, (e.deriv k).denote ps * (xs.getD k 0 - ps.getD k 0) =
        ∑ k ∈ range n, gk k * u k := rfl
    linarith

/-- Soundness of the format-3 checker: every accepted tree proves `P` on its box. -/
theorem checkQ_sound (e : IExpr) (upper : Bool) (g : KI → Bool) (hg : CanonOK g) (P : ℝ → Prop)
    (hgP : ∀ F, WF F → g F = true → ∀ y ∈ (toI F).toSet, P y)
    (hP : ∀ y z, (if upper then z ≤ y else y ≤ z) → P y → P z) :
    ∀ (t : QCert) (env : List KI) (xs : List ℝ), (∀ X ∈ env, WF X) →
      List.Forall₂ (fun x X => x ∈ (toI X).toSet) xs env →
      checkQ e upper g t (env.map toIC) = true → P (e.denote xs) := by
  intro t
  induction t with
  | leaf k =>
    intro env xs hw hxs h
    obtain ⟨h1, h2⟩ := encF_eq e k env hw
    simp only [checkQ, h1, bitsOf_toI h2] at h
    have m := RealFP.encK_mem e (toEC e k env) env xs hw hxs
    exact hgP _ m.2 (hg _ _ h) _ m.1
  | q2 =>
    intro env xs hw hxs h
    exact q2F_sound e upper g hg P hgP hP env xs hw hxs h
  | split i m l r ihl ihr =>
    intro env xs hw hxs h
    rw [checkQ_split_map] at h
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

/-- `e ≤ c` on the boxes `bs` from one format-3 (second-order) certificate. -/
theorem proveQ_le (e : IExpr) (bs : List (ℚ × ℚ)) (c : ℚ) (d : Nat) (hex : String)
    (h : checkGridQ e true (KI.ofRat c).lo d 0 hex ((boxes bs).map toIC) = true)
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : e.denote xs ≤ (c : ℝ) := by
  rw [checkGridQ_eq] at h
  simp only [↓reduceIte] at h
  exact checkQ_sound e true _ (gLe_canon _) (fun y => y ≤ (c : ℝ)) (RealFP.gLe_sound c)
    (fun y z h hy => by simp only [↓reduceIte] at h; linarith) _ _ _ (boxes_wf bs)
    (RealFP.boxes_mem hxs) h

theorem proveQ_ge (e : IExpr) (bs : List (ℚ × ℚ)) (c : ℚ) (d : Nat) (hex : String)
    (h : checkGridQ e false (KI.ofRat c).hi d 0 hex ((boxes bs).map toIC) = true)
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : (c : ℝ) ≤ e.denote xs := by
  rw [checkGridQ_eq] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  exact checkQ_sound e false _ (gGe_canon _) (fun y => (c : ℝ) ≤ y) (RealFP.gGe_sound c)
    (fun y z h hy => by simp only [Bool.false_eq_true, ↓reduceIte] at h; linarith) _ _ _
    (boxes_wf bs) (RealFP.boxes_mem hxs) h


/-- Split format-3 certificate: `midsOK` (kernel) and every sub-check (`native_decide`). -/
theorem proveTopQ_le (e : IExpr) (bs : List (ℚ × ℚ)) (c : ℚ) (d : Nat) (t : Top)
    (hm : t.midsOK = true)
    (hj : AllP (fun j => Job.checkQ e true (KI.ofRat c).lo d j = true) (t.jobs (boxes bs)))
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : e.denote xs ≤ (c : ℝ) := by
  have h := Top.soundQP e true (KI.ofRat c).lo d t (boxes bs) hm hj
  simp only [↓reduceIte] at h
  exact checkQ_sound e true _ (gLe_canon _) (fun y => y ≤ (c : ℝ)) (RealFP.gLe_sound c)
    (fun y z h hy => by simp only [↓reduceIte] at h; linarith) _ _ _ (boxes_wf bs)
    (RealFP.boxes_mem hxs) h

theorem proveTopQ_ge (e : IExpr) (bs : List (ℚ × ℚ)) (c : ℚ) (d : Nat) (t : Top)
    (hm : t.midsOK = true)
    (hj : AllP (fun j => Job.checkQ e false (KI.ofRat c).hi d j = true) (t.jobs (boxes bs)))
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : (c : ℝ) ≤ e.denote xs := by
  have h := Top.soundQP e false (KI.ofRat c).hi d t (boxes bs) hm hj
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  exact checkQ_sound e false _ (gGe_canon _) (fun y => (c : ℝ) ≤ y) (RealFP.gGe_sound c)
    (fun y z h hy => by simp only [Bool.false_eq_true, ↓reduceIte] at h; linarith) _ _ _
    (boxes_wf bs) (RealFP.boxes_mem hxs) h

/-- Two-level split format-3 certificate (`grid/gen_lean.py` on a format-3 split certificate). -/
theorem proveTopQ2_le (e : IExpr) (bs : List (ℚ × ℚ)) (c : ℚ) (t : TopQ) (hm : t.midsOK = true)
    (hl : AllP (fun p => checkQ e true (gLe (KI.ofRat c).lo) p.1 (p.2.map toIC) = true)
      (t.leaves (boxes bs)))
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : e.denote xs ≤ (c : ℝ) :=
  checkQ_sound e true _ (gLe_canon _) (fun y => y ≤ (c : ℝ)) (RealFP.gLe_sound c)
    (fun y z h hy => by simp only [↓reduceIte] at h; linarith) _ _ _ (boxes_wf bs)
    (RealFP.boxes_mem hxs) (TopQ.sound e true _ t _ hm hl)

theorem proveTopQ2_ge (e : IExpr) (bs : List (ℚ × ℚ)) (c : ℚ) (t : TopQ) (hm : t.midsOK = true)
    (hl : AllP (fun p => checkQ e false (gGe (KI.ofRat c).hi) p.1 (p.2.map toIC) = true)
      (t.leaves (boxes bs)))
    (xs : List ℝ) (hxs : RealFP.InBoxes xs bs) : (c : ℝ) ≤ e.denote xs :=
  checkQ_sound e false _ (gGe_canon _) (fun y => (c : ℝ) ≤ y) (RealFP.gGe_sound c)
    (fun y z h hy => by simp only [Bool.false_eq_true, ↓reduceIte] at h; linarith) _ _ _
    (boxes_wf bs) (RealFP.boxes_mem hxs) (TopQ.sound e false _ t _ hm hl)

end RealFP.Grid
