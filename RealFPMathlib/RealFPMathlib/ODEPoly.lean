/-
Soundness over `ℝ` of the polynomial-field Lohner checker `Interval64.KF.lohCheckP`
(`Interval64/Kernel/ODEPoly.lean`): real semantics of the sparse polynomials, the Lie derivative
along a solution, Taylor of any order, the mean value theorem for polynomials on a box, and the
step / run / check theorems.
-/
import RealFPMathlib.ODELohner
import Interval64.Kernel.ODEPoly

open Interval64 Interval64.Spec Interval64.KF
open Interval64Proofs.FloatBits
open Set

noncomputable section

namespace RealFP

set_option linter.concreteInstances false

/-! ### Real semantics of sparse polynomials -/

/-- `∏ᵢ xsᵢ ^ mᵢ` (missing variables are `0`). -/
def evalM : Mono → List ℝ → ℝ
  | [], _ => 1
  | e :: m, xs => xs.headD 0 ^ e * evalM m xs.tail

/-- `Σ c·monomial`. -/
def evalP (P : Poly) (xs : List ℝ) : ℝ := (P.map fun t => (t.1 : ℝ) * evalM t.2 xs).sum

@[simp] theorem evalP_nil (xs : List ℝ) : evalP [] xs = 0 := rfl

@[simp] theorem evalP_cons (t : ℚ × Mono) (P : Poly) (xs : List ℝ) :
    evalP (t :: P) xs = (t.1 : ℝ) * evalM t.2 xs + evalP P xs := by
  simp [evalP]

theorem evalM_monoAdd : ∀ (a b : Mono) (xs : List ℝ),
    evalM (monoAdd a b) xs = evalM a xs * evalM b xs
  | [], b, xs => by simp [monoAdd, evalM]
  | x :: a, [], xs => by simp [monoAdd, evalM]
  | x :: a, y :: b, xs => by simp only [monoAdd, evalM, evalM_monoAdd a b]; ring

theorem evalP_pInsert (c : ℚ) (m : Mono) (xs : List ℝ) :
    ∀ P : Poly, evalP (pInsert c m P) xs = (c : ℝ) * evalM m xs + evalP P xs
  | [] => by simp [pInsert]
  | (d, m') :: P => by
    unfold pInsert
    split_ifs with h
    · subst h; simp; ring
    · simp [evalP_pInsert c m xs P]; ring

theorem evalP_foldl_insert (xs : List ℝ) : ∀ (Q acc : Poly),
    evalP (Q.foldl (fun acc t => pInsert t.1 t.2 acc) acc) xs = evalP acc xs + evalP Q xs
  | [], acc => by simp
  | t :: Q, acc => by
    simp only [List.foldl_cons]; rw [evalP_foldl_insert xs Q, evalP_pInsert]; simp; ring

theorem evalP_pAdd (P Q : Poly) (xs : List ℝ) : evalP (pAdd P Q) xs = evalP P xs + evalP Q xs :=
  evalP_foldl_insert xs Q P

theorem evalP_pScale (c : ℚ) (xs : List ℝ) : ∀ P : Poly, evalP (pScale c P) xs = c * evalP P xs
  | [] => by simp [pScale]
  | t :: P => by
    have ih := evalP_pScale c xs P
    simp only [pScale, List.map_cons, evalP_cons] at ih ⊢
    rw [ih]; push_cast; ring

theorem evalP_mulInner (xs : List ℝ) (s : ℚ × Mono) : ∀ (Q acc : Poly),
    evalP (Q.foldl (fun acc t => pInsert (s.1 * t.1) (monoAdd s.2 t.2) acc) acc) xs =
      evalP acc xs + s.1 * evalM s.2 xs * evalP Q xs
  | [], acc => by simp
  | t :: Q, acc => by
    simp only [List.foldl_cons]; rw [evalP_mulInner xs s Q, evalP_pInsert, evalM_monoAdd]
    simp; ring

theorem evalP_mulOuter (xs : List ℝ) (Q : Poly) : ∀ (P acc : Poly),
    evalP (P.foldl (fun acc s => Q.foldl
      (fun acc t => pInsert (s.1 * t.1) (monoAdd s.2 t.2) acc) acc) acc) xs =
      evalP acc xs + evalP P xs * evalP Q xs
  | [], acc => by simp
  | s :: P, acc => by
    simp only [List.foldl_cons]; rw [evalP_mulOuter xs Q P, evalP_mulInner]; simp; ring

theorem evalP_pMul (P Q : Poly) (xs : List ℝ) : evalP (pMul P Q) xs = evalP P xs * evalP Q xs := by
  unfold pMul; rw [evalP_mulOuter]; simp

theorem evalP_pClean (xs : List ℝ) : ∀ P : Poly, evalP (pClean P) xs = evalP P xs
  | [] => rfl
  | t :: P => by
    have ih := evalP_pClean xs P
    unfold pClean at ih ⊢
    by_cases h : t.1 = 0
    · rw [List.filter_cons_of_neg (by simp [h]), ih]; simp [h]
    · rw [List.filter_cons_of_pos (by simp [h]), evalP_cons, evalP_cons, ih]

theorem tail_getD (xs : List ℝ) (j : ℕ) : xs.tail.getD j 0 = xs.getD (j + 1) 0 := by
  cases xs <;> simp

theorem headD_eq (xs : List ℝ) : xs.headD 0 = xs.getD 0 0 := by
  cases xs <;> simp

theorem evalM_var : ∀ (i : ℕ) (xs : List ℝ), evalM (List.replicate i 0 ++ [1]) xs = xs.getD i 0
  | 0, xs => by simp only [List.replicate_zero, List.nil_append, evalM, pow_one, mul_one, headD_eq]
  | i + 1, xs => by
    simp only [List.replicate_succ, List.cons_append, evalM, pow_zero, one_mul, evalM_var i,
      tail_getD]

theorem evalP_pVar (i : ℕ) (xs : List ℝ) : evalP (pVar i) xs = xs.getD i 0 := by
  simp [pVar, evalM_var]

theorem evalP_pConst (c : ℚ) (xs : List ℝ) : evalP (pConst c) xs = c := by
  simp [pConst, evalM]

theorem evalP_pPow (P : Poly) (xs : List ℝ) : ∀ k, evalP (pPow P k) xs = evalP P xs ^ k
  | 0 => by simp [pPow, evalP_pConst]
  | k + 1 => by rw [pPow, evalP_pMul, evalP_pPow P xs k, pow_succ]


/-! ### Derivatives -/

theorem sum_range_ext {f : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b) (h : ∀ j, a ≤ j → f j = 0) :
    ∑ j ∈ Finset.range b, f j = ∑ j ∈ Finset.range a, f j := by
  refine (Finset.sum_subset (Finset.range_subset_range.2 hab) fun j hj hn => ?_).symm
  simp only [Finset.mem_range, not_lt] at hn
  exact h j hn

/-- Chain rule for a monomial. -/
theorem evalM_hasDeriv : ∀ (m : Mono) {v : ℝ → List ℝ} {w : ℕ → ℝ} {t : ℝ},
    (∀ j, HasDerivAt (fun s => (v s).getD j 0) (w j) t) →
    HasDerivAt (fun s => evalM m (v s))
      (∑ j ∈ Finset.range m.length,
        ((m.getD j 0 : ℕ) : ℝ) * evalM (m.modify j (· - 1)) (v t) * w j) t
  | [], v, w, t, _ => by simpa [evalM] using hasDerivAt_const t (1 : ℝ)
  | e :: m, v, w, t, hv => by
    have h0 : HasDerivAt (fun s => (v s).headD 0) (w 0) t := by
      simpa only [headD_eq] using hv 0
    have ht := evalM_hasDeriv m (v := fun s => (v s).tail) (w := fun j => w (j + 1)) (t := t)
      fun j => by simpa only [tail_getD] using hv (j + 1)
    have := (h0.pow e).mul ht
    simp only [evalM]
    convert this using 1
    rw [List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.modify_succ_cons,
      List.modify_zero_cons, evalM]
    rw [add_comm]
    simp only [Pi.pow_apply]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      ring

/-- `Σ_t c_t·∂ⱼ(mono_t)`. -/
def dsum (P : Poly) (j : ℕ) (xs : List ℝ) : ℝ :=
  (P.map fun t => (t.1 : ℝ) * ((t.2.getD j 0 : ℕ) : ℝ) * evalM (t.2.modify j (· - 1)) xs).sum

theorem evalP_derivFold (j : ℕ) (xs : List ℝ) : ∀ (P acc : Poly),
    evalP (P.foldl (fun acc t => pInsert (t.1 * (t.2.getD j 0 : ℚ)) (t.2.modify j (· - 1)) acc)
      acc) xs = evalP acc xs + dsum P j xs
  | [], acc => by simp [dsum]
  | t :: P, acc => by
    simp only [List.foldl_cons]; rw [evalP_derivFold j xs P, evalP_pInsert]
    simp [dsum]; ring

theorem evalP_pDeriv (P : Poly) (j : ℕ) (xs : List ℝ) : evalP (pDeriv P j) xs = dsum P j xs := by
  unfold pDeriv; rw [evalP_pClean, evalP_derivFold]; simp

/-- **Chain rule for a polynomial**, when the inner velocity `w` vanishes from index `M` on. -/
theorem evalP_hasDeriv (P : Poly) {v : ℝ → List ℝ} {w : ℕ → ℝ} {t : ℝ} (M : ℕ)
    (hv : ∀ j, HasDerivAt (fun s => (v s).getD j 0) (w j) t) (hw : ∀ j, M ≤ j → w j = 0) :
    HasDerivAt (fun s => evalP P (v s))
      (∑ j ∈ Finset.range M, evalP (pDeriv P j) (v t) * w j) t := by
  simp only [evalP_pDeriv]
  induction P with
  | nil => simpa [dsum] using hasDerivAt_const t (0 : ℝ)
  | cons s P ih =>
    have h1 := (evalM_hasDeriv s.2 hv).const_mul (s.1 : ℝ)
    have := h1.add ih
    simp only [evalP_cons]
    convert this using 1
    set K := max s.2.length M
    have e1 : ∀ (g : ℕ → ℝ), (∀ j, s.2.length ≤ j → g j = 0) →
        ∑ j ∈ Finset.range s.2.length, g j = ∑ j ∈ Finset.range K, g j :=
      fun g hg => (sum_range_ext (le_max_left _ _) hg).symm
    have e2 : ∀ (g : ℕ → ℝ), (∀ j, M ≤ j → g j = 0) →
        ∑ j ∈ Finset.range M, g j = ∑ j ∈ Finset.range K, g j :=
      fun g hg => (sum_range_ext (le_max_right _ _) hg).symm
    rw [e1 _ (fun j hj => by simp [List.getElem?_eq_none hj]),
      e2 _ (fun j hj => by simp [hw j hj]), e2 _ (fun j hj => by simp [hw j hj]),
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [dsum, List.map_cons, List.sum_cons]
    ring

variable [ExtTbl] [ExtSem]

/-- **`polyOf` is exact**: the polynomial has the value of the expression. -/
theorem polyOf_sound (xs : List ℝ) : ∀ (e : IExpr) (P : Poly), polyOf e = some P →
    evalP P xs = e.denote xs := by
  intro e
  induction e with
  | var i => intro P h; simp only [polyOf, Option.some.injEq] at h; subst h
             simp [evalP_pVar, IExpr.denote]
  | rat q => intro P h; simp only [polyOf, Option.some.injEq] at h; subst h
             simp [evalP_pConst, IExpr.denote]
  | add a b iha ihb =>
    intro P h; simp only [polyOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨A, hA, B, hB, rfl⟩ := h
    rw [evalP_pAdd, iha A hA, ihb B hB]; rfl
  | sub a b iha ihb =>
    intro P h; simp only [polyOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨A, hA, B, hB, rfl⟩ := h
    rw [evalP_pAdd, evalP_pScale, iha A hA, ihb B hB]; simp [IExpr.denote]; ring
  | mul a b iha ihb =>
    intro P h; simp only [polyOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨A, hA, B, hB, rfl⟩ := h
    rw [evalP_pClean, evalP_pMul, iha A hA, ihb B hB]; rfl
  | neg a iha =>
    intro P h; simp only [polyOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨A, hA, rfl⟩ := h
    rw [evalP_pScale, iha A hA]; simp [IExpr.denote]
  | pow a k iha =>
    intro P h; simp only [polyOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨A, hA, rfl⟩ := h
    rw [evalP_pClean, evalP_pPow, iha A hA]; rfl
  | _ => intro P h; simp [polyOf] at h

/-! ### The field as polynomials, and the Lie derivative -/

omit [ExtTbl] [ExtSem] in
theorem polyFs_cons (e : IExpr) (fs : List IExpr) :
    polyFs (e :: fs) = (do let P ← polyOf e; let Ps ← polyFs fs; pure (P :: Ps)) := by
  simp [polyFs, List.mapM_cons]

theorem polyFs_spec : ∀ (fs : List IExpr) (F : List Poly), polyFs fs = some F →
    F.length = fs.length ∧ ∀ (j : ℕ) (xs : List ℝ),
      evalP (F.getD j []) xs = (fs.getD j (.rat 0)).denote xs
  | [], F, h => by
    simp only [polyFs, List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h
    exact ⟨rfl, fun j xs => by simp [IExpr.denote]⟩
  | e :: fs, F, h => by
    rw [polyFs_cons] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨P, hP, Ps, hPs, rfl⟩ := h
    obtain ⟨hl, hv⟩ := polyFs_spec fs Ps hPs
    refine ⟨by simp [hl], fun j xs => ?_⟩
    cases j with
    | zero => simpa using polyOf_sound xs e P hP
    | succ j => simpa using hv j xs

omit [ExtTbl] [ExtSem] in
theorem evalP_lieFold (F : List Poly) (P : Poly) (u : List ℝ) : ∀ (N : ℕ) (A : Poly),
    evalP ((List.range N).foldl
      (fun acc j => pAdd acc (pMul (pDeriv P (j + 1)) (F.getD j []))) A) u =
      evalP A u + ∑ j ∈ Finset.range N, evalP (pDeriv P (j + 1)) u * evalP (F.getD j []) u
  | 0, A => by simp
  | N + 1, A => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, evalP_pAdd,
      evalP_lieFold F P u N A, evalP_pMul, Finset.sum_range_succ]
    ring

omit [ExtTbl] [ExtSem] in
theorem evalP_pLie (F : List Poly) (P : Poly) (u : List ℝ) :
    evalP (pLie F P) u = evalP (pDeriv P 0) u +
      ∑ j ∈ Finset.range F.length, evalP (pDeriv P (j + 1)) u * evalP (F.getD j []) u := by
  unfold pLie; rw [evalP_pClean, evalP_lieFold]

section along

variable {fs : List IExpr} {n : ℕ} {x : ℝ → Fin n → ℝ}

/-- Along a solution, `d/dt P(t, x(t)) = (L P)(t, x(t))`. -/
theorem poly_lie_along (hn : fs.length = n) {F : List Poly} (hF : polyFs fs = some F) {a b : ℝ}
    (hsol : ∀ t ∈ Icc a b, HasDerivAt x (odeField fs t (x t)) t) {t : ℝ} (ht : t ∈ Icc a b)
    (P : Poly) :
    HasDerivAt (fun s => evalP P (s :: List.ofFn (x s)))
      (evalP (pLie F P) (t :: List.ofFn (x t))) t := by
  obtain ⟨hFl, hFv⟩ := polyFs_spec fs F hF
  have := evalP_hasDeriv P (v := fun s => s :: List.ofFn (x s)) (n + 1)
    (vel_deriv hn hsol ht) fun j hj => by
      rw [List.getD_eq_default _ _ (by simp [hn]; omega)]; simp [IExpr.denote]
  convert this using 1
  rw [evalP_pLie, Finset.sum_range_succ', hFl, hn]
  simp only [List.getD_cons_zero, List.getD_cons_succ, IExpr.denote, Rat.cast_one, mul_one,
    hFv]
  ring

/-- Taylor–Lagrange of order `p` for coordinate `k` of a solution, with polynomial Lie
derivatives. -/
theorem poly_taylor (hn : fs.length = n) {F : List Poly} (hF : polyFs fs = some F) {a b : ℝ}
    (hab : a < b) (hsol : ∀ t ∈ Icc a b, HasDerivAt x (odeField fs t (x t)) t) {p : ℕ}
    (hp : 0 < p) (k : Fin n) :
    ∃ ξ ∈ Ioo a b, x b k = ∑ q ∈ Finset.range p, (b - a) ^ q / q.factorial *
        evalP (pIter F q (pVar (k + 1))) (a :: List.ofFn (x a)) +
      (b - a) ^ p / p.factorial * evalP (pIter F p (pVar (k + 1))) (ξ :: List.ofFn (x ξ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  have hgd : ∀ j ≤ m, ∀ t ∈ Icc a b,
      HasDerivAt (fun t => evalP (pIter F j (pVar (k + 1))) (t :: List.ofFn (x t)))
        (evalP (pIter F (j + 1) (pVar (k + 1))) (t :: List.ofFn (x t))) t :=
    fun j _ t ht => poly_lie_along hn hF hsol ht _
  obtain ⟨ξ, hξ, hT⟩ := taylor_exists hab m hgd
  refine ⟨ξ, hξ, ?_⟩
  rw [← hT]
  simp only [pIter, evalP_pVar]; exact (getD_ofFn_succ _ _ k).symm

end along

/-! ### Expressions with constants in the environment -/

omit [ExtTbl] [ExtSem] in
theorem drop_getD0 (xs : List ℝ) (i : ℕ) : (xs.drop i).getD 0 0 = xs.getD i 0 := by
  simp [List.getD_eq_getElem?_getD]

theorem monoEo_spec {off : ℕ} {xs ys : List ℝ} (hys : ∀ j, ys.getD (off + j) 0 = xs.getD j 0) :
    ∀ (m : Mono) (i : ℕ), (monoEo off i m = none → evalM m (xs.drop i) = 1) ∧
      (∀ g, monoEo off i m = some g → g.denote ys = evalM m (xs.drop i))
  | [], i => ⟨fun _ => rfl, fun g h => by simp [monoEo] at h⟩
  | e :: m, i => by
    obtain ⟨ih1, ih2⟩ := monoEo_spec hys m (i + 1)
    have hev : evalM (e :: m) (xs.drop i) = xs.getD i 0 ^ e * evalM m (xs.drop (i + 1)) := by
      simp only [evalM, headD_eq, drop_getD0, List.tail_drop]
    rw [hev]
    have hv : (IExpr.var (off + i)).denote ys = xs.getD i 0 := by simp only [IExpr.denote]; exact hys i
    by_cases he0 : e = 0
    · subst he0
      rcases hg : monoEo off (i + 1) m with _ | g'
      · refine ⟨fun _ => by simp [ih1 hg], fun g h => by simp [monoEo, hg] at h⟩
      · refine ⟨fun h => by simp [monoEo, hg] at h, fun g h => ?_⟩
        simp only [monoEo, hg, ite_true, Option.some.injEq] at h; subst h
        simp [ih2 g' hg]
    · have hf : (if e = 1 then IExpr.var (off + i) else .pow (.var (off + i)) e).denote ys =
          xs.getD i 0 ^ e := by
        split_ifs with he1
        · subst he1; simp [hv]
        · simp only [IExpr.denote]; rw [hys i]
      rcases hg : monoEo off (i + 1) m with _ | g'
      · refine ⟨fun h => by simp [monoEo, hg, he0] at h, fun g h => ?_⟩
        simp only [monoEo, hg, he0, ite_false, Option.some.injEq] at h; subst h
        rw [hf, ih1 hg, mul_one]
      · refine ⟨fun h => by simp [monoEo, hg, he0] at h, fun g h => ?_⟩
        simp only [monoEo, hg, he0, ite_false, Option.some.injEq] at h; subst h
        rw [IExpr.denote, hf, ih2 g' hg]

theorem toEo_term {off : ℕ} {xs ys : List ℝ} (hys : ∀ j, ys.getD (off + j) 0 = xs.getD j 0)
    (i : ℕ) (t : ℚ × Mono) (hi : ys.getD i 0 = t.1) :
    (toEo off i [t]).denote ys = t.1 * evalM t.2 xs := by
  obtain ⟨h1, h2⟩ := monoEo_spec hys t.2 0
  rcases hg : monoEo off 0 t.2 with _ | g
  · simp only [toEo, hg, IExpr.denote, hi]; rw [← List.drop_zero (l := xs), h1 hg, mul_one]
  · simp only [toEo, hg, IExpr.denote, hi]; rw [h2 g hg, List.drop_zero]

theorem toEo_spec {off : ℕ} {xs ys : List ℝ} (hys : ∀ j, ys.getD (off + j) 0 = xs.getD j 0) :
    ∀ (P : Poly) (i : ℕ), (∀ l < P.length, ys.getD (i + l) 0 = (P.getD l (0, [])).1) →
      (toEo off i P).denote ys = evalP P xs
  | [], i, _ => by simp [toEo, IExpr.denote]
  | [t], i, hc => by
    simp only [evalP_cons, evalP_nil, add_zero]
    exact toEo_term hys i t (by simpa using hc 0 (by simp))
  | t :: t2 :: P, i, hc => by
    rw [show toEo off i (t :: t2 :: P) = .add (toEo off i [t]) (toEo off (i + 1) (t2 :: P)) from rfl,
      IExpr.denote, toEo_term hys i t (by simpa using hc 0 (by simp)),
      toEo_spec hys (t2 :: P) (i + 1) fun l hl => by
        have := hc (l + 1) (by simp at hl ⊢; omega)
        rw [show i + (l + 1) = i + 1 + l by ring] at this
        simpa using this]
    simp only [evalP_cons]

/-- Real value of a `CE` produced by `toCE`. -/
theorem toCE_denote (P : Poly) (xs : List ℝ) :
    (toCE P).1.denote (P.map (fun t => ((t.1 : ℚ) : ℝ)) ++ xs) = evalP P xs := by
  unfold toCE
  refine toEo_spec (fun j => ?_) P 0 fun l hl => ?_
  · rw [List.getD_append_right _ _ _ _ (by simp)]; simp
  · rw [List.getD_append _ _ _ _ (by simpa using hl), zero_add]
    simp [List.getD_eq_getElem?_getD, hl]

omit [ExtTbl] [ExtSem] in
theorem forall2_qmap (P : Poly) :
    List.Forall₂ (fun x X => x ∈ (toI X).toSet) (P.map fun t => ((t.1 : ℚ) : ℝ))
      (P.map fun t => KI.ofRat t.1) := by
  induction P with
  | nil => exact List.Forall₂.nil
  | cons t P ih => exact List.Forall₂.cons (mem_ofRatK _) ih

/-- **Enclosure of a polynomial** by `ceval`. -/
theorem ce_mem {env : List KI} (hw : ∀ X ∈ env, WF X) {xs : List ℝ}
    (hx : List.Forall₂ (fun x X => x ∈ (toI X).toSet) xs env) (P : Poly) :
    evalP P xs ∈ (toI (ceval env (toCE P))).toSet ∧ WF (ceval env (toCE P)) := by
  have hw' : ∀ X ∈ (toCE P).2.2 ++ env, WF X := by
    intro X hX
    rcases List.mem_append.1 hX with hX | hX
    · simp only [toCE, List.mem_map] at hX
      obtain ⟨t, -, rfl⟩ := hX
      exact (ofRat_toI _).2
    · exact hw X hX
  have := memK hw' (List.rel_append (forall2_qmap P) hx) (toCE P).1
  rw [toCE_denote] at this
  simpa only [ceval, evalKO_eq] using this

/-! ### Mean value theorem for a polynomial on a box -/

omit [ExtTbl] [ExtSem] in
theorem poly_set_deriv (P : Poly) {zs : List ℝ} {k : ℕ} (hk : k < zs.length) (t : ℝ) :
    HasDerivAt (fun s => evalP P (zs.set k s)) (evalP (pDeriv P k) (zs.set k t)) t := by
  have := evalP_hasDeriv P (v := fun s => zs.set k s) (w := fun j => if j = k then 1 else 0)
    (t := t) (k + 1) (fun j => by
      by_cases hjk : j = k
      · subst hjk
        simp only [getD_set_same hk, ite_true]
        exact hasDerivAt_id' t
      · have : ∀ s, (zs.set k s).getD j 0 = zs.getD j 0 := fun s => by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_set, Ne.symm hjk, ite_false]
        simp only [this, hjk, ite_false]
        exact hasDerivAt_const t _)
    fun j hj => by simp only [show j ≠ k by omega, ite_false]
  convert this using 1
  simp [Finset.sum_ite_eq']

/-- **Mean value theorem on a box** for a polynomial, one coordinate at a time. -/
theorem poly_mvt_box {env : List KI} (hw : ∀ X ∈ env, WF X) (P : Poly)
    {xs ys : List ℝ} (hx : List.Forall₂ (fun x X => x ∈ (toI X).toSet) xs env)
    (hy : List.Forall₂ (fun x X => x ∈ (toI X).toSet) ys env) :
    ∃ d : ℕ → ℝ, (∀ i < env.length, d i ∈ (toI (ceval env (toCE (pDeriv P i)))).toSet) ∧
      evalP P ys - evalP P xs =
        ∑ i ∈ Finset.range env.length, d i * (ys.getD i 0 - xs.getD i 0) := by
  set L := env.length with hL
  have hxl : xs.length = L := forall2_length hx
  have hyl : ys.length = L := forall2_length hy
  have hmixl : ∀ k, (loh_mixL xs ys L k).length = L := fun k => by simp [loh_mixL]
  have hmixin : ∀ k, List.Forall₂ (fun x X => x ∈ (toI X).toSet) (loh_mixL xs ys L k) env := by
    intro k
    refine loh_forall2_of_getD (hmixl k) fun i hi => ?_
    rw [loh_mixL_getD, ite_eq_left hi]
    split_ifs
    · exact forall2_getD hy hi
    · exact forall2_getD hx hi
  have hmix0 : loh_mixL xs ys L 0 = xs :=
    list_ext_getD (by rw [hmixl, hxl]) fun i hi => by
      rw [hmixl] at hi; rw [loh_mixL_getD, ite_eq_left hi]; simp
  have hmixL : loh_mixL xs ys L L = ys :=
    list_ext_getD (by rw [hmixl, hyl]) fun i hi => by
      rw [hmixl] at hi; rw [loh_mixL_getD, ite_eq_left hi, ite_eq_left hi]
  have hstep : ∀ k < L, loh_mixL xs ys L (k + 1) = (loh_mixL xs ys L k).set k (ys.getD k 0) := by
    intro k hk
    refine list_ext_getD (by simp [hmixl]) fun i hi => ?_
    rw [hmixl] at hi
    rw [loh_mixL_getD, ite_eq_left hi]
    by_cases hik : i = k
    · subst hik; rw [getD_set_same (by rw [hmixl]; exact hk)]; simp
    · have hs : ((loh_mixL xs ys L k).set k (ys.getD k 0)).getD i 0 =
          (loh_mixL xs ys L k).getD i 0 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_set, Ne.symm hik, ite_false]
      rw [hs, loh_mixL_getD]
      by_cases h1 : i < k
      · simp [hi, h1, show i < k + 1 by omega]
      · simp [hi, h1, show ¬ i < k + 1 by omega]
  have key : ∀ k ≤ L, ∃ d : ℕ → ℝ,
      (∀ i < k, d i ∈ (toI (ceval env (toCE (pDeriv P i)))).toSet) ∧
      evalP P (loh_mixL xs ys L k) - evalP P xs =
        ∑ i ∈ Finset.range k, d i * (ys.getD i 0 - xs.getD i 0) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨fun _ => 0, fun i hi => absurd hi (Nat.not_lt_zero _), by simp [hmix0]⟩
    | succ k ih =>
      intro hk
      obtain ⟨d, hd1, hd2⟩ := ih (by omega)
      have hkL : k < L := by omega
      have hxk := forall2_getD hx hkL
      have hyk := forall2_getD hy hkL
      have hmk : (loh_mixL xs ys L k).getD k 0 = xs.getD k 0 := by
        rw [loh_mixL_getD, ite_eq_left hkL, ite_eq_right (lt_irrefl k)]
      have hlen : k < (loh_mixL xs ys L k).length := by rw [hmixl]; exact hkL
      obtain ⟨dk, hdk, hmv⟩ := mvt_uIcc (φ := fun s => evalP P ((loh_mixL xs ys L k).set k s))
        (S := fun d => d ∈ (toI (ceval env (toCE (pDeriv P k)))).toSet) (a := xs.getD k 0)
        (b := ys.getD k 0) fun t ht => by
          have htI := seg_mem hxk hyk ht
          exact ⟨_, (ce_mem hw (forall2_setx (hmixin k) k htI) _).1, poly_set_deriv P hlen t⟩
      have hset0 : (loh_mixL xs ys L k).set k (xs.getD k 0) = loh_mixL xs ys L k :=
        list_ext_getD (by simp) fun i _ => by
          by_cases hik : i = k
          · subst hik; rw [getD_set_same hlen, hmk]
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_set, Ne.symm hik, ite_false]
      rw [hset0, ← hstep k hkL] at hmv
      refine ⟨fun i => if i = k then dk else d i, fun i hi => ?_, ?_⟩
      · by_cases hik : i = k
        · subst hik; simpa using hdk
        · simp only [hik, ite_false]; exact hd1 i (by omega)
      · rw [Finset.sum_range_succ]; dsimp only; rw [ite_eq_left rfl]
        have : ∑ i ∈ Finset.range k, (if i = k then dk else d i) * (ys.getD i 0 - xs.getD i 0) =
            ∑ i ∈ Finset.range k, d i * (ys.getD i 0 - xs.getD i 0) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [ite_eq_right (by simp at hi; omega)]
        rw [this, ← hd2]; linarith
  obtain ⟨d, hd1, hd2⟩ := key L le_rfl
  exact ⟨d, hd1, by rw [← hd2, hmixL]⟩

/-- Mean value theorem for `P(t, ·)` between two points of a box `E`. -/
theorem poly_mvt_shift {n : ℕ} {E : List KI} (hEw : ∀ K ∈ E, WF K) (hEl : E.length = n) {T0 : KI}
    (hT0 : WF T0) (P : Poly) {t : ℝ} (ht : t ∈ (toI T0).toSet) {u v : Fin n → ℝ} (hu : InBox u E)
    (hv : InBox v E) :
    ∃ d : Fin n → ℝ, (∀ j : Fin n, d j ∈ (toI (ceval (T0 :: E) (toCE (pDeriv P (j + 1))))).toSet) ∧
      evalP P (t :: List.ofFn v) - evalP P (t :: List.ofFn u) = ∑ j : Fin n, d j * (v j - u j) := by
  have hw : ∀ K ∈ T0 :: E, WF K := by
    intro K hK
    rcases List.mem_cons.1 hK with rfl | hK
    · exact hT0
    · exact hEw K hK
  obtain ⟨D, hD1, hD2⟩ := poly_mvt_box hw P (List.Forall₂.cons ht (forall2_ofFn hEl hu))
    (List.Forall₂.cons ht (forall2_ofFn hEl hv))
  refine ⟨fun j => D (j + 1), fun j => hD1 _ (by simp [hEl]), ?_⟩
  rw [hD2]
  simp only [List.length_cons, hEl]
  rw [Finset.sum_range_succ', Finset.sum_range (fun i => D (i + 1) *
    ((t :: List.ofFn v).getD (i + 1) 0 - (t :: List.ofFn u).getD (i + 1) 0))]
  simp only [List.getD_cons_zero, sub_self, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [getD_ofFn_succ, getD_ofFn_succ]

/-! ### The step data -/

omit [ExtTbl] [ExtSem] in
theorem liePolys_getD {F : List Poly} {p k q : ℕ} (hk : k < F.length) (hq : q ≤ p) :
    ((liePolys F p).getD k []).getD q [] = pIter F q (pVar (k + 1)) := by
  simp [liePolys, List.getD_eq_getElem?_getD, hk, Nat.lt_succ_of_le hq]

omit [ExtTbl] [ExtSem] in
theorem evalP_phiFold (Ls : List (List Poly)) (h : ℚ) (k : ℕ) (xs : List ℝ) :
    ∀ (N : ℕ) (A : Poly), evalP ((List.range N).foldl (fun acc q =>
      pAdd acc (pScale (h ^ q / (factN q : ℚ)) ((Ls.getD k []).getD q []))) A) xs =
      evalP A xs + ∑ q ∈ Finset.range N,
        ((h ^ q / (factN q : ℚ) : ℚ) : ℝ) * evalP ((Ls.getD k []).getD q []) xs
  | 0, A => by simp
  | N + 1, A => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, evalP_pAdd,
      evalP_phiFold Ls h k xs N A, evalP_pScale, Finset.sum_range_succ]
    ring

omit [ExtTbl] [ExtSem] in
theorem evalP_phiL {F : List Poly} {p k : ℕ} {h : ℚ} (hk : k < F.length) (xs : List ℝ) :
    evalP (phiL (liePolys F p) p h k) xs =
      ∑ q ∈ Finset.range p, (h : ℝ) ^ q / q.factorial * evalP (pIter F q (pVar (k + 1))) xs := by
  unfold phiL; rw [evalP_pClean, evalP_phiFold]; simp only [evalP_nil, zero_add]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [liePolys_getD hk (by simp at hq; omega), loh_factN_eq]; push_cast; ring

omit [ExtTbl] [ExtSem] in
theorem evalP_remL {F : List Poly} {p k : ℕ} {h : ℚ} (hk : k < F.length) (xs : List ℝ) :
    evalP (remL (liePolys F p) p h k) xs =
      (h : ℝ) ^ p / p.factorial * evalP (pIter F p (pVar (k + 1))) xs := by
  unfold remL; rw [evalP_pScale, liePolys_getD hk le_rfl, loh_factN_eq]; push_cast; ring

omit [ExtTbl] [ExtSem] in
theorem lohDataPL_phi_getD {n : ℕ} {Ls : List (List Poly)} {p : ℕ} {h : ℚ} {k : ℕ} (hk : k < n) :
    (lohDataPL n Ls p h).phi.getD k ce0 = toCE (phiL Ls p h k) := by
  simp [lohDataPL, List.getD_eq_getElem?_getD, hk]

section pstep

variable {fs : List IExpr} {n : ℕ} {x : ℝ → Fin n → ℝ}

set_option maxHeartbeats 1000000 in
/-- **Step soundness** (polynomial fields). If the step check passes, every solution through `x(a) ∈ X` with
`x(a) = c + A·r`, `r ∈ R`, stays in `B` on `[a, b]`, ends in `X'` and satisfies
`x(b) = c' + A'·r'` with `r' ∈ R'`. -/
theorem lohStepP_sound (hn : fs.length = n) {F : List Poly} (hF : polyFs fs = some F) {p : ℕ} (hp : 0 < p) {a b h : ℚ}
    (hh : ((h : ℚ) : ℝ) = (b : ℝ) - a) {X R : List KI} {c : List ℚ} {A : List (List ℚ)}
    {s : LStep} (hck : lohStepOKP fs (lohDataPL n (liePolys F p) p h) a b X c A R s = true)
    (hsol : ∀ t ∈ Icc (a : ℝ) b, HasDerivAt x (odeField fs t (x t)) t)
    (hXw : ∀ K ∈ X, WF K) (hXl : X.length = n) (hRw : ∀ K ∈ R, WF K)
    (hx0 : InBox (x a) X) (haff : AffIn (x a) c A R) :
    (∀ t ∈ Icc (a : ℝ) b, InBox (x t) s.1) ∧ (∀ K ∈ s.2.1, WF K) ∧ s.2.1.length = n ∧
      InBox (x b) s.2.1 ∧ (∀ K ∈ s.2.2.1, WF K) ∧
      AffIn (x b) s.2.2.2.1 s.2.2.2.2.1 s.2.2.1 := by
  obtain ⟨B, X', R', c', A', Ai'⟩ := s
  simp only [lohStepOKP, picardOKO_eq, Bool.and_eq_true, decide_eq_true_eq] at hck
  obtain ⟨⟨⟨⟨⟨⟨habq, hcl⟩, hRl⟩, hP⟩, hRs⟩, hXs⟩, hid⟩ := hck
  have hFl : F.length = n := by rw [(polyFs_spec fs F hF).1, hn]
  set Ls := liePolys F p with hLs
  have hab : (a : ℝ) < b := by exact_mod_cast habq
  have hcl' : c.length = n := by rw [← hn]; exact Nat.eq_of_beq_eq_true hcl
  have hRl' : R.length = n := by rw [← hn]; exact Nat.eq_of_beq_eq_true hRl
  obtain ⟨hBw, hBl, hB⟩ := picard_sound hn hP hsol hx0
  obtain ⟨r, hrR, hxa⟩ := haff
  set D := lohDataPL n Ls p h with hD
  set T0 := KI.ofRat a with hT0
  set C := c.map KI.ofRat with hC
  set envT := KI.ofRatInterval a b :: B with henvT
  set XH := hullL X C with hXH
  set envM := T0 :: XH with henvM
  have hCl : C.length = n := by rw [hC, List.length_map, hcl']
  obtain ⟨hXHw, hXHl, hXH1, hXH2⟩ := hullL_spec hXw (cmap_wf c) hXl hCl
  set cR : Fin n → ℝ := fun i => (qget c i : ℝ) with hcR
  have hcin : InBox cR C := fun i => by
    have := forall2_cmap (n := n) hcl'
    have h2 := forall2_getD this (i := i) (by simp [hcl'])
    rwa [getD_ofFn' _ _ i.2] at h2
  have hT0w : WF T0 := (ofRat_toI _).2
  have hTw : ∀ K ∈ envT, WF K := by
    intro K hK
    rcases List.mem_cons.1 hK with rfl | hK
    · exact (ofRatInterval_toI _ _).2
    · exact hBw K hK
  have hMw : ∀ K ∈ envM, WF K := by
    intro K hK
    rcases List.mem_cons.1 hK with rfl | hK
    · exact hT0w
    · exact hXHw K hK
  -- Taylor for every coordinate
  have hT : ∀ k : Fin n, ∃ ξ ∈ Ioo (a : ℝ) b, x b k =
      evalP (phiL Ls p h k) ((a : ℝ) :: List.ofFn (x a)) +
        evalP (remL Ls p h k) (ξ :: List.ofFn (x ξ)) := by
    intro k
    obtain ⟨ξ, hξ, e⟩ := poly_taylor hn hF hab hsol hp k
    refine ⟨ξ, hξ, ?_⟩
    rw [e, evalP_phiL (by rw [hFl]; exact k.2), evalP_remL (by rw [hFl]; exact k.2), hh]
  choose ξ hξ hTk using hT
  -- mean value theorem for every coordinate
  have hM : ∀ k : Fin n, ∃ d : Fin n → ℝ,
      (∀ j : Fin n, d j ∈ (toI (ceval envM (toCE (pDeriv (phiL Ls p h k) (j + 1))))).toSet) ∧
      evalP (phiL Ls p h k) ((a : ℝ) :: List.ofFn (x a)) -
        evalP (phiL Ls p h k) ((a : ℝ) :: List.ofFn cR) = ∑ j : Fin n, d j * (x a j - cR j) :=
    fun k => poly_mvt_shift hXHw hXHl hT0w _ (mem_ofRatK a) (hXH2 _ hcin) (hXH1 _ hx0)
  choose d hd hmv using hM
  set PR : Fin n → ℝ := fun k => evalP (phiL Ls p h k) ((a : ℝ) :: List.ofFn cR) with hPR
  set eR : Fin n → ℝ := fun k => evalP (remL Ls p h k) (ξ k :: List.ofFn (x (ξ k))) with heR
  have hxb : ∀ k : Fin n, x b k = PR k + ∑ j : Fin n, d k j * ∑ l : Fin n, (mget A j l : ℝ) * r l + eR k := by
    intro k
    rw [hTk k]
    have := hmv k
    have e2 : ∀ j, x a j - cR j = ∑ l : Fin n, (mget A j l : ℝ) * r l := fun j => by
      rw [hxa j]; simp [hcR]
    simp only [e2] at this
    simp only [hPR, heR]; linarith
  -- the new coordinates
  set AiR : Fin n → Fin n → ℝ := fun i k => (mget Ai' i k : ℝ) with hAiR
  set r' : Fin n → ℝ := fun i => ∑ k, AiR i k * (x b k - (qget c' k : ℝ)) with hr'
  have hn0 : ∀ q : Fin (n * n), 0 < n := fun q => by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · exact absurd q.2 (by simp [h0])
    · exact h0
  set dq : Fin (n * n) → ℝ := fun q =>
    d ⟨q / n, Nat.div_lt_of_lt_mul (by simp)⟩
      ⟨q % n, Nat.mod_lt _ (hn0 q)⟩ with hdq
  set envRl := List.ofFn PR ++ List.ofFn eR ++ List.ofFn r ++ List.ofFn dq with henvRl
  obtain ⟨g1, g2, g3, g4⟩ := loh_getD_app4 (z := List.ofFn dq) (List.length_ofFn (f := PR))
    (List.length_ofFn (f := eR)) (List.length_ofFn (f := r))
  have hkn : ∀ (k j : Fin n), (k : ℕ) * n + j < n * n := fun k j => by
    have := k.2; have := j.2; nlinarith
  have hdqk : ∀ k j : Fin n, (List.ofFn dq).getD (k * n + j) 0 = d k j := by
    intro k j
    rw [getD_ofFn' _ _ (hkn k j)]
    have hn' : 0 < n := Fin.pos k
    simp only [hdq]
    congr 1 <;> ext <;> simp only
    · rw [show (k : ℕ) * n + j = j + n * k by ring, Nat.add_mul_div_left _ _ hn',
        Nat.div_eq_of_lt j.2, zero_add]
    · rw [show (k : ℕ) * n + j = j + n * k by ring, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt j.2]
  have hrexp : ∀ i : Fin n, (rexpE n A Ai' c' i).denote envRl = r' i := by
    intro i
    have f1 : ∀ k : Fin n, envRl.getD k 0 = PR k := fun k => by
      rw [g1 _ k.2, getD_ofFn' _ _ k.2]
    have f2 : ∀ k : Fin n, envRl.getD (n + k) 0 = eR k := fun k => by
      rw [g2 _ k.2, getD_ofFn' _ _ k.2]
    have f3 : ∀ k : Fin n, envRl.getD (2 * n + k) 0 = r k := fun k => by
      rw [g3 _ k.2, getD_ofFn' _ _ k.2]
    have f4 : ∀ k j : Fin n, envRl.getD (3 * n + (k * n + j)) 0 = d k j := fun k j => by
      rw [g4, hdqk]
    simp only [rexpE, IExpr.denote, denote_sumN]
    simp only [Finset.sum_range, f1, f2, f3, f4]
    simp only [hr', hAiR, hxb]
    have alg : ∀ l : Fin n, (∑ k : Fin n, ∑ j : Fin n, (mget Ai' i k : ℝ) * d k j *
        (mget A j l : ℝ)) * r l = ∑ k : Fin n, ∑ j : Fin n,
          (mget Ai' i k : ℝ) * (d k j * ((mget A j l : ℝ) * r l)) := by
      intro l; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_; ring
    simp only [alg]
    rw [Finset.sum_comm]
    have e3 : ∀ k : Fin n, (∑ y : Fin n, ∑ j : Fin n, (mget Ai' i k : ℝ) *
        (d k j * ((mget A j y : ℝ) * r y))) =
        (mget Ai' i k : ℝ) * ∑ j : Fin n, d k j * ∑ l : Fin n, (mget A j l : ℝ) * r l := by
      intro k
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    simp only [e3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  -- interval environment
  set E := D.rem.map (ceval envT) with hE
  set envK := D.phi.map (ceval (T0 :: C)) ++ E ++ R ++ D.dphi.map (ceval envM) with henvK
  have hfa : List.Forall₂ (fun x X => x ∈ (toI X).toSet) ((a : ℝ) :: List.ofFn cR)
      (T0 :: C) := List.Forall₂.cons (mem_ofRatK a) (forall2_ofFn hCl hcin)
  have hTCw : ∀ K ∈ T0 :: C, WF K := by
    intro K hK
    rcases List.mem_cons.1 hK with rfl | hK
    · exact hT0w
    · exact cmap_wf c K hK
  have hξenv : ∀ k : Fin n, List.Forall₂ (fun x X => x ∈ (toI X).toSet)
      (ξ k :: List.ofFn (x (ξ k))) envT := fun k =>
    List.Forall₂.cons (mem_ofRatIntervalK (hξ k).1.le (hξ k).2.le)
      (forall2_ofFn hBl (hB _ (Ioo_subset_Icc_self (hξ k))))
  have hF : List.Forall₂ (fun x X => x ∈ (toI X).toSet) envRl envK := by
    refine List.rel_append (List.rel_append (List.rel_append ?_ ?_) (forall2_ofFn hRl' hrR)) ?_
    · rw [hD]; simp only [lohDataPL, List.map_map]
      exact forall2_ofFn_map (G := fun k => ceval (T0 :: C) (toCE (phiL Ls p h k)))
        fun k => (ce_mem hTCw hfa _).1
    · rw [hE, hD]; simp only [lohDataPL, List.map_map]
      exact forall2_ofFn_map (G := fun k => ceval envT (toCE (remL Ls p h k)))
        fun k => (ce_mem hTw (hξenv k) _).1
    · rw [hD]; simp only [lohDataPL, List.map_map]
      refine forall2_ofFn_map (G := fun q => ceval envM
        (toCE (pDeriv (((List.range n).map (phiL Ls p h)).getD (q / n) []) (q % n + 1)))) fun q => ?_
      have hq : (q : ℕ) / n < n := Nat.div_lt_of_lt_mul (by simp)
      rw [getD_map_range _ _ hq]
      exact hd ⟨q / n, hq⟩ ⟨q % n, Nat.mod_lt _ (hn0 q)⟩
  have hKw : ∀ K ∈ envK, WF K := by
    intro K hK
    simp only [henvK, hE, hD, lohDataPL, List.mem_append, List.map_map, List.mem_map,
      List.mem_range, Function.comp_apply] at hK
    rcases hK with ((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | hK) | ⟨q, -, rfl⟩
    · exact (ce_mem hTCw hfa _).2
    · exact (ce_mem hTw (hξenv ⟨k, hk⟩) _).2
    · exact hRw K hK
    · exact (ce_mem hMw (List.Forall₂.cons (mem_ofRatK a) (forall2_ofFn hXHl (hXH1 _ hx0))) _).2
  have hRc : ∀ i : Fin n, (lohBoxesP fs.length D a b X c A R B R' c' A' Ai').1.getD i zeroK =
      evalK envK (rexpE n A Ai' c' i) := fun i => by
    simp only [lohBoxesP, evalKO_eq]; rw [hn, getD_map_range _ _ i.2]
  have hRcl : (lohBoxesP fs.length D a b X c A R B R' c' A' Ai').1.length = n := by
    simp [lohBoxesP, hn]
  have hr'in : InBox r' (lohBoxesP fs.length D a b X c A R B R' c' A' Ai').1 := fun i => by
    rw [hRc i, ← hrexp i]; exact (memK hKw hF _).1
  obtain ⟨hR'l, hR'w, hr'R'⟩ := allSub_sound hRs hRcl hr'in
  -- the identity `x(b) = c' + A'·r'`
  rw [hn] at hid
  have hxb' : ∀ i : Fin n, x b i = (qget c' i : ℝ) + ∑ l : Fin n, (mget A' i l : ℝ) * r' l := by
    intro i
    have := matvec_id (A := fun i l => (mget A' i l : ℝ)) (B := AiR) (matIdOK_sound hid)
      (fun k => x b k - (qget c' k : ℝ)) i
    simp only [hr']; rw [this]; ring
  -- the end box
  have hE_getD : ∀ i : Fin n, E.getD i zeroK = ceval envT (toCE (remL Ls p h i)) := fun i => by
    rw [hE, hD]; simp only [lohDataPL, List.map_map]; rw [getD_map_range _ _ i.2]; rfl
  have hXc : ∀ i : Fin n, (lohBoxesP fs.length D a b X c A R B R' c' A' Ai').2.getD i zeroK =
      KI.meet (evalK R' (affE n c' A' i))
        (evalK [ceval (T0 :: X) (toCE (phiL Ls p h i)), E.getD i zeroK] (.add (.var 0) (.var 1))) :=
    fun i => by
      simp only [lohBoxesP, evalKO_eq]; rw [hn, getD_map_range _ _ i.2, hD, lohDataPL_phi_getD i.2]
  have hXcl : (lohBoxesP fs.length D a b X c A R B R' c' A' Ai').2.length = n := by
    simp [lohBoxesP, hn]
  have hTXw : ∀ K ∈ T0 :: X, WF K := by
    intro K hK
    rcases List.mem_cons.1 hK with rfl | hK
    · exact hT0w
    · exact hXw K hK
  have hxbin : InBox (x b) (lohBoxesP fs.length D a b X c A R B R' c' A' Ai').2 := fun i => by
    rw [hXc i]
    have m1 := memK hR'w (forall2_ofFn hR'l hr'R') (affE n c' A' i)
    have e1 : (affE n c' A' i).denote (List.ofFn r') = x b i := by
      rw [hxb' i]
      simp only [affE, IExpr.denote, denote_sumN, Finset.sum_range, getD_ofFn' _ _ (Fin.is_lt _),
        Fin.eta]
    rw [e1] at m1
    have mP := ce_mem hTXw (List.Forall₂.cons (mem_ofRatK a) (forall2_ofFn hXl hx0)) (phiL Ls p h i)
    have mE := ce_mem hTw (hξenv i) (remL Ls p h i)
    rw [← hE_getD i] at mE
    have hw2 : ∀ K ∈ [ceval (T0 :: X) (toCE (phiL Ls p h i)), E.getD i zeroK], WF K := by
      intro K hK
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hK
      rcases hK with rfl | rfl
      · exact mP.2
      · exact mE.2
    have m2 := memK hw2 (List.Forall₂.cons mP.1 (List.Forall₂.cons mE.1 List.Forall₂.nil))
      (.add (.var 0) (.var 1))
    have e2 : (IExpr.add (.var 0) (.var 1)).denote
        [evalP (phiL Ls p h i) ((a : ℝ) :: List.ofFn (x a)),
          evalP (remL Ls p h i) (ξ i :: List.ofFn (x (ξ i)))] = x b i := by
      rw [hTk i]; simp [IExpr.denote]
    rw [e2] at m2
    exact (meet_mem m1.2 m2.2 m1.1 m2.1).1
  obtain ⟨hX'l, hX'w, hX'in⟩ := allSub_sound hXs hXcl hxbin
  exact ⟨hB, hX'w, hX'l, hX'in, hR'w, r', hr'R', hxb'⟩

omit [ExtSem] in
theorem lohRunP_le {Ds : List LohDataP} {hs : List ℚ} :
    ∀ (cs : List LStepV) (a : ℚ) (X : List KI) (c : List ℚ) (A : List (List ℚ)) (R : List KI)
      (te : ℚ) (Xf : List KI), lohRunP fs Ds hs a X c A R cs = some (te, Xf) → (a : ℝ) ≤ te := by
  intro cs
  induction cs with
  | nil =>
    intro a X c A R te Xf hr
    simp only [lohRunP, Option.some.injEq, Prod.mk.injEq] at hr
    rw [hr.1]
  | cons ks cs ih =>
    obtain ⟨k, s⟩ := ks
    intro a X c A R te Xf hr
    simp only [lohRunP] at hr
    cases hc : (Nat.blt k hs.length &&
        lohStepOKP fs (Ds.getD k lohDefaultP) a (a + hs.getD k 0) X c A R s) with
    | false => rw [hc] at hr; simp at hr
    | true =>
      rw [hc] at hr
      simp only [Bool.cond_true] at hr
      have hlt : a < a + hs.getD k 0 := by
        obtain ⟨B, X', R', c', A', Ai'⟩ := s
        simp only [lohStepOKP, Bool.and_eq_true, decide_eq_true_eq] at hc
        exact hc.2.1.1.1.1.1.1
      have : (a : ℝ) < ((a + hs.getD k 0 : ℚ) : ℝ) := by exact_mod_cast hlt
      exact this.le.trans (ih _ _ _ _ _ te Xf hr)

omit [ExtTbl] [ExtSem] in
theorem lohDsP_getD {Ls : List (List Poly)} {p : ℕ} {hs : List ℚ} {k : ℕ} (hk : k < hs.length) :
    (hs.map (lohDataPL n Ls p)).getD k lohDefaultP = lohDataPL n Ls p (hs.getD k 0) := by
  simp [List.getD_eq_getElem?_getD, hk]

/-- **The run** (polynomial fields, variable steps). -/
theorem lohRunP_sound (hn : fs.length = n) {F : List Poly} (hF : polyFs fs = some F) {p : ℕ}
    (hp : 0 < p) {hs : List ℚ} :
    ∀ (cs : List LStepV) (a : ℚ) (X : List KI) (c : List ℚ) (A : List (List ℚ)) (R : List KI)
      (te : ℚ) (Xf : List KI),
      lohRunP fs (hs.map (lohDataPL n (liePolys F p) p)) hs a X c A R cs = some (te, Xf) →
      (∀ K ∈ X, WF K) → X.length = n → (∀ K ∈ R, WF K) →
      (∀ t ∈ Icc (a : ℝ) te, HasDerivAt x (odeField fs t (x t)) t) →
      InBox (x a) X → AffIn (x a) c A R →
      InBox (x te) Xf ∧ ∀ t ∈ Icc (a : ℝ) te, t ≠ a → ∃ s ∈ cs, InBox (x t) s.2.1 := by
  intro cs
  induction cs with
  | nil =>
    intro a X c A R te Xf hr _ _ _ _ hx0 _
    simp only [lohRunP, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨hx0, fun t ht hta => absurd (le_antisymm ht.2 ht.1) hta⟩
  | cons ks cs ih =>
    obtain ⟨k, s⟩ := ks
    intro a X c A R te Xf hr hXw hXl hRw hsol hx0 haff
    simp only [lohRunP] at hr
    cases hc : (Nat.blt k hs.length && lohStepOKP fs
        ((hs.map (lohDataPL n (liePolys F p) p)).getD k lohDefaultP)
        a (a + hs.getD k 0) X c A R s) with
    | false => rw [hc] at hr; simp at hr
    | true =>
      rw [hc] at hr
      simp only [Bool.cond_true] at hr
      simp only [Bool.and_eq_true, Nat.blt_eq] at hc
      obtain ⟨hk, hc⟩ := hc
      rw [lohDsP_getD hk] at hc
      set h := hs.getD k 0 with hhd
      have hbte : ((a + h : ℚ) : ℝ) ≤ te := lohRunP_le cs _ _ _ _ _ te Xf hr
      have hh : ((h : ℚ) : ℝ) = ((a + h : ℚ) : ℝ) - a := by push_cast; ring
      have hsolab : ∀ t ∈ Icc (a : ℝ) (a + h : ℚ), HasDerivAt x (odeField fs t (x t)) t :=
        fun t ht => hsol t ⟨ht.1, ht.2.trans hbte⟩
      obtain ⟨hB, hX'w, hX'l, hxb, hR'w, haff'⟩ :=
        lohStepP_sound hn hF hp hh hc hsolab hXw hXl hRw hx0 haff
      have hab : (a : ℝ) ≤ ((a + h : ℚ) : ℝ) := by
        obtain ⟨B, X', R', c', A', Ai'⟩ := s
        simp only [lohStepOKP, Bool.and_eq_true, decide_eq_true_eq] at hc
        exact_mod_cast hc.1.1.1.1.1.1.le
      obtain ⟨hxe, htube⟩ := ih _ _ _ _ _ te Xf hr hX'w hX'l hR'w
        (fun t ht => hsol t ⟨hab.trans ht.1, ht.2⟩) hxb haff'
      refine ⟨hxe, fun t ht _ => ?_⟩
      rcases le_or_gt t ((a + h : ℚ) : ℝ) with htb | htb
      · exact ⟨(k, s), List.mem_cons_self .., hB t ⟨ht.1, htb⟩⟩
      · obtain ⟨c, hc, hct⟩ := htube t ⟨htb.le, ht.2⟩ (ne_of_gt htb)
        exact ⟨c, List.mem_cons_of_mem _ hc, hct⟩

end pstep

omit [ExtTbl] [ExtSem] in
theorem lohDatasP_some {fs : List IExpr} {p : ℕ} {hs : List ℚ} {Ds : List LohDataP}
    (h : lohDatasP fs p hs = some Ds) :
    ∃ F, polyFs fs = some F ∧ Ds = hs.map (lohDataPL fs.length (liePolys F p) p) := by
  unfold lohDatasP at h
  split at h
  · simp at h
  · rename_i F hF
    exact ⟨F, hF, (Option.some.inj h).symm⟩

/-- **Soundness of `lohCheckP`** (polynomial fields): every solution on `[t0, t1]` starting in
`bs0` ends in `goal`, and stays in `tube` when one is given. -/
theorem lohP_sound {fs : List IExpr} {p : Nat} {t0 : ℚ} {hs : List ℚ} {bs0 : List (ℚ × ℚ)}
    {cs : List LStepV} {t1 : ℚ} {goal tube : List (ℚ × ℚ)} {n : ℕ} (hn : fs.length = n)
    (hc : lohCheckP fs p t0 hs bs0 cs t1 goal tube = true)
    (x : ℝ → Fin n → ℝ)
    (hsol : ∀ t ∈ Icc (t0 : ℝ) t1, HasDerivAt x (odeField fs t (x t)) t)
    (hx0 : ∀ i : Fin n, ((bs0.getD i (0, 0)).1 : ℝ) ≤ x t0 i ∧ x t0 i ≤ (bs0.getD i (0, 0)).2) :
    (∀ i : Fin n, ((goal.getD i (0, 0)).1 : ℝ) ≤ x t1 i ∧ x t1 i ≤ (goal.getD i (0, 0)).2) ∧
    (tube ≠ [] → ∀ t ∈ Icc (t0 : ℝ) t1, ∀ i : Fin n,
      ((tube.getD i (0, 0)).1 : ℝ) ≤ x t i ∧ x t i ≤ (tube.getD i (0, 0)).2) := by
  simp only [lohCheckP, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hlen, hglen⟩, hp⟩, htube⟩, hc⟩ := hc
  have hp' : 0 < p := by rwa [Nat.blt_eq] at hp
  have hbl : bs0.length = n := by rw [← hn]; exact Nat.eq_of_beq_eq_true hlen
  have hgl : goal.length = n := by rw [← hn]; exact Nat.eq_of_beq_eq_true hglen
  split at hc
  · exact absurd hc (by simp)
  · rename_i Ds hDs
    obtain ⟨F, hF, rfl⟩ := lohDatasP_some hDs
    split at hc
    · exact absurd hc (by simp)
    · rename_i te Xf hrun
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨rfl, hgoal⟩ := hc
      have hl : (boxes bs0).length = n := by rw [boxes_length, hbl]
      have hxb := inBox_boxes hbl hx0
      rw [hn] at hrun
      obtain ⟨hxe, htb⟩ := lohRunP_sound hn hF hp' cs t0 _ _ _ _ te Xf hrun (boxes_wf bs0) hl
        (boxes_wf _) hsol hxb (lohInit hbl hx0)
      refine ⟨allInRat_sound hgoal hgl hxe, fun hne t ht => ?_⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at htube
      rcases htube with he | ⟨⟨htl, h0⟩, hall⟩
      · exact absurd (List.isEmpty_iff.1 he) hne
      · have htl' : tube.length = n := by rw [← hn]; exact Nat.eq_of_beq_eq_true htl
        rcases eq_or_ne t t0 with rfl | hne'
        · exact allInRat_sound h0 htl' hxb
        · obtain ⟨c, hc, hct⟩ := htb t ht hne'
          exact allInRat_sound (hall c hc) htl' hct

end RealFP
