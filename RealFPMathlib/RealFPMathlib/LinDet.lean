/-
Soundness of the determinant certificate (`Interval64.Lin.detCheck`, core file
`Interval64/LinDet.lean`).

* `det_submatrix_perm` : the row swaps change the determinant by `(-1)^nSwaps`.
* `det_mem_of_detCheck` : `detCheck A c = true` → `det A' ∈ detEncl A c` for every real `A' ∈ A`.
* `det_bounds_of_detWithin` : `detWithin A lo hi = true` → `lo ≤ det A' ≤ hi`.
-/
import RealFPMathlib.LinSolve
import RealFPMathlib.LinDetAlg
import Interval64.LinDet

open Interval64 Interval64.Mat Interval64.Lin Matrix Finset RealFP.Mat

noncomputable section

namespace RealFP.Lin

/-! ### Row swaps -/

theorem swapIdx_lt {n a b i : ℕ} (ha : a < n) (hb : b < n) (hi : i < n) : swapIdx a b i < n := by
  unfold swapIdx; split_ifs <;> omega

/-- All swap indices are `< n`. -/
def SwOK (n : ℕ) (sw : List (ℕ × ℕ)) : Prop := ∀ p ∈ sw, p.1 < n ∧ p.2 < n

theorem permIdx_lt {n : ℕ} : ∀ {sw : List (ℕ × ℕ)}, SwOK n sw → ∀ {i}, i < n → permIdx sw i < n
  | [], _, _, hi => hi
  | (a, b) :: l, h, _, hi => by
    have hab := h (a, b) (List.mem_cons_self ..)
    exact swapIdx_lt hab.1 hab.2 (permIdx_lt (fun p hp => h p (List.mem_cons_of_mem _ hp)) hi)

/-- `permIdx sw` on `Fin n`. -/
def permF {n : ℕ} (sw : List (ℕ × ℕ)) (h : SwOK n sw) (i : Fin n) : Fin n :=
  ⟨permIdx sw i, permIdx_lt h i.isLt⟩

theorem nSwaps_cons (a b : ℕ) (l : List (ℕ × ℕ)) :
    nSwaps ((a, b) :: l) = nSwaps l + if a = b then 0 else 1 := by
  by_cases h : a = b
  · simp [nSwaps, h]
  · simp [nSwaps, h, Nat.add_comm]

theorem det_submatrix_perm {n : ℕ} : ∀ (sw : List (ℕ × ℕ)) (h : SwOK n sw)
    (M : Matrix (Fin n) (Fin n) ℝ),
    (M.submatrix (permF sw h) id).det = (-1) ^ nSwaps sw * M.det
  | [], _, M => by
    have : permF (n := n) [] (fun p hp => by simp at hp) = id := by funext i; rfl
    simp [nSwaps]
    rfl
  | (a, b) :: l, h, M => by
    have hab := h (a, b) (List.mem_cons_self ..)
    have hl : SwOK n l := fun p hp => h p (List.mem_cons_of_mem _ hp)
    set s : Equiv.Perm (Fin n) := Equiv.swap ⟨a, hab.1⟩ ⟨b, hab.2⟩
    have hfun : permF ((a, b) :: l) h = s ∘ permF l hl := by
      funext i
      apply Fin.ext
      simp only [permF, permIdx, Function.comp, s, Equiv.swap_apply_def, swapIdx]
      split_ifs <;> simp_all [Fin.ext_iff]
    have e1 : M.submatrix (permF ((a, b) :: l) h) id =
        (M.submatrix s id).submatrix (permF l hl) id := by
      rw [hfun]; rfl
    rw [e1, det_submatrix_perm l hl, Matrix.det_permute, nSwaps_cons]
    by_cases hab' : a = b
    · subst hab'
      simp [s]
    · have hne : (⟨a, hab.1⟩ : Fin n) ≠ ⟨b, hab.2⟩ := fun h' => hab' (Fin.mk.inj h')
      simp only [s, Equiv.Perm.sign_swap hne, hab', ↓reduceIte, pow_succ]
      push_cast; ring

/-! ### Interval lemmas -/

theorem mem_iprod {f : ℕ → Interval64} {u : ℕ → ℝ} :
    ∀ len, (∀ k < len, u k ∈ f k) → (∏ k ∈ range len, u k) ∈ iprod f len
  | 0, _ => by simpa [iprod] using mem_one
  | len + 1, hu => by
    rw [prod_range_succ]
    exact Iv.mem_mul (mem_iprod len (fun k hk => hu k (by omega))) (hu len (by omega))

theorem le_of_mem_hi_le {I : Interval64} {x : ℝ} {d : Float} (hx : x ∈ I) (h : I.hi ≤ d)
    (hn : d.isNaN = false) (hi : d.isInf = false) : x ≤ d.toReal := by
  obtain ⟨-, ⟨hh, hx2⟩⟩ := mem_toSet_iff_toE.1 hx
  have h3 := (float_le_iff_toE hh hn).1 h
  rw [toE_eq_toReal hn hi] at h3
  exact EReal.coe_le_coe_iff.1 (le_trans hx2 h3)

theorem toReal_lt_one {d : Float} (h : d < 1) (hn : d.isNaN = false) (hi : d.isInf = false) :
    d.toReal < 1 := by
  have h3 := (float_lt_iff_toE hn isNaN_one).1 h
  rw [toE_eq_toReal hn hi, toE_one] at h3
  exact_mod_cast h3

/-! ### Real matrices of the certificate -/

/-- Unit lower triangular `XL`. -/
def xlR (n : ℕ) (XL : FloatArray) : Matrix (Fin n) (Fin n) ℝ :=
  fun i k => if (k : ℕ) ≤ i then (if (k : ℕ) = i then 1 else (fget XL (i * n + k)).toReal) else 0

/-- Upper triangular `XU`. -/
def xuR (n : ℕ) (XU : FloatArray) : Matrix (Fin n) (Fin n) ℝ :=
  fun i k => if (i : ℕ) ≤ k then (fget XU (i * n + k)).toReal else 0

theorem det_xlR (n : ℕ) (XL : FloatArray) : (xlR n XL).det = 1 := by
  rw [det_of_isLowerTriangular _ (fun i k (h : OrderDual.toDual k < OrderDual.toDual i) => by
    have : (i : ℕ) < k := h
    simp only [xlR]; split_ifs <;> first | rfl | omega)]
  simp [xlR]

theorem det_xuR (n : ℕ) (XU : FloatArray) :
    (xuR n XU).det = ∏ i : Fin n, (fget XU (i * n + i)).toReal := by
  rw [det_of_isUpperTriangular (fun i k (h : k < i) => by
    have : (k : ℕ) < i := h
    simp only [xuR]; split_ifs <;> first | rfl | omega)]
  simp [xuR]

/-- `Σ_{k : Fin n, i ≤ k} F k = Σ_{t < n - i} F (i + t)`. -/
theorem sum_fin_upper {n i : ℕ} (F : Fin n → ℝ) :
    (∑ k : Fin n, if i ≤ (k : ℕ) then F k else 0) = ∑ t ∈ range (n - i), extV F (i + t) := by
  set G : ℕ → ℝ := fun k => if i ≤ k then extV F k else 0
  calc (∑ k : Fin n, if i ≤ (k : ℕ) then F k else 0) = ∑ k : Fin n, G k :=
        Finset.sum_congr rfl fun k _ => by simp [G, extV, k.isLt]
    _ = ∑ k ∈ range n, G k := Fin.sum_univ_eq_sum_range G n
    _ = ∑ t ∈ range (n - i), extV F (i + t) := by
        rcases le_or_gt i n with hin | hin
        · rw [← Finset.sum_range_add_sum_Ico G hin, Finset.sum_eq_zero (s := range i)
            (fun k hk => by simp only [Finset.mem_range] at hk; simp [G]; intro h; omega),
            zero_add, Finset.sum_Ico_eq_sum_range]
          exact Finset.sum_congr rfl fun t _ => by simp [G]
        · rw [show n - i = 0 by omega, Finset.sum_range_zero]
          exact Finset.sum_eq_zero fun k hk => by
            simp only [Finset.mem_range] at hk; simp [G]; intro h; omega

theorem t1Arr_getD {A : IMat} {p : Array ℕ} {XL : FloatArray} {k j : ℕ} (hk : k < A.n)
    (hj : j < A.n) : (t1Arr A p XL).getD (k * A.n + j) zeroI = t1Ent A p XL k j := by
  rw [t1Arr, getD_ofFn' (idx_lt hk hj)]
  simp only [idx_div hj, idx_mod hj]

theorem permArr_getD {n : ℕ} {sw : List (ℕ × ℕ)} {k : ℕ} (hk : k < n) :
    (permArr n sw).getD k 0 = permIdx sw k := by
  simp [permArr, Array.getD, hk]

section
variable {A : IMat} {c : DetCert}

theorem t1_mem (hsw : SwOK A.n c.sw) (hXL : allFinite c.XL (A.n * A.n) = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A') (i j : Fin A.n) :
    (xlR A.n c.XL * A'.submatrix (permF c.sw hsw) id) i j ∈
      t1Ent A (permArr A.n c.sw) c.XL i j := by
  rw [Matrix.mul_apply]
  simp only [xlR, ite_mul, zero_mul]
  rw [sum_fin_tri i.isLt]
  have e : (∑ k ∈ range (i + 1), if h : k < A.n then
        (if ((⟨k, h⟩ : Fin A.n) : ℕ) = i then 1 * A'.submatrix (permF c.sw hsw) id ⟨k, h⟩ j
         else (fget c.XL (i * A.n + ((⟨k, h⟩ : Fin A.n) : ℕ))).toReal *
           A'.submatrix (permF c.sw hsw) id ⟨k, h⟩ j) else 0) =
      ∑ k ∈ range (i + 1), (if k = (i : ℕ) then (1 : ℝ) else (fget c.XL (i * A.n + k)).toReal) *
        extV (fun k => A'.submatrix (permF c.sw hsw) id k j) k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_range] at hk
    have hkn : k < A.n := by omega
    simp only [hkn, ↓reduceDIte, extV]
    split_ifs <;> ring
  rw [e]
  refine mem_idot (i + 1) (fun k hk => ?_) (fun k hk => ?_)
  · have hkn : k < A.n := by omega
    unfold xlI
    by_cases hki : k = (i : ℕ)
    · simp only [hki, ↓reduceIte]; exact mem_one
    · simp only [hki, ↓reduceIte]
      have := fin_of_allFinite hXL (idx_lt i.isLt hkn)
      exact toReal_mem_point this.1 this.2
  · have hkn : k < A.n := by omega
    simp only [extV, hkn, ↓reduceDIte, Matrix.submatrix_apply, id]
    rw [permArr_getD hkn]
    exact hA (permF c.sw hsw ⟨k, hkn⟩) j

theorem dc_mem (hsw : SwOK A.n c.sw) (hXL : allFinite c.XL (A.n * A.n) = true)
    (hXU : allFinite c.XU (A.n * A.n) = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A') (i j : Fin A.n) :
    (1 - xuR A.n c.XU * (xlR A.n c.XL * A'.submatrix (permF c.sw hsw) id)) i j ∈
      dcEnt A.n c.XU (t1Arr A (permArr A.n c.sw) c.XL) i j := by
  rw [Matrix.sub_apply]
  refine Iv.sub_mem ?_ ?_
  · by_cases hij : i = j
    · subst hij; simp only [Matrix.one_apply_eq, ↓reduceIte]; exact mem_one
    · have : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      simp only [Matrix.one_apply_ne hij, this, ↓reduceIte]; exact zeroI_mem
  rw [Matrix.mul_apply]
  simp only [xuR, ite_mul, zero_mul]
  rw [sum_fin_upper]
  have e : (∑ t ∈ range (A.n - i), extV (fun k => (fget c.XU (i * A.n + k)).toReal *
        (xlR A.n c.XL * A'.submatrix (permF c.sw hsw) id) k j) (i + t)) =
      ∑ t ∈ range (A.n - i), (fget c.XU (i * A.n + (i + t))).toReal *
        extV (fun k => (xlR A.n c.XL * A'.submatrix (permF c.sw hsw) id) k j) (i + t) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    simp only [extV]
    split_ifs <;> simp
  rw [e]
  refine mem_idot (A.n - i) (fun t ht => ?_) (fun t ht => ?_)
  · have := fin_of_allFinite hXU (idx_lt i.isLt (show (i : ℕ) + t < A.n by omega))
    exact toReal_mem_point this.1 this.2
  · have hkn : (i : ℕ) + t < A.n := by omega
    simp only [extV, hkn, ↓reduceDIte]
    rw [t1Arr_getD hkn j.isLt]
    exact t1_mem hsw hXL hA ⟨i + t, hkn⟩ j

end

/-! ### Main theorem -/

theorem detRho_eq {A : IMat} {p : Array ℕ} {XL XU : FloatArray} {i : ℕ} (hi : i < A.n) :
    fget (detRho A p XL XU) i =
      (isum (fun j => Interval64.abs (dcEnt A.n XU (t1Arr A p XL) i j)) A.n).hi := by
  show fget (detRhoSpec A p XL XU) i = _
  simp only [detRhoSpec]
  rw [fget_ofFn hi]

/-- **Soundness of the determinant certificate.** If `detCheck A c = true`, then
    `det A' ∈ detEncl A c` for every real `A' ∈ A`. -/
theorem det_mem_of_detCheck {A : IMat} {c : DetCert} (h : detCheck A c = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A') : A'.det ∈ detEncl A c := by
  simp only [detCheck, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨hsw', hXL⟩, hXU⟩, han⟩, hai⟩, ha1⟩, hr⟩ := h
  have hsw : SwOK A.n c.sw := fun p hp => hsw' p hp
  set PA := A'.submatrix (permF c.sw hsw) id
  set M := xuR A.n c.XU * (xlR A.n c.XL * PA)
  set C' := 1 - M
  have hρ : ∀ i, ∑ j, |C' i j| ≤ c.a.toReal := by
    intro i
    have hm : (∑ j, |C' i j|) ∈ isum (fun j => Interval64.abs
        (dcEnt A.n c.XU (t1Arr A (permArr A.n c.sw) c.XL) i j)) A.n := by
      rw [sum_fin]
      refine mem_isum A.n fun j hj => ?_
      simp only [extV, hj, ↓reduceDIte]
      exact mem_abs (dc_mem hsw hXL hXU hA i ⟨j, hj⟩)
    have hle := hr i i.isLt
    rw [detRho_eq i.isLt] at hle
    exact le_of_mem_hi_le hm hle han hai
  have ha := toReal_lt_one ha1 han hai
  have hCM : 1 - C' = M := sub_sub_cancel 1 M
  have hlo := det_one_sub_ge C' ha hρ
  have hhi := det_one_sub_le C' hρ
  have hpos := det_one_sub_pos C' ha hρ
  rw [hCM] at hlo hhi hpos
  set P := ∏ i : Fin A.n, (fget c.XU (i * A.n + i)).toReal
  set k := nSwaps c.sw
  have hM : M.det = P * ((-1) ^ k * A'.det) := by
    simp only [M, PA, Matrix.det_mul, det_xlR, det_xuR, one_mul, det_submatrix_perm, P, k]
  have hP : P ≠ 0 := by
    intro h0; rw [hM, h0, zero_mul] at hpos; exact lt_irrefl _ hpos
  -- `det M ∈ [lo, hi]`
  have m1 := mem_ipow (Iv.sub_mem (mem_one) (toReal_mem_point han hai)) A.n
  have m2 := mem_ipow (Iv.add_mem (mem_one) (toReal_mem_point han hai)) A.n
  obtain ⟨⟨hl1, hl2⟩, -⟩ := mem_toSet_iff_toE.1 m1
  obtain ⟨-, ⟨hh1, hh2⟩⟩ := mem_toSet_iff_toE.1 m2
  have hD : M.det ∈ (⟨(ipow (point 1 - point c.a) A.n).lo, (ipow (point 1 + point c.a) A.n).hi⟩ :
      Interval64) :=
    mem_toSet_of_toE (I := ⟨_, _⟩) hl1 hh1 (hl2.trans (EReal.coe_le_coe_iff.2 hlo))
      ((EReal.coe_le_coe_iff.2 hhi).trans hh2)
  have hPm : P ∈ iprod (fun i => point (fget c.XU (i * A.n + i))) A.n := by
    rw [show P = ∏ i ∈ range A.n, (fget c.XU (i * A.n + i)).toReal from
      Fin.prod_univ_eq_prod_range (fun i => (fget c.XU (i * A.n + i)).toReal) A.n]
    refine mem_iprod A.n fun i hi => ?_
    have := fin_of_allFinite hXU (idx_lt hi hi)
    exact toReal_mem_point this.1 this.2
  have hq := Iv.mem_div hD hPm hP
  have hdet : A'.det = (-1) ^ k * (M.det / P) := by
    rw [hM, mul_div_cancel_left₀ _ hP, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [hdet]
  unfold detEncl
  by_cases hk : k % 2 = 0
  · have : (-1 : ℝ) ^ k = 1 := Even.neg_one_pow (Nat.even_iff.2 hk)
    rw [this, one_mul]
    simp only [show nSwaps c.sw % 2 = 0 from hk, ↓reduceIte]
    exact hq
  · have : (-1 : ℝ) ^ k = -1 := Odd.neg_one_pow (Nat.odd_iff.2 (by omega))
    rw [this, neg_one_mul]
    simp only [show ¬ nSwaps c.sw % 2 = 0 from hk, ↓reduceIte]
    exact mem_neg hq

/-- `detOK A = true` (e.g. by `native_decide`) → `det A' ∈ detI A` for every real `A' ∈ A`. -/
theorem det_mem_of_detOK {A : IMat} (h : detOK A = true) {A' : Matrix (Fin A.n) (Fin A.n) ℝ}
    (hA : A.Mem A') : A'.det ∈ detI A :=
  det_mem_of_detCheck h hA

/-- `detWithin A lo hi = true` (e.g. by `native_decide`) → `lo ≤ det A' ≤ hi` for every real
    `A' ∈ A`. -/
theorem det_bounds_of_detWithin {A : IMat} {lo hi : ℚ} (h : detWithin A lo hi = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A') :
    (lo : ℝ) ≤ A'.det ∧ A'.det ≤ (hi : ℝ) := by
  simp only [detWithin, Bool.and_eq_true] at h
  obtain ⟨⟨hc, h1⟩, h2⟩ := h
  have hm := det_mem_of_detCheck hc hA
  exact ⟨ge_of_mem_loGe hm h1, le_of_mem_hiLe hm h2⟩

end RealFP.Lin
