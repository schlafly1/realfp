/-
Pure linear algebra behind verified eigenvalue counting (`RealFPMathlib.LinCount`).

No continuity argument is used: counting is by a congruence / inertia argument.

* `quad_ge_margin` : `Σ_i (B_ii - Σ_{l≠i} |B_il|) x_i² ≤ xᵀ B x` for symmetric `B`.
* `quad_pos_of_support` : rows dominant on a support set ⇒ `zᵀ B z > 0` for `z ≠ 0` supported there.
* `quad_spectral` : `xᵀ A x - t xᵀx = Σ_i (λ_i - t) y_i²` with `y = Uᵀ x`.
* `card_le_of_quad` : a subspace (the range of a linear map `f`) on which `σ (xᵀAx - t xᵀx) > 0`
  has dimension at most `#{i | σ (λ_i - t) > 0}`.
* `count_of_signs` : if every row of `K = Zᵀ (A - t I) Z` is strictly diagonally dominant, the
  number of eigenvalues of `A` below `t` is the number of rows with negative diagonal, the number
  above `t` is the number with positive diagonal, and no eigenvalue equals `t`.
-/
import RealFPMathlib.MatrixPD
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open Matrix Finset Module

namespace RealFP.Lin

variable {n : Type*} [Fintype n] [DecidableEq n]

open RealFP.Mat in
/-- Gershgorin lower bound for the quadratic form of a symmetric matrix. -/
theorem quad_ge_margin {B : Matrix n n ℝ} (hs : Bᵀ = B) (x : n → ℝ) :
    ∑ i, (B i i - offSum B i) * x i ^ 2 ≤ x ⬝ᵥ (B *ᵥ x) := by
  have hq : x ⬝ᵥ (B *ᵥ x) = ∑ i, ∑ l, x i * B i l * x l := by
    have := quad_eq B x; simpa [star_trivial] using this
  rw [hq]
  have hsym : ∀ i l, B l i = B i l := fun i l => by
    have := congrFun (congrFun hs i) l; simpa [transpose_apply] using this
  set c : n → n → ℝ := fun i l => if l = i then 0 else |B i l| with hc
  have S12 : ∑ i, ∑ l, c i l * x l ^ 2 = ∑ i, ∑ l, c i l * x i ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [hc]
    by_cases hil : i = l
    · subst hil; simp
    · simp only [hil, Ne.symm hil, ite_false]; rw [hsym]
  have E1 : ∑ i, ∑ l, (2 * (if l = i then B i i * x i ^ 2 else 0) - c i l * x i ^ 2 -
      c i l * x l ^ 2) = 2 * ∑ i, B i i * x i ^ 2 - ∑ i, ∑ l, c i l * x i ^ 2 -
        ∑ i, ∑ l, c i l * x l ^ 2 := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  have E3 : ∑ i, (B i i - offSum B i) * x i ^ 2 = ∑ i, B i i * x i ^ 2 -
      ∑ i, ∑ l, c i l * x i ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [offSum, sub_mul, Finset.sum_mul]
  have hle : ∑ i, ∑ l, (2 * (if l = i then B i i * x i ^ 2 else 0) - c i l * x i ^ 2 -
      c i l * x l ^ 2) ≤ ∑ i, ∑ l, 2 * (x i * B i l * x l) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => term_ge B x i l
  have E4 : ∑ i, ∑ l, 2 * (x i * B i l * x l) = 2 * ∑ i, ∑ l, x i * B i l * x l := by
    simp only [← Finset.mul_sum]
  linarith

open RealFP.Mat in
/-- If the rows in `p` are strictly diagonally dominant with positive diagonal, the quadratic
    form is positive on nonzero vectors supported in `p`. -/
theorem quad_pos_of_support {B : Matrix n n ℝ} (hs : Bᵀ = B) (p : n → Prop)
    (hdom : ∀ i, p i → offSum B i < B i i) {z : n → ℝ} (hz : ∀ j, ¬ p j → z j = 0)
    (hz0 : z ≠ 0) : 0 < z ⬝ᵥ (B *ᵥ z) := by
  refine lt_of_lt_of_le ?_ (quad_ge_margin hs z)
  obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hz0 (funext hcon)
  have hpj : p j := by by_contra h; exact hj (hz j h)
  have hnn : ∀ i, 0 ≤ (B i i - offSum B i) * z i ^ 2 := fun i => by
    by_cases hp : p i
    · exact mul_nonneg (sub_nonneg.2 (hdom i hp).le) (sq_nonneg _)
    · simp [hz i hp]
  calc (0:ℝ) < (B j j - offSum B j) * z j ^ 2 :=
        mul_pos (sub_pos.2 (hdom j hpj)) (by positivity)
    _ ≤ _ := Finset.single_le_sum (fun i _ => hnn i) (mem_univ j)

open RealFP.Mat in
/-- Negative version of `quad_pos_of_support`. -/
theorem quad_neg_of_support {B : Matrix n n ℝ} (hs : Bᵀ = B) (p : n → Prop)
    (hdom : ∀ i, p i → offSum B i < -B i i) {z : n → ℝ} (hz : ∀ j, ¬ p j → z j = 0)
    (hz0 : z ≠ 0) : z ⬝ᵥ (B *ᵥ z) < 0 := by
  have hs' : (-B)ᵀ = -B := by rw [transpose_neg, hs]
  have hoff : ∀ i, offSum (-B) i = offSum B i := fun i => by
    simp [offSum, abs_neg]
  have := quad_pos_of_support hs' p (fun i hi => by rw [hoff]; simpa using hdom i hi) hz hz0
  rw [neg_mulVec, dotProduct_neg] at this
  linarith

/-! ### Spectral form of the quadratic form -/

section Spectral

variable {A : Matrix n n ℝ} (hA : A.IsHermitian)

/-- The eigenvector matrix as a plain matrix. -/
noncomputable abbrev eU : Matrix n n ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ)

theorem eU_star_mul : star (eU hA) * eU hA = 1 := Unitary.coe_star_mul_self _
theorem eU_mul_star : eU hA * star (eU hA) = 1 := Unitary.coe_mul_star_self _

theorem eU_star_eq : star (eU hA) = (eU hA)ᵀ := by
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]

theorem dot_eU (v w : n → ℝ) : (eU hA *ᵥ v) ⬝ᵥ (eU hA *ᵥ w) = v ⬝ᵥ w := by
  rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, ← eU_star_eq, eU_star_mul,
    vecMul_one]

theorem A_mul_eU : A * eU hA = eU hA * diagonal hA.eigenvalues := by
  ext i j
  rw [mul_diagonal, Matrix.mul_apply]
  have h := congrFun (hA.mulVec_eigenvectorBasis j) i
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
  simp only [eU, IsHermitian.eigenvectorUnitary_apply]
  rw [h]; ring

/-- `xᵀ A x - t xᵀ x = Σ_i (λ_i - t) y_i²`, `y = Uᵀ x`. -/
theorem quad_spectral (x : n → ℝ) (t : ℝ) :
    x ⬝ᵥ (A *ᵥ x) - t * (x ⬝ᵥ x) =
      ∑ i, (hA.eigenvalues i - t) * ((star (eU hA) *ᵥ x) i) ^ 2 := by
  set y := star (eU hA) *ᵥ x
  have hx : x = eU hA *ᵥ y := by
    simp only [y, mulVec_mulVec, eU_mul_star, one_mulVec]
  clear_value y
  have h1 : x ⬝ᵥ (A *ᵥ x) = y ⬝ᵥ (diagonal hA.eigenvalues *ᵥ y) := by
    subst hx
    rw [mulVec_mulVec, A_mul_eU, ← mulVec_mulVec, dot_eU]
  have h2 : x ⬝ᵥ x = y ⬝ᵥ y := by
    subst hx
    rw [dot_eU]
  rw [h1, h2]
  simp only [dotProduct, mulVec_diagonal, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- A subspace on which `σ (xᵀ A x - t xᵀ x) > 0` has dimension at most
    `#{i | σ (λ_i - t) > 0}`. -/
theorem card_le_of_quad (t σ : ℝ) {ι : Type*} [Fintype ι]
    (f : (ι → ℝ) →ₗ[ℝ] (n → ℝ))
    (hf : ∀ y, y ≠ 0 → 0 < σ * ((f y) ⬝ᵥ (A *ᵥ f y) - t * ((f y) ⬝ᵥ f y))) :
    Fintype.card ι ≤ (univ.filter fun i => 0 < σ * (hA.eigenvalues i - t)).card := by
  set S := univ.filter fun i => 0 < σ * (hA.eigenvalues i - t)
  let g : (n → ℝ) →ₗ[ℝ] (S → ℝ) :=
    LinearMap.pi fun i : S => (LinearMap.proj (i : n)).comp (Matrix.mulVecLin (star (eU hA)))
  have hg : ∀ x i, g x i = (star (eU hA) *ᵥ x) (i : n) := fun _ _ => rfl
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro y hy
    rw [LinearMap.mem_ker] at hy
    rw [Submodule.mem_bot]
    by_contra hne
    have := hf y hne
    rw [hy] at this
    simp at this
  have hdisj : LinearMap.range f ⊓ LinearMap.ker g = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨⟨y, rfl⟩, hxW⟩
    rw [Submodule.mem_bot]
    by_cases hy : y = 0
    · rw [hy, map_zero]
    exfalso
    have hpos := hf y hy
    rw [quad_spectral hA, Finset.mul_sum] at hpos
    have hW : ∀ i : S, (star (eU hA) *ᵥ f y) (i : n) = 0 := fun i => by
      have := congrFun (LinearMap.mem_ker.1 hxW) i
      rw [hg] at this; simpa using this
    have hle : ∑ i, σ * ((hA.eigenvalues i - t) * ((star (eU hA) *ᵥ f y) i) ^ 2) ≤ 0 := by
      refine Finset.sum_nonpos fun i _ => ?_
      by_cases hi : i ∈ S
      · rw [hW ⟨i, hi⟩]; simp
      · have : σ * (hA.eigenvalues i - t) ≤ 0 := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi; exact hi
        have h2 := sq_nonneg ((star (eU hA) *ᵥ f y) i)
        nlinarith
    linarith
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f) (LinearMap.ker g)
  rw [hdisj, finrank_bot, add_zero] at h1
  have h2 : finrank ℝ ↥(LinearMap.range f ⊔ LinearMap.ker g) ≤ Fintype.card n := by
    have := Submodule.finrank_le (LinearMap.range f ⊔ LinearMap.ker g)
    simpa using this
  have h3 := LinearMap.finrank_range_add_finrank_ker g
  have h4 : finrank ℝ ↥(LinearMap.range g) ≤ S.card := by
    have := Submodule.finrank_le (LinearMap.range g)
    simpa using this
  have h5 : finrank ℝ ↥(LinearMap.range f) = Fintype.card ι := by
    rw [LinearMap.finrank_range_of_inj hinj]; simp
  simp only [Module.finrank_fintype_fun_eq_card] at h3
  omega

end Spectral

/-! ### Counting from row signs -/

/-- Zero extension from the rows where `s` holds, as a linear map. -/
def extL (s : n → Bool) (b : Bool) : ({i // s i = b} → ℝ) →ₗ[ℝ] (n → ℝ) where
  toFun y j := if h : s j = b then y ⟨j, h⟩ else 0
  map_add' y y' := by ext j; by_cases h : s j = b <;> simp [h]
  map_smul' c y := by ext j; by_cases h : s j = b <;> simp [h]

omit [Fintype n] [DecidableEq n] in
theorem extL_apply (s : n → Bool) (b : Bool) (y : {i // s i = b} → ℝ) (j : n) :
    extL s b y j = if h : s j = b then y ⟨j, h⟩ else 0 := rfl

omit [Fintype n] [DecidableEq n] in
theorem extL_ne_zero {s : n → Bool} {b : Bool} {y : {i // s i = b} → ℝ} (hy : y ≠ 0) :
    extL s b y ≠ 0 := by
  intro h
  apply hy
  funext k
  have := congrFun h k.val
  rw [extL_apply, dite_eq_left_of_eq_true (eq_true k.property)] at this
  simpa using this

theorem quad_congr (Z A : Matrix n n ℝ) (t : ℝ) (z : n → ℝ) :
    (Z *ᵥ z) ⬝ᵥ (A *ᵥ (Z *ᵥ z)) - t * ((Z *ᵥ z) ⬝ᵥ (Z *ᵥ z)) =
      z ⬝ᵥ ((Zᵀ * (A - t • 1) * Z) *ᵥ z) := by
  symm
  calc z ⬝ᵥ ((Zᵀ * (A - t • 1) * Z) *ᵥ z) = z ⬝ᵥ (Zᵀ *ᵥ ((A - t • 1) *ᵥ (Z *ᵥ z))) := by
        simp only [mulVec_mulVec, Matrix.mul_assoc]
    _ = (Z *ᵥ z) ⬝ᵥ ((A - t • 1) *ᵥ (Z *ᵥ z)) := by
        rw [dotProduct_mulVec, vecMul_transpose]
    _ = _ := by
        rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]

open RealFP.Mat in
/-- **Counting by congruence.** If every row of `K = Zᵀ (A - t I) Z` is strictly diagonally
    dominant, with sign `s i` (`true`: positive diagonal), then `#{λ_i < t} = #{s i = false}`,
    `#{λ_i > t} = #{s i = true}`, and no eigenvalue equals `t`. -/
theorem count_of_signs {A : Matrix n n ℝ} (hA : A.IsHermitian) (Z : Matrix n n ℝ) (t : ℝ)
    (s : n → Bool)
    (hpos : ∀ i, s i = true →
      offSum (Zᵀ * (A - t • 1) * Z) i < (Zᵀ * (A - t • 1) * Z) i i)
    (hneg : ∀ i, s i = false →
      offSum (Zᵀ * (A - t • 1) * Z) i < -(Zᵀ * (A - t • 1) * Z) i i) :
    (univ.filter fun i => hA.eigenvalues i < t).card = (univ.filter fun i => s i = false).card ∧
    (univ.filter fun i => t < hA.eigenvalues i).card = (univ.filter fun i => s i = true).card ∧
    ∀ i, hA.eigenvalues i ≠ t := by
  set K := Zᵀ * (A - t • 1) * Z
  have hAs : Aᵀ = A := by
    have := hA.eq; rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hKs : Kᵀ = K := by
    simp only [K, transpose_mul, transpose_transpose, transpose_sub, transpose_smul,
      transpose_one, hAs, Matrix.mul_assoc]
  have hP : Fintype.card {i // s i = true} ≤
      (univ.filter fun i => 0 < (1 : ℝ) * (hA.eigenvalues i - t)).card := by
    refine card_le_of_quad hA t 1 ((Matrix.mulVecLin Z).comp (extL s true)) fun y hy => ?_
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, one_mul]
    rw [quad_congr]
    exact quad_pos_of_support hKs (fun i => s i = true) hpos
      (fun j hj => by rw [extL_apply, dif_neg hj]) (extL_ne_zero hy)
  have hQ : Fintype.card {i // s i = false} ≤
      (univ.filter fun i => 0 < (-1 : ℝ) * (hA.eigenvalues i - t)).card := by
    refine card_le_of_quad hA t (-1) ((Matrix.mulVecLin Z).comp (extL s false)) fun y hy => ?_
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply]
    rw [quad_congr]
    have := quad_neg_of_support hKs (fun i => s i = false) hneg
      (fun j hj => by rw [extL_apply, dif_neg hj]) (extL_ne_zero hy)
    linarith
  have eP : (univ.filter fun i => 0 < (1 : ℝ) * (hA.eigenvalues i - t)) =
      univ.filter fun i => t < hA.eigenvalues i := by
    ext i; simp
  have eQ : (univ.filter fun i => 0 < (-1 : ℝ) * (hA.eigenvalues i - t)) =
      univ.filter fun i => hA.eigenvalues i < t := by
    ext i; simp
  rw [eP, Fintype.card_subtype] at hP
  rw [eQ, Fintype.card_subtype] at hQ
  have hsum : (univ.filter fun i => s i = true).card + (univ.filter fun i => s i = false).card =
      Fintype.card n := by
    have := Finset.card_filter_add_card_filter_not (s := univ) (p := fun i => s i = true)
    simpa using this
  have hdisj : Disjoint (univ.filter fun i => hA.eigenvalues i < t)
      (univ.filter fun i => t < hA.eigenvalues i) := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; linarith
  have hU := Finset.card_union_of_disjoint hdisj
  have hle : ((univ.filter fun i => hA.eigenvalues i < t) ∪
      (univ.filter fun i => t < hA.eigenvalues i)).card ≤ Fintype.card n :=
    Finset.card_le_univ _
  refine ⟨by omega, by omega, fun i hi => ?_⟩
  have hss : (univ.filter fun i => hA.eigenvalues i < t) ∪
      (univ.filter fun i => t < hA.eigenvalues i) ⊂ univ := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, fun h => ?_⟩
    have : i ∈ (univ.filter fun i => hA.eigenvalues i < t) ∪
        (univ.filter fun i => t < hA.eigenvalues i) := by rw [h]; exact mem_univ i
    simp [hi] at this
  have := Finset.card_lt_card hss
  rw [Finset.card_univ] at this
  omega

open RealFP.Mat in
/-- `count_of_signs` with `Z = X D`, `D = diag(d)`, `d > 0`, stated on `N = Xᵀ (A - t I) X`:
    row `i` is positive if `Σ_{l≠i} |N_il| d_l < d_i N_ii`, negative if
    `Σ_{l≠i} |N_il| d_l < -(d_i N_ii)`. -/
theorem count_of_signs_scaled {A : Matrix n n ℝ} (hA : A.IsHermitian) (X : Matrix n n ℝ)
    (d : n → ℝ) (hd : ∀ i, 0 < d i) (t : ℝ) (s : n → Bool)
    (hpos : ∀ i, s i = true →
      ∑ l, (if l = i then 0 else |(Xᵀ * (A - t • 1) * X) i l| * d l) <
        d i * (Xᵀ * (A - t • 1) * X) i i)
    (hneg : ∀ i, s i = false →
      ∑ l, (if l = i then 0 else |(Xᵀ * (A - t • 1) * X) i l| * d l) <
        -(d i * (Xᵀ * (A - t • 1) * X) i i)) :
    (univ.filter fun i => hA.eigenvalues i < t).card = (univ.filter fun i => s i = false).card ∧
    (univ.filter fun i => t < hA.eigenvalues i).card = (univ.filter fun i => s i = true).card ∧
    ∀ i, hA.eigenvalues i ≠ t := by
  set N := Xᵀ * (A - t • 1) * X
  have hK : (X * diagonal d)ᵀ * (A - t • 1) * (X * diagonal d) = diagonal d * N * diagonal d := by
    simp only [N, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
  have hKe : ∀ i l, ((X * diagonal d)ᵀ * (A - t • 1) * (X * diagonal d)) i l =
      d i * N i l * d l := fun i l => by
    rw [hK, mul_diagonal, diagonal_mul]
  have hoff : ∀ i, offSum ((X * diagonal d)ᵀ * (A - t • 1) * (X * diagonal d)) i =
      d i * ∑ l, (if l = i then 0 else |N i l| * d l) := fun i => by
    simp only [offSum, hKe, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h : l = i
    · simp [h]
    · simp only [h, ite_false, abs_mul, abs_of_pos (hd i), abs_of_pos (hd l)]; ring
  refine count_of_signs hA (X * diagonal d) t s (fun i hi => ?_) (fun i hi => ?_)
  · rw [hoff, hKe]
    have := mul_lt_mul_of_pos_left (hpos i hi) (hd i)
    linarith
  · rw [hoff, hKe]
    have := mul_lt_mul_of_pos_left (hneg i hi) (hd i)
    linarith

/-! ### Eigenvector bound (Davis–Kahan / `sin θ` type, residual over gap) -/

/-- If every eigenvalue other than `λ_{i₀}` is at distance `≥ g` from `ρ`, there is an
    eigenvector `v` for `λ_{i₀}` (the projection of `x` on its eigenvector) with
    `g² ‖x - v‖² ≤ ‖A x - ρ x‖²`. -/
theorem evec_bound {A : Matrix n n ℝ} (hA : A.IsHermitian) (x : n → ℝ) (ρ g : ℝ) (i0 : n)
    (hgap : ∀ i, i ≠ i0 → g ≤ |hA.eigenvalues i - ρ|) (hg : 0 ≤ g) :
    ∃ v : n → ℝ, A *ᵥ v = hA.eigenvalues i0 • v ∧
      g ^ 2 * ((x - v) ⬝ᵥ (x - v)) ≤ (A *ᵥ x - ρ • x) ⬝ᵥ (A *ᵥ x - ρ • x) := by
  set U := eU hA
  set y := star U *ᵥ x
  set sv : n → ℝ := Pi.single i0 (y i0)
  have hx : x = U *ᵥ y := by simp only [y, mulVec_mulVec, U, eU_mul_star, one_mulVec]
  refine ⟨U *ᵥ sv, ?_, ?_⟩
  · have hd : diagonal hA.eigenvalues *ᵥ sv = hA.eigenvalues i0 • sv := by
      ext j
      rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      by_cases hj : j = i0
      · subst hj; rfl
      · simp [sv, Pi.single_apply, hj]
    rw [mulVec_mulVec, A_mul_eU, ← mulVec_mulVec, hd, mulVec_smul]
  · have e1 : x - U *ᵥ sv = U *ᵥ (y - sv) := by
      rw [mulVec_sub, ← hx]
    have e2 : A *ᵥ x - ρ • x = U *ᵥ (diagonal hA.eigenvalues *ᵥ y - ρ • y) := by
      conv_lhs => rw [hx]
      rw [mulVec_mulVec, A_mul_eU, ← mulVec_mulVec, mulVec_sub, mulVec_smul]
    rw [e1, e2, dot_eU, dot_eU]
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [Pi.sub_apply, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hj : j = i0
    · subst hj
      simp only [sv, Pi.single_eq_same, sub_self, mul_zero]
      exact mul_self_nonneg _
    · have hs : sv j = 0 := by simp [sv, Pi.single_apply, hj]
      rw [hs, sub_zero]
      have h1 := hgap j hj
      have h2 : g ^ 2 ≤ (hA.eigenvalues j - ρ) ^ 2 := by
        rw [← sq_abs (hA.eigenvalues j - ρ)]
        exact pow_le_pow_left₀ hg h1 2
      have h3 : (hA.eigenvalues j * y j - ρ * y j) * (hA.eigenvalues j * y j - ρ * y j) =
          (hA.eigenvalues j - ρ) ^ 2 * (y j * y j) := by ring
      rw [h3]
      exact mul_le_mul_of_nonneg_right h2 (mul_self_nonneg _)

end RealFP.Lin
