/-
Copyright (c) 2027 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Verified time-evolution enclosures for the 1D viscous Burgers equation on the circle [0, 2π]:
  u_t + u u_x = ν u_xx,   ν > 0,   u(x, t) = ∑_{k ≥ 1} a_k(t) sin(k x)  (odd periodic).

The infinite Fourier sine system is:
  a_k'(t) = -ν k² a_k(t) + (k/2) ∑_{j ≥ 1} a_j(t) a_{j+k}(t) - (k/4) ∑_{j=1}^{k-1} a_j(t) a_{k-j}(t).

We use Zgliczyński-style self-consistent bounds:
* Finite Galerkin block `1 ≤ k ≤ N` enclosed with 1st- and 2nd-order Duhamel
  (exponential-integrator) interval steps, eliminating stiffness from `-ν k²`.
* Infinite tail `k > N` enclosed by the self-consistent algebraic bound `|a_k(t)| ≤ C / k^s`
  (`s ≥ 2`), verified on every time step and coupled into the finite block as a rigorous
  interval perturbation `[-ρ_k, ρ_k]`.

Main theorem: `RealFP.burgers_sound`, stated for the **full infinite Fourier system**.
-/
import RealFPMathlib.PDE.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

open Interval64 Interval64.Spec Interval64.KF
open Interval64Proofs.FloatBits
open Set BigOperators

noncomputable section

namespace RealFP.PDE

/-! ### Elementary tail-sum bound -/

/-- For `j ≥ 2` and `s ≥ 2`, `(s - 1) / j^s ≤ 1 / (j - 1)^(s - 1) - 1 / j^(s - 1)`. -/
theorem inv_pow_le_diff {j s : ℕ} (hj : 2 ≤ j) (hs : 2 ≤ s) :
    ((s - 1 : ℕ) : ℝ) / (j : ℝ) ^ s ≤
      1 / ((j - 1 : ℕ) : ℝ) ^ (s - 1) - 1 / (j : ℝ) ^ (s - 1) := by
  have hj1_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by
    have : 1 ≤ j - 1 := by omega
    exact_mod_cast (by omega : 0 < j - 1)
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
  set m := s - 1
  have hm : 1 ≤ m := by omega
  have hs_eq : s = m + 1 := by omega
  -- Key algebraic bound: m * (j - 1)^(m - 1) ≤ j^m - (j - 1)^m
  have hgeom : (m : ℝ) * ((j - 1 : ℕ) : ℝ) ^ (m - 1) ≤
      (j : ℝ) ^ m - ((j - 1 : ℕ) : ℝ) ^ m := by
    have hsub : (j : ℝ) - ((j - 1 : ℕ) : ℝ) = 1 := by rw [hcast]; ring
    have hfac : (j : ℝ) ^ m - ((j - 1 : ℕ) : ℝ) ^ m =
        ∑ r ∈ Finset.range m, (j : ℝ) ^ r * ((j - 1 : ℕ) : ℝ) ^ (m - 1 - r) := by
      have := geom_sum₂_mul (j : ℝ) ((j - 1 : ℕ) : ℝ) m
      rw [hsub, mul_one] at this
      exact this.symm
    rw [hfac]
    have hle : ∀ r ∈ Finset.range m,
        ((j - 1 : ℕ) : ℝ) ^ (m - 1) ≤ (j : ℝ) ^ r * ((j - 1 : ℕ) : ℝ) ^ (m - 1 - r) := by
      intro r hr
      have hrm : r ≤ m - 1 := by
        have := Finset.mem_range.1 hr; omega
      have h1 : ((j - 1 : ℕ) : ℝ) ^ r ≤ (j : ℝ) ^ r := by
        gcongr; omega
      calc ((j - 1 : ℕ) : ℝ) ^ (m - 1)
          = ((j - 1 : ℕ) : ℝ) ^ (r + (m - 1 - r)) := by congr 1; omega
        _ = ((j - 1 : ℕ) : ℝ) ^ r * ((j - 1 : ℕ) : ℝ) ^ (m - 1 - r) := pow_add _ _ _
        _ ≤ (j : ℝ) ^ r * ((j - 1 : ℕ) : ℝ) ^ (m - 1 - r) := by gcongr
    calc (m : ℝ) * ((j - 1 : ℕ) : ℝ) ^ (m - 1)
        = ∑ _r ∈ Finset.range m, ((j - 1 : ℕ) : ℝ) ^ (m - 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ r ∈ Finset.range m, (j : ℝ) ^ r * ((j - 1 : ℕ) : ℝ) ^ (m - 1 - r) :=
            Finset.sum_le_sum hle
  -- Now divide by (j - 1)^m * j^m and use (j - 1) ≤ j
  have hden1 : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) ^ m := pow_pos hj1_pos m
  have hden2 : (0 : ℝ) < (j : ℝ) ^ m := pow_pos hj_pos m
  have hrhs : 1 / ((j - 1 : ℕ) : ℝ) ^ m - 1 / (j : ℝ) ^ m =
      ((j : ℝ) ^ m - ((j - 1 : ℕ) : ℝ) ^ m) / (((j - 1 : ℕ) : ℝ) ^ m * (j : ℝ) ^ m) := by
    field_simp
  rw [hrhs, hs_eq, pow_succ]
  have h1 : (m : ℝ) / ((j : ℝ) ^ m * (j : ℝ)) ≤
      (m : ℝ) / (((j - 1 : ℕ) : ℝ) * (j : ℝ) ^ m) := by
    rw [mul_comm ((j : ℝ) ^ m) (j : ℝ)]
    gcongr
    omega
  have h2 : (m : ℝ) / (((j - 1 : ℕ) : ℝ) * (j : ℝ) ^ m) =
      ((m : ℝ) * ((j - 1 : ℕ) : ℝ) ^ (m - 1)) / (((j - 1 : ℕ) : ℝ) ^ m * (j : ℝ) ^ m) := by
    have hm1 : ((j - 1 : ℕ) : ℝ) ^ m = ((j - 1 : ℕ) : ℝ) * ((j - 1 : ℕ) : ℝ) ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    rw [hm1]
    have hne : ((j - 1 : ℕ) : ℝ) ^ (m - 1) ≠ 0 := (pow_pos hj1_pos _).ne'
    field_simp
  calc (m : ℝ) / ((j : ℝ) ^ m * (j : ℝ))
      ≤ (m : ℝ) / (((j - 1 : ℕ) : ℝ) * (j : ℝ) ^ m) := h1
    _ = ((m : ℝ) * ((j - 1 : ℕ) : ℝ) ^ (m - 1)) / (((j - 1 : ℕ) : ℝ) ^ m * (j : ℝ) ^ m) := h2
    _ ≤ ((j : ℝ) ^ m - ((j - 1 : ℕ) : ℝ) ^ m) / (((j - 1 : ℕ) : ℝ) ^ m * (j : ℝ) ^ m) := by
          gcongr

/-- Tail-sum bound: for `N ≥ 1` and `s ≥ 2`,
`∑'_{j} (if N + 1 ≤ j then 1 / j^s else 0) ≤ 1 / ((s - 1) * N^(s - 1))`. -/
theorem tsum_tail_inv_pow {N s : ℕ} (hN : 1 ≤ N) (hs : 2 ≤ s) :
    Summable (fun j : ℕ => if N + 1 ≤ j then (1 : ℝ) / (j : ℝ) ^ s else 0) ∧
    (∑' j : ℕ, if N + 1 ≤ j then (1 : ℝ) / (j : ℝ) ^ s else 0) ≤
      1 / (((s - 1 : ℕ) : ℝ) * (N : ℝ) ^ (s - 1)) := by
  have hs1_pos : (0 : ℝ) < ((s - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < s - 1)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set f : ℕ → ℝ := fun j => if N + 1 ≤ j then (1 : ℝ) / (j : ℝ) ^ s else 0
  have hf_nonneg : ∀ j, 0 ≤ f j := fun j => by
    simp only [f]; split_ifs <;> positivity
  -- Partial sum bound over any Finset F
  have hfin_bound : ∀ F : Finset ℕ, ∑ j ∈ F, f j ≤ 1 / (((s - 1 : ℕ) : ℝ) * (N : ℝ) ^ (s - 1)) := by
    intro F
    set M := F.sup id + N + 1
    have hsub : F ⊆ Finset.range (M + 1) := by
      intro j hj
      rw [Finset.mem_range]
      have : j ≤ F.sup id := Finset.le_sup (f := id) hj
      omega
    have h1 : ∑ j ∈ F, f j ≤ ∑ j ∈ Finset.range (M + 1), f j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hf_nonneg j)
    -- Rewrite ∑_{j ≤ M} f j = ∑_{r < M - N} 1 / (N + 1 + r)^s
    have h2 : ∑ j ∈ Finset.range (M + 1), f j =
        ∑ r ∈ Finset.range (M - N), (1 : ℝ) / ((N + 1 + r : ℕ) : ℝ) ^ s := by
      have hsplit : Finset.range (M + 1) = Finset.range (N + 1) ∪ Finset.Ico (N + 1) (M + 1) := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_union]
      · have hzero : ∑ j ∈ Finset.range (N + 1), f j = 0 := by
          apply Finset.sum_eq_zero; intro j hj
          simp only [Finset.mem_range] at hj
          simp only [f, show ¬(N + 1 ≤ j) by omega, ↓reduceIte]
        rw [hzero, zero_add]
        refine Finset.sum_nbij (fun j => j - (N + 1)) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Ico] at hj; simp only [Finset.mem_range]; omega
        · intro j1 hj1 j2 hj2 heq; simp only [Finset.mem_coe, Finset.mem_Ico] at hj1 hj2; dsimp only at heq; omega
        · intro r hr; simp only [Finset.mem_coe, Finset.mem_range] at hr
          exact ⟨N + 1 + r, by simp only [Finset.mem_coe, Finset.mem_Ico]; omega, by dsimp only; omega⟩
        · intro j hj; simp only [Finset.mem_Ico] at hj
          simp only [f, hj.1, ↓reduceIte]
          have hj_eq : N + 1 + (j - (N + 1)) = j := by omega
          rw [hj_eq]
      · rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
    -- Telescope ∑_{r < K} ((s-1) / (N+1+r)^s) ≤ 1 / N^(s-1) - 1 / (N+K)^(s-1) ≤ 1 / N^(s-1)
    have htele : ∀ K : ℕ,
        ∑ r ∈ Finset.range K, ((s - 1 : ℕ) : ℝ) / ((N + 1 + r : ℕ) : ℝ) ^ s ≤
          1 / (N : ℝ) ^ (s - 1) - 1 / ((N + K : ℕ) : ℝ) ^ (s - 1) := by
      intro K
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ]
        have hstep := inv_pow_le_diff (j := N + 1 + K) (s := s) (by omega) hs
        have hsub1 : N + 1 + K - 1 = N + K := by omega
        have hadd1 : N + (K + 1) = N + 1 + K := by omega
        rw [hsub1] at hstep
        rw [hadd1]
        linarith
    have hK := htele (M - N)
    have hmul : ((s - 1 : ℕ) : ℝ) * ∑ r ∈ Finset.range (M - N), (1 : ℝ) / ((N + 1 + r : ℕ) : ℝ) ^ s =
        ∑ r ∈ Finset.range (M - N), ((s - 1 : ℕ) : ℝ) / ((N + 1 + r : ℕ) : ℝ) ^ s := by
      rw [Finset.mul_sum]; congr 1; ext r; ring
    have hnonneg_last : (0 : ℝ) ≤ 1 / ((N + (M - N) : ℕ) : ℝ) ^ (s - 1) := by positivity
    have h3 : ((s - 1 : ℕ) : ℝ) * ∑ r ∈ Finset.range (M - N), (1 : ℝ) / ((N + 1 + r : ℕ) : ℝ) ^ s ≤
        1 / (N : ℝ) ^ (s - 1) := by linarith
    have h4 : ∑ r ∈ Finset.range (M - N), (1 : ℝ) / ((N + 1 + r : ℕ) : ℝ) ^ s ≤
        1 / (((s - 1 : ℕ) : ℝ) * (N : ℝ) ^ (s - 1)) := by
      rw [le_div_iff₀ (mul_pos hs1_pos (pow_pos hN_pos _))]
      have := (le_div_iff₀ (pow_pos hN_pos (s - 1))).1 h3
      linarith
    linarith
  have hsum : Summable f := summable_of_sum_le hf_nonneg hfin_bound
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin_bound⟩

/-! ### Exact infinite Fourier-Burgers ODE system -/

/-- Finite-mode Burgers nonlinearity for mode `k` (using modes `1 .. N`). -/
def burgersFinN (N : ℕ) (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) / 2) * ∑ j ∈ Finset.Icc 1 (N - k), a j * a (j + k) -
  ((k : ℝ) / 4) * ∑ j ∈ Finset.Icc 1 (k - 1), a j * a (k - j)

/-- Tail perturbation to mode `k` (`1 ≤ k ≤ N`) from modes `j + k > N`. -/
def burgersTailR (N : ℕ) (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) / 2) * ∑' j : ℕ, if N - k + 1 ≤ j then a j * a (j + k) else 0

/-- Full infinite Burgers nonlinearity for any mode `k ≥ 1`. -/
def burgersNonlin (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) / 2) * (∑' j : ℕ, if 1 ≤ j then a j * a (j + k) else 0) -
  ((k : ℝ) / 4) * ∑ j ∈ Finset.Icc 1 (k - 1), a j * a (k - j)

/-- Full infinite Burgers RHS for mode `k ≥ 1`: `-ν k² a_k + N_k(a)`. -/
def burgersRHS (ν : ℝ) (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  -ν * (k : ℝ) ^ 2 * a k + burgersNonlin a k

/-- A solution of the infinite Fourier-sine Burgers system on `[t0, t1]`. -/
structure IsBurgersSol (ν : ℝ) (a : ℝ → ℕ → ℝ) (t0 t1 : ℝ) : Prop where
  summable : ∀ t ∈ Icc t0 t1, ∀ k ≥ 1, Summable (fun j : ℕ => if 1 ≤ j then a t j * a t (j + k) else 0)
  deriv : ∀ t ∈ Icc t0 t1, ∀ k ≥ 1, HasDerivAt (fun s => a s k) (burgersRHS ν (a t) k) t

/-- Splitting `burgersNonlin` into finite + tail for `1 ≤ k ≤ N`. -/
theorem burgersNonlin_eq_fin_add_tail {N k : ℕ} {a : ℕ → ℝ} (_hk1 : 1 ≤ k) (_hkN : k ≤ N)
    (hsum : Summable (fun j : ℕ => if 1 ≤ j then a j * a (j + k) else 0)) :
    burgersNonlin a k = burgersFinN N a k + burgersTailR N a k := by
  unfold burgersNonlin burgersFinN burgersTailR
  suffices h : (∑' j : ℕ, if 1 ≤ j then a j * a (j + k) else 0) =
      (∑ j ∈ Finset.Icc 1 (N - k), a j * a (j + k)) +
      (∑' j : ℕ, if N - k + 1 ≤ j then a j * a (j + k) else 0) by
    rw [h]; ring
  set g : ℕ → ℝ := fun j => if 1 ≤ j then a j * a (j + k) else 0
  set g1 : ℕ → ℝ := fun j => if j ∈ Finset.Icc 1 (N - k) then a j * a (j + k) else 0
  set g2 : ℕ → ℝ := fun j => if N - k + 1 ≤ j then a j * a (j + k) else 0
  have hpt : ∀ j, g j = g1 j + g2 j := by
    intro j
    simp only [g, g1, g2, Finset.mem_Icc]
    by_cases h1 : 1 ≤ j
    · by_cases h2 : j ≤ N - k
      · have h3 : ¬(N - k + 1 ≤ j) := by omega
        simp [h1, h2, h3]
      · have h3 : N - k + 1 ≤ j := by omega
        simp [h1, h2, h3]
    · have h3 : ¬(N - k + 1 ≤ j) := by omega
      simp [h1, h3]
  have hsum1 : Summable g1 := summable_of_ne_finset_zero (s := Finset.Icc 1 (N - k)) (fun j hj => by
    simp only [g1, ite_eq_right_iff]; intro h; exact absurd h hj)
  have hsum2 : Summable g2 := by
    have : g2 = fun j => g j - g1 j := funext fun j => by linarith [hpt j]
    rw [this]; exact hsum.sub hsum1
  have htsum_eq : ∑' j, g j = (∑' j, g1 j) + ∑' j, g2 j := by
    rw [show g = fun j => g1 j + g2 j from funext hpt]
    exact hsum1.tsum_add hsum2
  rw [htsum_eq]
  congr 1
  rw [tsum_eq_sum (s := Finset.Icc 1 (N - k)) (fun j hj => by simp only [g1, ite_eq_right_iff]; intro h; exact absurd h hj)]
  apply Finset.sum_congr rfl
  intro j hj; simp only [g1, ite_eq_left_iff]; intro h; exact absurd hj h

/-! ### Executable `KI` Burgers checker -/

/-- 1-based lookup into a length-`N` list of `KI`s. -/
def getM (L : List KI) (k : ℕ) : KI := L.getD (k - 1) ⟨0, 0⟩

/-- Sum of a list of `KI`s. -/
def sumK (L : List KI) : KI := L.foldl KI.add ⟨0, 0⟩

theorem memK_sumK {ι : Type*} (l : List ι) (f : ι → ℝ) (F : ι → KI)
    (h : ∀ x ∈ l, MemK (f x) (F x)) :
    MemK (l.map f).sum (sumK (l.map F)) := by
  unfold sumK
  suffices ∀ (accR : ℝ) (accK : KI), MemK accR accK →
      MemK (accR + (l.map f).sum) (List.foldl KI.add accK (l.map F)) by
    simpa using this 0 ⟨0, 0⟩ memK_zero
  induction l with
  | nil => intro accR accK hacc; simpa using hacc
  | cons a rest ih =>
    intro accR accK hacc
    simp only [List.map_cons, List.sum_cons, List.foldl_cons]
    have ha := h a (by simp)
    have hnext := ih (fun x hx => h x (by simp [hx])) (accR + f a) (KI.add accK (F a))
      (memK_add hacc ha)
    simpa [add_assoc] using hnext

/-- Helper: sum over `Finset.Icc a b` equals `(List.range (b + 1 - a)).map (fun r => f (a + r))`.sum. -/
theorem sum_Icc_eq_list_sum (a b : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc a b, f j = ((List.range (b + 1 - a)).map (fun r => f (a + r))).sum := by
  by_cases h : b < a
  · have h1 : Finset.Icc a b = ∅ := Finset.Icc_eq_empty (by omega)
    have h2 : b + 1 - a = 0 := by omega
    simp [h1, h2]
  · push Not at h
    set n := b + 1 - a with hn
    have hb : b = a + n - 1 := by omega
    clear_value n
    induction n generalizing b with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        have hba : b = a := by omega
        subst hba; simp
      | succ m' =>
        have hb' : b = a + (m' + 1) := by omega
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        have hsplit : Finset.Icc a b = insert b (Finset.Icc a (b - 1)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        rw [ih (b - 1) (by omega) (by omega) (by omega), add_comm]
        have : a + (m' + 1) = b := by omega
        rw [this]


/-! ### Additional `KI` arithmetic helpers for Burgers -/

/-- Natural number as a kernel interval. -/
def kiNat (n : ℕ) : KI := KI.ofRat (n : ℚ)

theorem memK_kiNat (n : ℕ) : MemK (n : ℝ) (kiNat n) := by
  simpa [kiNat] using memK_ofRat (n : ℚ)

/-- Natural-number power of a kernel interval. -/
def kiPow (X : KI) : ℕ → KI
  | 0 => KI.one
  | n + 1 => KI.mul X (kiPow X n)

theorem memK_kiPow {x : ℝ} {X : KI} (hx : MemK x X) : ∀ n : ℕ, MemK (x ^ n) (kiPow X n)
  | 0 => by simpa [kiPow] using memK_one
  | n + 1 => by
      rw [pow_succ', kiPow]
      exact memK_mul hx (memK_kiPow hx n)

theorem memK_max_hull {x y : ℝ} {A B : KI} (hx : MemK x A) (hy : MemK y B) :
    MemK (max x y) (KI.hull A B) := by
  rcases max_choice x y with h | h <;> rw [h]
  · exact memK_hull_left hx hy.1
  · exact memK_hull_right hx.1 hy

/-- Non-negative upper bound extracted from `MemK r R`: `|x| ≤ r` and `MemK r R` implies
`MemK x (symK R)`. -/
theorem memK_symK_of_abs_le {x r : ℝ} {R : KI} (hr : MemK r R) (hx : |x| ≤ r) :
    MemK x (symK R) :=
  memK_symK hr hx

/-- Fold `KI.hull` over a list starting from `init`, enclosing the max of all elements. -/
def maxListK (init : KI) (L : List KI) : KI := L.foldl KI.hull init

theorem memK_maxListK {ι : Type*} (l : List ι) (f : ι → ℝ) (F : ι → KI)
    (initR : ℝ) (initK : KI) (hinit : MemK initR initK)
    (h : ∀ x ∈ l, MemK (f x) (F x)) :
    ∃ M : ℝ, MemK M (maxListK initK (l.map F)) ∧ initR ≤ M ∧ ∀ x ∈ l, f x ≤ M := by
  unfold maxListK
  induction l generalizing initR initK with
  | nil => exact ⟨initR, hinit, le_rfl, fun x hx => by simp at hx⟩
  | cons a rest ih =>
    simp only [List.map_cons, List.foldl_cons]
    have ha := h a (by simp)
    obtain ⟨M, hMK, hle1, hle2⟩ := ih (max initR (f a)) (KI.hull initK (F a))
      (memK_max_hull hinit ha) (fun x hx => h x (by simp [hx]))
    refine ⟨M, hMK, le_trans (le_max_left _ _) hle1, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hrest
    · exact le_trans (le_max_right _ _) hle1
    · exact hle2 x hrest

/-- `MemK` of an absolute value using `absMaxK`. -/
theorem memK_absMaxK {x : ℝ} {X : KI} (hx : MemK x X) : MemK |x| (absMaxK X) :=
  memK_abs hx

/-! ### Executable `KI` Burgers nonlinearity, derivative, and tail bounds -/

/-- Finite-mode Burgers nonlinearity in `KI`. -/
def burgersFinNK (N : ℕ) (X : List KI) (k : ℕ) : KI :=
  let s1 := sumK ((List.range (N - k)).map fun r =>
    KI.mul (getM X (1 + r)) (getM X (1 + r + k)))
  let s2 := sumK ((List.range (k - 1)).map fun r =>
    KI.mul (getM X (1 + r)) (getM X (k - (1 + r))))
  KI.sub (KI.mul (KI.ofRat ((k : ℚ) / 2)) s1) (KI.mul (KI.ofRat ((k : ℚ) / 4)) s2)

theorem memK_burgersFinNK {N k : ℕ} {a : ℕ → ℝ} {X : List KI}
    (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hX : ∀ j ∈ Finset.Icc 1 N, MemK (a j) (getM X j)) :
    MemK (burgersFinN N a k) (burgersFinNK N X k) := by
  unfold burgersFinN burgersFinNK
  have hs1 : MemK (∑ j ∈ Finset.Icc 1 (N - k), a j * a (j + k))
      (sumK ((List.range (N - k)).map fun r =>
        KI.mul (getM X (1 + r)) (getM X (1 + r + k)))) := by
    rw [sum_Icc_eq_list_sum]
    have hlen : N - k + 1 - 1 = N - k := by omega
    rw [hlen]
    exact memK_sumK (List.range (N - k)) (fun r => a (1 + r) * a (1 + r + k))
      (fun r => KI.mul (getM X (1 + r)) (getM X (1 + r + k))) fun r hr => by
        rw [List.mem_range] at hr
        exact memK_mul (hX (1 + r) (by simp only [Finset.mem_Icc]; omega))
          (hX (1 + r + k) (by simp only [Finset.mem_Icc]; omega))
  have hs2 : MemK (∑ j ∈ Finset.Icc 1 (k - 1), a j * a (k - j))
      (sumK ((List.range (k - 1)).map fun r =>
        KI.mul (getM X (1 + r)) (getM X (k - (1 + r))))) := by
    rw [sum_Icc_eq_list_sum]
    have hlen : k - 1 + 1 - 1 = k - 1 := by omega
    rw [hlen]
    exact memK_sumK (List.range (k - 1)) (fun r => a (1 + r) * a (k - (1 + r)))
      (fun r => KI.mul (getM X (1 + r)) (getM X (k - (1 + r)))) fun r hr => by
        rw [List.mem_range] at hr
        exact memK_mul (hX (1 + r) (by simp only [Finset.mem_Icc]; omega))
          (hX (k - (1 + r)) (by simp only [Finset.mem_Icc]; omega))
  have hc1 : MemK ((k : ℝ) / 2) (KI.ofRat ((k : ℚ) / 2)) := by
    simpa using memK_ofRat ((k : ℚ) / 2)
  have hc2 : MemK ((k : ℝ) / 4) (KI.ofRat ((k : ℚ) / 4)) := by
    simpa using memK_ofRat ((k : ℚ) / 4)
  exact memK_sub (memK_mul hc1 hs1) (memK_mul hc2 hs2)

/-- Time derivative of the finite-mode Burgers nonlinearity. -/
def burgersFinNDeriv (N : ℕ) (a da : ℕ → ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) / 2) * ∑ j ∈ Finset.Icc 1 (N - k), (da j * a (j + k) + a j * da (j + k)) -
  ((k : ℝ) / 4) * ∑ j ∈ Finset.Icc 1 (k - 1), (da j * a (k - j) + a j * da (k - j))

theorem hasDerivAt_burgersFinN {N k : ℕ} {a da : ℝ → ℕ → ℝ} {t : ℝ}
    (ha : ∀ j ∈ Finset.Icc 1 N, HasDerivAt (fun s => a s j) (da t j) t)
    (hkN : k ≤ N) :
    HasDerivAt (fun s => burgersFinN N (a s) k) (burgersFinNDeriv N (a t) (da t) k) t := by
  unfold burgersFinN burgersFinNDeriv
  have h1 : HasDerivAt (fun s => ∑ j ∈ Finset.Icc 1 (N - k), a s j * a s (j + k))
      (∑ j ∈ Finset.Icc 1 (N - k), (da t j * a t (j + k) + a t j * da t (j + k))) t := by
    have := HasDerivAt.fun_sum (u := Finset.Icc 1 (N - k))
      (A := fun j s => a s j * a s (j + k))
      (A' := fun j => da t j * a t (j + k) + a t j * da t (j + k))
      (x := t) fun j hj => by
        simp only [Finset.mem_Icc] at hj
        exact (ha j (by simp only [Finset.mem_Icc]; omega)).mul
          (ha (j + k) (by simp only [Finset.mem_Icc]; omega))
    exact this
  have h2 : HasDerivAt (fun s => ∑ j ∈ Finset.Icc 1 (k - 1), a s j * a s (k - j))
      (∑ j ∈ Finset.Icc 1 (k - 1), (da t j * a t (k - j) + a t j * da t (k - j))) t := by
    have := HasDerivAt.fun_sum (u := Finset.Icc 1 (k - 1))
      (A := fun j s => a s j * a s (k - j))
      (A' := fun j => da t j * a t (k - j) + a t j * da t (k - j))
      (x := t) fun j hj => by
        simp only [Finset.mem_Icc] at hj
        exact (ha j (by simp only [Finset.mem_Icc]; omega)).mul
          (ha (k - j) (by simp only [Finset.mem_Icc]; omega))
    exact this
  exact (h1.const_mul ((k : ℝ) / 2)).sub (h2.const_mul ((k : ℝ) / 4))

/-- Kernel interval enclosure of `burgersFinNDeriv`. -/
def burgersFinNDerivK (N : ℕ) (B dB : List KI) (k : ℕ) : KI :=
  let s1 := sumK ((List.range (N - k)).map fun r =>
    KI.add (KI.mul (getM dB (1 + r)) (getM B (1 + r + k)))
           (KI.mul (getM B (1 + r)) (getM dB (1 + r + k))))
  let s2 := sumK ((List.range (k - 1)).map fun r =>
    KI.add (KI.mul (getM dB (1 + r)) (getM B (k - (1 + r))))
           (KI.mul (getM B (1 + r)) (getM dB (k - (1 + r)))))
  KI.sub (KI.mul (KI.ofRat ((k : ℚ) / 2)) s1) (KI.mul (KI.ofRat ((k : ℚ) / 4)) s2)

theorem memK_burgersFinNDerivK {N k : ℕ} {a da : ℕ → ℝ} {B dB : List KI}
    (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hB : ∀ j ∈ Finset.Icc 1 N, MemK (a j) (getM B j))
    (hdB : ∀ j ∈ Finset.Icc 1 N, MemK (da j) (getM dB j)) :
    MemK (burgersFinNDeriv N a da k) (burgersFinNDerivK N B dB k) := by
  unfold burgersFinNDeriv burgersFinNDerivK
  have hs1 : MemK (∑ j ∈ Finset.Icc 1 (N - k), (da j * a (j + k) + a j * da (j + k)))
      (sumK ((List.range (N - k)).map fun r =>
        KI.add (KI.mul (getM dB (1 + r)) (getM B (1 + r + k)))
               (KI.mul (getM B (1 + r)) (getM dB (1 + r + k))))) := by
    rw [sum_Icc_eq_list_sum]
    have hlen : N - k + 1 - 1 = N - k := by omega
    rw [hlen]
    exact memK_sumK (List.range (N - k))
      (fun r => da (1 + r) * a (1 + r + k) + a (1 + r) * da (1 + r + k))
      (fun r => KI.add (KI.mul (getM dB (1 + r)) (getM B (1 + r + k)))
                       (KI.mul (getM B (1 + r)) (getM dB (1 + r + k)))) fun r hr => by
        rw [List.mem_range] at hr
        exact memK_add
          (memK_mul (hdB (1 + r) (by simp only [Finset.mem_Icc]; omega))
                    (hB (1 + r + k) (by simp only [Finset.mem_Icc]; omega)))
          (memK_mul (hB (1 + r) (by simp only [Finset.mem_Icc]; omega))
                    (hdB (1 + r + k) (by simp only [Finset.mem_Icc]; omega)))
  have hs2 : MemK (∑ j ∈ Finset.Icc 1 (k - 1), (da j * a (k - j) + a j * da (k - j)))
      (sumK ((List.range (k - 1)).map fun r =>
        KI.add (KI.mul (getM dB (1 + r)) (getM B (k - (1 + r))))
               (KI.mul (getM B (1 + r)) (getM dB (k - (1 + r)))))) := by
    rw [sum_Icc_eq_list_sum]
    have hlen : k - 1 + 1 - 1 = k - 1 := by omega
    rw [hlen]
    exact memK_sumK (List.range (k - 1))
      (fun r => da (1 + r) * a (k - (1 + r)) + a (1 + r) * da (k - (1 + r)))
      (fun r => KI.add (KI.mul (getM dB (1 + r)) (getM B (k - (1 + r))))
                       (KI.mul (getM B (1 + r)) (getM dB (k - (1 + r))))) fun r hr => by
        rw [List.mem_range] at hr
        exact memK_add
          (memK_mul (hdB (1 + r) (by simp only [Finset.mem_Icc]; omega))
                    (hB (k - (1 + r)) (by simp only [Finset.mem_Icc]; omega)))
          (memK_mul (hB (1 + r) (by simp only [Finset.mem_Icc]; omega))
                    (hdB (k - (1 + r)) (by simp only [Finset.mem_Icc]; omega)))
  have hc1 : MemK ((k : ℝ) / 2) (KI.ofRat ((k : ℚ) / 2)) := by
    simpa using memK_ofRat ((k : ℚ) / 2)
  have hc2 : MemK ((k : ℝ) / 4) (KI.ofRat ((k : ℚ) / 4)) := by
    simpa using memK_ofRat ((k : ℚ) / 4)
  exact memK_sub (memK_mul hc1 hs1) (memK_mul hc2 hs2)

/-- Radius bound for the tail perturbation `burgersTailR N a k` (`1 ≤ k ≤ N`). -/
def burgersTailRadK (N s : ℕ) (B : List KI) (CK : KI) (k : ℕ) : KI :=
  let s1 := sumK ((List.range k).map fun r =>
    let j := N - k + 1 + r
    KI.div (KI.mul (absMaxK (getM B j)) CK) (kiPow (kiNat (j + k)) s))
  let t2 := KI.div (KI.mul CK CK)
    (KI.mul (kiPow (kiNat (N + 1 + k)) s) (KI.mul (kiNat (s - 1)) (kiPow (kiNat N) (s - 1))))
  KI.mul (KI.ofRat ((k : ℚ) / 2)) (KI.add s1 t2)

theorem memK_burgersTailR {N s k : ℕ} {a : ℕ → ℝ} {B : List KI} {C : ℝ} {CK : KI}
    (hN : 1 ≤ N) (hs : 2 ≤ s) (hk1 : 1 ≤ k) (hkN : k ≤ N) (hC : 0 < C)
    (hCK : MemK C CK)
    (hB : ∀ j ∈ Finset.Icc 1 N, MemK (a j) (getM B j))
    (htail : ∀ j, N < j → |a j| ≤ C / (j : ℝ) ^ s) :
    MemK (burgersTailR N a k) (symK (burgersTailRadK N s B CK k)) := by
  -- Bound |∑'_{j ≥ N - k + 1} a_j * a_{j+k}| by splitting j ∈ [N-k+1, N] and j ≥ N+1
  set g : ℕ → ℝ := fun j => if N - k + 1 ≤ j then a j * a (j + k) else 0
  set u : ℕ → ℝ := fun j =>
    if j ∈ Finset.Icc (N - k + 1) N then |a j| * C / ((j + k : ℕ) : ℝ) ^ s
    else if N + 1 ≤ j then (C * C / ((N + 1 + k : ℕ) : ℝ) ^ s) * (1 / (j : ℝ) ^ s)
    else 0
  have hts := tsum_tail_inv_pow hN hs
  have hdom : ∀ j, |g j| ≤ u j := by
    intro j
    simp only [g, u]
    by_cases h1 : N - k + 1 ≤ j
    · simp only [h1, ↓reduceIte, abs_mul]
      by_cases h2 : j ≤ N
      · have hmem : j ∈ Finset.Icc (N - k + 1) N := Finset.mem_Icc.2 ⟨h1, h2⟩
        simp only [hmem, ↓reduceIte]
        have hjk : N < j + k := by omega
        have hbound := htail (j + k) hjk
        calc |a j| * |a (j + k)|
            ≤ |a j| * (C / ((j + k : ℕ) : ℝ) ^ s) := by gcongr
          _ = |a j| * C / ((j + k : ℕ) : ℝ) ^ s := by ring
      · have hnot : j ∉ Finset.Icc (N - k + 1) N := by simp only [Finset.mem_Icc]; omega
        have hN1 : N + 1 ≤ j := by omega
        simp only [hnot, hN1, ↓reduceIte]
        have hj_tail := htail j (by omega)
        have hjk_tail := htail (j + k) (by omega)
        have hjk_le : C / ((j + k : ℕ) : ℝ) ^ s ≤ C / ((N + 1 + k : ℕ) : ℝ) ^ s := by
          gcongr
        calc |a j| * |a (j + k)|
            ≤ (C / (j : ℝ) ^ s) * (C / ((j + k : ℕ) : ℝ) ^ s) :=
              mul_le_mul hj_tail hjk_tail (abs_nonneg _) (by positivity)
          _ ≤ (C / (j : ℝ) ^ s) * (C / ((N + 1 + k : ℕ) : ℝ) ^ s) := by gcongr
          _ = (C * C / ((N + 1 + k : ℕ) : ℝ) ^ s) * (1 / (j : ℝ) ^ s) := by ring
    · simp only [h1, ↓reduceIte, abs_zero]
      split_ifs <;> positivity
  set u1 : ℕ → ℝ := fun j => if j ∈ Finset.Icc (N - k + 1) N then |a j| * C / ((j + k : ℕ) : ℝ) ^ s else 0
  set u2 : ℕ → ℝ := fun j => if N + 1 ≤ j then (C * C / ((N + 1 + k : ℕ) : ℝ) ^ s) * (1 / (j : ℝ) ^ s) else 0
  have hu_eq : ∀ j, u j = u1 j + u2 j := fun j => by
    simp only [u, u1, u2]
    by_cases hmem : j ∈ Finset.Icc (N - k + 1) N
    · have hN1 : ¬(N + 1 ≤ j) := by simp only [Finset.mem_Icc] at hmem; omega
      simp [hmem, hN1]
    · by_cases hN1 : N + 1 ≤ j
      · simp [hmem, hN1]
      · simp [hmem, hN1]
  have hu1_sum : Summable u1 :=
    summable_of_ne_finset_zero (s := Finset.Icc (N - k + 1) N) fun j hj => by
      simp only [u1, ite_eq_right_iff]; intro h; exact absurd h hj
  have hu2_eq : u2 = fun j => (C * C / ((N + 1 + k : ℕ) : ℝ) ^ s) *
      (if N + 1 ≤ j then (1 : ℝ) / (j : ℝ) ^ s else 0) := funext fun j => by
    simp only [u2]; split_ifs <;> ring
  have hu2_sum : Summable u2 := by
    rw [hu2_eq]; exact hts.1.mul_left _
  have hu_sum : Summable u := by
    rw [show u = fun j => u1 j + u2 j from funext hu_eq]
    exact hu1_sum.add hu2_sum
  have hg_norm_sum : Summable (fun j => ‖g j‖) :=
    Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => by simpa [Real.norm_eq_abs] using hdom j) hu_sum
  have habs_tsum : |∑' j, g j| ≤ ∑' j, u j := by
    calc |∑' j, g j| = ‖∑' j, g j‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' j, ‖g j‖ := norm_tsum_le_tsum_norm hg_norm_sum
      _ ≤ ∑' j, u j := hg_norm_sum.tsum_le_tsum (fun j => by simpa [Real.norm_eq_abs] using hdom j) hu_sum
  have htsum_u : ∑' j, u j ≤
      (∑ j ∈ Finset.Icc (N - k + 1) N, |a j| * C / ((j + k : ℕ) : ℝ) ^ s) +
      (C * C) / (((N + 1 + k : ℕ) : ℝ) ^ s * (((s - 1 : ℕ) : ℝ) * (N : ℝ) ^ (s - 1))) := by
    rw [show u = fun j => u1 j + u2 j from funext hu_eq, hu1_sum.tsum_add hu2_sum]
    have h1 : ∑' j, u1 j = ∑ j ∈ Finset.Icc (N - k + 1) N, |a j| * C / ((j + k : ℕ) : ℝ) ^ s := by
      rw [tsum_eq_sum (s := Finset.Icc (N - k + 1) N) fun j hj => by
        simp only [u1, ite_eq_right_iff]; intro h; exact absurd h hj]
      apply Finset.sum_congr rfl; intro j hj
      simp only [u1, ite_eq_left_iff]; intro h; exact absurd hj h
    have h2 : ∑' j, u2 j ≤ (C * C) / (((N + 1 + k : ℕ) : ℝ) ^ s * (((s - 1 : ℕ) : ℝ) * (N : ℝ) ^ (s - 1))) := by
      rw [hu2_eq, tsum_mul_left]
      calc (C * C / ((N + 1 + k : ℕ) : ℝ) ^ s) * (∑' j, if N + 1 ≤ j then (1 : ℝ) / (j : ℝ) ^ s else 0)
          ≤ (C * C / ((N + 1 + k : ℕ) : ℝ) ^ s) * (1 / (((s - 1 : ℕ) : ℝ) * (N : ℝ) ^ (s - 1))) := by
            gcongr; exact hts.2
        _ = (C * C) / (((N + 1 + k : ℕ) : ℝ) ^ s * (((s - 1 : ℕ) : ℝ) * (N : ℝ) ^ (s - 1))) := by ring
    linarith
  set radR := ((k : ℝ) / 2) *
    ((∑ j ∈ Finset.Icc (N - k + 1) N, |a j| * C / ((j + k : ℕ) : ℝ) ^ s) +
     (C * C) / (((N + 1 + k : ℕ) : ℝ) ^ s * (((s - 1 : ℕ) : ℝ) * (N : ℝ) ^ (s - 1))))
  have hrad_le : |burgersTailR N a k| ≤ radR := by
    unfold burgersTailR
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) / 2)]
    exact mul_le_mul_of_nonneg_left (le_trans habs_tsum htsum_u) (by positivity)
  have hrad_mem : MemK radR (burgersTailRadK N s B CK k) := by
    unfold radR burgersTailRadK
    have hs1_mem : MemK (∑ j ∈ Finset.Icc (N - k + 1) N, |a j| * C / ((j + k : ℕ) : ℝ) ^ s)
        (sumK ((List.range k).map fun r =>
          KI.div (KI.mul (absMaxK (getM B (N - k + 1 + r))) CK) (kiPow (kiNat (N - k + 1 + r + k)) s))) := by
      rw [sum_Icc_eq_list_sum]
      have hlen : N + 1 - (N - k + 1) = k := by omega
      rw [hlen]
      exact memK_sumK (List.range k)
        (fun r => |a (N - k + 1 + r)| * C / ((N - k + 1 + r + k : ℕ) : ℝ) ^ s)
        (fun r => KI.div (KI.mul (absMaxK (getM B (N - k + 1 + r))) CK) (kiPow (kiNat (N - k + 1 + r + k)) s))
        fun r hr => by
          rw [List.mem_range] at hr
          have hpos : ((N - k + 1 + r + k : ℕ) : ℝ) ^ s ≠ 0 := by positivity
          exact memK_div
            (memK_mul (memK_absMaxK (hB (N - k + 1 + r) (by simp only [Finset.mem_Icc]; omega))) hCK)
            (memK_kiPow (memK_kiNat _) s) hpos
    have ht2_mem : MemK ((C * C) / (((N + 1 + k : ℕ) : ℝ) ^ s * (((s - 1 : ℕ) : ℝ) * (N : ℝ) ^ (s - 1))))
        (KI.div (KI.mul CK CK)
          (KI.mul (kiPow (kiNat (N + 1 + k)) s) (KI.mul (kiNat (s - 1)) (kiPow (kiNat N) (s - 1))))) := by
      have hs1_pos : (0 : ℝ) < ((s - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < s - 1)
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hden_ne : ((N + 1 + k : ℕ) : ℝ) ^ s * (((s - 1 : ℕ) : ℝ) * (N : ℝ) ^ (s - 1)) ≠ 0 := by positivity
      exact memK_div (memK_mul hCK hCK)
        (memK_mul (memK_kiPow (memK_kiNat _) s) (memK_mul (memK_kiNat _) (memK_kiPow (memK_kiNat _) (s - 1))))
        hden_ne
    have hc1 : MemK ((k : ℝ) / 2) (KI.ofRat ((k : ℚ) / 2)) := by
      simpa using memK_ofRat ((k : ℚ) / 2)
    exact memK_mul hc1 (memK_add hs1_mem ht2_mem)
  exact memK_symK hrad_mem hrad_le


/-! ### Tail isolation check (`k > N`) -/

/-- Executable tail-isolation check: certifies that for all `k > N`,
`k^(s-2) * |burgersNonlin a k| < ν * C` whenever `a_j ∈ B_j` (`1 ≤ j ≤ N`) and
`|a_j| ≤ C / j^s` (`j > N`). -/
def burgersTailIsoCheck (nuK : KI) (N s : ℕ) (B : List KI) (CK : KI) : Bool :=
  let Nhalf := (N + 2) / 2
  let tailL1 := KI.div CK (KI.mul (kiNat (s - 1)) (kiPow (kiNat N) (s - 1)))
  let L1 := KI.add (sumK ((List.range N).map fun r => absMaxK (getM B (1 + r)))) tailL1
  let L1_tail := KI.add (sumK ((List.range (N + 1 - Nhalf)).map fun r =>
    absMaxK (getM B (Nhalf + r)))) tailL1
  let D_half := maxListK CK ((List.range (N + 1 - Nhalf)).map fun r =>
    KI.mul (kiPow (kiNat (Nhalf + r)) s) (absMaxK (getM B (Nhalf + r))))
  let W_low := sumK ((List.range (Nhalf - 1)).map fun r =>
    let j := 1 + r
    KI.mul (absMaxK (getM B j)) (kiPow (KI.div (kiNat (N + 1)) (kiNat (N + 1 - j))) s))
  let t1 := KI.div (KI.mul CK L1) (kiNat 2)
  let t2 := KI.div (KI.mul D_half (KI.add W_low (KI.mul (kiNat (2 ^ s)) L1_tail))) (kiNat 2)
  let lhs := KI.div (KI.add t1 t2) (kiNat (N + 1))
  let rhs := KI.mul nuK CK
  ltK lhs rhs

/-- Helper: bound `∑'_{j ≥ 1} |a j|` and `∑_{j ∈ Icc m M} |a j|` using `tsum_tail_inv_pow`. -/
private theorem tsum_abs_le_L1 {N s : ℕ} {a : ℕ → ℝ} {C : ℝ}
    (hN : 1 ≤ N) (hs : 2 ≤ s) (hC : 0 < C)
    (htail : ∀ j, N < j → |a j| ≤ C / (j : ℝ) ^ s) :
    Summable (fun j : ℕ => if 1 ≤ j then |a j| else 0) ∧
    (∑' j : ℕ, if 1 ≤ j then |a j| else 0) ≤
      (∑ j ∈ Finset.Icc 1 N, |a j|) + C / (((s - 1 : ℕ) : ℝ) * (N : ℝ) ^ (s - 1)) := by
  have hts := tsum_tail_inv_pow hN hs
  set f1 : ℕ → ℝ := fun j => if j ∈ Finset.Icc 1 N then |a j| else 0
  set f2 : ℕ → ℝ := fun j => if N + 1 ≤ j then |a j| else 0
  set g2 : ℕ → ℝ := fun j => C * (if N + 1 ≤ j then (1 : ℝ) / (j : ℝ) ^ s else 0)
  have hf1_sum : Summable f1 :=
    summable_of_ne_finset_zero (s := Finset.Icc 1 N) fun j hj => by
      simp only [f1, ite_eq_right_iff]; intro h; exact absurd h hj
  have hg2_sum : Summable g2 := hts.1.mul_left C
  have hf2_le : ∀ j, f2 j ≤ g2 j := fun j => by
    simp only [f2, g2]
    by_cases h : N + 1 ≤ j
    · simp only [h, ↓reduceIte]
      have := htail j (by omega)
      linarith [show C * (1 / (j : ℝ) ^ s) = C / (j : ℝ) ^ s by ring]
    · simp only [h, ↓reduceIte, mul_zero, le_refl]
  have hf2_sum : Summable f2 :=
    Summable.of_nonneg_of_le (fun j => by simp only [f2]; split_ifs <;> positivity) hf2_le hg2_sum
  have hpt : (fun j : ℕ => if 1 ≤ j then |a j| else 0) = fun j => f1 j + f2 j := funext fun j => by
    simp only [f1, f2, Finset.mem_Icc]
    by_cases h1 : 1 ≤ j
    · by_cases h2 : j ≤ N
      · have h3 : ¬(N + 1 ≤ j) := by omega
        simp [h1, h2, h3]
      · have h3 : N + 1 ≤ j := by omega
        simp [h1, h2, h3]
    · have h3 : ¬(N + 1 ≤ j) := by omega
      simp [h1, h3]
  rw [hpt]
  refine ⟨hf1_sum.add hf2_sum, ?_⟩
  rw [hf1_sum.tsum_add hf2_sum]
  have h1 : ∑' j, f1 j = ∑ j ∈ Finset.Icc 1 N, |a j| := by
    rw [tsum_eq_sum (s := Finset.Icc 1 N) fun j hj => by
      simp only [f1, ite_eq_right_iff]; intro h; exact absurd h hj]
    apply Finset.sum_congr rfl; intro j hj
    simp only [f1, ite_eq_left_iff]; intro h; exact absurd hj h
  have h2 : ∑' j, f2 j ≤ C / (((s - 1 : ℕ) : ℝ) * (N : ℝ) ^ (s - 1)) := by
    calc ∑' j, f2 j ≤ ∑' j, g2 j := hf2_sum.tsum_le_tsum hf2_le hg2_sum
      _ = C * ∑' j, (if N + 1 ≤ j then (1 : ℝ) / (j : ℝ) ^ s else 0) := tsum_mul_left
      _ ≤ C * (1 / (((s - 1 : ℕ) : ℝ) * (N : ℝ) ^ (s - 1))) := by gcongr; exact hts.2
      _ = C / (((s - 1 : ℕ) : ℝ) * (N : ℝ) ^ (s - 1)) := by ring
  linarith

theorem burgersTailIsoCheck_sound {ν C : ℝ} {nuK CK : KI} {N s : ℕ} {a : ℕ → ℝ} {B : List KI}
    (hN : 1 ≤ N) (hs : 2 ≤ s) (hC : 0 < C)
    (hnu : MemK ν nuK) (hCK : MemK C CK)
    (hB : ∀ j ∈ Finset.Icc 1 N, MemK (a j) (getM B j))
    (htail : ∀ j, N < j → |a j| ≤ C / (j : ℝ) ^ s)
    (hcheck : burgersTailIsoCheck nuK N s B CK = true) :
    ∀ k, N < k → (k : ℝ) ^ (s - 2) * |burgersNonlin a k| < ν * C := by
  set Nhalf := (N + 2) / 2
  have hNhalf1 : 1 ≤ Nhalf := by omega
  have hNhalfN : Nhalf ≤ N + 1 := by omega
  have hs1_pos : (0 : ℝ) < ((s - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < s - 1)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set tailL1R : ℝ := C / (((s - 1 : ℕ) : ℝ) * (N : ℝ) ^ (s - 1))
  set L1R : ℝ := (∑ j ∈ Finset.Icc 1 N, |a j|) + tailL1R
  set L1_tailR : ℝ := (∑ j ∈ Finset.Icc Nhalf N, |a j|) + tailL1R
  set W_lowR : ℝ := ∑ j ∈ Finset.Icc 1 (Nhalf - 1),
    |a j| * (((N + 1 : ℕ) : ℝ) / ((N + 1 - j : ℕ) : ℝ)) ^ s
  -- Extract D_halfR enclosed by D_halfK
  have hD_ex := memK_maxListK (List.range (N + 1 - Nhalf))
    (fun r => ((Nhalf + r : ℕ) : ℝ) ^ s * |a (Nhalf + r)|)
    (fun r => KI.mul (kiPow (kiNat (Nhalf + r)) s) (absMaxK (getM B (Nhalf + r))))
    C CK hCK fun r hr => by
      rw [List.mem_range] at hr
      exact memK_mul (memK_kiPow (memK_kiNat _) s)
        (memK_absMaxK (hB (Nhalf + r) (by simp only [Finset.mem_Icc]; omega)))
  obtain ⟨D_halfR, hD_mem, hC_le_D, hD_ge⟩ := hD_ex
  have hD_bound : ∀ m, Nhalf ≤ m → |a m| ≤ D_halfR / (m : ℝ) ^ s := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) ^ s := by
      have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      positivity
    by_cases hmN : m ≤ N
    · have hmem : m - Nhalf ∈ List.range (N + 1 - Nhalf) := by
        rw [List.mem_range]; omega
      have h1 := hD_ge (m - Nhalf) hmem
      have heq : Nhalf + (m - Nhalf) = m := by omega
      rw [heq] at h1
      rw [le_div_iff₀ hm_pos, mul_comm]; exact h1
    · calc |a m| ≤ C / (m : ℝ) ^ s := htail m (by omega)
        _ ≤ D_halfR / (m : ℝ) ^ s := by gcongr
  -- Show lhsR ∈ lhsK and ν * C ∈ rhsK
  set lhsR : ℝ := (C * L1R / 2 + D_halfR * (W_lowR + ((2 ^ s : ℕ) : ℝ) * L1_tailR) / 2) / ((N + 1 : ℕ) : ℝ)
  have htailL1_mem : MemK tailL1R (KI.div CK (KI.mul (kiNat (s - 1)) (kiPow (kiNat N) (s - 1)))) :=
    memK_div hCK (memK_mul (memK_kiNat _) (memK_kiPow (memK_kiNat _) _)) (by positivity)
  have hL1_mem : MemK L1R
      (KI.add (sumK ((List.range N).map fun r => absMaxK (getM B (1 + r))))
              (KI.div CK (KI.mul (kiNat (s - 1)) (kiPow (kiNat N) (s - 1))))) := by
    apply memK_add _ htailL1_mem
    rw [sum_Icc_eq_list_sum]
    have hlen : N + 1 - 1 = N := by omega
    rw [hlen]
    exact memK_sumK (List.range N) (fun r => |a (1 + r)|) (fun r => absMaxK (getM B (1 + r)))
      fun r hr => by
        rw [List.mem_range] at hr
        exact memK_absMaxK (hB (1 + r) (by simp only [Finset.mem_Icc]; omega))
  have hL1_tail_mem : MemK L1_tailR
      (KI.add (sumK ((List.range (N + 1 - Nhalf)).map fun r => absMaxK (getM B (Nhalf + r))))
              (KI.div CK (KI.mul (kiNat (s - 1)) (kiPow (kiNat N) (s - 1))))) := by
    apply memK_add _ htailL1_mem
    rw [sum_Icc_eq_list_sum]
    exact memK_sumK (List.range (N + 1 - Nhalf)) (fun r => |a (Nhalf + r)|)
      (fun r => absMaxK (getM B (Nhalf + r))) fun r hr => by
        rw [List.mem_range] at hr
        exact memK_absMaxK (hB (Nhalf + r) (by simp only [Finset.mem_Icc]; omega))
  have hW_low_mem : MemK W_lowR
      (sumK ((List.range (Nhalf - 1)).map fun r =>
        KI.mul (absMaxK (getM B (1 + r))) (kiPow (KI.div (kiNat (N + 1)) (kiNat (N + 1 - (1 + r)))) s))) := by
    unfold W_lowR
    rw [sum_Icc_eq_list_sum]
    have hlen : Nhalf - 1 + 1 - 1 = Nhalf - 1 := by omega
    rw [hlen]
    exact memK_sumK (List.range (Nhalf - 1))
      (fun r => |a (1 + r)| * (((N + 1 : ℕ) : ℝ) / ((N + 1 - (1 + r) : ℕ) : ℝ)) ^ s)
      (fun r => KI.mul (absMaxK (getM B (1 + r)))
        (kiPow (KI.div (kiNat (N + 1)) (kiNat (N + 1 - (1 + r)))) s)) fun r hr => by
        rw [List.mem_range] at hr
        have hden : ((N + 1 - (1 + r) : ℕ) : ℝ) ≠ 0 := by
          have : 0 < N + 1 - (1 + r) := by omega
          exact_mod_cast this.ne'
        exact memK_mul (memK_absMaxK (hB (1 + r) (by simp only [Finset.mem_Icc]; omega)))
          (memK_kiPow (memK_div (memK_kiNat _) (memK_kiNat _) hden) s)
  have hlhs_lt : lhsR < ν * C := by
    unfold burgersTailIsoCheck at hcheck
    have hlhs_mem : MemK lhsR
        (KI.div (KI.add
          (KI.div (KI.mul CK (KI.add (sumK ((List.range N).map fun r => absMaxK (getM B (1 + r))))
            (KI.div CK (KI.mul (kiNat (s - 1)) (kiPow (kiNat N) (s - 1)))))) (kiNat 2))
          (KI.div (KI.mul (maxListK CK ((List.range (N + 1 - Nhalf)).map fun r =>
              KI.mul (kiPow (kiNat (Nhalf + r)) s) (absMaxK (getM B (Nhalf + r)))))
            (KI.add (sumK ((List.range (Nhalf - 1)).map fun r =>
              KI.mul (absMaxK (getM B (1 + r))) (kiPow (KI.div (kiNat (N + 1)) (kiNat (N + 1 - (1 + r)))) s)))
              (KI.mul (kiNat (2 ^ s))
                (KI.add (sumK ((List.range (N + 1 - Nhalf)).map fun r => absMaxK (getM B (Nhalf + r))))
                  (KI.div CK (KI.mul (kiNat (s - 1)) (kiPow (kiNat N) (s - 1)))))))) (kiNat 2)))
          (kiNat (N + 1))) := by
      have h2ne : ((2 : ℕ) : ℝ) ≠ 0 := by norm_num
      have hN1ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      exact memK_div (memK_add
        (memK_div (memK_mul hCK hL1_mem) (memK_kiNat 2) h2ne)
        (memK_div (memK_mul hD_mem (memK_add hW_low_mem (memK_mul (memK_kiNat (2 ^ s)) hL1_tail_mem)))
          (memK_kiNat 2) h2ne))
        (memK_kiNat (N + 1)) hN1ne
    exact ltK_sound hcheck hlhs_mem (memK_mul hnu hCK)
  -- Now bound k^(s-2) * |burgersNonlin a k| ≤ lhsR for every k > N
  intro k hkN
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hN1_le_k : ((N + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : N + 1 ≤ k)
  have hL1 := tsum_abs_le_L1 hN hs hC htail
  have hts := tsum_tail_inv_pow hN hs
  -- Bound term 1: (k/2) * |∑'_{j ≥ 1} a j * a (j + k)| ≤ (C * L1R) / (2 * k^(s - 1))
  have hterm1 : ((k : ℝ) / 2) * |∑' j : ℕ, if 1 ≤ j then a j * a (j + k) else 0| ≤
      (C * L1R) / (2 * (k : ℝ) ^ (s - 1)) := by
    set g : ℕ → ℝ := fun j => if 1 ≤ j then a j * a (j + k) else 0
    set u : ℕ → ℝ := fun j => (C / (k : ℝ) ^ s) * (if 1 ≤ j then |a j| else 0)
    have hdom : ∀ j, ‖g j‖ ≤ u j := fun j => by
      simp only [g, u, Real.norm_eq_abs]
      by_cases h1 : 1 ≤ j
      · simp only [h1, ↓reduceIte, abs_mul]
        have hjk : N < j + k := by omega
        have h1' := htail (j + k) hjk
        have h2' : C / ((j + k : ℕ) : ℝ) ^ s ≤ C / (k : ℝ) ^ s := by
          gcongr; exact_mod_cast (by omega : k ≤ j + k)
        calc |a j| * |a (j + k)| ≤ |a j| * (C / (k : ℝ) ^ s) := by gcongr; exact le_trans h1' h2'
          _ = (C / (k : ℝ) ^ s) * |a j| := mul_comm _ _
      · simp only [h1, ↓reduceIte, abs_zero, mul_zero, le_refl]
    have hu_sum : Summable u := hL1.1.mul_left (C / (k : ℝ) ^ s)
    have hg_sum : Summable (fun j => ‖g j‖) :=
      Summable.of_nonneg_of_le (fun j => norm_nonneg _) hdom hu_sum
    have habs : |∑' j, g j| ≤ (C / (k : ℝ) ^ s) * L1R := by
      calc |∑' j, g j| = ‖∑' j, g j‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∑' j, ‖g j‖ := norm_tsum_le_tsum_norm hg_sum
        _ ≤ ∑' j, u j := hg_sum.tsum_le_tsum hdom hu_sum
        _ = (C / (k : ℝ) ^ s) * ∑' j, (if 1 ≤ j then |a j| else 0) := tsum_mul_left
        _ ≤ (C / (k : ℝ) ^ s) * L1R := by gcongr; exact hL1.2
    have hpow : (k : ℝ) ^ s = (k : ℝ) * (k : ℝ) ^ (s - 1) := by
      conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
    calc ((k : ℝ) / 2) * |∑' j, g j|
        ≤ ((k : ℝ) / 2) * ((C / (k : ℝ) ^ s) * L1R) := by gcongr
      _ = (C * L1R) / (2 * (k : ℝ) ^ (s - 1)) := by
          rw [hpow]; field_simp
  -- Bound term 2: (k/4) * |∑_{j=1}^{k-1} a j * a (k-j)| ≤ D_halfR * (W_lowR + 2^s * L1_tailR) / (2 * k^(s-1))
  have hterm2 : ((k : ℝ) / 4) * |∑ j ∈ Finset.Icc 1 (k - 1), a j * a (k - j)| ≤
      (D_halfR * (W_lowR + ((2 ^ s : ℕ) : ℝ) * L1_tailR)) / (2 * (k : ℝ) ^ (s - 1)) := by
    have htri : |∑ j ∈ Finset.Icc 1 (k - 1), a j * a (k - j)| ≤
        ∑ j ∈ Finset.Icc 1 (k - 1), |a j| * |a (k - j)| := by
      calc |∑ j ∈ Finset.Icc 1 (k - 1), a j * a (k - j)|
          ≤ ∑ j ∈ Finset.Icc 1 (k - 1), |a j * a (k - j)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.Icc 1 (k - 1), |a j| * |a (k - j)| := by
            apply Finset.sum_congr rfl; intro j _; exact abs_mul _ _
    -- Split Icc 1 (k-1) into Icc 1 (k/2) and Icc (k/2+1) (k-1)
    have hsplit : Finset.Icc 1 (k - 1) = Finset.Icc 1 (k / 2) ∪ Finset.Icc (k / 2 + 1) (k - 1) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (k / 2)) (Finset.Icc (k / 2 + 1) (k - 1)) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_Icc] at hj1 hj2; omega
    have hsym : ∑ j ∈ Finset.Icc (k / 2 + 1) (k - 1), |a j| * |a (k - j)| ≤
        ∑ j ∈ Finset.Icc 1 (k / 2), |a j| * |a (k - j)| := by
      -- Map j ↦ k - j into Finset.Icc 1 (k / 2)
      have hreidx : ∑ j ∈ Finset.Icc (k / 2 + 1) (k - 1), |a j| * |a (k - j)| =
          ∑ m ∈ (Finset.Icc (k / 2 + 1) (k - 1)).image (fun j => k - j), |a m| * |a (k - m)| := by
        rw [Finset.sum_image]
        · apply Finset.sum_congr rfl; intro j hj
          simp only [Finset.mem_Icc] at hj
          rw [Nat.sub_sub_self (by omega : j ≤ k), mul_comm]
        · intro j1 hj1 j2 hj2 heq
          simp only [Finset.mem_coe, Finset.mem_Icc] at hj1 hj2
          dsimp only at heq; omega
      rw [hreidx]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro m hm
        rcases Finset.mem_image.1 hm with ⟨j, hj, rfl⟩
        simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro m _ _; positivity
    have hhalf_sum : ∑ j ∈ Finset.Icc 1 (k - 1), |a j| * |a (k - j)| ≤
        2 * ∑ j ∈ Finset.Icc 1 (k / 2), |a j| * |a (k - j)| := by
      rw [hsplit, Finset.sum_union hdisj]; linarith
    -- Split Icc 1 (k/2) into Icc 1 (Nhalf - 1) and Icc Nhalf (k/2)
    have hsplit2 : Finset.Icc 1 (k / 2) ⊆ Finset.Icc 1 (Nhalf - 1) ∪ Finset.Icc Nhalf (k / 2) := by
      intro j hj; simp only [Finset.mem_Icc, Finset.mem_union] at hj ⊢; omega
    have hsub2 : ∑ j ∈ Finset.Icc 1 (k / 2), |a j| * |a (k - j)| ≤
        (∑ j ∈ Finset.Icc 1 (Nhalf - 1), |a j| * |a (k - j)|) +
        (∑ j ∈ Finset.Icc Nhalf (k / 2), |a j| * |a (k - j)|) := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => |a j| * |a (k - j)|) hsplit2 (fun j _ _ => by positivity)
      have hdisj2 : Disjoint (Finset.Icc 1 (Nhalf - 1)) (Finset.Icc Nhalf (k / 2)) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [Finset.mem_Icc] at hj1 hj2; omega
      rw [Finset.sum_union hdisj2] at h1; exact h1
    -- Bound part A: j ∈ Icc 1 (Nhalf - 1)
    have hpartA : ∑ j ∈ Finset.Icc 1 (Nhalf - 1), |a j| * |a (k - j)| ≤
        (D_halfR / (k : ℝ) ^ s) * W_lowR := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro j hj
      simp only [Finset.mem_Icc] at hj
      have hkj_ge : Nhalf ≤ k - j := by omega
      have hkj_pos : (0 : ℝ) < ((k - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - j)
      have hN1j_pos : (0 : ℝ) < ((N + 1 - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + 1 - j)
      have hrat : (k : ℝ) / ((k - j : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) / ((N + 1 - j : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hkj_pos hN1j_pos]
        have h1 : ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := by
          rw [Nat.cast_sub (by omega : j ≤ k)]
        have h2 : ((N + 1 - j : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) - (j : ℝ) := by
          rw [Nat.cast_sub (by omega : j ≤ N + 1)]
        rw [h1, h2]
        have hj_nonneg : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        nlinarith
      have hpow_le : (1 : ℝ) / ((k - j : ℕ) : ℝ) ^ s ≤
          (((N + 1 : ℕ) : ℝ) / ((N + 1 - j : ℕ) : ℝ)) ^ s / (k : ℝ) ^ s := by
        rw [le_div_iff₀ (pow_pos hk_pos s), div_mul_eq_mul_div, one_mul, ← div_pow]
        exact pow_le_pow_left₀ (by positivity) hrat s
      have hakj := hD_bound (k - j) hkj_ge
      have hD_nonneg : 0 ≤ D_halfR := le_trans hC.le hC_le_D
      calc |a j| * |a (k - j)|
          ≤ |a j| * (D_halfR / ((k - j : ℕ) : ℝ) ^ s) := by gcongr
        _ = |a j| * D_halfR * (1 / ((k - j : ℕ) : ℝ) ^ s) := by ring
        _ ≤ |a j| * D_halfR * ((((N + 1 : ℕ) : ℝ) / ((N + 1 - j : ℕ) : ℝ)) ^ s / (k : ℝ) ^ s) := by gcongr
        _ = (D_halfR / (k : ℝ) ^ s) * (|a j| * (((N + 1 : ℕ) : ℝ) / ((N + 1 - j : ℕ) : ℝ)) ^ s) := by ring
    -- Bound part B: j ∈ Icc Nhalf (k / 2)
    have hpartB : ∑ j ∈ Finset.Icc Nhalf (k / 2), |a j| * |a (k - j)| ≤
        (D_halfR / (k : ℝ) ^ s) * (((2 ^ s : ℕ) : ℝ) * L1_tailR) := by
      have hD_nonneg : 0 ≤ D_halfR := le_trans hC.le hC_le_D
      have hstep1 : ∑ j ∈ Finset.Icc Nhalf (k / 2), |a j| * |a (k - j)| ≤
          ((D_halfR * ((2 ^ s : ℕ) : ℝ)) / (k : ℝ) ^ s) * ∑ j ∈ Finset.Icc Nhalf (k / 2), |a j| := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro j hj
        simp only [Finset.mem_Icc] at hj
        have hkj_ge : Nhalf ≤ k - j := by omega
        have hkj_pos : (0 : ℝ) < ((k - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - j)
        have h2kj : (k : ℝ) ≤ 2 * ((k - j : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ 2 * (k - j))
        have hpow2 : (k : ℝ) ^ s ≤ ((2 ^ s : ℕ) : ℝ) * ((k - j : ℕ) : ℝ) ^ s := by
          calc (k : ℝ) ^ s ≤ (2 * ((k - j : ℕ) : ℝ)) ^ s := pow_le_pow_left₀ hk_pos.le h2kj s
            _ = (2 : ℝ) ^ s * ((k - j : ℕ) : ℝ) ^ s := mul_pow _ _ _
            _ = ((2 ^ s : ℕ) : ℝ) * ((k - j : ℕ) : ℝ) ^ s := by push_cast; rfl
        have hinv : 1 / ((k - j : ℕ) : ℝ) ^ s ≤ ((2 ^ s : ℕ) : ℝ) / (k : ℝ) ^ s := by
          rw [div_le_div_iff₀ (pow_pos hkj_pos s) (pow_pos hk_pos s), one_mul]
          linarith
        have hakj := hD_bound (k - j) hkj_ge
        calc |a j| * |a (k - j)|
            ≤ |a j| * (D_halfR / ((k - j : ℕ) : ℝ) ^ s) := by gcongr
          _ = |a j| * D_halfR * (1 / ((k - j : ℕ) : ℝ) ^ s) := by ring
          _ ≤ |a j| * D_halfR * (((2 ^ s : ℕ) : ℝ) / (k : ℝ) ^ s) := by gcongr
          _ = ((D_halfR * ((2 ^ s : ℕ) : ℝ)) / (k : ℝ) ^ s) * |a j| := by ring
      have htail_sum_le : ∑ j ∈ Finset.Icc Nhalf (k / 2), |a j| ≤ L1_tailR := by
        have hsub3 : Finset.Icc Nhalf (k / 2) ⊆ Finset.Icc Nhalf N ∪ Finset.Icc (N + 1) (k / 2) := by
          intro j hj; simp only [Finset.mem_Icc, Finset.mem_union] at hj ⊢; omega
        have hdisj3 : Disjoint (Finset.Icc Nhalf N) (Finset.Icc (N + 1) (k / 2)) := by
          rw [Finset.disjoint_left]; intro j hj1 hj2
          simp only [Finset.mem_Icc] at hj1 hj2; omega
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => |a j|) hsub3 (fun j _ _ => abs_nonneg _)
        rw [Finset.sum_union hdisj3] at h1
        have h2 : ∑ j ∈ Finset.Icc (N + 1) (k / 2), |a j| ≤ tailL1R := by
          have h3 : ∑ j ∈ Finset.Icc (N + 1) (k / 2), |a j| ≤
              ∑ j ∈ Finset.Icc (N + 1) (k / 2), C * (if N + 1 ≤ j then (1 : ℝ) / (j : ℝ) ^ s else 0) := by
            apply Finset.sum_le_sum; intro j hj
            simp only [Finset.mem_Icc] at hj
            simp only [hj.1, ↓reduceIte]
            have := htail j (by omega)
            linarith [show C * (1 / (j : ℝ) ^ s) = C / (j : ℝ) ^ s by ring]
          have h4 : ∑ j ∈ Finset.Icc (N + 1) (k / 2), C * (if N + 1 ≤ j then (1 : ℝ) / (j : ℝ) ^ s else 0) ≤
              C * ∑' j, (if N + 1 ≤ j then (1 : ℝ) / (j : ℝ) ^ s else 0) := by
            rw [← Finset.mul_sum]
            gcongr
            exact hts.1.sum_le_tsum (Finset.Icc (N + 1) (k / 2)) (fun j _ => by split_ifs <;> positivity)
          have h5 : C * ∑' j, (if N + 1 ≤ j then (1 : ℝ) / (j : ℝ) ^ s else 0) ≤ tailL1R := by
            calc C * ∑' j, (if N + 1 ≤ j then (1 : ℝ) / (j : ℝ) ^ s else 0)
                ≤ C * (1 / (((s - 1 : ℕ) : ℝ) * (N : ℝ) ^ (s - 1))) := by gcongr; exact hts.2
              _ = tailL1R := by unfold tailL1R; ring
          linarith
        unfold L1_tailR; linarith
      calc ∑ j ∈ Finset.Icc Nhalf (k / 2), |a j| * |a (k - j)|
          ≤ ((D_halfR * ((2 ^ s : ℕ) : ℝ)) / (k : ℝ) ^ s) * ∑ j ∈ Finset.Icc Nhalf (k / 2), |a j| := hstep1
        _ ≤ ((D_halfR * ((2 ^ s : ℕ) : ℝ)) / (k : ℝ) ^ s) * L1_tailR := by gcongr
        _ = (D_halfR / (k : ℝ) ^ s) * (((2 ^ s : ℕ) : ℝ) * L1_tailR) := by ring
    have hpow : (k : ℝ) ^ s = (k : ℝ) * (k : ℝ) ^ (s - 1) := by
      conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
    calc ((k : ℝ) / 4) * |∑ j ∈ Finset.Icc 1 (k - 1), a j * a (k - j)|
        ≤ ((k : ℝ) / 4) * (2 * ((D_halfR / (k : ℝ) ^ s) * W_lowR +
            (D_halfR / (k : ℝ) ^ s) * (((2 ^ s : ℕ) : ℝ) * L1_tailR))) := by
          gcongr; linarith
      _ = (D_halfR * (W_lowR + ((2 ^ s : ℕ) : ℝ) * L1_tailR)) / (2 * (k : ℝ) ^ (s - 1)) := by
          rw [hpow]; field_simp; ring
  -- Combine both terms and multiply by k^(s - 2)
  have hnonlin_abs : |burgersNonlin a k| ≤
      ((k : ℝ) / 2) * |∑' j : ℕ, if 1 ≤ j then a j * a (j + k) else 0| +
      ((k : ℝ) / 4) * |∑ j ∈ Finset.Icc 1 (k - 1), a j * a (k - j)| := by
    unfold burgersNonlin
    calc |((k : ℝ) / 2) * (∑' j : ℕ, if 1 ≤ j then a j * a (j + k) else 0) -
          ((k : ℝ) / 4) * ∑ j ∈ Finset.Icc 1 (k - 1), a j * a (k - j)|
        ≤ |((k : ℝ) / 2) * (∑' j : ℕ, if 1 ≤ j then a j * a (j + k) else 0)| +
          |((k : ℝ) / 4) * ∑ j ∈ Finset.Icc 1 (k - 1), a j * a (k - j)| := abs_sub _ _
      _ = ((k : ℝ) / 2) * |∑' j : ℕ, if 1 ≤ j then a j * a (j + k) else 0| +
          ((k : ℝ) / 4) * |∑ j ∈ Finset.Icc 1 (k - 1), a j * a (k - j)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) / 2),
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) / 4)]
  have hpow_s1 : (k : ℝ) ^ (s - 1) = (k : ℝ) * (k : ℝ) ^ (s - 2) := by
    conv_lhs => rw [show s - 1 = (s - 2) + 1 by omega, pow_succ']
  have hnum_nonneg : 0 ≤ C * L1R / 2 + D_halfR * (W_lowR + ((2 ^ s : ℕ) : ℝ) * L1_tailR) / 2 := by
    have hD_nonneg : 0 ≤ D_halfR := le_trans hC.le hC_le_D
    have hL1_nn : 0 ≤ L1R := by
      unfold L1R tailL1R
      exact add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
    have hL1t_nn : 0 ≤ L1_tailR := by
      unfold L1_tailR tailL1R
      exact add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
    have hW_nn : 0 ≤ W_lowR := Finset.sum_nonneg fun _ _ => by positivity
    positivity
  have hle_lhs : (k : ℝ) ^ (s - 2) * |burgersNonlin a k| ≤ lhsR := by
    calc (k : ℝ) ^ (s - 2) * |burgersNonlin a k|
        ≤ (k : ℝ) ^ (s - 2) * ((C * L1R) / (2 * (k : ℝ) ^ (s - 1)) +
            (D_halfR * (W_lowR + ((2 ^ s : ℕ) : ℝ) * L1_tailR)) / (2 * (k : ℝ) ^ (s - 1))) := by
          gcongr; linarith
      _ = (C * L1R / 2 + D_halfR * (W_lowR + ((2 ^ s : ℕ) : ℝ) * L1_tailR) / 2) / (k : ℝ) := by
          rw [hpow_s1]; field_simp
      _ ≤ (C * L1R / 2 + D_halfR * (W_lowR + ((2 ^ s : ℕ) : ℝ) * L1_tailR) / 2) / ((N + 1 : ℕ) : ℝ) := by
          gcongr
      _ = lhsR := rfl
  exact lt_of_le_of_lt hle_lhs hlhs_lt



/-- Non-strict interval comparison `A.hi ≤ B.lo` (certifies `∀ a ∈ A, ∀ b ∈ B, a ≤ b`). -/
def leK (A B : KI) : Bool :=
  wfK A && wfK B && !isNaN A.hi && !isNaN B.lo && le A.hi B.lo

theorem leK_sound {A B : KI} (h : leK A B = true) {a b : ℝ}
    (ha : MemK a A) (hb : MemK b B) : a ≤ b := by
  simp only [leK, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨hA, hB⟩, _⟩, _⟩, hle⟩ := h
  have hA' := wfK_wf hA
  have hB' := wfK_wf hB
  obtain ⟨_, ⟨r2, ha2⟩⟩ := mem_toSet_iff_toE.1 ha.2
  obtain ⟨⟨r3, hb1⟩, _⟩ := mem_toSet_iff_toE.1 hb.2
  simp only [toI] at r2 ha2 r3 hb1
  have c : toF A.hi ≤ toF B.lo := by
    have := le_toF hA'.2 hB'.1; rw [hle] at this; exact of_decide_eq_true this
  rw [float_le_iff_toE r2 r3] at c
  exact EReal.coe_le_coe_iff.1 (le_trans ha2 (le_trans c hb1))

/-! ### Precomputed Duhamel coefficients & verified Burgers time stepper -/

/-- Precomputed Duhamel factors for modes `k = 1 .. N` at fixed step size `h`. -/
structure DuhamelCoeffs where
  E : List KI
  P1 : List KI
  P2 : List KI
  Etube : List KI
  P1tube : List KI

/-- Build Duhamel coefficients for modes `1 .. N` with viscosity `nuK` and step `hK`. -/
def mkDuhamelCoeffs (nuK hK : KI) (N : ℕ) : DuhamelCoeffs :=
  let ks := (List.range N).map (· + 1)
  let mkLam (k : ℕ) := KI.mul nuK (kiNat (k * k))
  let E := ks.map fun k => KI.exp (KI.neg (KI.mul (mkLam k) hK))
  let P1 := (ks.zip E).map fun (k, e) => KI.div (KI.sub KI.one e) (mkLam k)
  let P2 := (ks.zip E).map fun (k, e) =>
    let lam := mkLam k
    KI.div (KI.add (KI.sub (KI.mul lam hK) KI.one) e) (KI.mul lam lam)
  let Etube := E.map fun e => KI.hull e KI.one
  let P1tube := P1.map fun p => KI.hull ⟨0, 0⟩ p
  { E, P1, P2, Etube, P1tube }

/-- Validity predicate for `DuhamelCoeffs`. -/
def DuhamelCoeffsValid (ν h : ℝ) (N : ℕ) (dc : DuhamelCoeffs) : Prop :=
  ∀ k ∈ Finset.Icc 1 N,
    let lam := ν * (k : ℝ) ^ 2
    MemK (Real.exp (-lam * h)) (getM dc.E k) ∧
    MemK ((1 - Real.exp (-lam * h)) / lam) (getM dc.P1 k) ∧
    MemK ((lam * h - 1 + Real.exp (-lam * h)) / lam ^ 2) (getM dc.P2 k) ∧
    (∀ σ ∈ Icc 0 h, MemK (Real.exp (-lam * σ)) (getM dc.Etube k)) ∧
    (∀ σ ∈ Icc 0 h, MemK ((1 - Real.exp (-lam * σ)) / lam) (getM dc.P1tube k))

private theorem getM_map_range {α : Type*} (N : ℕ) (f : ℕ → α) (d : α) {k : ℕ}
    (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    (((List.range N).map (· + 1)).map f).getD (k - 1) d = f k := by
  have hlt : k - 1 < N := by omega
  simp [List.getD_eq_getElem?_getD, hlt, Nat.sub_add_cancel hk1]

theorem mkDuhamelCoeffs_valid {ν h : ℝ} {nuK hK : KI} {N : ℕ}
    (hν : 0 < ν) (_hh : 0 < h) (hnuK : MemK ν nuK) (hhK : MemK h hK) :
    DuhamelCoeffsValid ν h N (mkDuhamelCoeffs nuK hK N) := by
  intro k hk
  simp only [Finset.mem_Icc] at hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set lam : ℝ := ν * (k : ℝ) ^ 2
  have hlam_pos : 0 < lam := by positivity
  have hlamK : MemK lam (KI.mul nuK (kiNat (k * k))) := by
    have hkk : (k : ℝ) ^ 2 = ((k * k : ℕ) : ℝ) := by push_cast; ring
    rw [show lam = ν * ((k * k : ℕ) : ℝ) by rw [← hkk]]
    exact memK_mul hnuK (memK_kiNat (k * k))
  have hlt : k - 1 < N := by omega
  have hE_eq : getM (mkDuhamelCoeffs nuK hK N).E k =
      KI.exp (KI.neg (KI.mul (KI.mul nuK (kiNat (k * k))) hK)) := by
    unfold getM mkDuhamelCoeffs
    simp [List.getD_eq_getElem?_getD, hlt, Nat.sub_add_cancel hk.1]
  have hE_mem : MemK (Real.exp (-lam * h)) (getM (mkDuhamelCoeffs nuK hK N).E k) := by
    rw [hE_eq, show -lam * h = -(lam * h) by ring]
    exact memK_exp (memK_neg (memK_mul hlamK hhK))
  have hP1_eq : getM (mkDuhamelCoeffs nuK hK N).P1 k =
      KI.div (KI.sub KI.one (getM (mkDuhamelCoeffs nuK hK N).E k))
        (KI.mul nuK (kiNat (k * k))) := by
    rw [hE_eq]
    unfold getM mkDuhamelCoeffs
    simp [List.getD_eq_getElem?_getD, hlt, Nat.sub_add_cancel hk.1]
  have hP1_mem : MemK ((1 - Real.exp (-lam * h)) / lam) (getM (mkDuhamelCoeffs nuK hK N).P1 k) := by
    rw [hP1_eq]
    exact memK_div (memK_sub memK_one hE_mem) hlamK hlam_pos.ne'
  have hP2_eq : getM (mkDuhamelCoeffs nuK hK N).P2 k =
      KI.div (KI.add (KI.sub (KI.mul (KI.mul nuK (kiNat (k * k))) hK) KI.one)
          (getM (mkDuhamelCoeffs nuK hK N).E k))
        (KI.mul (KI.mul nuK (kiNat (k * k))) (KI.mul nuK (kiNat (k * k)))) := by
    rw [hE_eq]
    unfold getM mkDuhamelCoeffs
    simp [List.getD_eq_getElem?_getD, hlt, Nat.sub_add_cancel hk.1]
  have hP2_mem : MemK ((lam * h - 1 + Real.exp (-lam * h)) / lam ^ 2)
      (getM (mkDuhamelCoeffs nuK hK N).P2 k) := by
    rw [hP2_eq, sq]
    exact memK_div (memK_add (memK_sub (memK_mul hlamK hhK) memK_one) hE_mem)
      (memK_mul hlamK hlamK) (mul_pos hlam_pos hlam_pos).ne'
  have hEtube_eq : getM (mkDuhamelCoeffs nuK hK N).Etube k =
      KI.hull (getM (mkDuhamelCoeffs nuK hK N).E k) KI.one := by
    rw [hE_eq]
    unfold getM mkDuhamelCoeffs
    simp [List.getD_eq_getElem?_getD, hlt, Nat.sub_add_cancel hk.1]
  have hP1tube_eq : getM (mkDuhamelCoeffs nuK hK N).P1tube k =
      KI.hull ⟨0, 0⟩ (getM (mkDuhamelCoeffs nuK hK N).P1 k) := by
    rw [hP1_eq, hE_eq]
    unfold getM mkDuhamelCoeffs
    simp [List.getD_eq_getElem?_getD, hlt, Nat.sub_add_cancel hk.1]
  refine ⟨hE_mem, hP1_mem, hP2_mem, fun σ hσ => ?_, fun σ hσ => ?_⟩
  · rw [hEtube_eq]
    have hlo : Real.exp (-lam * h) ≤ Real.exp (-lam * σ) :=
      Real.exp_le_exp.2 (by nlinarith [hσ.2])
    have hhi : Real.exp (-lam * σ) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by nlinarith [hσ.1])
    exact memK_of_between (memK_hull_left hE_mem memK_one.1)
      (memK_hull_right hE_mem.1 memK_one) hlo hhi
  · rw [hP1tube_eq]
    have hlo : (0 : ℝ) ≤ (1 - Real.exp (-lam * σ)) / lam := by
      apply div_nonneg _ hlam_pos.le
      have : Real.exp (-lam * σ) ≤ 1 := by
        rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by nlinarith [hσ.1])
      linarith
    have hhi : (1 - Real.exp (-lam * σ)) / lam ≤ (1 - Real.exp (-lam * h)) / lam := by
      apply div_le_div_of_nonneg_right _ hlam_pos.le
      have : Real.exp (-lam * h) ≤ Real.exp (-lam * σ) :=
        Real.exp_le_exp.2 (by nlinarith [hσ.2])
      linarith
    exact memK_of_between (memK_hull_left memK_zero hP1_mem.1)
      (memK_hull_right memK_zero.1 hP1_mem) hlo hhi

/-- Widen a kernel interval symmetrically by `frac * width + pad`.
Untrusted heuristic used only to propose a candidate tube `B`. -/
def expandK (X frac pad : KI) : KI :=
  let w := KI.abs (KI.sub ⟨X.hi, X.hi⟩ ⟨X.lo, X.lo⟩)
  let d := KI.add (KI.mul frac w) pad
  KI.add X (symK d)

/-- Check all modes `1 .. N` satisfy `inK (T[k-1]) (B[k-1]) = true`. -/
def allInK (N : ℕ) (T B : List KI) : Bool :=
  (List.range N).all fun r => inK (getM T (1 + r)) (getM B (1 + r))

/-- Verify a candidate step tube `B` and compute the order-2 endpoint enclosure `X_next`. -/
def burgersVerifyStep (nuK : KI) (N s : ℕ) (CK : KI) (dc : DuhamelCoeffs)
    (X B : List KI) : Option (List KI) :=
  let ks := (List.range N).map (· + 1)
  let R := ks.map fun k => symK (burgersTailRadK N s B CK k)
  let G := ks.map fun k => KI.add (burgersFinNK N B k) (getM R k)
  let Tbox := ks.map fun k =>
    let xk := getM X k
    KI.hull xk (KI.add (KI.mul (getM dc.Etube k) xk) (KI.mul (getM dc.P1tube k) (getM G k)))
  if !allInK N X B || !allInK N Tbox B then none
  else if !burgersTailIsoCheck nuK N s B CK then none
  else
    let G0 := ks.map fun k => burgersFinNK N X k
    let dB := ks.map fun k =>
      KI.add (KI.neg (KI.mul (KI.mul nuK (kiNat (k * k))) (getM B k))) (getM G k)
    let DG := ks.map fun k => burgersFinNDerivK N B dB k
    let Xnext := ks.map fun k =>
      KI.add (KI.add (KI.mul (getM dc.E k) (getM X k))
                     (KI.mul (getM dc.P1 k) (KI.add (getM G0 k) (getM R k))))
             (KI.mul (getM dc.P2 k) (getM DG k))
    some Xnext

/-- Untrusted tube predictor: iteratively proposes a candidate tube `B` for `burgersVerifyStep`. -/
def burgersFindTube (N s : ℕ) (CK : KI) (dc : DuhamelCoeffs) (X : List KI) : List KI :=
  let ks := (List.range N).map (· + 1)
  let frac := KI.ofRat (1 / 4)
  let pad := KI.ofRat (1 / 1000000)
  let B0 := ks.map fun k =>
    let xk := getM X k
    let g0 := KI.add (burgersFinNK N X k) (symK (burgersTailRadK N s X CK k))
    let tk := KI.hull xk (KI.add (KI.mul (getM dc.Etube k) xk) (KI.mul (getM dc.P1tube k) g0))
    expandK tk frac pad
  let rec loop (fuel : ℕ) (B : List KI) : List KI :=
    match fuel with
    | 0 => B
    | fuel' + 1 =>
      let Tbox := ks.map fun k =>
        let xk := getM X k
        let gk := KI.add (burgersFinNK N B k) (symK (burgersTailRadK N s B CK k))
        KI.hull xk (KI.add (KI.mul (getM dc.Etube k) xk) (KI.mul (getM dc.P1tube k) gk))
      if allInK N Tbox B then B
      else loop fuel' (Tbox.map fun t => expandK t frac pad)
  loop 8 B0

/-- One verified Burgers time step. -/
def burgersStep (nuK : KI) (N s : ℕ) (CK : KI) (dc : DuhamelCoeffs)
    (X : List KI) : Option (List KI) :=
  let B := burgersFindTube N s CK dc X
  burgersVerifyStep nuK N s CK dc X B

/-- Multi-step verified Burgers time integrator. -/
def burgersRunLoop (nuK : KI) (N s : ℕ) (CK : KI) (dc : DuhamelCoeffs) :
    ℕ → List KI → Option (List KI)
  | 0, X => some X
  | n + 1, X =>
    match burgersStep nuK N s CK dc X with
    | none => none
    | some X' => burgersRunLoop nuK N s CK dc n X'

/-- Top-level executable checker for the 1D viscous Burgers infinite Fourier system. -/
def burgersCheck (ν h : ℚ) (N s : ℕ) (C : ℚ) (nSteps : ℕ)
    (X0 Y : List (ℚ × ℚ)) : Bool :=
  if !(0 < ν) || !(0 < h) || !(1 ≤ N) || !(2 ≤ s) || !(0 < C) then false
  else
    let nuK := KI.ofRat ν
    let hK := KI.ofRat h
    let CK := KI.ofRat C
    let dc := mkDuhamelCoeffs nuK hK N
    let Xinit := X0.map fun p => KI.ofRatInterval p.1 p.2
    match burgersRunLoop nuK N s CK dc nSteps Xinit with
    | none => false
    | some Xend =>
      (List.range N).all fun r =>
        let p := Y.getD r (0, 0)
        leK (KI.ofRat p.1) (getM Xend (1 + r)) && leK (getM Xend (1 + r)) (KI.ofRat p.2)

/-! ### Soundness of `burgersVerifyStep`, `burgersRunLoop`, and `burgersCheck` -/

private theorem tailRegular_zero_pad {s : ℕ} {a : ℝ → ℕ → ℝ} {t0 t1 : ℝ}
    (hreg : TailRegular (fun k : ℕ => ((max k 1 : ℕ) : ℝ) ^ s) a t0 t1) :
    TailRegular (fun k : ℕ => ((max k 1 : ℕ) : ℝ) ^ s)
      (fun t k => if 1 ≤ k then a t k else 0) t0 t1 := by
  constructor
  · intro t ht ε hε
    apply (hreg.decay t ht ε hε).subset
    intro k hk
    simp only [Set.mem_ofPred_eq] at hk ⊢
    by_cases h1 : 1 ≤ k
    · simpa [h1] using hk
    · simp only [h1, ↓reduceIte, abs_zero, mul_zero] at hk
      linarith
  · intro t ht ε hε
    obtain ⟨δ, hδ, hcont⟩ := hreg.unif_cont t ht ε hε
    refine ⟨δ, hδ, fun t' ht' hdist k => ?_⟩
    by_cases h1 : 1 ≤ k
    · simpa [h1] using hcont t' ht' hdist k
    · simp only [h1, ↓reduceIte, sub_self, abs_zero, mul_zero]; exact hε

set_option maxHeartbeats 400000 in
theorem burgersVerifyStep_sound {ν h C t0 : ℝ} {nuK CK : KI} {N s : ℕ}
    {dc : DuhamelCoeffs} {X B Xnext : List KI} {a : ℝ → ℕ → ℝ}
    (hν : 0 < ν) (hh : 0 < h) (hN : 1 ≤ N) (hs : 2 ≤ s) (hC : 0 < C)
    (hnuK : MemK ν nuK) (hCK : MemK C CK)
    (hdc : DuhamelCoeffsValid ν h N dc)
    (hsol : IsBurgersSol ν a t0 (t0 + h))
    (hreg : TailRegular (fun k : ℕ => ((max k 1 : ℕ) : ℝ) ^ s) a t0 (t0 + h))
    (hX : ∀ k ∈ Finset.Icc 1 N, MemK (a t0 k) (getM X k))
    (htail0 : ∀ k, N < k → (k : ℝ) ^ s * |a t0 k| < C)
    (hstep : burgersVerifyStep nuK N s CK dc X B = some Xnext) :
    (∀ k ∈ Finset.Icc 1 N, MemK (a (t0 + h) k) (getM Xnext k)) ∧
    (∀ k, N < k → (k : ℝ) ^ s * |a (t0 + h) k| < C) := by
  unfold burgersVerifyStep at hstep
  dsimp only at hstep
  set ks := (List.range N).map (· + 1)
  set R := ks.map fun k => symK (burgersTailRadK N s B CK k)
  set G := ks.map fun k => KI.add (burgersFinNK N B k) (getM R k)
  set Tbox := ks.map fun k =>
    let xk := getM X k
    KI.hull xk (KI.add (KI.mul (getM dc.Etube k) xk) (KI.mul (getM dc.P1tube k) (getM G k)))
  split_ifs at hstep with h1 h2
  · injection hstep with hXnext
    have hallInX : allInK N X B = true := by simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at h1; exact Bool.eq_true_of_not_eq_false h1.1
    have hallIn : allInK N Tbox B = true := by simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at h1; exact Bool.eq_true_of_not_eq_false h1.2
    have hiso : burgersTailIsoCheck nuK N s B CK = true := by simpa using h2
    have hinK_k : ∀ k ∈ Finset.Icc 1 N, inK (getM Tbox k) (getM B k) = true := by
      intro k hk
      simp only [Finset.mem_Icc] at hk
      have hmem : k - 1 ∈ List.range N := by rw [List.mem_range]; omega
      have h := List.all_eq_true.1 hallIn (k - 1) hmem
      have h1k : 1 + (k - 1) = k := by omega
      rwa [h1k] at h
    have hR_k : ∀ k ∈ Finset.Icc 1 N, getM R k = symK (burgersTailRadK N s B CK k) := fun k hk => by
      simp only [Finset.mem_Icc] at hk
      exact getM_map_range N _ (⟨0, 0⟩ : KI) hk.1 hk.2
    have hG_k : ∀ k ∈ Finset.Icc 1 N, getM G k = KI.add (burgersFinNK N B k) (getM R k) := fun k hk => by
      simp only [Finset.mem_Icc] at hk
      exact getM_map_range N _ (⟨0, 0⟩ : KI) hk.1 hk.2
    have hTbox_k : ∀ k ∈ Finset.Icc 1 N,
        getM Tbox k = KI.hull (getM X k)
          (KI.add (KI.mul (getM dc.Etube k) (getM X k)) (KI.mul (getM dc.P1tube k) (getM G k))) := fun k hk => by
      simp only [Finset.mem_Icc] at hk
      exact getM_map_range N _ (⟨0, 0⟩ : KI) hk.1 hk.2
    -- Apply first_exit_infinite with ι = ℕ, S = Icc 1 N, w k = (max k 1)^s, x t k = if 1 ≤ k then a t k else 0
    set w : ℕ → ℝ := fun k => ((max k 1 : ℕ) : ℝ) ^ s
    set x : ℝ → ℕ → ℝ := fun t k => if 1 ≤ k then a t k else 0
    have hw_pos : ∀ k : ℕ, 0 < w k := fun k => by
      have : (0 : ℝ) < ((max k 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < max k 1)
      positivity
    have hB_mem_of_int : ∀ k ∈ Finset.Icc 1 N, ∀ y : ℝ, IntB (getM B k) y → MemK y (getM B k) := by
      intro k hk y hy
      have hsnd := inK_sound (hinK_k k hk)
      exact ⟨hsnd.2.1, hsnd.2.2.2 y hy⟩
    have hT_int_B : ∀ k ∈ Finset.Icc 1 N, ∀ y : ℝ, MemK y (getM Tbox k) → IntB (getM B k) y := by
      intro k hk y hy
      exact (inK_sound (hinK_k k hk)).2.2.1 y hy.2
    have hcont_k : ∀ k ≥ 1, ContinuousOn (fun t => a t k) (Icc t0 (t0 + h)) := fun k hk1 =>
      fun t ht => (hsol.deriv t ht k hk1).continuousAt.continuousWithinAt
    -- Key helper: if (B, C) holds on [t0, σ), then by continuity it holds (non-strictly) on [t0, σ]
    have hclosed_step : ∀ σ ∈ Ioc t0 (t0 + h),
        (∀ t ∈ Ico t0 σ, (∀ k ∈ Finset.Icc 1 N, IntB (getM B k) (x t k)) ∧
          (∀ k ∉ Finset.Icc 1 N, w k * |x t k| < C)) →
        ∀ t ∈ Icc t0 σ, (∀ k ∈ Finset.Icc 1 N, MemK (a t k) (getM B k)) ∧
          (∀ k, N < k → |a t k| ≤ C / (k : ℝ) ^ s) := by
      intro σ hσ hprev t ht
      have ht_sub : t ∈ Icc t0 (t0 + h) := ⟨ht.1, le_trans ht.2 hσ.2⟩
      constructor
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        rcases eq_or_lt_of_le ht.2 with ht_eq | ht_lt
        · subst ht_eq
          have hBwf := (inK_sound (hinK_k k (Finset.mem_Icc.2 hk))).2.1
          have hne : (nhdsWithin t (Ico t0 t)).NeBot :=
            mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ico hσ.1.ne]; exact ⟨hσ.1.le, le_rfl⟩)
          have hlim : Filter.Tendsto (fun u => ((a u k : ℝ) : EReal))
              (nhdsWithin t (Ico t0 t)) (nhds ((a t k : ℝ) : EReal)) := by
            have hc := continuous_coe_real_ereal.continuousAt.comp
              (hsol.deriv t ⟨hσ.1.le, hσ.2⟩ k hk.1).continuousAt
            exact hc.tendsto.mono_left nhdsWithin_le_nhds
          have hev : ∀ᶠ u in nhdsWithin t (Ico t0 t),
              ((a u k : ℝ) : EReal) ∈ Icc (toF (getM B k).lo).toE (toF (getM B k).hi).toE := by
            filter_upwards [self_mem_nhdsWithin] with u hu
            have h1 := (hprev u hu).1 k (Finset.mem_Icc.2 hk)
            simp only [x, hk.1, ↓reduceIte] at h1
            exact ⟨h1.1.le, h1.2.le⟩
          have hmemE : ((a t k : ℝ) : EReal) ∈ Icc (toF (getM B k).lo).toE (toF (getM B k).hi).toE :=
            isClosed_Icc.mem_of_tendsto hlim hev
          have h0 : a t0 k ∈ (toI (getM B k)).toSet := by
            have h1 := (hprev t0 ⟨le_rfl, hσ.1⟩).1 k (Finset.mem_Icc.2 hk)
            simp only [x, hk.1, ↓reduceIte] at h1
            exact (hB_mem_of_int k (Finset.mem_Icc.2 hk) (a t0 k) h1).2
          obtain ⟨⟨hn1, _⟩, ⟨hn2, _⟩⟩ := mem_toSet_iff_toE.1 h0
          exact ⟨hBwf, mem_toSet_of_toE hn1 hn2 hmemE.1 hmemE.2⟩
        · have h1 := (hprev t ⟨ht.1, ht_lt⟩).1 k (Finset.mem_Icc.2 hk)
          simp only [x, hk.1, ↓reduceIte] at h1
          exact hB_mem_of_int k (Finset.mem_Icc.2 hk) (a t k) h1
      · intro k hkN
        have hk1 : 1 ≤ k := by omega
        have hk_not : k ∉ Finset.Icc 1 N := by simp only [Finset.mem_Icc]; omega
        have hk_pos : (0 : ℝ) < (k : ℝ) ^ s := by
          have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          positivity
        have hw_eq : w k = (k : ℝ) ^ s := by simp [w, hk1]
        rw [le_div_iff₀ hk_pos, mul_comm]
        rcases eq_or_lt_of_le ht.2 with ht_eq | ht_lt
        · subst ht_eq
          have hne : (nhdsWithin t (Ico t0 t)).NeBot :=
            mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ico hσ.1.ne]; exact ⟨hσ.1.le, le_rfl⟩)
          have hlim : Filter.Tendsto (fun u => (k : ℝ) ^ s * |a u k|)
              (nhdsWithin t (Ico t0 t)) (nhds ((k : ℝ) ^ s * |a t k|)) := by
            have hc := ((hsol.deriv t ⟨hσ.1.le, hσ.2⟩ k hk1).continuousAt.abs.const_mul ((k : ℝ) ^ s))
            exact hc.tendsto.mono_left nhdsWithin_le_nhds
          have hev : ∀ᶠ u in nhdsWithin t (Ico t0 t), (k : ℝ) ^ s * |a u k| ≤ C := by
            filter_upwards [self_mem_nhdsWithin] with u hu
            have h1 := (hprev u hu).2 k hk_not
            simp only [x, hk1, ↓reduceIte, hw_eq] at h1
            exact h1.le
          exact le_of_tendsto hlim hev
        · have h1 := (hprev t ⟨ht.1, ht_lt⟩).2 k hk_not
          simp only [x, hk1, ↓reduceIte, hw_eq] at h1
          exact h1.le
    -- Now invoke first_exit_infinite
    have htube : ∀ t ∈ Icc t0 (t0 + h),
        (∀ k ∈ Finset.Icc 1 N, IntB (getM B k) (x t k)) ∧
        (∀ k ∉ Finset.Icc 1 N, w k * |x t k| < C) := by
      refine first_exit_infinite (S := Finset.Icc 1 N) (w := w) (C := C) (a := t0) (b := t0 + h)
        (B := fun k => getM B k) (x := x) hC hw_pos (tailRegular_zero_pad hreg) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        have : (fun t => x t k) = (fun t => a t k) := funext fun t => by simp [x, hk.1]
        rw [this]; exact hcont_k k hk.1
      · intro k hk
        have hk' := Finset.mem_Icc.1 hk
        simp only [x, hk'.1, ↓reduceIte]
        have hmem : k - 1 ∈ List.range N := by rw [List.mem_range]; omega
        have h := List.all_eq_true.1 hallInX (k - 1) hmem
        have h1k : 1 + (k - 1) = k := by omega
        rw [h1k] at h
        exact (inK_sound h).2.2.1 (a t0 k) (hX k hk).2
      · intro k hk
        by_cases hk1 : 1 ≤ k
        · have hkN : N < k := by simp only [Finset.mem_Icc] at hk; omega
          simp only [x, hk1, ↓reduceIte, w, Nat.max_eq_left hk1]
          exact htail0 k hkN
        · simp only [x, hk1, ↓reduceIte, abs_zero, mul_zero]; exact hC
      · -- hpicard: apply duhamel_tube_mem on [t0, σ]
        intro σ hσ hprev k hk
        have hk' := Finset.mem_Icc.1 hk
        simp only [x, hk'.1, ↓reduceIte]
        have hcl := hclosed_step σ hσ hprev
        have hlam_pos : 0 < ν * (k : ℝ) ^ 2 := by
          have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          positivity
        have hderiv : ∀ t ∈ Icc t0 σ,
            HasDerivAt (fun s => a s k) (-(ν * (k : ℝ) ^ 2) * a t k + burgersNonlin (a t) k) t := by
          intro t ht
          have hd := hsol.deriv t ⟨ht.1, le_trans ht.2 hσ.2⟩ k hk'.1
          unfold burgersRHS at hd
          convert hd using 1; ring
        have hg_mem : ∀ t ∈ Icc t0 σ, MemK (burgersNonlin (a t) k) (getM G k) := by
          intro t ht
          have hcl_t := hcl t ht
          rw [burgersNonlin_eq_fin_add_tail hk'.1 hk'.2
              (hsol.summable t ⟨ht.1, le_trans ht.2 hσ.2⟩ k hk'.1),
              hG_k k hk, hR_k k hk]
          exact memK_add (memK_burgersFinNK hk'.1 hk'.2 hcl_t.1)
            (memK_burgersTailR hN hs hk'.1 hk'.2 hC hCK hcl_t.1 hcl_t.2)
        have hσ_sub : σ - t0 ∈ Icc 0 h := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
        have hdt := duhamel_tube_mem hlam_pos hσ.1.le hderiv (hX k hk) hg_mem
          ((hdc k hk).2.2.2.1 (σ - t0) hσ_sub) ((hdc k hk).2.2.2.2 (σ - t0) hσ_sub)
          σ ⟨hσ.1.le, le_rfl⟩
        rw [← hTbox_k k hk] at hdt
        exact hT_int_B k hk (a σ k) hdt
      · -- htail_iso: strict inward drift at w k * |x σ k| = C
        intro σ hσ hprev k hk heq
        by_cases hk1 : 1 ≤ k
        · have hkN : N < k := by simp only [Finset.mem_Icc] at hk; omega
          have hw_eq : w k = (k : ℝ) ^ s := by simp [w, hk1]
          simp only [x, hk1, ↓reduceIte, hw_eq] at heq
          have hcl := hclosed_step σ hσ hprev σ ⟨hσ.1.le, le_rfl⟩
          have hiso_k := burgersTailIsoCheck_sound hN hs hC hnuK hCK hcl.1 hcl.2 hiso k hkN
          have hd := hsol.deriv σ ⟨hσ.1.le, hσ.2⟩ k hk1
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          have hks_pos : (0 : ℝ) < (k : ℝ) ^ s := pow_pos hk_pos s
          have habs_eq : |a σ k| = C / (k : ℝ) ^ s := by
            rw [eq_div_iff hks_pos.ne', mul_comm]; exact heq
          have hpow2 : (k : ℝ) ^ s = (k : ℝ) ^ 2 * (k : ℝ) ^ (s - 2) := by
            rw [← pow_add, show 2 + (s - 2) = s by omega]
          rcases abs_cases (a σ k) with ⟨hpos, _⟩ | ⟨hneg, _⟩
          · -- a σ k = C / k^s
            have ha_eq : a σ k = C / (k : ℝ) ^ s := by linarith
            have hlt : ∀ t ∈ Ico t0 σ, a t k < a σ k := fun t ht => by
              have h1 := (hprev t ht).2 k hk
              simp only [x, hk1, ↓reduceIte, hw_eq] at h1
              have h2 : |a t k| < C / (k : ℝ) ^ s := by
                rw [lt_div_iff₀ hks_pos, mul_comm]; exact h1
              linarith [le_abs_self (a t k)]
            have hd_nn := deriv_nonneg_of_lt_left hσ.1 hd hlt
            unfold burgersRHS at hd_nn
            rw [ha_eq] at hd_nn
            have hmul : ν * C ≤ (k : ℝ) ^ (s - 2) * burgersNonlin (a σ) k := by
              have h1 : ν * (k : ℝ) ^ 2 * (C / (k : ℝ) ^ s) ≤ burgersNonlin (a σ) k := by linarith
              have h2 : (k : ℝ) ^ (s - 2) * (ν * (k : ℝ) ^ 2 * (C / (k : ℝ) ^ s)) = ν * C := by
                rw [hpow2]; field_simp
              calc ν * C = (k : ℝ) ^ (s - 2) * (ν * (k : ℝ) ^ 2 * (C / (k : ℝ) ^ s)) := h2.symm
                _ ≤ (k : ℝ) ^ (s - 2) * burgersNonlin (a σ) k := by gcongr
            have h3 : (k : ℝ) ^ (s - 2) * burgersNonlin (a σ) k ≤
                (k : ℝ) ^ (s - 2) * |burgersNonlin (a σ) k| := by
              gcongr; exact le_abs_self _
            linarith
          · -- a σ k = -C / k^s
            have ha_eq : a σ k = -(C / (k : ℝ) ^ s) := by linarith
            have hgt : ∀ t ∈ Ico t0 σ, a σ k < a t k := fun t ht => by
              have h1 := (hprev t ht).2 k hk
              simp only [x, hk1, ↓reduceIte, hw_eq] at h1
              have h2 : |a t k| < C / (k : ℝ) ^ s := by
                rw [lt_div_iff₀ hks_pos, mul_comm]; exact h1
              linarith [neg_abs_le (a t k)]
            have hd_np := deriv_nonpos_of_gt_left hσ.1 hd hgt
            unfold burgersRHS at hd_np
            rw [ha_eq] at hd_np
            have hmul : ν * C ≤ (k : ℝ) ^ (s - 2) * (-burgersNonlin (a σ) k) := by
              have h1 : ν * (k : ℝ) ^ 2 * (C / (k : ℝ) ^ s) ≤ -burgersNonlin (a σ) k := by linarith
              have h2 : (k : ℝ) ^ (s - 2) * (ν * (k : ℝ) ^ 2 * (C / (k : ℝ) ^ s)) = ν * C := by
                rw [hpow2]; field_simp
              calc ν * C = (k : ℝ) ^ (s - 2) * (ν * (k : ℝ) ^ 2 * (C / (k : ℝ) ^ s)) := h2.symm
                _ ≤ (k : ℝ) ^ (s - 2) * (-burgersNonlin (a σ) k) := by gcongr
            have h3 : (k : ℝ) ^ (s - 2) * (-burgersNonlin (a σ) k) ≤
                (k : ℝ) ^ (s - 2) * |burgersNonlin (a σ) k| := by
              gcongr; exact neg_le_abs _
            linarith
        · simp only [x, hk1, ↓reduceIte, abs_zero, mul_zero] at heq; linarith
    -- Now conclude both parts at t0 + h!
    constructor
    · -- Order-2 Duhamel endpoint enclosure for 1 ≤ k ≤ N
      intro k hk
      have hk' := Finset.mem_Icc.1 hk
      have htube_all : ∀ t ∈ Icc t0 (t0 + h),
          (∀ j ∈ Finset.Icc 1 N, MemK (a t j) (getM B j)) ∧
          (∀ j, N < j → |a t j| ≤ C / (j : ℝ) ^ s) := by
        intro t ht
        constructor
        · intro j hj
          have hj' := Finset.mem_Icc.1 hj
          have h1 := (htube t ht).1 j hj
          simp only [x, hj'.1, ↓reduceIte] at h1
          exact hB_mem_of_int j hj (a t j) h1
        · intro j hjN
          have hj1 : 1 ≤ j := by omega
          have hj_not : j ∉ Finset.Icc 1 N := by simp only [Finset.mem_Icc]; omega
          have h1 := (htube t ht).2 j hj_not
          simp only [x, hj1, ↓reduceIte, w, Nat.max_eq_left hj1] at h1
          have hjs : (0 : ℝ) < (j : ℝ) ^ s := by
            have : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
            positivity
          rw [le_div_iff₀ hjs, mul_comm]; exact h1.le
      have hlam_pos : 0 < ν * (k : ℝ) ^ 2 := by
        have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        positivity
      have hderiv_k : ∀ t ∈ Icc t0 (t0 + h),
          HasDerivAt (fun s => a s k)
            (-(ν * (k : ℝ) ^ 2) * a t k + (burgersFinN N (a t) k + burgersTailR N (a t) k)) t := by
        intro t ht
        have hd := hsol.deriv t ht k hk'.1
        unfold burgersRHS at hd
        rw [burgersNonlin_eq_fin_add_tail hk'.1 hk'.2 (hsol.summable t ht k hk'.1)] at hd
        convert hd using 1; ring
      have hg0_deriv : ∀ t ∈ Icc t0 (t0 + h),
          HasDerivAt (fun u => burgersFinN N (a u) k)
            (burgersFinNDeriv N (a t) (fun j => burgersRHS ν (a t) j) k) t := by
        intro t ht
        exact hasDerivAt_burgersFinN (da := fun u j => burgersRHS ν (a u) j)
          (fun j hj => hsol.deriv t ht j (Finset.mem_Icc.1 hj).1) hk'.2
      have hG0_k : MemK (burgersFinN N (a t0) k) (burgersFinNK N X k) :=
        memK_burgersFinNK hk'.1 hk'.2 hX
      have hR_t : ∀ t ∈ Icc t0 (t0 + h), MemK (burgersTailR N (a t) k) (getM R k) := by
        intro t ht
        rw [hR_k k hk]
        exact memK_burgersTailR hN hs hk'.1 hk'.2 hC hCK (htube_all t ht).1 (htube_all t ht).2
      set dB := ks.map fun j =>
        KI.add (KI.neg (KI.mul (KI.mul nuK (kiNat (j * j))) (getM B j))) (getM G j)
      have hdB_t : ∀ t ∈ Icc t0 (t0 + h), ∀ j ∈ Finset.Icc 1 N,
          MemK (burgersRHS ν (a t) j) (getM dB j) := by
        intro t ht j hj
        have hj' := Finset.mem_Icc.1 hj
        have hdB_eq : getM dB j =
            KI.add (KI.neg (KI.mul (KI.mul nuK (kiNat (j * j))) (getM B j))) (getM G j) :=
          getM_map_range N _ (⟨0, 0⟩ : KI) hj'.1 hj'.2
        rw [hdB_eq]
        unfold burgersRHS
        have hjj : (j : ℝ) ^ 2 = ((j * j : ℕ) : ℝ) := by push_cast; ring
        have hlin : MemK (-ν * (j : ℝ) ^ 2 * a t j)
            (KI.neg (KI.mul (KI.mul nuK (kiNat (j * j))) (getM B j))) := by
          rw [show -ν * (j : ℝ) ^ 2 * a t j = -(ν * ((j * j : ℕ) : ℝ) * a t j) by rw [← hjj]; ring]
          exact memK_neg (memK_mul (memK_mul hnuK (memK_kiNat (j * j))) ((htube_all t ht).1 j hj))
        have hnonlin : MemK (burgersNonlin (a t) j) (getM G j) := by
          rw [burgersNonlin_eq_fin_add_tail hj'.1 hj'.2 (hsol.summable t ht j hj'.1),
              hG_k j hj, hR_k j hj]
          exact memK_add (memK_burgersFinNK hj'.1 hj'.2 (htube_all t ht).1)
            (memK_burgersTailR hN hs hj'.1 hj'.2 hC hCK (htube_all t ht).1 (htube_all t ht).2)
        exact memK_add hlin hnonlin
      have hDG_t : ∀ t ∈ Icc t0 (t0 + h),
          MemK (burgersFinNDeriv N (a t) (fun j => burgersRHS ν (a t) j) k)
            (burgersFinNDerivK N B dB k) := fun t ht =>
        memK_burgersFinNDerivK hk'.1 hk'.2 (htube_all t ht).1 (hdB_t t ht)
      have hE_eq : t0 + h - t0 = h := by ring
      have hord2 := duhamel_order2_mem hlam_pos (by linarith : t0 ≤ t0 + h) hderiv_k hg0_deriv
        (hX k hk) hG0_k hR_t hDG_t
        (by rw [hE_eq]; exact (hdc k hk).1)
        (by rw [hE_eq]; exact (hdc k hk).2.1)
        (by rw [hE_eq]; exact (hdc k hk).2.2.1)
      have hXnext_k : getM Xnext k =
          KI.add (KI.add (KI.mul (getM dc.E k) (getM X k))
                         (KI.mul (getM dc.P1 k) (KI.add (burgersFinNK N X k) (getM R k))))
                 (KI.mul (getM dc.P2 k) (burgersFinNDerivK N B dB k)) := by
        rw [← hXnext]
        change (ks.map _).getD (k - 1) (⟨0, 0⟩ : KI) = _
        rw [getM_map_range N _ (⟨0, 0⟩ : KI) hk'.1 hk'.2]
        have h2 : getM (ks.map fun m => burgersFinNK N X m) k = burgersFinNK N X k :=
          getM_map_range N (fun m => burgersFinNK N X m) (⟨0, 0⟩ : KI) hk'.1 hk'.2
        have h3 : getM (ks.map fun m => burgersFinNDerivK N B dB m) k = burgersFinNDerivK N B dB k :=
          getM_map_range N (fun m => burgersFinNDerivK N B dB m) (⟨0, 0⟩ : KI) hk'.1 hk'.2
        rw [h2, h3]
      rw [hXnext_k]; exact hord2
    · -- Tail bound at t0 + h
      intro k hkN
      have hk1 : 1 ≤ k := by omega
      have hk_not : k ∉ Finset.Icc 1 N := by simp only [Finset.mem_Icc]; omega
      have h1 := (htube (t0 + h) ⟨by linarith, le_rfl⟩).2 k hk_not
      simpa [x, hk1, w, Nat.max_eq_left hk1] using h1

private theorem isBurgersSol_mono {ν : ℝ} {a : ℝ → ℕ → ℝ} {t0 t1 s0 s1 : ℝ}
    (hsol : IsBurgersSol ν a t0 t1) (h0 : t0 ≤ s0) (h1 : s1 ≤ t1) :
    IsBurgersSol ν a s0 s1 :=
  ⟨fun t ht => hsol.summable t ⟨le_trans h0 ht.1, le_trans ht.2 h1⟩,
   fun t ht => hsol.deriv t ⟨le_trans h0 ht.1, le_trans ht.2 h1⟩⟩

private theorem tailRegular_mono {ι : Type*} {w : ι → ℝ} {a : ℝ → ι → ℝ} {t0 t1 s0 s1 : ℝ}
    (hreg : TailRegular w a t0 t1) (h0 : t0 ≤ s0) (h1 : s1 ≤ t1) :
    TailRegular w a s0 s1 :=
  ⟨fun t ht => hreg.decay t ⟨le_trans h0 ht.1, le_trans ht.2 h1⟩,
   fun t ht ε hε => by
     obtain ⟨δ, hδ, hc⟩ := hreg.unif_cont t ⟨le_trans h0 ht.1, le_trans ht.2 h1⟩ ε hε
     exact ⟨δ, hδ, fun t' ht' => hc t' ⟨le_trans h0 ht'.1, le_trans ht'.2 h1⟩⟩⟩

theorem burgersRunLoop_sound {ν h C : ℝ} {nuK CK : KI} {N s : ℕ}
    {dc : DuhamelCoeffs} {a : ℝ → ℕ → ℝ}
    (hν : 0 < ν) (hh : 0 < h) (hN : 1 ≤ N) (hs : 2 ≤ s) (hC : 0 < C)
    (hnuK : MemK ν nuK) (hCK : MemK C CK)
    (hdc : DuhamelCoeffsValid ν h N dc) :
    ∀ (nSteps : ℕ) (t0 : ℝ) (X Xend : List KI),
      IsBurgersSol ν a t0 (t0 + nSteps * h) →
      TailRegular (fun k : ℕ => ((max k 1 : ℕ) : ℝ) ^ s) a t0 (t0 + nSteps * h) →
      (∀ k ∈ Finset.Icc 1 N, MemK (a t0 k) (getM X k)) →
      (∀ k, N < k → (k : ℝ) ^ s * |a t0 k| < C) →
      burgersRunLoop nuK N s CK dc nSteps X = some Xend →
      (∀ k ∈ Finset.Icc 1 N, MemK (a (t0 + nSteps * h) k) (getM Xend k)) ∧
      (∀ k, N < k → (k : ℝ) ^ s * |a (t0 + nSteps * h) k| < C)
  | 0, t0, X, Xend, _, _, hX, htail, hrun => by
      simp only [burgersRunLoop, Option.some.injEq] at hrun
      subst hrun; exact ⟨by simpa using hX, by simpa using htail⟩
  | n + 1, t0, X, Xend, hsol, hreg, hX, htail, hrun => by
      simp only [burgersRunLoop] at hrun
      cases hst : burgersStep nuK N s CK dc X with
      | none => simp [hst] at hrun
      | some X' =>
        simp only [hst] at hrun
        have ht1 : t0 + h ≤ t0 + ((n + 1 : ℕ) : ℝ) * h := by push_cast; nlinarith
        have hstep := burgersVerifyStep_sound hν hh hN hs hC hnuK hCK hdc
          (isBurgersSol_mono hsol le_rfl ht1) (tailRegular_mono hreg le_rfl ht1)
          hX htail hst
        have hsum_eq : t0 + ((n + 1 : ℕ) : ℝ) * h = (t0 + h) + (n : ℝ) * h := by push_cast; ring
        rw [hsum_eq] at hsol hreg ⊢
        exact burgersRunLoop_sound hν hh hN hs hC hnuK hCK hdc n (t0 + h) X' Xend
          (isBurgersSol_mono hsol (by linarith) le_rfl)
          (tailRegular_mono hreg (by linarith) le_rfl)
          hstep.1 hstep.2 hrun

end RealFP.PDE

namespace RealFP

open RealFP.PDE Interval64 Interval64.Spec Interval64.KF

/-- **Main soundness theorem for the 1D viscous Burgers infinite Fourier system.**

If `a(t, k)` (`k ≥ 1`) solves the full infinite Fourier-sine Burgers ODE system on
`[0, nSteps * h]` with weighted tail regularity `k^s |a_k(t)| → 0`, satisfies the
initial finite-mode enclosure `X0` and strict tail bound `k^s |a_k(0)| < C`, and the
kernel checker `burgersCheck` returns `true`, then at `T = nSteps * h`:
1. Every low mode `1 ≤ k ≤ N` lies in its target rational interval `Y[k-1]`.
2. Every high mode `k > N` still satisfies `k^s |a_k(T)| < C`. -/
theorem burgers_sound {ν h C : ℚ} {N s nSteps : ℕ} {X0 Y : List (ℚ × ℚ)}
    {a : ℝ → ℕ → ℝ}
    (hsol : IsBurgersSol (ν : ℝ) a 0 ((nSteps : ℝ) * (h : ℝ)))
    (hreg : TailRegular (fun k : ℕ => ((max k 1 : ℕ) : ℝ) ^ s) a 0 ((nSteps : ℝ) * (h : ℝ)))
    (hinit_fin : ∀ k ∈ Finset.Icc 1 N,
      let p := X0.getD (k - 1) (0, 0)
      (p.1 : ℝ) ≤ a 0 k ∧ a 0 k ≤ (p.2 : ℝ))
    (hinit_tail : ∀ k, N < k → (k : ℝ) ^ s * |a 0 k| < (C : ℝ))
    (hcheck : burgersCheck ν h N s C nSteps X0 Y = true) :
    (∀ k ∈ Finset.Icc 1 N,
      let p := Y.getD (k - 1) (0, 0)
      (p.1 : ℝ) ≤ a ((nSteps : ℝ) * (h : ℝ)) k ∧ a ((nSteps : ℝ) * (h : ℝ)) k ≤ (p.2 : ℝ)) ∧
    (∀ k, N < k → (k : ℝ) ^ s * |a ((nSteps : ℝ) * (h : ℝ)) k| < (C : ℝ)) := by
  unfold burgersCheck at hcheck
  split_ifs at hcheck with hcond
  · simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_or, not_not] at hcond
    obtain ⟨⟨⟨⟨hνq, hhq⟩, hN⟩, hs⟩, hCq⟩ := hcond
    have hν : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast hνq
    have hh : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hhq
    have hC : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hCq
    dsimp only at hcheck
    cases hrun : burgersRunLoop (KI.ofRat ν) N s (KI.ofRat C)
        (mkDuhamelCoeffs (KI.ofRat ν) (KI.ofRat h) N) nSteps
        (X0.map fun p => KI.ofRatInterval p.1 p.2) with
    | none => simp [hrun] at hcheck
    | some Xend =>
      simp only [hrun] at hcheck
      have hXinit : ∀ k ∈ Finset.Icc 1 N,
          MemK (a 0 k) (getM (X0.map fun p => KI.ofRatInterval p.1 p.2) k) := by
        intro k hk
        have hbounds := hinit_fin k hk
        by_cases hlt : k - 1 < X0.length
        · have hget : getM (X0.map fun p => KI.ofRatInterval p.1 p.2) k =
              KI.ofRatInterval (X0.getD (k - 1) (0, 0)).1 (X0.getD (k - 1) (0, 0)).2 := by
            unfold getM
            simp [List.getD_eq_getElem?_getD, hlt]
          rw [hget]
          exact memK_ofRatInterval hbounds.1 hbounds.2
        · have hget1 : X0.getD (k - 1) (0, 0) = (0, 0) := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : X0.length ≤ k - 1)]
          have hget2 : getM (X0.map fun p => KI.ofRatInterval p.1 p.2) k = ⟨0, 0⟩ := by
            unfold getM
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : X0.length ≤ k - 1)]
          rw [hget1] at hbounds
          rw [hget2]
          have ha0 : a 0 k = 0 := by norm_num at hbounds; linarith
          rw [ha0]; exact memK_zero
      have hsol' : IsBurgersSol (ν : ℝ) a 0 (0 + (nSteps : ℝ) * (h : ℝ)) := by simpa using hsol
      have hreg' : TailRegular (fun k : ℕ => ((max k 1 : ℕ) : ℝ) ^ s) a 0 (0 + (nSteps : ℝ) * (h : ℝ)) := by
        simpa using hreg
      have hdc := mkDuhamelCoeffs_valid (N := N) hν hh (memK_ofRat ν) (memK_ofRat h)
      have hres := burgersRunLoop_sound hν hh hN hs hC (memK_ofRat ν) (memK_ofRat C) hdc
        nSteps 0 _ Xend hsol' hreg' hXinit hinit_tail hrun
      simp only [zero_add] at hres
      refine ⟨fun k hk => ?_, hres.2⟩
      have hk' := Finset.mem_Icc.1 hk
      have hmem : k - 1 ∈ List.range N := by rw [List.mem_range]; omega
      have hsub := List.all_eq_true.1 hcheck (k - 1) hmem
      have h1k : 1 + (k - 1) = k := by omega
      rw [h1k] at hsub
      simp only [Bool.and_eq_true] at hsub
      exact ⟨leK_sound hsub.1 (memK_ofRat _) (hres.1 k hk),
             leK_sound hsub.2 (hres.1 k hk) (memK_ofRat _)⟩

end RealFP


namespace RealFP.PDE

/-! ### Fast zero-division, certificate-driven checker (`burgersCheckC`)

Precomputes all step-invariant constants (`k/2`, `k/4`, `ν k²`, `1/m^s`, Duhamel factors,
and tail-isolation weights) once per trajectory so each verified step executes **zero**
`KI.div` and **zero** `KI.ofRat` calls, and accepts precomputed step tubes `Bs` so tube
search never runs inside the Lean kernel. -/

structure BurgersPrecomp where
  dc : DuhamelCoeffs
  lamK : List KI        -- ν * k² for k = 1 .. N
  halfK : List KI       -- k / 2 for k = 1 .. N
  quarterK : List KI    -- k / 4 for k = 1 .. N
  invPow : List KI      -- 1 / (N + 1 + r)^s for r = 0 .. N
  tailRad2 : List KI    -- C² / ((N + 1 + k)^s * (s - 1) * N^(s - 1)) for k = 1 .. N
  tailL1 : KI           -- C / ((s - 1) * N^(s - 1))
  powHalf : List KI     -- (Nhalf + r)^s for r = 0 .. N - Nhalf
  wLowFac : List KI     -- ((N + 1) / (N + 1 - (1 + r)))^s for r = 0 .. Nhalf - 2
  invTwo : KI           -- 1 / 2
  invN1 : KI            -- 1 / (N + 1)
  twoPowS : KI          -- 2^s
  nuC : KI              -- ν * C

def mkBurgersPrecomp (nuK hK CK : KI) (N s : ℕ) : BurgersPrecomp :=
  let ks := (List.range N).map (· + 1)
  let Nhalf := (N + 2) / 2
  let dc := mkDuhamelCoeffs nuK hK N
  let lamK := ks.map fun k => KI.mul nuK (kiNat (k * k))
  let halfK := ks.map fun (k : ℕ) => KI.ofRat (((k : ℕ) : ℚ) / 2)
  let quarterK := ks.map fun (k : ℕ) => KI.ofRat (((k : ℕ) : ℚ) / 4)
  let invPow := (List.range (N + 1)).map fun r => KI.div KI.one (kiPow (kiNat (N + 1 + r)) s)
  let denomTail := KI.mul (kiNat (s - 1)) (kiPow (kiNat N) (s - 1))
  let tailL1 := KI.div CK denomTail
  let CK2 := KI.mul CK CK
  let tailRad2 := ks.map fun k =>
    KI.div CK2 (KI.mul (kiPow (kiNat (N + 1 + k)) s) denomTail)
  let powHalf := (List.range (N + 1 - Nhalf)).map fun r => kiPow (kiNat (Nhalf + r)) s
  let wLowFac := (List.range (Nhalf - 1)).map fun r =>
    kiPow (KI.div (kiNat (N + 1)) (kiNat (N + 1 - (1 + r)))) s
  let invTwo := KI.ofRat (1 / 2)
  let invN1 := KI.ofRat (1 / ((N + 1 : ℕ) : ℚ))
  let twoPowS := kiNat (2 ^ s)
  let nuC := KI.mul nuK CK
  { dc, lamK, halfK, quarterK, invPow, tailRad2, tailL1, powHalf, wLowFac, invTwo, invN1, twoPowS, nuC }

def BurgersPrecompValid (ν h C : ℝ) (N s : ℕ) (P : BurgersPrecomp) : Prop :=
  let Nhalf := (N + 2) / 2
  DuhamelCoeffsValid ν h N P.dc ∧
  (∀ k ∈ Finset.Icc 1 N, MemK (ν * (k : ℝ) ^ 2) (getM P.lamK k)) ∧
  (∀ k ∈ Finset.Icc 1 N, MemK ((k : ℝ) / 2) (getM P.halfK k)) ∧
  (∀ k ∈ Finset.Icc 1 N, MemK ((k : ℝ) / 4) (getM P.quarterK k)) ∧
  (∀ r < N + 1, MemK ((1 : ℝ) / ((N + 1 + r : ℕ) : ℝ) ^ s) (P.invPow.getD r ⟨0, 0⟩)) ∧
  (∀ k ∈ Finset.Icc 1 N,
    MemK ((C * C) / (((N + 1 + k : ℕ) : ℝ) ^ s * (((s - 1 : ℕ) : ℝ) * (N : ℝ) ^ (s - 1))))
      (getM P.tailRad2 k)) ∧
  MemK (C / (((s - 1 : ℕ) : ℝ) * (N : ℝ) ^ (s - 1))) P.tailL1 ∧
  (∀ r < N + 1 - Nhalf, MemK (((Nhalf + r : ℕ) : ℝ) ^ s) (P.powHalf.getD r ⟨0, 0⟩)) ∧
  (∀ r < Nhalf - 1,
    MemK ((((N + 1 : ℕ) : ℝ) / ((N + 1 - (1 + r) : ℕ) : ℝ)) ^ s) (P.wLowFac.getD r ⟨0, 0⟩)) ∧
  MemK ((1 : ℝ) / 2) P.invTwo ∧
  MemK ((1 : ℝ) / ((N + 1 : ℕ) : ℝ)) P.invN1 ∧
  MemK ((2 ^ s : ℕ) : ℝ) P.twoPowS ∧
  MemK (ν * C) P.nuC

theorem mkBurgersPrecomp_valid {ν h C : ℝ} {nuK hK CK : KI} {N s : ℕ}
    (hν : 0 < ν) (hh : 0 < h) (hN : 1 ≤ N) (hs : 2 ≤ s)
    (hnuK : MemK ν nuK) (hhK : MemK h hK) (hCK : MemK C CK) :
    BurgersPrecompValid ν h C N s (mkBurgersPrecomp nuK hK CK N s) := by
  have hs1_pos : (0 : ℝ) < ((s - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < s - 1)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  refine ⟨mkDuhamelCoeffs_valid hν hh hnuK hhK, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk; simp only [Finset.mem_Icc] at hk
    unfold getM mkBurgersPrecomp; dsimp only
    rw [getM_map_range N _ (⟨0, 0⟩ : KI) hk.1 hk.2]
    have hkk : (k : ℝ) ^ 2 = ((k * k : ℕ) : ℝ) := by push_cast; ring
    rw [hkk]; exact memK_mul hnuK (memK_kiNat (k * k))
  · intro k hk; simp only [Finset.mem_Icc] at hk
    unfold getM mkBurgersPrecomp; dsimp only
    rw [getM_map_range N _ (⟨0, 0⟩ : KI) hk.1 hk.2]
    simpa using memK_ofRat ((k : ℚ) / 2)
  · intro k hk; simp only [Finset.mem_Icc] at hk
    unfold getM mkBurgersPrecomp; dsimp only
    rw [getM_map_range N _ (⟨0, 0⟩ : KI) hk.1 hk.2]
    simpa using memK_ofRat ((k : ℚ) / 4)
  · intro r hr
    unfold mkBurgersPrecomp
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr, Option.map_some, Option.getD_some]
    exact memK_div memK_one (memK_kiPow (memK_kiNat _) s) (by positivity)
  · intro k hk; simp only [Finset.mem_Icc] at hk
    unfold getM mkBurgersPrecomp; dsimp only
    rw [getM_map_range N _ (⟨0, 0⟩ : KI) hk.1 hk.2]
    exact memK_div (memK_mul hCK hCK)
      (memK_mul (memK_kiPow (memK_kiNat _) s) (memK_mul (memK_kiNat _) (memK_kiPow (memK_kiNat _) (s - 1))))
      (by positivity)
  · unfold mkBurgersPrecomp
    exact memK_div hCK (memK_mul (memK_kiNat _) (memK_kiPow (memK_kiNat _) (s - 1))) (by positivity)
  · intro r hr
    unfold mkBurgersPrecomp
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr, Option.map_some, Option.getD_some]
    exact memK_kiPow (memK_kiNat _) s
  · intro r hr
    unfold mkBurgersPrecomp
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr, Option.map_some, Option.getD_some]
    have hden : ((N + 1 - (1 + r) : ℕ) : ℝ) ≠ 0 := by
      have : 0 < N + 1 - (1 + r) := by omega
      exact_mod_cast this.ne'
    exact memK_kiPow (memK_div (memK_kiNat _) (memK_kiNat _) hden) s
  · unfold mkBurgersPrecomp; simpa using memK_ofRat (1 / 2)
  · unfold mkBurgersPrecomp; simpa using memK_ofRat (1 / ((N + 1 : ℕ) : ℚ))
  · unfold mkBurgersPrecomp; exact memK_kiNat (2 ^ s)
  · unfold mkBurgersPrecomp; exact memK_mul hnuK hCK

/-- Zero-division `burgersFinNK` using precomputed `halfK` and `quarterK`. -/
def burgersFinNKF (P : BurgersPrecomp) (N : ℕ) (X : List KI) (k : ℕ) : KI :=
  let s1 := sumK ((List.range (N - k)).map fun r =>
    KI.mul (getM X (1 + r)) (getM X (1 + r + k)))
  let s2 := sumK ((List.range (k - 1)).map fun r =>
    KI.mul (getM X (1 + r)) (getM X (k - (1 + r))))
  KI.sub (KI.mul (getM P.halfK k) s1) (KI.mul (getM P.quarterK k) s2)

/-- Zero-division `burgersFinNDerivK` using precomputed `halfK` (and symmetry on `s2`:
`(k/4) ∑ (da_j a_{k-j} + a_j da_{k-j}) = (k/2) ∑ da_j a_{k-j}`). -/
def burgersFinNDerivKF (P : BurgersPrecomp) (N : ℕ) (B dB : List KI) (k : ℕ) : KI :=
  let s1 := sumK ((List.range (N - k)).map fun r =>
    KI.add (KI.mul (getM dB (1 + r)) (getM B (1 + r + k)))
           (KI.mul (getM B (1 + r)) (getM dB (1 + r + k))))
  let s2 := sumK ((List.range (k - 1)).map fun r =>
    KI.mul (getM dB (1 + r)) (getM B (k - (1 + r))))
  KI.mul (getM P.halfK k) (KI.sub s1 s2)

/-- Zero-division `burgersTailRadK` using precomputed `invPow`, `tailRad2`, `halfK`. -/
def burgersTailRadKF (P : BurgersPrecomp) (N : ℕ) (B : List KI) (CK : KI) (k : ℕ) : KI :=
  let s1 := sumK ((List.range k).map fun r =>
    let j := N - k + 1 + r
    KI.mul (absMaxK (getM B j)) (P.invPow.getD r ⟨0, 0⟩))
  KI.mul (getM P.halfK k) (KI.add (KI.mul CK s1) (getM P.tailRad2 k))

/-- Zero-division `burgersTailIsoCheck` using precomputed weights. -/
def burgersTailIsoCheckF (P : BurgersPrecomp) (N : ℕ) (B : List KI) (CK : KI) : Bool :=
  let Nhalf := (N + 2) / 2
  let L1 := KI.add (sumK ((List.range N).map fun r => absMaxK (getM B (1 + r)))) P.tailL1
  let L1_tail := KI.add (sumK ((List.range (N + 1 - Nhalf)).map fun r =>
    absMaxK (getM B (Nhalf + r)))) P.tailL1
  let D_half := maxListK CK ((List.range (N + 1 - Nhalf)).map fun r =>
    KI.mul (P.powHalf.getD r ⟨0, 0⟩) (absMaxK (getM B (Nhalf + r))))
  let W_low := sumK ((List.range (Nhalf - 1)).map fun r =>
    KI.mul (absMaxK (getM B (1 + r))) (P.wLowFac.getD r ⟨0, 0⟩))
  let t1 := KI.mul P.invTwo (KI.mul CK L1)
  let t2 := KI.mul P.invTwo (KI.mul D_half (KI.add W_low (KI.mul P.twoPowS L1_tail)))
  let lhs := KI.mul P.invN1 (KI.add t1 t2)
  ltK lhs P.nuC

/-- Zero-division step verifier taking a precomputed candidate tube `B`. -/
def burgersVerifyStepF (P : BurgersPrecomp) (N : ℕ) (CK : KI)
    (X B : List KI) : Option (List KI) :=
  let ks := (List.range N).map (· + 1)
  let R := ks.map fun k => symK (burgersTailRadKF P N B CK k)
  let G := ks.map fun k => KI.add (burgersFinNKF P N B k) (getM R k)
  let Tbox := ks.map fun k =>
    let xk := getM X k
    KI.hull xk (KI.add (KI.mul (getM P.dc.Etube k) xk) (KI.mul (getM P.dc.P1tube k) (getM G k)))
  if !allInK N X B || !allInK N Tbox B then none
  else if !burgersTailIsoCheckF P N B CK then none
  else
    let G0 := ks.map fun k => burgersFinNKF P N X k
    let dB := ks.map fun k =>
      KI.add (KI.neg (KI.mul (getM P.lamK k) (getM B k))) (getM G k)
    let DG := ks.map fun k => burgersFinNDerivKF P N B dB k
    let Xnext := ks.map fun k =>
      KI.add (KI.add (KI.mul (getM P.dc.E k) (getM X k))
                     (KI.mul (getM P.dc.P1 k) (KI.add (getM G0 k) (getM R k))))
             (KI.mul (getM P.dc.P2 k) (getM DG k))
    some Xnext

/-- Untrusted fast tube finder using `BurgersPrecomp`. -/
def burgersFindTubeF (P : BurgersPrecomp) (N : ℕ) (CK : KI) (X : List KI) : List KI :=
  let ks := (List.range N).map (· + 1)
  let frac := KI.ofRat (1 / 4)
  let pad := KI.ofRat (1 / 1000000)
  let B0 := ks.map fun k =>
    let xk := getM X k
    let g0 := KI.add (burgersFinNKF P N X k) (symK (burgersTailRadKF P N X CK k))
    let tk := KI.hull xk (KI.add (KI.mul (getM P.dc.Etube k) xk) (KI.mul (getM P.dc.P1tube k) g0))
    expandK tk frac pad
  let rec loop (fuel : ℕ) (B : List KI) : List KI :=
    match fuel with
    | 0 => B
    | fuel' + 1 =>
      let Tbox := ks.map fun k =>
        let xk := getM X k
        let gk := KI.add (burgersFinNKF P N B k) (symK (burgersTailRadKF P N B CK k))
        KI.hull xk (KI.add (KI.mul (getM P.dc.Etube k) xk) (KI.mul (getM P.dc.P1tube k) gk))
      if allInK N X B && allInK N Tbox B then B
      else loop fuel' (Tbox.map fun t => expandK t frac pad)
  loop 8 B0

/-- Untrusted certificate generator: produces the list of `nSteps` tubes `Bs`. -/
def burgersGenCert (ν h : ℚ) (N s : ℕ) (C : ℚ) (nSteps : ℕ)
    (X0 : List (ℚ × ℚ)) : List (List KI) :=
  let P := mkBurgersPrecomp (KI.ofRat ν) (KI.ofRat h) (KI.ofRat C) N s
  let CK := KI.ofRat C
  let Xinit := X0.map fun p => KI.ofRatInterval p.1 p.2
  let rec go (n : ℕ) (X : List KI) (acc : List (List KI)) : List (List KI) :=
    match n with
    | 0 => acc.reverse
    | n' + 1 =>
      let B := burgersFindTubeF P N CK X
      match burgersVerifyStepF P N CK X B with
      | none => acc.reverse
      | some X' => go n' X' (B :: acc)
  go nSteps Xinit []

/-- Certificate-driven multi-step loop. -/
def burgersRunCert (P : BurgersPrecomp) (N : ℕ) (CK : KI) :
    List (List KI) → List KI → Option (List KI)
  | [], X => some X
  | B :: Bs, X =>
    match burgersVerifyStepF P N CK X B with
    | none => none
    | some X' => burgersRunCert P N CK Bs X'

/-- Fast zero-division, certificate-driven Burgers checker. -/
def burgersCheckC (ν h : ℚ) (N s : ℕ) (C : ℚ) (nSteps : ℕ)
    (X0 Y : List (ℚ × ℚ)) (Bs : List (List KI)) : Bool :=
  if !(0 < ν) || !(0 < h) || !(1 ≤ N) || !(2 ≤ s) || !(0 < C) || !(Bs.length == nSteps) then false
  else
    let CK := KI.ofRat C
    let P := mkBurgersPrecomp (KI.ofRat ν) (KI.ofRat h) CK N s
    let Xinit := X0.map fun p => KI.ofRatInterval p.1 p.2
    match burgersRunCert P N CK Bs Xinit with
    | none => false
    | some Xend =>
      (List.range N).all fun r =>
        let p := Y.getD r (0, 0)
        leK (KI.ofRat p.1) (getM Xend (1 + r)) && leK (getM Xend (1 + r)) (KI.ofRat p.2)

/-! ### Soundness of the fast zero-division checker -/

theorem memK_burgersFinNKF {ν h C : ℝ} {N s k : ℕ} {P : BurgersPrecomp} {a : ℕ → ℝ} {X : List KI}
    (hP : BurgersPrecompValid ν h C N s P)
    (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hX : ∀ j ∈ Finset.Icc 1 N, MemK (a j) (getM X j)) :
    MemK (burgersFinN N a k) (burgersFinNKF P N X k) := by
  unfold burgersFinN burgersFinNKF
  have hkI : k ∈ Finset.Icc 1 N := Finset.mem_Icc.2 ⟨hk1, hkN⟩
  have hs1 : MemK (∑ j ∈ Finset.Icc 1 (N - k), a j * a (j + k))
      (sumK ((List.range (N - k)).map fun r =>
        KI.mul (getM X (1 + r)) (getM X (1 + r + k)))) := by
    rw [sum_Icc_eq_list_sum, show N - k + 1 - 1 = N - k by omega]
    exact memK_sumK (List.range (N - k)) (fun r => a (1 + r) * a (1 + r + k))
      (fun r => KI.mul (getM X (1 + r)) (getM X (1 + r + k))) fun r hr => by
        rw [List.mem_range] at hr
        exact memK_mul (hX (1 + r) (by simp only [Finset.mem_Icc]; omega))
          (hX (1 + r + k) (by simp only [Finset.mem_Icc]; omega))
  have hs2 : MemK (∑ j ∈ Finset.Icc 1 (k - 1), a j * a (k - j))
      (sumK ((List.range (k - 1)).map fun r =>
        KI.mul (getM X (1 + r)) (getM X (k - (1 + r))))) := by
    rw [sum_Icc_eq_list_sum, show k - 1 + 1 - 1 = k - 1 by omega]
    exact memK_sumK (List.range (k - 1)) (fun r => a (1 + r) * a (k - (1 + r)))
      (fun r => KI.mul (getM X (1 + r)) (getM X (k - (1 + r)))) fun r hr => by
        rw [List.mem_range] at hr
        exact memK_mul (hX (1 + r) (by simp only [Finset.mem_Icc]; omega))
          (hX (k - (1 + r)) (by simp only [Finset.mem_Icc]; omega))
  exact memK_sub (memK_mul (hP.2.2.1 k hkI) hs1) (memK_mul (hP.2.2.2.1 k hkI) hs2)

theorem memK_burgersFinNDerivKF {ν h C : ℝ} {N s k : ℕ} {P : BurgersPrecomp} {a da : ℕ → ℝ} {B dB : List KI}
    (hP : BurgersPrecompValid ν h C N s P)
    (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hB : ∀ j ∈ Finset.Icc 1 N, MemK (a j) (getM B j))
    (hdB : ∀ j ∈ Finset.Icc 1 N, MemK (da j) (getM dB j)) :
    MemK (burgersFinNDeriv N a da k) (burgersFinNDerivKF P N B dB k) := by
  have hsym : ∑ j ∈ Finset.Icc 1 (k - 1), (da j * a (k - j) + a j * da (k - j)) =
      2 * ∑ j ∈ Finset.Icc 1 (k - 1), da j * a (k - j) := by
    rw [Finset.sum_add_distrib, two_mul]
    congr 1
    refine Finset.sum_nbij (fun j => k - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro j1 hj1 j2 hj2 heq; simp only [Finset.mem_coe, Finset.mem_Icc] at hj1 hj2; dsimp only at heq; omega
    · intro m hm; simp only [Finset.mem_coe, Finset.mem_Icc] at hm
      exact ⟨k - m, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp only; omega⟩
    · intro j hj; simp only [Finset.mem_Icc] at hj
      rw [Nat.sub_sub_self (by omega : j ≤ k), mul_comm]
  have heq : burgersFinNDeriv N a da k =
      ((k : ℝ) / 2) *
        ((∑ j ∈ Finset.Icc 1 (N - k), (da j * a (j + k) + a j * da (j + k))) -
         (∑ j ∈ Finset.Icc 1 (k - 1), da j * a (k - j))) := by
    unfold burgersFinNDeriv; rw [hsym]; ring
  rw [heq]
  unfold burgersFinNDerivKF
  have hkI : k ∈ Finset.Icc 1 N := Finset.mem_Icc.2 ⟨hk1, hkN⟩
  have hs1 : MemK (∑ j ∈ Finset.Icc 1 (N - k), (da j * a (j + k) + a j * da (j + k)))
      (sumK ((List.range (N - k)).map fun r =>
        KI.add (KI.mul (getM dB (1 + r)) (getM B (1 + r + k)))
               (KI.mul (getM B (1 + r)) (getM dB (1 + r + k))))) := by
    rw [sum_Icc_eq_list_sum, show N - k + 1 - 1 = N - k by omega]
    exact memK_sumK (List.range (N - k))
      (fun r => da (1 + r) * a (1 + r + k) + a (1 + r) * da (1 + r + k))
      (fun r => KI.add (KI.mul (getM dB (1 + r)) (getM B (1 + r + k)))
                       (KI.mul (getM B (1 + r)) (getM dB (1 + r + k)))) fun r hr => by
        rw [List.mem_range] at hr
        exact memK_add
          (memK_mul (hdB (1 + r) (by simp only [Finset.mem_Icc]; omega))
                    (hB (1 + r + k) (by simp only [Finset.mem_Icc]; omega)))
          (memK_mul (hB (1 + r) (by simp only [Finset.mem_Icc]; omega))
                    (hdB (1 + r + k) (by simp only [Finset.mem_Icc]; omega)))
  have hs2 : MemK (∑ j ∈ Finset.Icc 1 (k - 1), da j * a (k - j))
      (sumK ((List.range (k - 1)).map fun r =>
        KI.mul (getM dB (1 + r)) (getM B (k - (1 + r))))) := by
    rw [sum_Icc_eq_list_sum, show k - 1 + 1 - 1 = k - 1 by omega]
    exact memK_sumK (List.range (k - 1))
      (fun r => da (1 + r) * a (k - (1 + r)))
      (fun r => KI.mul (getM dB (1 + r)) (getM B (k - (1 + r)))) fun r hr => by
        rw [List.mem_range] at hr
        exact memK_mul (hdB (1 + r) (by simp only [Finset.mem_Icc]; omega))
          (hB (k - (1 + r)) (by simp only [Finset.mem_Icc]; omega))
  exact memK_mul (hP.2.2.1 k hkI) (memK_sub hs1 hs2)

theorem memK_burgersTailRF {ν h C : ℝ} {N s k : ℕ} {P : BurgersPrecomp} {a : ℕ → ℝ} {B : List KI} {CK : KI}
    (hP : BurgersPrecompValid ν h C N s P)
    (hN : 1 ≤ N) (hs : 2 ≤ s) (hk1 : 1 ≤ k) (hkN : k ≤ N) (hC : 0 < C)
    (hCK : MemK C CK)
    (hB : ∀ j ∈ Finset.Icc 1 N, MemK (a j) (getM B j))
    (htail : ∀ j, N < j → |a j| ≤ C / (j : ℝ) ^ s) :
    MemK (burgersTailR N a k) (symK (burgersTailRadKF P N B CK k)) := by
  -- Identical real bound as memK_burgersTailR, just enclosed by burgersTailRadKF!
  have hts := tsum_tail_inv_pow hN hs
  set g : ℕ → ℝ := fun j => if N - k + 1 ≤ j then a j * a (j + k) else 0
  set u1 : ℕ → ℝ := fun j => if j ∈ Finset.Icc (N - k + 1) N then |a j| * C / ((j + k : ℕ) : ℝ) ^ s else 0
  set u2 : ℕ → ℝ := fun j => if N + 1 ≤ j then (C * C / ((N + 1 + k : ℕ) : ℝ) ^ s) * (1 / (j : ℝ) ^ s) else 0
  have hu1_sum : Summable u1 :=
    summable_of_ne_finset_zero (s := Finset.Icc (N - k + 1) N) fun j hj => by
      simp only [u1, ite_eq_right_iff]; intro h; exact absurd h hj
  have hu2_eq : u2 = fun j => (C * C / ((N + 1 + k : ℕ) : ℝ) ^ s) *
      (if N + 1 ≤ j then (1 : ℝ) / (j : ℝ) ^ s else 0) := funext fun j => by
    simp only [u2]; split_ifs <;> ring
  have hu2_sum : Summable u2 := by rw [hu2_eq]; exact hts.1.mul_left _
  have hdom : ∀ j, ‖g j‖ ≤ u1 j + u2 j := fun j => by
    simp only [g, u1, u2, Real.norm_eq_abs]
    by_cases h1 : N - k + 1 ≤ j
    · simp only [h1, ↓reduceIte, abs_mul]
      by_cases h2 : j ≤ N
      · have hmem : j ∈ Finset.Icc (N - k + 1) N := Finset.mem_Icc.2 ⟨h1, h2⟩
        have hnot : ¬(N + 1 ≤ j) := by omega
        simp only [hmem, hnot, ↓reduceIte, add_zero]
        have hbound := htail (j + k) (by omega)
        calc |a j| * |a (j + k)| ≤ |a j| * (C / ((j + k : ℕ) : ℝ) ^ s) := by gcongr
          _ = |a j| * C / ((j + k : ℕ) : ℝ) ^ s := by ring
      · have hnot : j ∉ Finset.Icc (N - k + 1) N := by simp only [Finset.mem_Icc]; omega
        have hN1 : N + 1 ≤ j := by omega
        simp only [hnot, hN1, ↓reduceIte, zero_add]
        have hj_tail := htail j (by omega)
        have hjk_tail := htail (j + k) (by omega)
        have hjk_le : C / ((j + k : ℕ) : ℝ) ^ s ≤ C / ((N + 1 + k : ℕ) : ℝ) ^ s := by gcongr
        calc |a j| * |a (j + k)|
            ≤ (C / (j : ℝ) ^ s) * (C / ((j + k : ℕ) : ℝ) ^ s) :=
              mul_le_mul hj_tail hjk_tail (abs_nonneg _) (by positivity)
          _ ≤ (C / (j : ℝ) ^ s) * (C / ((N + 1 + k : ℕ) : ℝ) ^ s) := by gcongr
          _ = (C * C / ((N + 1 + k : ℕ) : ℝ) ^ s) * (1 / (j : ℝ) ^ s) := by ring
    · simp only [h1, ↓reduceIte, abs_zero]
      split_ifs <;> positivity
  have hg_sum : Summable (fun j => ‖g j‖) :=
    Summable.of_nonneg_of_le (fun j => norm_nonneg _) hdom (hu1_sum.add hu2_sum)
  have habs_tsum : |∑' j, g j| ≤ (∑' j, u1 j) + ∑' j, u2 j := by
    calc |∑' j, g j| = ‖∑' j, g j‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' j, ‖g j‖ := norm_tsum_le_tsum_norm hg_sum
      _ ≤ ∑' j, (u1 j + u2 j) := hg_sum.tsum_le_tsum hdom (hu1_sum.add hu2_sum)
      _ = (∑' j, u1 j) + ∑' j, u2 j := hu1_sum.tsum_add hu2_sum
  have hu1_val' : ∑' j, u1 j = C * ∑ j ∈ Finset.Icc (N - k + 1) N, |a j| * (1 / ((j + k : ℕ) : ℝ) ^ s) := by
    rw [tsum_eq_sum (s := Finset.Icc (N - k + 1) N) fun j hj => by
      simp only [u1, ite_eq_right_iff]; intro h; exact absurd h hj, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j hj
    simp only [u1, hj, ↓reduceIte]; ring
  have hu2_val : ∑' j, u2 j ≤ (C * C) / (((N + 1 + k : ℕ) : ℝ) ^ s * (((s - 1 : ℕ) : ℝ) * (N : ℝ) ^ (s - 1))) := by
    rw [hu2_eq, tsum_mul_left]
    calc (C * C / ((N + 1 + k : ℕ) : ℝ) ^ s) * (∑' j, if N + 1 ≤ j then (1 : ℝ) / (j : ℝ) ^ s else 0)
        ≤ (C * C / ((N + 1 + k : ℕ) : ℝ) ^ s) * (1 / (((s - 1 : ℕ) : ℝ) * (N : ℝ) ^ (s - 1))) := by gcongr; exact hts.2
      _ = (C * C) / (((N + 1 + k : ℕ) : ℝ) ^ s * (((s - 1 : ℕ) : ℝ) * (N : ℝ) ^ (s - 1))) := by ring
  set radR := ((k : ℝ) / 2) *
    (C * (∑ j ∈ Finset.Icc (N - k + 1) N, |a j| * (1 / ((j + k : ℕ) : ℝ) ^ s)) +
     (C * C) / (((N + 1 + k : ℕ) : ℝ) ^ s * (((s - 1 : ℕ) : ℝ) * (N : ℝ) ^ (s - 1))))
  have hrad_le : |burgersTailR N a k| ≤ radR := by
    unfold burgersTailR
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) / 2)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hrad_mem : MemK radR (burgersTailRadKF P N B CK k) := by
    unfold radR burgersTailRadKF
    have hkI : k ∈ Finset.Icc 1 N := Finset.mem_Icc.2 ⟨hk1, hkN⟩
    have hs1_mem : MemK (∑ j ∈ Finset.Icc (N - k + 1) N, |a j| * (1 / ((j + k : ℕ) : ℝ) ^ s))
        (sumK ((List.range k).map fun r => KI.mul (absMaxK (getM B (N - k + 1 + r))) (P.invPow.getD r ⟨0, 0⟩))) := by
      rw [sum_Icc_eq_list_sum, show N + 1 - (N - k + 1) = k by omega]
      exact memK_sumK (List.range k)
        (fun r => |a (N - k + 1 + r)| * (1 / ((N - k + 1 + r + k : ℕ) : ℝ) ^ s))
        (fun r => KI.mul (absMaxK (getM B (N - k + 1 + r))) (P.invPow.getD r ⟨0, 0⟩))
        fun r hr => by
          rw [List.mem_range] at hr
          have hjk_eq : N - k + 1 + r + k = N + 1 + r := by omega
          rw [hjk_eq]
          exact memK_mul (memK_absMaxK (hB (N - k + 1 + r) (by simp only [Finset.mem_Icc]; omega)))
            (hP.2.2.2.2.1 r (by omega))
    exact memK_mul (hP.2.2.1 k hkI) (memK_add (memK_mul hCK hs1_mem) (hP.2.2.2.2.2.1 k hkI))
  exact memK_symK hrad_mem hrad_le

theorem burgersTailIsoCheckF_sound {ν h C : ℝ} {P : BurgersPrecomp} {CK : KI} {N s : ℕ}
    {a : ℕ → ℝ} {B : List KI}
    (hP : BurgersPrecompValid ν h C N s P)
    (hN : 1 ≤ N) (hs : 2 ≤ s) (hC : 0 < C) (hCK : MemK C CK)
    (hB : ∀ j ∈ Finset.Icc 1 N, MemK (a j) (getM B j))
    (htail : ∀ j, N < j → |a j| ≤ C / (j : ℝ) ^ s)
    (hcheck : burgersTailIsoCheckF P N B CK = true) :
    ∀ k, N < k → (k : ℝ) ^ (s - 2) * |burgersNonlin a k| < ν * C := by
  -- Identical real bound as burgersTailIsoCheck_sound, using P's precomputed intervals!
  set Nhalf := (N + 2) / 2
  set tailL1R : ℝ := C / (((s - 1 : ℕ) : ℝ) * (N : ℝ) ^ (s - 1))
  set L1R : ℝ := (∑ j ∈ Finset.Icc 1 N, |a j|) + tailL1R
  set L1_tailR : ℝ := (∑ j ∈ Finset.Icc Nhalf N, |a j|) + tailL1R
  set W_lowR : ℝ := ∑ j ∈ Finset.Icc 1 (Nhalf - 1),
    |a j| * (((N + 1 : ℕ) : ℝ) / ((N + 1 - j : ℕ) : ℝ)) ^ s
  have hD_ex := memK_maxListK (List.range (N + 1 - Nhalf))
    (fun r => ((Nhalf + r : ℕ) : ℝ) ^ s * |a (Nhalf + r)|)
    (fun r => KI.mul (P.powHalf.getD r ⟨0, 0⟩) (absMaxK (getM B (Nhalf + r))))
    C CK hCK fun r hr => by
      rw [List.mem_range] at hr
      exact memK_mul (hP.2.2.2.2.2.2.2.1 r hr)
        (memK_absMaxK (hB (Nhalf + r) (by simp only [Finset.mem_Icc]; omega)))
  obtain ⟨D_halfR, hD_mem, hC_le_D, hD_ge⟩ := hD_ex
  have hD_bound : ∀ m, Nhalf ≤ m → |a m| ≤ D_halfR / (m : ℝ) ^ s := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) ^ s := by
      have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      positivity
    by_cases hmN : m ≤ N
    · have hmem : m - Nhalf ∈ List.range (N + 1 - Nhalf) := by rw [List.mem_range]; omega
      have h1 := hD_ge (m - Nhalf) hmem
      have heq : Nhalf + (m - Nhalf) = m := by omega
      rw [heq] at h1
      rw [le_div_iff₀ hm_pos, mul_comm]; exact h1
    · calc |a m| ≤ C / (m : ℝ) ^ s := htail m (by omega)
        _ ≤ D_halfR / (m : ℝ) ^ s := by gcongr
  set lhsR : ℝ := (1 / ((N + 1 : ℕ) : ℝ)) *
    ((1 / 2) * (C * L1R) + (1 / 2) * (D_halfR * (W_lowR + ((2 ^ s : ℕ) : ℝ) * L1_tailR)))
  have hL1_mem : MemK L1R (KI.add (sumK ((List.range N).map fun r => absMaxK (getM B (1 + r)))) P.tailL1) := by
    apply memK_add _ hP.2.2.2.2.2.2.1
    rw [sum_Icc_eq_list_sum, show N + 1 - 1 = N by omega]
    exact memK_sumK (List.range N) (fun r => |a (1 + r)|) (fun r => absMaxK (getM B (1 + r))) fun r hr => by
      rw [List.mem_range] at hr; exact memK_absMaxK (hB (1 + r) (by simp only [Finset.mem_Icc]; omega))
  have hL1_tail_mem : MemK L1_tailR
      (KI.add (sumK ((List.range (N + 1 - Nhalf)).map fun r => absMaxK (getM B (Nhalf + r)))) P.tailL1) := by
    apply memK_add _ hP.2.2.2.2.2.2.1
    rw [sum_Icc_eq_list_sum]
    exact memK_sumK (List.range (N + 1 - Nhalf)) (fun r => |a (Nhalf + r)|)
      (fun r => absMaxK (getM B (Nhalf + r))) fun r hr => by
        rw [List.mem_range] at hr; exact memK_absMaxK (hB (Nhalf + r) (by simp only [Finset.mem_Icc]; omega))
  have hW_low_mem : MemK W_lowR
      (sumK ((List.range (Nhalf - 1)).map fun r => KI.mul (absMaxK (getM B (1 + r))) (P.wLowFac.getD r ⟨0, 0⟩))) := by
    unfold W_lowR
    rw [sum_Icc_eq_list_sum, show Nhalf - 1 + 1 - 1 = Nhalf - 1 by omega]
    exact memK_sumK (List.range (Nhalf - 1))
      (fun r => |a (1 + r)| * (((N + 1 : ℕ) : ℝ) / ((N + 1 - (1 + r) : ℕ) : ℝ)) ^ s)
      (fun r => KI.mul (absMaxK (getM B (1 + r))) (P.wLowFac.getD r ⟨0, 0⟩)) fun r hr => by
        rw [List.mem_range] at hr
        exact memK_mul (memK_absMaxK (hB (1 + r) (by simp only [Finset.mem_Icc]; omega)))
          (hP.2.2.2.2.2.2.2.2.1 r hr)
  have hlhs_lt : lhsR < ν * C := by
    unfold burgersTailIsoCheckF at hcheck
    have hlhs_mem : MemK lhsR
        (KI.mul P.invN1 (KI.add
          (KI.mul P.invTwo (KI.mul CK (KI.add (sumK ((List.range N).map fun r => absMaxK (getM B (1 + r)))) P.tailL1)))
          (KI.mul P.invTwo (KI.mul (maxListK CK ((List.range (N + 1 - Nhalf)).map fun r =>
              KI.mul (P.powHalf.getD r ⟨0, 0⟩) (absMaxK (getM B (Nhalf + r)))))
            (KI.add (sumK ((List.range (Nhalf - 1)).map fun r => KI.mul (absMaxK (getM B (1 + r))) (P.wLowFac.getD r ⟨0, 0⟩)))
              (KI.mul P.twoPowS (KI.add (sumK ((List.range (N + 1 - Nhalf)).map fun r => absMaxK (getM B (Nhalf + r)))) P.tailL1))))))) :=
      memK_mul hP.2.2.2.2.2.2.2.2.2.2.1 (memK_add
        (memK_mul hP.2.2.2.2.2.2.2.2.2.1 (memK_mul hCK hL1_mem))
        (memK_mul hP.2.2.2.2.2.2.2.2.2.1 (memK_mul hD_mem
          (memK_add hW_low_mem (memK_mul hP.2.2.2.2.2.2.2.2.2.2.2.1 hL1_tail_mem)))))
    exact ltK_sound hcheck hlhs_mem hP.2.2.2.2.2.2.2.2.2.2.2.2
  -- Reuse the exact algebraic bound from burgersTailIsoCheck_sound
  intro k hkN
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hN1_le_k : ((N + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : N + 1 ≤ k)
  have hL1 := tsum_abs_le_L1 hN hs hC htail
  have hts := tsum_tail_inv_pow hN hs
  have hterm1 : ((k : ℝ) / 2) * |∑' j : ℕ, if 1 ≤ j then a j * a (j + k) else 0| ≤
      (C * L1R) / (2 * (k : ℝ) ^ (s - 1)) := by
    set g : ℕ → ℝ := fun j => if 1 ≤ j then a j * a (j + k) else 0
    set u : ℕ → ℝ := fun j => (C / (k : ℝ) ^ s) * (if 1 ≤ j then |a j| else 0)
    have hdom : ∀ j, ‖g j‖ ≤ u j := fun j => by
      simp only [g, u, Real.norm_eq_abs]
      by_cases h1 : 1 ≤ j
      · simp only [h1, ↓reduceIte, abs_mul]
        have h1' := htail (j + k) (by omega)
        have h2' : C / ((j + k : ℕ) : ℝ) ^ s ≤ C / (k : ℝ) ^ s := by gcongr; exact_mod_cast (by omega : k ≤ j + k)
        calc |a j| * |a (j + k)| ≤ |a j| * (C / (k : ℝ) ^ s) := by gcongr; exact le_trans h1' h2'
          _ = (C / (k : ℝ) ^ s) * |a j| := mul_comm _ _
      · simp only [h1, ↓reduceIte, abs_zero, mul_zero, le_refl]
    have hu_sum : Summable u := hL1.1.mul_left (C / (k : ℝ) ^ s)
    have hg_sum : Summable (fun j => ‖g j‖) := Summable.of_nonneg_of_le (fun j => norm_nonneg _) hdom hu_sum
    have habs : |∑' j, g j| ≤ (C / (k : ℝ) ^ s) * L1R := by
      calc |∑' j, g j| = ‖∑' j, g j‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∑' j, ‖g j‖ := norm_tsum_le_tsum_norm hg_sum
        _ ≤ ∑' j, u j := hg_sum.tsum_le_tsum hdom hu_sum
        _ = (C / (k : ℝ) ^ s) * ∑' j, (if 1 ≤ j then |a j| else 0) := tsum_mul_left
        _ ≤ (C / (k : ℝ) ^ s) * L1R := by gcongr; exact hL1.2
    have hpow : (k : ℝ) ^ s = (k : ℝ) * (k : ℝ) ^ (s - 1) := by
      conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
    calc ((k : ℝ) / 2) * |∑' j, g j| ≤ ((k : ℝ) / 2) * ((C / (k : ℝ) ^ s) * L1R) := by gcongr
      _ = (C * L1R) / (2 * (k : ℝ) ^ (s - 1)) := by rw [hpow]; field_simp
  have hterm2 : ((k : ℝ) / 4) * |∑ j ∈ Finset.Icc 1 (k - 1), a j * a (k - j)| ≤
      (D_halfR * (W_lowR + ((2 ^ s : ℕ) : ℝ) * L1_tailR)) / (2 * (k : ℝ) ^ (s - 1)) := by
    have htri : |∑ j ∈ Finset.Icc 1 (k - 1), a j * a (k - j)| ≤
        ∑ j ∈ Finset.Icc 1 (k - 1), |a j| * |a (k - j)| := by
      calc |∑ j ∈ Finset.Icc 1 (k - 1), a j * a (k - j)|
          ≤ ∑ j ∈ Finset.Icc 1 (k - 1), |a j * a (k - j)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.Icc 1 (k - 1), |a j| * |a (k - j)| := by
            apply Finset.sum_congr rfl; intro j _; exact abs_mul _ _
    have hsplit : Finset.Icc 1 (k - 1) = Finset.Icc 1 (k / 2) ∪ Finset.Icc (k / 2 + 1) (k - 1) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (k / 2)) (Finset.Icc (k / 2 + 1) (k - 1)) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2; simp only [Finset.mem_Icc] at hj1 hj2; omega
    have hsym : ∑ j ∈ Finset.Icc (k / 2 + 1) (k - 1), |a j| * |a (k - j)| ≤
        ∑ j ∈ Finset.Icc 1 (k / 2), |a j| * |a (k - j)| := by
      have hreidx : ∑ j ∈ Finset.Icc (k / 2 + 1) (k - 1), |a j| * |a (k - j)| =
          ∑ m ∈ (Finset.Icc (k / 2 + 1) (k - 1)).image (fun j => k - j), |a m| * |a (k - m)| := by
        rw [Finset.sum_image]
        · apply Finset.sum_congr rfl; intro j hj; simp only [Finset.mem_Icc] at hj
          rw [Nat.sub_sub_self (by omega : j ≤ k), mul_comm]
        · intro j1 hj1 j2 hj2 heq; simp only [Finset.mem_coe, Finset.mem_Icc] at hj1 hj2; dsimp only at heq; omega
      rw [hreidx]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro m hm; rcases Finset.mem_image.1 hm with ⟨j, hj, rfl⟩; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro m _ _; positivity
    have hhalf_sum : ∑ j ∈ Finset.Icc 1 (k - 1), |a j| * |a (k - j)| ≤
        2 * ∑ j ∈ Finset.Icc 1 (k / 2), |a j| * |a (k - j)| := by
      rw [hsplit, Finset.sum_union hdisj]; linarith
    have hsplit2 : Finset.Icc 1 (k / 2) ⊆ Finset.Icc 1 (Nhalf - 1) ∪ Finset.Icc Nhalf (k / 2) := by
      intro j hj; simp only [Finset.mem_Icc, Finset.mem_union] at hj ⊢; omega
    have hsub2 : ∑ j ∈ Finset.Icc 1 (k / 2), |a j| * |a (k - j)| ≤
        (∑ j ∈ Finset.Icc 1 (Nhalf - 1), |a j| * |a (k - j)|) +
        (∑ j ∈ Finset.Icc Nhalf (k / 2), |a j| * |a (k - j)|) := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => |a j| * |a (k - j)|) hsplit2 (fun j _ _ => by positivity)
      have hdisj2 : Disjoint (Finset.Icc 1 (Nhalf - 1)) (Finset.Icc Nhalf (k / 2)) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2; simp only [Finset.mem_Icc] at hj1 hj2; omega
      rw [Finset.sum_union hdisj2] at h1; exact h1
    have hD_nonneg : 0 ≤ D_halfR := le_trans hC.le hC_le_D
    have hpartA : ∑ j ∈ Finset.Icc 1 (Nhalf - 1), |a j| * |a (k - j)| ≤ (D_halfR / (k : ℝ) ^ s) * W_lowR := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro j hj; simp only [Finset.mem_Icc] at hj
      have hkj_pos : (0 : ℝ) < ((k - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - j)
      have hN1j_pos : (0 : ℝ) < ((N + 1 - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + 1 - j)
      have hrat : (k : ℝ) / ((k - j : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) / ((N + 1 - j : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hkj_pos hN1j_pos, Nat.cast_sub (by omega : j ≤ k), Nat.cast_sub (by omega : j ≤ N + 1)]
        have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; nlinarith
      have hpow_le : (1 : ℝ) / ((k - j : ℕ) : ℝ) ^ s ≤
          (((N + 1 : ℕ) : ℝ) / ((N + 1 - j : ℕ) : ℝ)) ^ s / (k : ℝ) ^ s := by
        rw [le_div_iff₀ (pow_pos hk_pos s), div_mul_eq_mul_div, one_mul, ← div_pow]
        exact pow_le_pow_left₀ (by positivity) hrat s
      have hakj := hD_bound (k - j) (by omega)
      calc |a j| * |a (k - j)| ≤ |a j| * (D_halfR / ((k - j : ℕ) : ℝ) ^ s) := by gcongr
        _ = |a j| * D_halfR * (1 / ((k - j : ℕ) : ℝ) ^ s) := by ring
        _ ≤ |a j| * D_halfR * ((((N + 1 : ℕ) : ℝ) / ((N + 1 - j : ℕ) : ℝ)) ^ s / (k : ℝ) ^ s) := by gcongr
        _ = (D_halfR / (k : ℝ) ^ s) * (|a j| * (((N + 1 : ℕ) : ℝ) / ((N + 1 - j : ℕ) : ℝ)) ^ s) := by ring
    have hpartB : ∑ j ∈ Finset.Icc Nhalf (k / 2), |a j| * |a (k - j)| ≤
        (D_halfR / (k : ℝ) ^ s) * (((2 ^ s : ℕ) : ℝ) * L1_tailR) := by
      have hstep1 : ∑ j ∈ Finset.Icc Nhalf (k / 2), |a j| * |a (k - j)| ≤
          ((D_halfR * ((2 ^ s : ℕ) : ℝ)) / (k : ℝ) ^ s) * ∑ j ∈ Finset.Icc Nhalf (k / 2), |a j| := by
        rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro j hj; simp only [Finset.mem_Icc] at hj
        have hkj_pos : (0 : ℝ) < ((k - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - j)
        have h2kj : (k : ℝ) ≤ 2 * ((k - j : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ 2 * (k - j))
        have hpow2 : (k : ℝ) ^ s ≤ ((2 ^ s : ℕ) : ℝ) * ((k - j : ℕ) : ℝ) ^ s := by
          calc (k : ℝ) ^ s ≤ (2 * ((k - j : ℕ) : ℝ)) ^ s := pow_le_pow_left₀ hk_pos.le h2kj s
            _ = (2 : ℝ) ^ s * ((k - j : ℕ) : ℝ) ^ s := mul_pow _ _ _
            _ = ((2 ^ s : ℕ) : ℝ) * ((k - j : ℕ) : ℝ) ^ s := by push_cast; rfl
        have hinv : 1 / ((k - j : ℕ) : ℝ) ^ s ≤ ((2 ^ s : ℕ) : ℝ) / (k : ℝ) ^ s := by
          rw [div_le_div_iff₀ (pow_pos hkj_pos s) (pow_pos hk_pos s), one_mul]; linarith
        have hakj := hD_bound (k - j) (by omega)
        calc |a j| * |a (k - j)| ≤ |a j| * (D_halfR / ((k - j : ℕ) : ℝ) ^ s) := by gcongr
          _ = |a j| * D_halfR * (1 / ((k - j : ℕ) : ℝ) ^ s) := by ring
          _ ≤ |a j| * D_halfR * (((2 ^ s : ℕ) : ℝ) / (k : ℝ) ^ s) := by gcongr
          _ = ((D_halfR * ((2 ^ s : ℕ) : ℝ)) / (k : ℝ) ^ s) * |a j| := by ring
      have htail_sum_le : ∑ j ∈ Finset.Icc Nhalf (k / 2), |a j| ≤ L1_tailR := by
        have hsub3 : Finset.Icc Nhalf (k / 2) ⊆ Finset.Icc Nhalf N ∪ Finset.Icc (N + 1) (k / 2) := by
          intro j hj; simp only [Finset.mem_Icc, Finset.mem_union] at hj ⊢; omega
        have hdisj3 : Disjoint (Finset.Icc Nhalf N) (Finset.Icc (N + 1) (k / 2)) := by
          rw [Finset.disjoint_left]; intro j hj1 hj2; simp only [Finset.mem_Icc] at hj1 hj2; omega
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => |a j|) hsub3 (fun j _ _ => abs_nonneg _)
        rw [Finset.sum_union hdisj3] at h1
        have h2 : ∑ j ∈ Finset.Icc (N + 1) (k / 2), |a j| ≤ tailL1R := by
          have h3 : ∑ j ∈ Finset.Icc (N + 1) (k / 2), |a j| ≤
              ∑ j ∈ Finset.Icc (N + 1) (k / 2), C * (if N + 1 ≤ j then (1 : ℝ) / (j : ℝ) ^ s else 0) := by
            apply Finset.sum_le_sum; intro j hj; simp only [Finset.mem_Icc] at hj
            simp only [hj.1, ↓reduceIte]; have := htail j (by omega)
            linarith [show C * (1 / (j : ℝ) ^ s) = C / (j : ℝ) ^ s by ring]
          have h4 : ∑ j ∈ Finset.Icc (N + 1) (k / 2), C * (if N + 1 ≤ j then (1 : ℝ) / (j : ℝ) ^ s else 0) ≤
              C * ∑' j, (if N + 1 ≤ j then (1 : ℝ) / (j : ℝ) ^ s else 0) := by
            rw [← Finset.mul_sum]; gcongr
            exact hts.1.sum_le_tsum (Finset.Icc (N + 1) (k / 2)) (fun j _ => by split_ifs <;> positivity)
          have h5 : C * ∑' j, (if N + 1 ≤ j then (1 : ℝ) / (j : ℝ) ^ s else 0) ≤ tailL1R := by
            calc C * ∑' j, (if N + 1 ≤ j then (1 : ℝ) / (j : ℝ) ^ s else 0)
                ≤ C * (1 / (((s - 1 : ℕ) : ℝ) * (N : ℝ) ^ (s - 1))) := by gcongr; exact hts.2
              _ = tailL1R := by unfold tailL1R; ring
          linarith
        unfold L1_tailR; linarith
      calc ∑ j ∈ Finset.Icc Nhalf (k / 2), |a j| * |a (k - j)|
          ≤ ((D_halfR * ((2 ^ s : ℕ) : ℝ)) / (k : ℝ) ^ s) * ∑ j ∈ Finset.Icc Nhalf (k / 2), |a j| := hstep1
        _ ≤ ((D_halfR * ((2 ^ s : ℕ) : ℝ)) / (k : ℝ) ^ s) * L1_tailR := by gcongr
        _ = (D_halfR / (k : ℝ) ^ s) * (((2 ^ s : ℕ) : ℝ) * L1_tailR) := by ring
    have hpow : (k : ℝ) ^ s = (k : ℝ) * (k : ℝ) ^ (s - 1) := by
      conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
    calc ((k : ℝ) / 4) * |∑ j ∈ Finset.Icc 1 (k - 1), a j * a (k - j)|
        ≤ ((k : ℝ) / 4) * (2 * ((D_halfR / (k : ℝ) ^ s) * W_lowR +
            (D_halfR / (k : ℝ) ^ s) * (((2 ^ s : ℕ) : ℝ) * L1_tailR))) := by gcongr; linarith
      _ = (D_halfR * (W_lowR + ((2 ^ s : ℕ) : ℝ) * L1_tailR)) / (2 * (k : ℝ) ^ (s - 1)) := by
          rw [hpow]; field_simp; ring
  have hnonlin_abs : |burgersNonlin a k| ≤
      ((k : ℝ) / 2) * |∑' j : ℕ, if 1 ≤ j then a j * a (j + k) else 0| +
      ((k : ℝ) / 4) * |∑ j ∈ Finset.Icc 1 (k - 1), a j * a (k - j)| := by
    unfold burgersNonlin
    calc |((k : ℝ) / 2) * (∑' j : ℕ, if 1 ≤ j then a j * a (j + k) else 0) -
          ((k : ℝ) / 4) * ∑ j ∈ Finset.Icc 1 (k - 1), a j * a (k - j)|
        ≤ |((k : ℝ) / 2) * (∑' j : ℕ, if 1 ≤ j then a j * a (j + k) else 0)| +
          |((k : ℝ) / 4) * ∑ j ∈ Finset.Icc 1 (k - 1), a j * a (k - j)| := abs_sub _ _
      _ = ((k : ℝ) / 2) * |∑' j : ℕ, if 1 ≤ j then a j * a (j + k) else 0| +
          ((k : ℝ) / 4) * |∑ j ∈ Finset.Icc 1 (k - 1), a j * a (k - j)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) / 2),
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) / 4)]
  have hpow_s1 : (k : ℝ) ^ (s - 1) = (k : ℝ) * (k : ℝ) ^ (s - 2) := by
    conv_lhs => rw [show s - 1 = (s - 2) + 1 by omega, pow_succ']
  have hnum_nonneg : 0 ≤ C * L1R / 2 + D_halfR * (W_lowR + ((2 ^ s : ℕ) : ℝ) * L1_tailR) / 2 := by
    have hD_nonneg : 0 ≤ D_halfR := le_trans hC.le hC_le_D
    have hL1_nn : 0 ≤ L1R := by unfold L1R tailL1R; exact add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
    have hL1t_nn : 0 ≤ L1_tailR := by unfold L1_tailR tailL1R; exact add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
    have hW_nn : 0 ≤ W_lowR := Finset.sum_nonneg fun _ _ => by positivity
    positivity
  have hle_lhs : (k : ℝ) ^ (s - 2) * |burgersNonlin a k| ≤ lhsR := by
    calc (k : ℝ) ^ (s - 2) * |burgersNonlin a k|
        ≤ (k : ℝ) ^ (s - 2) * ((C * L1R) / (2 * (k : ℝ) ^ (s - 1)) +
            (D_halfR * (W_lowR + ((2 ^ s : ℕ) : ℝ) * L1_tailR)) / (2 * (k : ℝ) ^ (s - 1))) := by gcongr; linarith
      _ = (C * L1R / 2 + D_halfR * (W_lowR + ((2 ^ s : ℕ) : ℝ) * L1_tailR) / 2) / (k : ℝ) := by
          rw [hpow_s1]; field_simp
      _ ≤ (C * L1R / 2 + D_halfR * (W_lowR + ((2 ^ s : ℕ) : ℝ) * L1_tailR) / 2) / ((N + 1 : ℕ) : ℝ) := by gcongr
      _ = lhsR := by unfold lhsR; ring
  exact lt_of_le_of_lt hle_lhs hlhs_lt

set_option maxHeartbeats 400000 in
theorem burgersVerifyStepF_sound {ν h C t0 : ℝ} {P : BurgersPrecomp} {CK : KI} {N s : ℕ}
    {X B Xnext : List KI} {a : ℝ → ℕ → ℝ}
    (hν : 0 < ν) (hh : 0 < h) (hN : 1 ≤ N) (hs : 2 ≤ s) (hC : 0 < C)
    (hCK : MemK C CK)
    (hP : BurgersPrecompValid ν h C N s P)
    (hsol : IsBurgersSol ν a t0 (t0 + h))
    (hreg : TailRegular (fun k : ℕ => ((max k 1 : ℕ) : ℝ) ^ s) a t0 (t0 + h))
    (hX : ∀ k ∈ Finset.Icc 1 N, MemK (a t0 k) (getM X k))
    (htail0 : ∀ k, N < k → (k : ℝ) ^ s * |a t0 k| < C)
    (hstep : burgersVerifyStepF P N CK X B = some Xnext) :
    (∀ k ∈ Finset.Icc 1 N, MemK (a (t0 + h) k) (getM Xnext k)) ∧
    (∀ k, N < k → (k : ℝ) ^ s * |a (t0 + h) k| < C) := by
  unfold burgersVerifyStepF at hstep
  dsimp only at hstep
  set ks := (List.range N).map (· + 1)
  set R := ks.map fun k => symK (burgersTailRadKF P N B CK k)
  set G := ks.map fun k => KI.add (burgersFinNKF P N B k) (getM R k)
  set Tbox := ks.map fun k =>
    let xk := getM X k
    KI.hull xk (KI.add (KI.mul (getM P.dc.Etube k) xk) (KI.mul (getM P.dc.P1tube k) (getM G k)))
  split_ifs at hstep with h1 h2
  · injection hstep with hXnext
    have hallInX : allInK N X B = true := by simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at h1; exact Bool.eq_true_of_not_eq_false h1.1
    have hallIn : allInK N Tbox B = true := by simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at h1; exact Bool.eq_true_of_not_eq_false h1.2
    have hiso : burgersTailIsoCheckF P N B CK = true := by simpa using h2
    have hinK_k : ∀ k ∈ Finset.Icc 1 N, inK (getM Tbox k) (getM B k) = true := by
      intro k hk; simp only [Finset.mem_Icc] at hk
      have h := List.all_eq_true.1 hallIn (k - 1) (by rw [List.mem_range]; omega)
      rwa [show 1 + (k - 1) = k by omega] at h
    have hR_k : ∀ k ∈ Finset.Icc 1 N, getM R k = symK (burgersTailRadKF P N B CK k) := fun k hk => by
      simp only [Finset.mem_Icc] at hk; exact getM_map_range N _ (⟨0, 0⟩ : KI) hk.1 hk.2
    have hG_k : ∀ k ∈ Finset.Icc 1 N, getM G k = KI.add (burgersFinNKF P N B k) (getM R k) := fun k hk => by
      simp only [Finset.mem_Icc] at hk; exact getM_map_range N _ (⟨0, 0⟩ : KI) hk.1 hk.2
    have hTbox_k : ∀ k ∈ Finset.Icc 1 N,
        getM Tbox k = KI.hull (getM X k)
          (KI.add (KI.mul (getM P.dc.Etube k) (getM X k)) (KI.mul (getM P.dc.P1tube k) (getM G k))) := fun k hk => by
      simp only [Finset.mem_Icc] at hk; exact getM_map_range N _ (⟨0, 0⟩ : KI) hk.1 hk.2
    set w : ℕ → ℝ := fun k => ((max k 1 : ℕ) : ℝ) ^ s
    set x : ℝ → ℕ → ℝ := fun t k => if 1 ≤ k then a t k else 0
    have hw_pos : ∀ k : ℕ, 0 < w k := fun k => by
      have : (0 : ℝ) < ((max k 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < max k 1)
      positivity
    have hB_mem_of_int : ∀ k ∈ Finset.Icc 1 N, ∀ y : ℝ, IntB (getM B k) y → MemK y (getM B k) := fun k hk y hy =>
      ⟨(inK_sound (hinK_k k hk)).2.1, (inK_sound (hinK_k k hk)).2.2.2 y hy⟩
    have hT_int_B : ∀ k ∈ Finset.Icc 1 N, ∀ y : ℝ, MemK y (getM Tbox k) → IntB (getM B k) y := fun k hk y hy =>
      (inK_sound (hinK_k k hk)).2.2.1 y hy.2
    have hcont_k : ∀ k ≥ 1, ContinuousOn (fun t => a t k) (Icc t0 (t0 + h)) := fun k hk1 =>
      fun t ht => (hsol.deriv t ht k hk1).continuousAt.continuousWithinAt
    have hclosed_step : ∀ σ ∈ Ioc t0 (t0 + h),
        (∀ t ∈ Ico t0 σ, (∀ k ∈ Finset.Icc 1 N, IntB (getM B k) (x t k)) ∧
          (∀ k ∉ Finset.Icc 1 N, w k * |x t k| < C)) →
        ∀ t ∈ Icc t0 σ, (∀ k ∈ Finset.Icc 1 N, MemK (a t k) (getM B k)) ∧
          (∀ k, N < k → |a t k| ≤ C / (k : ℝ) ^ s) := by
      intro σ hσ hprev t ht
      constructor
      · intro k hk; simp only [Finset.mem_Icc] at hk
        rcases eq_or_lt_of_le ht.2 with ht_eq | ht_lt
        · subst ht_eq
          have hBwf := (inK_sound (hinK_k k (Finset.mem_Icc.2 hk))).2.1
          have hne : (nhdsWithin t (Ico t0 t)).NeBot :=
            mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ico hσ.1.ne]; exact ⟨hσ.1.le, le_rfl⟩)
          have hlim : Filter.Tendsto (fun u => ((a u k : ℝ) : EReal))
              (nhdsWithin t (Ico t0 t)) (nhds ((a t k : ℝ) : EReal)) := by
            exact (continuous_coe_real_ereal.continuousAt.comp
              (hsol.deriv t ⟨hσ.1.le, hσ.2⟩ k hk.1).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
          have hev : ∀ᶠ u in nhdsWithin t (Ico t0 t),
              ((a u k : ℝ) : EReal) ∈ Icc (toF (getM B k).lo).toE (toF (getM B k).hi).toE := by
            filter_upwards [self_mem_nhdsWithin] with u hu
            have h1 := (hprev u hu).1 k (Finset.mem_Icc.2 hk); simp only [x, hk.1, ↓reduceIte] at h1
            exact ⟨h1.1.le, h1.2.le⟩
          have hmemE := isClosed_Icc.mem_of_tendsto hlim hev
          have h0 : a t0 k ∈ (toI (getM B k)).toSet := by
            have h1 := (hprev t0 ⟨le_rfl, hσ.1⟩).1 k (Finset.mem_Icc.2 hk); simp only [x, hk.1, ↓reduceIte] at h1
            exact (hB_mem_of_int k (Finset.mem_Icc.2 hk) (a t0 k) h1).2
          obtain ⟨⟨hn1, _⟩, ⟨hn2, _⟩⟩ := mem_toSet_iff_toE.1 h0
          exact ⟨hBwf, mem_toSet_of_toE hn1 hn2 hmemE.1 hmemE.2⟩
        · have h1 := (hprev t ⟨ht.1, ht_lt⟩).1 k (Finset.mem_Icc.2 hk); simp only [x, hk.1, ↓reduceIte] at h1
          exact hB_mem_of_int k (Finset.mem_Icc.2 hk) (a t k) h1
      · intro k hkN
        have hk1 : 1 ≤ k := by omega
        have hk_not : k ∉ Finset.Icc 1 N := by simp only [Finset.mem_Icc]; omega
        have hk_pos : (0 : ℝ) < (k : ℝ) ^ s := by
          have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          positivity
        have hw_eq : w k = (k : ℝ) ^ s := by simp [w, hk1]
        rw [le_div_iff₀ hk_pos, mul_comm]
        rcases eq_or_lt_of_le ht.2 with ht_eq | ht_lt
        · subst ht_eq
          have hne : (nhdsWithin t (Ico t0 t)).NeBot :=
            mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ico hσ.1.ne]; exact ⟨hσ.1.le, le_rfl⟩)
          have hlim : Filter.Tendsto (fun u => (k : ℝ) ^ s * |a u k|)
              (nhdsWithin t (Ico t0 t)) (nhds ((k : ℝ) ^ s * |a t k|)) := by
            exact ((hsol.deriv t ⟨hσ.1.le, hσ.2⟩ k hk1).continuousAt.abs.const_mul ((k : ℝ) ^ s)).tendsto.mono_left nhdsWithin_le_nhds
          have hev : ∀ᶠ u in nhdsWithin t (Ico t0 t), (k : ℝ) ^ s * |a u k| ≤ C := by
            filter_upwards [self_mem_nhdsWithin] with u hu
            have h1 := (hprev u hu).2 k hk_not; simp only [x, hk1, ↓reduceIte, hw_eq] at h1; exact h1.le
          exact le_of_tendsto hlim hev
        · have h1 := (hprev t ⟨ht.1, ht_lt⟩).2 k hk_not; simp only [x, hk1, ↓reduceIte, hw_eq] at h1; exact h1.le
    have htube : ∀ t ∈ Icc t0 (t0 + h),
        (∀ k ∈ Finset.Icc 1 N, IntB (getM B k) (x t k)) ∧
        (∀ k ∉ Finset.Icc 1 N, w k * |x t k| < C) := by
      refine first_exit_infinite (S := Finset.Icc 1 N) (w := w) (C := C) (a := t0) (b := t0 + h)
        (B := fun k => getM B k) (x := x) hC hw_pos (tailRegular_zero_pad hreg) ?_ ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk
        have : (fun t => x t k) = (fun t => a t k) := funext fun t => by simp [x, hk.1]
        rw [this]; exact hcont_k k hk.1
      · intro k hk; have hk' := Finset.mem_Icc.1 hk; simp only [x, hk'.1, ↓reduceIte]
        have h := List.all_eq_true.1 hallInX (k - 1) (by rw [List.mem_range]; omega)
        rw [show 1 + (k - 1) = k by omega] at h
        exact (inK_sound h).2.2.1 (a t0 k) (hX k hk).2
      · intro k hk
        by_cases hk1 : 1 ≤ k
        · have hkN : N < k := by simp only [Finset.mem_Icc] at hk; omega
          simp only [x, hk1, ↓reduceIte, w, Nat.max_eq_left hk1]; exact htail0 k hkN
        · simp only [x, hk1, ↓reduceIte, abs_zero, mul_zero]; exact hC
      · intro σ hσ hprev k hk; have hk' := Finset.mem_Icc.1 hk; simp only [x, hk'.1, ↓reduceIte]
        have hcl := hclosed_step σ hσ hprev
        have hlam_pos : 0 < ν * (k : ℝ) ^ 2 := by
          have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          positivity
        have hderiv : ∀ t ∈ Icc t0 σ,
            HasDerivAt (fun u => a u k) (-(ν * (k : ℝ) ^ 2) * a t k + burgersNonlin (a t) k) t := fun t ht => by
          have hd := hsol.deriv t ⟨ht.1, le_trans ht.2 hσ.2⟩ k hk'.1; unfold burgersRHS at hd; convert hd using 1; ring
        have hg_mem : ∀ t ∈ Icc t0 σ, MemK (burgersNonlin (a t) k) (getM G k) := fun t ht => by
          have hcl_t := hcl t ht
          rw [burgersNonlin_eq_fin_add_tail hk'.1 hk'.2 (hsol.summable t ⟨ht.1, le_trans ht.2 hσ.2⟩ k hk'.1),
              hG_k k hk, hR_k k hk]
          exact memK_add (memK_burgersFinNKF hP hk'.1 hk'.2 hcl_t.1)
            (memK_burgersTailRF hP hN hs hk'.1 hk'.2 hC hCK hcl_t.1 hcl_t.2)
        have hσ_sub : σ - t0 ∈ Icc 0 h := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
        have hdt := duhamel_tube_mem hlam_pos hσ.1.le hderiv (hX k hk) hg_mem
          ((hP.1 k hk).2.2.2.1 (σ - t0) hσ_sub) ((hP.1 k hk).2.2.2.2 (σ - t0) hσ_sub) σ ⟨hσ.1.le, le_rfl⟩
        rw [← hTbox_k k hk] at hdt; exact hT_int_B k hk (a σ k) hdt
      · intro σ hσ hprev k hk heq
        by_cases hk1 : 1 ≤ k
        · have hkN : N < k := by simp only [Finset.mem_Icc] at hk; omega
          have hw_eq : w k = (k : ℝ) ^ s := by simp [w, hk1]
          simp only [x, hk1, ↓reduceIte, hw_eq] at heq
          have hcl := hclosed_step σ hσ hprev σ ⟨hσ.1.le, le_rfl⟩
          have hiso_k := burgersTailIsoCheckF_sound hP hN hs hC hCK hcl.1 hcl.2 hiso k hkN
          have hd := hsol.deriv σ ⟨hσ.1.le, hσ.2⟩ k hk1
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          have hks_pos : (0 : ℝ) < (k : ℝ) ^ s := pow_pos hk_pos s
          have habs_eq : |a σ k| = C / (k : ℝ) ^ s := by rw [eq_div_iff hks_pos.ne', mul_comm]; exact heq
          have hpow2 : (k : ℝ) ^ s = (k : ℝ) ^ 2 * (k : ℝ) ^ (s - 2) := by
            rw [← pow_add, show 2 + (s - 2) = s by omega]
          rcases abs_cases (a σ k) with ⟨hpos, _⟩ | ⟨hneg, _⟩
          · have ha_eq : a σ k = C / (k : ℝ) ^ s := by linarith
            have hlt : ∀ t ∈ Ico t0 σ, a t k < a σ k := fun t ht => by
              have h1 := (hprev t ht).2 k hk; simp only [x, hk1, ↓reduceIte, hw_eq] at h1
              have h2 : |a t k| < C / (k : ℝ) ^ s := by rw [lt_div_iff₀ hks_pos, mul_comm]; exact h1
              linarith [le_abs_self (a t k)]
            have hd_nn := deriv_nonneg_of_lt_left hσ.1 hd hlt; unfold burgersRHS at hd_nn; rw [ha_eq] at hd_nn
            have hmul : ν * C ≤ (k : ℝ) ^ (s - 2) * burgersNonlin (a σ) k := by
              have h1 : ν * (k : ℝ) ^ 2 * (C / (k : ℝ) ^ s) ≤ burgersNonlin (a σ) k := by linarith
              have h2 : (k : ℝ) ^ (s - 2) * (ν * (k : ℝ) ^ 2 * (C / (k : ℝ) ^ s)) = ν * C := by rw [hpow2]; field_simp
              calc ν * C = (k : ℝ) ^ (s - 2) * (ν * (k : ℝ) ^ 2 * (C / (k : ℝ) ^ s)) := h2.symm
                _ ≤ (k : ℝ) ^ (s - 2) * burgersNonlin (a σ) k := by gcongr
            have h3 : (k : ℝ) ^ (s - 2) * burgersNonlin (a σ) k ≤ (k : ℝ) ^ (s - 2) * |burgersNonlin (a σ) k| := by
              gcongr; exact le_abs_self _
            linarith
          · have ha_eq : a σ k = -(C / (k : ℝ) ^ s) := by linarith
            have hgt : ∀ t ∈ Ico t0 σ, a σ k < a t k := fun t ht => by
              have h1 := (hprev t ht).2 k hk; simp only [x, hk1, ↓reduceIte, hw_eq] at h1
              have h2 : |a t k| < C / (k : ℝ) ^ s := by rw [lt_div_iff₀ hks_pos, mul_comm]; exact h1
              linarith [neg_abs_le (a t k)]
            have hd_np := deriv_nonpos_of_gt_left hσ.1 hd hgt; unfold burgersRHS at hd_np; rw [ha_eq] at hd_np
            have hmul : ν * C ≤ (k : ℝ) ^ (s - 2) * (-burgersNonlin (a σ) k) := by
              have h1 : ν * (k : ℝ) ^ 2 * (C / (k : ℝ) ^ s) ≤ -burgersNonlin (a σ) k := by linarith
              have h2 : (k : ℝ) ^ (s - 2) * (ν * (k : ℝ) ^ 2 * (C / (k : ℝ) ^ s)) = ν * C := by rw [hpow2]; field_simp
              calc ν * C = (k : ℝ) ^ (s - 2) * (ν * (k : ℝ) ^ 2 * (C / (k : ℝ) ^ s)) := h2.symm
                _ ≤ (k : ℝ) ^ (s - 2) * (-burgersNonlin (a σ) k) := by gcongr
            have h3 : (k : ℝ) ^ (s - 2) * (-burgersNonlin (a σ) k) ≤ (k : ℝ) ^ (s - 2) * |burgersNonlin (a σ) k| := by
              gcongr; exact neg_le_abs _
            linarith
        · simp only [x, hk1, ↓reduceIte, abs_zero, mul_zero] at heq; linarith
    constructor
    · intro k hk; have hk' := Finset.mem_Icc.1 hk
      have htube_all : ∀ t ∈ Icc t0 (t0 + h),
          (∀ j ∈ Finset.Icc 1 N, MemK (a t j) (getM B j)) ∧
          (∀ j, N < j → |a t j| ≤ C / (j : ℝ) ^ s) := fun t ht =>
        ⟨fun j hj => by
            have hj' := Finset.mem_Icc.1 hj; have h1 := (htube t ht).1 j hj
            simp only [x, hj'.1, ↓reduceIte] at h1; exact hB_mem_of_int j hj (a t j) h1,
         fun j hjN => by
            have hj1 : 1 ≤ j := by omega
            have h1 := (htube t ht).2 j (by simp only [Finset.mem_Icc]; omega)
            simp only [x, hj1, ↓reduceIte, w, Nat.max_eq_left hj1] at h1
            have hjs : (0 : ℝ) < (j : ℝ) ^ s := by
              have : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
              positivity
            rw [le_div_iff₀ hjs, mul_comm]; exact h1.le⟩
      have hlam_pos : 0 < ν * (k : ℝ) ^ 2 := by
        have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        positivity
      have hderiv_k : ∀ t ∈ Icc t0 (t0 + h),
          HasDerivAt (fun u => a u k)
            (-(ν * (k : ℝ) ^ 2) * a t k + (burgersFinN N (a t) k + burgersTailR N (a t) k)) t := fun t ht => by
        have hd := hsol.deriv t ht k hk'.1; unfold burgersRHS at hd
        rw [burgersNonlin_eq_fin_add_tail hk'.1 hk'.2 (hsol.summable t ht k hk'.1)] at hd
        convert hd using 1; ring
      have hg0_deriv : ∀ t ∈ Icc t0 (t0 + h),
          HasDerivAt (fun u => burgersFinN N (a u) k)
            (burgersFinNDeriv N (a t) (fun j => burgersRHS ν (a t) j) k) t := fun t ht =>
        hasDerivAt_burgersFinN (da := fun u j => burgersRHS ν (a u) j)
          (fun j hj => hsol.deriv t ht j (Finset.mem_Icc.1 hj).1) hk'.2
      have hG0_k : MemK (burgersFinN N (a t0) k) (burgersFinNKF P N X k) :=
        memK_burgersFinNKF hP hk'.1 hk'.2 hX
      have hR_t : ∀ t ∈ Icc t0 (t0 + h), MemK (burgersTailR N (a t) k) (getM R k) := fun t ht => by
        rw [hR_k k hk]; exact memK_burgersTailRF hP hN hs hk'.1 hk'.2 hC hCK (htube_all t ht).1 (htube_all t ht).2
      set dB := ks.map fun j => KI.add (KI.neg (KI.mul (getM P.lamK j) (getM B j))) (getM G j)
      have hdB_t : ∀ t ∈ Icc t0 (t0 + h), ∀ j ∈ Finset.Icc 1 N,
          MemK (burgersRHS ν (a t) j) (getM dB j) := fun t ht j hj => by
        have hj' := Finset.mem_Icc.1 hj
        have hdB_eq : getM dB j = KI.add (KI.neg (KI.mul (getM P.lamK j) (getM B j))) (getM G j) :=
          getM_map_range N _ (⟨0, 0⟩ : KI) hj'.1 hj'.2
        rw [hdB_eq]
        unfold burgersRHS
        have hlin : MemK (-ν * (j : ℝ) ^ 2 * a t j) (KI.neg (KI.mul (getM P.lamK j) (getM B j))) := by
          rw [show -ν * (j : ℝ) ^ 2 * a t j = -(ν * (j : ℝ) ^ 2 * a t j) by ring]
          exact memK_neg (memK_mul (hP.2.1 j hj) ((htube_all t ht).1 j hj))
        have hnonlin : MemK (burgersNonlin (a t) j) (getM G j) := by
          rw [burgersNonlin_eq_fin_add_tail hj'.1 hj'.2 (hsol.summable t ht j hj'.1), hG_k j hj, hR_k j hj]
          exact memK_add (memK_burgersFinNKF hP hj'.1 hj'.2 (htube_all t ht).1)
            (memK_burgersTailRF hP hN hs hj'.1 hj'.2 hC hCK (htube_all t ht).1 (htube_all t ht).2)
        exact memK_add hlin hnonlin
      have hDG_t : ∀ t ∈ Icc t0 (t0 + h),
          MemK (burgersFinNDeriv N (a t) (fun j => burgersRHS ν (a t) j) k)
            (burgersFinNDerivKF P N B dB k) := fun t ht =>
        memK_burgersFinNDerivKF hP hk'.1 hk'.2 (htube_all t ht).1 (hdB_t t ht)
      have hE_eq : t0 + h - t0 = h := by ring
      have hord2 := duhamel_order2_mem hlam_pos (by linarith : t0 ≤ t0 + h) hderiv_k hg0_deriv
        (hX k hk) hG0_k hR_t hDG_t
        (by rw [hE_eq]; exact (hP.1 k hk).1)
        (by rw [hE_eq]; exact (hP.1 k hk).2.1)
        (by rw [hE_eq]; exact (hP.1 k hk).2.2.1)
      have hXnext_k : getM Xnext k =
          KI.add (KI.add (KI.mul (getM P.dc.E k) (getM X k))
                         (KI.mul (getM P.dc.P1 k) (KI.add (burgersFinNKF P N X k) (getM R k))))
                 (KI.mul (getM P.dc.P2 k) (burgersFinNDerivKF P N B dB k)) := by
        rw [← hXnext]
        change (ks.map _).getD (k - 1) (⟨0, 0⟩ : KI) = _
        rw [getM_map_range N _ (⟨0, 0⟩ : KI) hk'.1 hk'.2]
        have h2 : getM (ks.map fun m => burgersFinNKF P N X m) k = burgersFinNKF P N X k :=
          getM_map_range N (fun m => burgersFinNKF P N X m) (⟨0, 0⟩ : KI) hk'.1 hk'.2
        have h3 : getM (ks.map fun m => burgersFinNDerivKF P N B dB m) k = burgersFinNDerivKF P N B dB k :=
          getM_map_range N (fun m => burgersFinNDerivKF P N B dB m) (⟨0, 0⟩ : KI) hk'.1 hk'.2
        rw [h2, h3]
      rw [hXnext_k]; exact hord2
    · intro k hkN; have hk1 : 1 ≤ k := by omega
      have h1 := (htube (t0 + h) ⟨by linarith, le_rfl⟩).2 k (by simp only [Finset.mem_Icc]; omega)
      simpa [x, hk1, w, Nat.max_eq_left hk1] using h1

theorem burgersRunCert_sound {ν h C : ℝ} {P : BurgersPrecomp} {CK : KI} {N s : ℕ}
    {a : ℝ → ℕ → ℝ}
    (hν : 0 < ν) (hh : 0 < h) (hN : 1 ≤ N) (hs : 2 ≤ s) (hC : 0 < C)
    (hCK : MemK C CK) (hP : BurgersPrecompValid ν h C N s P) :
    ∀ (Bs : List (List KI)) (t0 : ℝ) (X Xend : List KI),
      IsBurgersSol ν a t0 (t0 + Bs.length * h) →
      TailRegular (fun k : ℕ => ((max k 1 : ℕ) : ℝ) ^ s) a t0 (t0 + Bs.length * h) →
      (∀ k ∈ Finset.Icc 1 N, MemK (a t0 k) (getM X k)) →
      (∀ k, N < k → (k : ℝ) ^ s * |a t0 k| < C) →
      burgersRunCert P N CK Bs X = some Xend →
      (∀ k ∈ Finset.Icc 1 N, MemK (a (t0 + Bs.length * h) k) (getM Xend k)) ∧
      (∀ k, N < k → (k : ℝ) ^ s * |a (t0 + Bs.length * h) k| < C)
  | [], t0, X, Xend, _, _, hX, htail, hrun => by
      simp only [burgersRunCert, Option.some.injEq] at hrun
      subst hrun; exact ⟨by simpa using hX, by simpa using htail⟩
  | B :: Bs, t0, X, Xend, hsol, hreg, hX, htail, hrun => by
      simp only [burgersRunCert] at hrun
      cases hst : burgersVerifyStepF P N CK X B with
      | none => simp [hst] at hrun
      | some X' =>
        simp only [hst] at hrun
        have hlen : ((B :: Bs).length : ℝ) = (Bs.length : ℝ) + 1 := by simp
        have ht1 : t0 + h ≤ t0 + ((B :: Bs).length : ℝ) * h := by rw [hlen]; nlinarith
        have hstep := burgersVerifyStepF_sound hν hh hN hs hC hCK hP
          (isBurgersSol_mono hsol le_rfl ht1) (tailRegular_mono hreg le_rfl ht1)
          hX htail hst
        have hsum_eq : t0 + ((B :: Bs).length : ℝ) * h = (t0 + h) + (Bs.length : ℝ) * h := by rw [hlen]; ring
        rw [hsum_eq] at hsol hreg ⊢
        exact burgersRunCert_sound hν hh hN hs hC hCK hP Bs (t0 + h) X' Xend
          (isBurgersSol_mono hsol (by linarith) le_rfl)
          (tailRegular_mono hreg (by linarith) le_rfl)
          hstep.1 hstep.2 hrun

end RealFP.PDE

namespace RealFP

open RealFP.PDE Interval64 Interval64.Spec Interval64.KF

/-- **Certificate-driven soundness theorem for the 1D viscous Burgers infinite Fourier system.**
Identical mathematical conclusion to `burgers_sound`, using the zero-division precomputed
checker `burgersCheckC` with precomputed step tubes `Bs`. -/
theorem burgersC_sound {ν h C : ℚ} {N s nSteps : ℕ} {X0 Y : List (ℚ × ℚ)}
    {Bs : List (List KI)} {a : ℝ → ℕ → ℝ}
    (hsol : IsBurgersSol (ν : ℝ) a 0 ((nSteps : ℝ) * (h : ℝ)))
    (hreg : TailRegular (fun k : ℕ => ((max k 1 : ℕ) : ℝ) ^ s) a 0 ((nSteps : ℝ) * (h : ℝ)))
    (hinit_fin : ∀ k ∈ Finset.Icc 1 N,
      let p := X0.getD (k - 1) (0, 0)
      (p.1 : ℝ) ≤ a 0 k ∧ a 0 k ≤ (p.2 : ℝ))
    (hinit_tail : ∀ k, N < k → (k : ℝ) ^ s * |a 0 k| < (C : ℝ))
    (hcheck : burgersCheckC ν h N s C nSteps X0 Y Bs = true) :
    (∀ k ∈ Finset.Icc 1 N,
      let p := Y.getD (k - 1) (0, 0)
      (p.1 : ℝ) ≤ a ((nSteps : ℝ) * (h : ℝ)) k ∧ a ((nSteps : ℝ) * (h : ℝ)) k ≤ (p.2 : ℝ)) ∧
    (∀ k, N < k → (k : ℝ) ^ s * |a ((nSteps : ℝ) * (h : ℝ)) k| < (C : ℝ)) := by
  unfold burgersCheckC at hcheck
  split_ifs at hcheck with hcond
  · simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_or, not_not] at hcond
    obtain ⟨⟨⟨⟨⟨hνq, hhq⟩, hN⟩, hs⟩, hCq⟩, hlen⟩ := hcond
    have hν : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast hνq
    have hh : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hhq
    have hC : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hCq
    dsimp only at hcheck
    cases hrun : burgersRunCert (mkBurgersPrecomp (KI.ofRat ν) (KI.ofRat h) (KI.ofRat C) N s)
        N (KI.ofRat C) Bs (X0.map fun p => KI.ofRatInterval p.1 p.2) with
    | none => simp [hrun] at hcheck
    | some Xend =>
      simp only [hrun] at hcheck
      have hXinit : ∀ k ∈ Finset.Icc 1 N,
          MemK (a 0 k) (getM (X0.map fun p => KI.ofRatInterval p.1 p.2) k) := by
        intro k hk
        have hbounds := hinit_fin k hk
        by_cases hlt : k - 1 < X0.length
        · have hget : getM (X0.map fun p => KI.ofRatInterval p.1 p.2) k =
              KI.ofRatInterval (X0.getD (k - 1) (0, 0)).1 (X0.getD (k - 1) (0, 0)).2 := by
            unfold getM; simp [List.getD_eq_getElem?_getD, hlt]
          rw [hget]; exact memK_ofRatInterval hbounds.1 hbounds.2
        · have hget1 : X0.getD (k - 1) (0, 0) = (0, 0) := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : X0.length ≤ k - 1)]
          have hget2 : getM (X0.map fun p => KI.ofRatInterval p.1 p.2) k = ⟨0, 0⟩ := by
            unfold getM; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : X0.length ≤ k - 1)]
          rw [hget1] at hbounds; rw [hget2]
          have ha0 : a 0 k = 0 := by norm_num at hbounds; linarith
          rw [ha0]; exact memK_zero
      have hlen' : Bs.length = nSteps := by simpa using hlen
      subst hlen'
      have hsol' : IsBurgersSol (ν : ℝ) a 0 (0 + (Bs.length : ℝ) * (h : ℝ)) := by simpa using hsol
      have hreg' : TailRegular (fun k : ℕ => ((max k 1 : ℕ) : ℝ) ^ s) a 0 (0 + (Bs.length : ℝ) * (h : ℝ)) := by
        simpa using hreg
      have hP := mkBurgersPrecomp_valid (N := N) (s := s) hν hh hN hs
        (memK_ofRat ν) (memK_ofRat h) (memK_ofRat C)
      have hres := burgersRunCert_sound hν hh hN hs hC (memK_ofRat C) hP
        Bs 0 _ Xend hsol' hreg' hXinit hinit_tail hrun
      simp only [zero_add] at hres
      refine ⟨fun k hk => ?_, hres.2⟩
      have hk' := Finset.mem_Icc.1 hk
      have hsub := List.all_eq_true.1 hcheck (k - 1) (by rw [List.mem_range]; omega)
      rw [show 1 + (k - 1) = k by omega] at hsub
      simp only [Bool.and_eq_true] at hsub
      exact ⟨leK_sound hsub.1 (memK_ofRat _) (hres.1 k hk),
             leK_sound hsub.2 (hres.1 k hk) (memK_ofRat _)⟩

end RealFP
