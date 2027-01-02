/-
Copyright (c) 2027 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Verified time-evolution enclosures for the 2D incompressible Navier-Stokes equations in
vorticity form on the 2-torus T² = [0, 2π]² in the odd-odd sine-sine invariant subspace:
  ω_t + (u · ∇)ω = ν Δω,   -Δψ = ω,   u = (ψ_y, -ψ_x),
  ω(x, y, t) = ∑_{m,n ≥ 1} w_{m,n}(t) sin(mx) sin(ny).

Uses the odd extension w̃(p₁, p₂) = sgn(p₁) sgn(p₂) w(|p₁|, |p₂|) on ℤ², the ℓ∞ box
truncation 1 ≤ m, n ≤ M, scaled-integer Duhamel-2 integration (`PDE/IntInterval.lean`),
and Zgliczyński viscous tail isolation (`first_exit_infinite_II`) under the algebraic
weight max(m, n)^s (s ≥ 3).

Main theorems: `RealFP.ns2dInt_sound` and `RealFP.ns2dCert_sound` for the **full infinite**
2D Fourier vorticity system, proved with only the three standard Lean axioms.
-/
import RealFPMathlib.PDE.Burgers
import RealFPMathlib.PDE.IntInterval

open Interval64 Interval64.Spec Interval64.KF
open Set BigOperators

noncomputable section

namespace RealFP.PDE

/-! ### Section 1: Odd-odd sine-sine 2D Navier-Stokes vorticity ODE system -/

/-- Sign on ℤ: +1 for z > 0, -1 for z < 0, 0 for z = 0. -/
def sgnZ (z : ℤ) : ℝ :=
  if 0 < z then 1 else if z < 0 then -1 else 0

lemma abs_sgnZ (z : ℤ) : |sgnZ z| = if z = 0 then 0 else 1 := by
  unfold sgnZ
  split_ifs with h1 h2 h3 h4 <;> simp_all <;> omega

lemma sgnZ_zero : sgnZ 0 = 0 := by simp [sgnZ]

/-- Odd-odd extension of w : ℕ × ℕ → ℝ to ℤ × ℤ:
oddExt w (p₁, p₂) = sgn(p₁) sgn(p₂) w(|p₁|, |p₂|). -/
def oddExt (w : ℕ × ℕ → ℝ) (p : ℤ × ℤ) : ℝ :=
  sgnZ p.1 * sgnZ p.2 * w (p.1.natAbs, p.2.natAbs)

lemma oddExt_zero_left (w : ℕ × ℕ → ℝ) (p2 : ℤ) : oddExt w (0, p2) = 0 := by
  simp [oddExt, sgnZ]

lemma oddExt_zero_right (w : ℕ × ℕ → ℝ) (p1 : ℤ) : oddExt w (p1, 0) = 0 := by
  simp [oddExt, sgnZ]

lemma abs_oddExt (w : ℕ × ℕ → ℝ) (p : ℤ × ℤ) :
    |oddExt w p| = if p.1 = 0 ∨ p.2 = 0 then 0 else |w (p.1.natAbs, p.2.natAbs)| := by
  unfold oddExt
  rw [abs_mul, abs_mul, abs_sgnZ, abs_sgnZ]
  by_cases h1 : p.1 = 0
  · simp [h1]
  · by_cases h2 : p.2 = 0
    · simp [h1, h2]
    · simp [h1, h2]

/-- ℓ∞ norm on ℤ × ℤ. -/
def infNormZ (p : ℤ × ℤ) : ℕ := max p.1.natAbs p.2.natAbs

/-- ℓ∞ norm on ℕ × ℕ. -/
def infNormN (k : ℕ × ℕ) : ℕ := max k.1 k.2

/-- Biot-Savart advection multiplier (p₁ n - p₂ m) / (p₁² + p₂²) for target mode (m, n). -/
def nsCoeff (m n : ℕ) (p : ℤ × ℤ) : ℝ :=
  if p.1 = 0 ∧ p.2 = 0 then 0
  else ((p.1 * (n : ℤ) - p.2 * (m : ℤ) : ℤ) : ℝ) / ((p.1 ^ 2 + p.2 ^ 2 : ℤ) : ℝ)

/-- Single term in the 2D vorticity convolution sum for mode k = (m, n). -/
def nsTerm (w : ℕ × ℕ → ℝ) (k : ℕ × ℕ) (p : ℤ × ℤ) : ℝ :=
  nsCoeff k.1 k.2 p * oddExt w p * oddExt w ((k.1 : ℤ) - p.1, (k.2 : ℤ) - p.2)

/-- Full infinite-dimensional 2D vorticity advection nonlinearity -(u · ∇)ω projected
onto sin(m x) sin(n y). -/
def nsNonlin (w : ℕ × ℕ → ℝ) (k : ℕ × ℕ) : ℝ :=
  (1 / 4 : ℝ) * ∑' p : ℤ × ℤ, nsTerm w k p

/-- Full infinite-dimensional 2D Navier-Stokes vorticity ODE right-hand side for mode k = (m, n). -/
def nsRHS (ν : ℝ) (w : ℕ × ℕ → ℝ) (k : ℕ × ℕ) : ℝ :=
  -ν * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) * w k + nsNonlin w k

/-- A solution w : ℝ → ℕ × ℕ → ℝ of the full infinite 2D Navier-Stokes vorticity Fourier-sine
system on [t0, t1] with viscosity ν. -/
structure IsNS2DVortSol (ν : ℝ) (w : ℝ → ℕ × ℕ → ℝ) (t0 t1 : ℝ) : Prop where
  deriv : ∀ t ∈ Icc t0 t1, ∀ k : ℕ × ℕ, 1 ≤ k.1 → 1 ≤ k.2 →
    HasDerivAt (fun s => w s k) (nsRHS ν (w t) k) t
  summable : ∀ t ∈ Icc t0 t1, ∀ k : ℕ × ℕ, 1 ≤ k.1 → 1 ≤ k.2 →
    Summable (nsTerm (w t) k)

lemma isNS2DVortSol_mono {ν t0 t1 a b : ℝ} {w : ℝ → ℕ × ℕ → ℝ}
    (h : IsNS2DVortSol ν w t0 t1) (ha : t0 ≤ a) (hb : b ≤ t1) :
    IsNS2DVortSol ν w a b :=
  ⟨fun t ht => h.deriv t ⟨le_trans ha ht.1, le_trans ht.2 hb⟩,
   fun t ht => h.summable t ⟨le_trans ha ht.1, le_trans ht.2 hb⟩⟩

/-- Finite mode box {1 .. M} × {1 .. M}. -/
def nsFinModes (M : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)

/-- Signed lattice box [-M, M] × [-M, M]. -/
def nsFinBox (M : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(M : ℤ)) (M : ℤ)) ×ˢ (Finset.Icc (-(M : ℤ)) (M : ℤ))

lemma mem_nsFinBox_iff {M : ℕ} {p : ℤ × ℤ} :
    p ∈ nsFinBox M ↔ infNormZ p ≤ M := by
  simp only [nsFinBox, Finset.mem_product, Finset.mem_Icc, infNormZ, max_le_iff]
  omega

/-! ### Section 2: Elementary multiplier & 2D shell-counting bounds -/

/-- Exact rational-free multiplier bound:
|nsCoeff m n p| ≤ ((|p₁| + |p₂|) / (|p₁|² + |p₂|²)) * max(m, n). -/
lemma abs_nsCoeff_le_l1_l2 (m n : ℕ) (p : ℤ × ℤ) (hp : p.1 ≠ 0 ∨ p.2 ≠ 0) :
    |nsCoeff m n p| ≤
      (((p.1.natAbs + p.2.natAbs : ℕ) : ℝ) / ((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℝ)) *
        ((max m n : ℕ) : ℝ) := by
  have hne : ¬(p.1 = 0 ∧ p.2 = 0) := by rcases hp with h | h <;> simp [h]
  unfold nsCoeff
  simp only [hne, ↓reduceIte]
  have hden_eq : ((p.1 ^ 2 + p.2 ^ 2 : ℤ) : ℝ) = ((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℝ) := by
    have h1 : (p.1 ^ 2 + p.2 ^ 2 : ℤ) = ((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℤ) := by
      push_cast; simp [sq_abs]
    rw [h1]; norm_cast
  have hden_pos : (0 : ℝ) < ((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℝ) := by
    have : 0 < p.1.natAbs ^ 2 + p.2.natAbs ^ 2 := by
      rcases hp with h | h
      · have : 0 < p.1.natAbs := Int.natAbs_pos.2 h; positivity
      · have : 0 < p.2.natAbs := Int.natAbs_pos.2 h; positivity
    exact_mod_cast this
  rw [hden_eq, abs_div, abs_of_pos hden_pos, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hden_pos.le
  have hm : (m : ℝ) ≤ ((max m n : ℕ) : ℝ) := by exact_mod_cast le_max_left m n
  have hn : (n : ℝ) ≤ ((max m n : ℕ) : ℝ) := by exact_mod_cast le_max_right m n
  have hp1 : |(p.1 : ℝ)| = (p.1.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
  have hp2 : |(p.2 : ℝ)| = (p.2.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
  have htri : |((p.1 * (n : ℤ) - p.2 * (m : ℤ) : ℤ) : ℝ)| ≤
      (p.1.natAbs : ℝ) * (n : ℝ) + (p.2.natAbs : ℝ) * (m : ℝ) := by
    push_cast
    calc |(p.1 : ℝ) * (n : ℝ) - (p.2 : ℝ) * (m : ℝ)|
        ≤ |(p.1 : ℝ) * (n : ℝ)| + |(p.2 : ℝ) * (m : ℝ)| := abs_sub _ _
      _ = |(p.1 : ℝ)| * |(n : ℝ)| + |(p.2 : ℝ)| * |(m : ℝ)| := by rw [abs_mul, abs_mul]
      _ = (p.1.natAbs : ℝ) * (n : ℝ) + (p.2.natAbs : ℝ) * (m : ℝ) := by
          rw [hp1, hp2, abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg (Nat.cast_nonneg m)]
  push_cast at htri hm hn ⊢
  nlinarith [Nat.cast_nonneg (α := ℝ) p.1.natAbs, Nat.cast_nonneg (α := ℝ) p.2.natAbs]

/-- Simpler multiplier bound: |nsCoeff m n p| ≤ (m + n) / infNormZ p. -/
lemma abs_nsCoeff_le_sum_div_inf (m n : ℕ) (p : ℤ × ℤ) (hp : p.1 ≠ 0 ∨ p.2 ≠ 0) :
    |nsCoeff m n p| ≤ ((m + n : ℕ) : ℝ) / (infNormZ p : ℝ) := by
  have hne : ¬(p.1 = 0 ∧ p.2 = 0) := by rcases hp with h | h <;> simp [h]
  unfold nsCoeff
  simp only [hne, ↓reduceIte]
  have hr_pos : 0 < infNormZ p := by
    unfold infNormZ
    rcases hp with h | h
    · exact lt_of_lt_of_le (Int.natAbs_pos.2 h) (le_max_left _ _)
    · exact lt_of_lt_of_le (Int.natAbs_pos.2 h) (le_max_right _ _)
  have hr_r : (0 : ℝ) < (infNormZ p : ℝ) := by exact_mod_cast hr_pos
  have hden_eq : ((p.1 ^ 2 + p.2 ^ 2 : ℤ) : ℝ) = ((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℝ) := by
    have h1 : (p.1 ^ 2 + p.2 ^ 2 : ℤ) = ((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℤ) := by
      push_cast; simp [sq_abs]
    rw [h1]; norm_cast
  have hden_ge : (infNormZ p : ℝ) ^ 2 ≤ ((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℝ) := by
    have hnat : (infNormZ p) ^ 2 ≤ p.1.natAbs ^ 2 + p.2.natAbs ^ 2 := by
      unfold infNormZ
      rcases le_total p.1.natAbs p.2.natAbs with h | h
      · rw [max_eq_right h]; nlinarith
      · rw [max_eq_left h]; nlinarith
    exact_mod_cast hnat
  have hden_pos : (0 : ℝ) < ((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℝ) := by nlinarith
  rw [hden_eq, abs_div, abs_of_pos hden_pos, div_le_div_iff₀ hden_pos hr_r]
  have hp1_le : (p.1.natAbs : ℝ) ≤ (infNormZ p : ℝ) := by exact_mod_cast le_max_left p.1.natAbs p.2.natAbs
  have hp2_le : (p.2.natAbs : ℝ) ≤ (infNormZ p : ℝ) := by exact_mod_cast le_max_right p.1.natAbs p.2.natAbs
  have hp1 : |(p.1 : ℝ)| = (p.1.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
  have hp2 : |(p.2 : ℝ)| = (p.2.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
  have htri : |((p.1 * (n : ℤ) - p.2 * (m : ℤ) : ℤ) : ℝ)| ≤
      (p.1.natAbs : ℝ) * (n : ℝ) + (p.2.natAbs : ℝ) * (m : ℝ) := by
    push_cast
    calc |(p.1 : ℝ) * (n : ℝ) - (p.2 : ℝ) * (m : ℝ)|
        ≤ |(p.1 : ℝ) * (n : ℝ)| + |(p.2 : ℝ) * (m : ℝ)| := abs_sub _ _
      _ = |(p.1 : ℝ)| * |(n : ℝ)| + |(p.2 : ℝ)| * |(m : ℝ)| := by rw [abs_mul, abs_mul]
      _ = (p.1.natAbs : ℝ) * (n : ℝ) + (p.2.natAbs : ℝ) * (m : ℝ) := by
          rw [hp1, hp2, abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg (Nat.cast_nonneg m)]
  have hnum : |((p.1 * (n : ℤ) - p.2 * (m : ℤ) : ℤ) : ℝ)| ≤ ((m + n : ℕ) : ℝ) * (infNormZ p : ℝ) := by
    push_cast at htri ⊢; nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
  calc |((p.1 * (n : ℤ) - p.2 * (m : ℤ) : ℤ) : ℝ)| * (infNormZ p : ℝ)
      ≤ (((m + n : ℕ) : ℝ) * (infNormZ p : ℝ)) * (infNormZ p : ℝ) := by gcongr
    _ = ((m + n : ℕ) : ℝ) * (infNormZ p : ℝ) ^ 2 := by ring
    _ ≤ ((m + n : ℕ) : ℝ) * ((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℝ) := by gcongr

/-- Also ((|p₁| + |p₂|) / (|p₁|² + |p₂|²)) ≤ 2 / infNormZ p for p ≠ 0. -/
lemma l1_div_l2_le_two_div_inf (p : ℤ × ℤ) (hp : p.1 ≠ 0 ∨ p.2 ≠ 0) :
    (((p.1.natAbs + p.2.natAbs : ℕ) : ℝ) / ((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℝ)) ≤
      2 / (infNormZ p : ℝ) := by
  have hr_pos : 0 < infNormZ p := by
    unfold infNormZ
    rcases hp with h | h
    · exact lt_of_lt_of_le (Int.natAbs_pos.2 h) (le_max_left _ _)
    · exact lt_of_lt_of_le (Int.natAbs_pos.2 h) (le_max_right _ _)
  have hr_r : (0 : ℝ) < (infNormZ p : ℝ) := by exact_mod_cast hr_pos
  have hden_ge : (infNormZ p : ℝ) ^ 2 ≤ ((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℝ) := by
    have hnat : (infNormZ p) ^ 2 ≤ p.1.natAbs ^ 2 + p.2.natAbs ^ 2 := by
      unfold infNormZ
      rcases le_total p.1.natAbs p.2.natAbs with h | h
      · rw [max_eq_right h]; nlinarith
      · rw [max_eq_left h]; nlinarith
    exact_mod_cast hnat
  have hden_pos : (0 : ℝ) < ((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℝ) := by nlinarith
  rw [div_le_div_iff₀ hden_pos hr_r]
  have hp1 : (p.1.natAbs : ℝ) ≤ (infNormZ p : ℝ) := by exact_mod_cast le_max_left p.1.natAbs p.2.natAbs
  have hp2 : (p.2.natAbs : ℝ) ≤ (infNormZ p : ℝ) := by exact_mod_cast le_max_right p.1.natAbs p.2.natAbs
  push_cast at hden_ge ⊢
  nlinarith

/-- Nonzero shell of ℤ² at ℓ∞ radius r: {p ∈ [-r, r]² | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ infNormZ p = r}. -/
def nsShell (r : ℕ) : Finset (ℤ × ℤ) :=
  (nsFinBox r).filter fun p => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ infNormZ p = r

/-- Shell cardinality bound: for r ≥ 1, #(nsShell r) ≤ 8 * r. -/
lemma card_nsShell_le (r : ℕ) (hr : 1 ≤ r) : (nsShell r).card ≤ 8 * r := by
  let S_nz : Finset ℤ := (Finset.Icc (-(r : ℤ)) (r : ℤ)).erase 0
  have hcard_nz : S_nz.card = 2 * r := by
    have h0 : (0 : ℤ) ∈ Finset.Icc (-(r : ℤ)) (r : ℤ) := by simp
    rw [Finset.card_erase_of_mem h0, Int.card_Icc]
    omega
  let A1 := ({(r : ℤ)} : Finset ℤ) ×ˢ S_nz
  let A2 := ({-(r : ℤ)} : Finset ℤ) ×ˢ S_nz
  let A3 := S_nz ×ˢ ({(r : ℤ)} : Finset ℤ)
  let A4 := S_nz ×ˢ ({-(r : ℤ)} : Finset ℤ)
  have hsub : nsShell r ⊆ ((A1 ∪ A2) ∪ A3) ∪ A4 := by
    intro p hp
    simp only [nsShell, Finset.mem_filter, mem_nsFinBox_iff] at hp
    obtain ⟨_, hp1, hp2, hnorm⟩ := hp
    have h1 : p.1.natAbs ≤ r := by unfold infNormZ at hnorm; omega
    have h2 : p.2.natAbs ≤ r := by unfold infNormZ at hnorm; omega
    have h1_mem : p.1 ∈ S_nz := by simp [S_nz, hp1]; omega
    have h2_mem : p.2 ∈ S_nz := by simp [S_nz, hp2]; omega
    have hcases : p.1 = r ∨ p.1 = -r ∨ p.2 = r ∨ p.2 = -r := by
      unfold infNormZ at hnorm; omega
    simp only [Finset.mem_union, A1, A2, A3, A4, Finset.mem_product, Finset.mem_singleton]
    rcases hcases with h | h | h | h
    · left; left; left; exact ⟨h, h2_mem⟩
    · left; left; right; exact ⟨h, h2_mem⟩
    · left; right; exact ⟨h1_mem, h⟩
    · right; exact ⟨h1_mem, h⟩
  calc (nsShell r).card
      ≤ ((((A1 ∪ A2) ∪ A3) ∪ A4)).card := Finset.card_le_card hsub
    _ ≤ ((A1 ∪ A2) ∪ A3).card + A4.card := Finset.card_union_le _ _
    _ ≤ (A1 ∪ A2).card + A3.card + A4.card := by linarith [Finset.card_union_le (A1 ∪ A2) A3]
    _ ≤ A1.card + A2.card + A3.card + A4.card := by linarith [Finset.card_union_le A1 A2]
    _ = 8 * r := by simp [A1, A2, A3, A4, hcard_nz]; ring

/-- 4-quadrant sum of a function of (|p₁|, |p₂|) over nsFinBox M with p₁ ≠ 0, p₂ ≠ 0. -/
lemma sum_nsFinBox_eq_four_mul (M : ℕ) (f : ℕ × ℕ → ℝ) :
    ∑ p ∈ nsFinBox M, (if p.1 = 0 ∨ p.2 = 0 then (0 : ℝ) else f (p.1.natAbs, p.2.natAbs)) =
      4 * ∑ k ∈ nsFinModes M, f k := by
  let Q := nsFinModes M
  let e1 : ℕ × ℕ → ℤ × ℤ := fun k => (k.1, k.2)
  let e2 : ℕ × ℕ → ℤ × ℤ := fun k => (-(k.1 : ℤ), k.2)
  let e3 : ℕ × ℕ → ℤ × ℤ := fun k => (k.1, -(k.2 : ℤ))
  let e4 : ℕ × ℕ → ℤ × ℤ := fun k => (-(k.1 : ℤ), -(k.2 : ℤ))
  let S := (nsFinBox M).filter fun p => p.1 ≠ 0 ∧ p.2 ≠ 0
  have hS_eq : ∑ p ∈ nsFinBox M, (if p.1 = 0 ∨ p.2 = 0 then (0 : ℝ) else f (p.1.natAbs, p.2.natAbs)) =
      ∑ p ∈ S, f (p.1.natAbs, p.2.natAbs) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro p _
    by_cases h : p.1 = 0 ∨ p.2 = 0
    · have h' : ¬(p.1 ≠ 0 ∧ p.2 ≠ 0) := by tauto
      simp [h, h']
    · have h' : p.1 ≠ 0 ∧ p.2 ≠ 0 := by tauto
      simp [h']
  rw [hS_eq]
  have hdecomp : S = ((Q.image e1 ∪ Q.image e2) ∪ Q.image e3) ∪ Q.image e4 := by
    ext ⟨p1, p2⟩
    simp only [S, Q, nsFinModes, Finset.mem_filter, mem_nsFinBox_iff, infNormZ, max_le_iff,
      Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_Icc, e1, e2, e3, e4]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp1, hp2⟩
      have ha1 : 1 ≤ p1.natAbs ∧ p1.natAbs ≤ M := ⟨by omega, h1⟩
      have ha2 : 1 ≤ p2.natAbs ∧ p2.natAbs ≤ M := ⟨by omega, h2⟩
      rcases lt_or_gt_of_ne hp1 with h1n | h1p <;> rcases lt_or_gt_of_ne hp2 with h2n | h2p
      · right; exact ⟨(p1.natAbs, p2.natAbs), ⟨ha1, ha2⟩, Prod.ext (by omega) (by omega)⟩
      · left; left; right; exact ⟨(p1.natAbs, p2.natAbs), ⟨ha1, ha2⟩, Prod.ext (by omega) (by omega)⟩
      · left; right; exact ⟨(p1.natAbs, p2.natAbs), ⟨ha1, ha2⟩, Prod.ext (by omega) (by omega)⟩
      · left; left; left; exact ⟨(p1.natAbs, p2.natAbs), ⟨ha1, ha2⟩, Prod.ext (by omega) (by omega)⟩
    · rintro (((⟨k, hk, h⟩ | ⟨k, hk, h⟩) | ⟨k, hk, h⟩) | ⟨k, hk, h⟩) <;>
        (cases h; refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩)
  have hd12 : Disjoint (Q.image e1) (Q.image e2) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    rcases Finset.mem_image.1 h1 with ⟨k1, hk1, rfl⟩
    rcases Finset.mem_image.1 h2 with ⟨k2, hk2, heq⟩
    simp only [Q, nsFinModes, Finset.mem_product, Finset.mem_Icc] at hk1 hk2
    simp only [e1, e2, Prod.mk.injEq] at heq; omega
  have hd12_3 : Disjoint (Q.image e1 ∪ Q.image e2) (Q.image e3) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    rcases Finset.mem_image.1 h2 with ⟨k2, hk2, rfl⟩
    simp only [Q, nsFinModes, Finset.mem_product, Finset.mem_Icc] at hk2
    rcases Finset.mem_union.1 h1 with h1 | h1 <;>
      (rcases Finset.mem_image.1 h1 with ⟨k1, hk1, heq⟩
       simp only [Q, nsFinModes, Finset.mem_product, Finset.mem_Icc] at hk1
       simp only [e1, e2, e3, Prod.mk.injEq] at heq; omega)
  have hd123_4 : Disjoint ((Q.image e1 ∪ Q.image e2) ∪ Q.image e3) (Q.image e4) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    rcases Finset.mem_image.1 h2 with ⟨k2, hk2, rfl⟩
    simp only [Q, nsFinModes, Finset.mem_product, Finset.mem_Icc] at hk2
    rcases Finset.mem_union.1 h1 with (h1 | h1)
    · rcases Finset.mem_union.1 h1 with h1 | h1 <;>
        (rcases Finset.mem_image.1 h1 with ⟨k1, hk1, heq⟩
         simp only [Q, nsFinModes, Finset.mem_product, Finset.mem_Icc] at hk1
         simp only [e1, e2, e4, Prod.mk.injEq] at heq; omega)
    · rcases Finset.mem_image.1 h1 with ⟨k1, hk1, heq⟩
      simp only [Q, nsFinModes, Finset.mem_product, Finset.mem_Icc] at hk1
      simp only [e3, e4, Prod.mk.injEq] at heq; omega
  have hi1 : Set.InjOn e1 Q := fun a _ b _ h => by simp [e1] at h; ext <;> omega
  have hi2 : Set.InjOn e2 Q := fun a _ b _ h => by simp [e2] at h; ext <;> omega
  have hi3 : Set.InjOn e3 Q := fun a _ b _ h => by simp [e3] at h; ext <;> omega
  have hi4 : Set.InjOn e4 Q := fun a _ b _ h => by simp [e4] at h; ext <;> omega
  rw [hdecomp, Finset.sum_union hd123_4, Finset.sum_union hd12_3, Finset.sum_union hd12,
      Finset.sum_image hi1, Finset.sum_image hi2, Finset.sum_image hi3, Finset.sum_image hi4]
  have hf1 : ∑ k ∈ Q, f ((e1 k).1.natAbs, (e1 k).2.natAbs) = ∑ k ∈ Q, f k :=
    Finset.sum_congr rfl fun k _ => by simp [e1]
  have hf2 : ∑ k ∈ Q, f ((e2 k).1.natAbs, (e2 k).2.natAbs) = ∑ k ∈ Q, f k :=
    Finset.sum_congr rfl fun k _ => by simp [e2]
  have hf3 : ∑ k ∈ Q, f ((e3 k).1.natAbs, (e3 k).2.natAbs) = ∑ k ∈ Q, f k :=
    Finset.sum_congr rfl fun k _ => by simp [e3]
  have hf4 : ∑ k ∈ Q, f ((e4 k).1.natAbs, (e4 k).2.natAbs) = ∑ k ∈ Q, f k :=
    Finset.sum_congr rfl fun k _ => by simp [e4]
  rw [hf1, hf2, hf3, hf4]; ring

/-- 2D tail ℓ¹-norm bound on ℤ²: if |w k| ≤ C / (infNormN k)^s for infNormN k > M
with 1 ≤ M and 3 ≤ s, then |oddExt w| is summable on ℤ² and its tail (infNormZ p > M)
is bounded by 8 * C / ((s - 2) * M^(s - 2)). -/
lemma summable_abs_oddExt_and_tail_le {M s : ℕ} {C : ℝ} {w : ℕ × ℕ → ℝ}
    (hM : 1 ≤ M) (hs : 3 ≤ s) (hC : 0 ≤ C)
    (htail : ∀ k : ℕ × ℕ, M < infNormN k → |w k| ≤ C / (infNormN k : ℝ) ^ s) :
    Summable (fun p : ℤ × ℤ => |oddExt w p|) ∧
    (∑' p : ℤ × ℤ, if M < infNormZ p then |oddExt w p| else 0) ≤
      8 * C / (((s - 2 : ℕ) : ℝ) * (M : ℝ) ^ (s - 2)) := by
  let g : ℤ × ℤ → ℝ := fun p => if M < infNormZ p then |oddExt w p| else 0
  have hg_nonneg : ∀ p, 0 ≤ g p := fun p => by dsimp [g]; split_ifs <;> positivity
  have hshell_bound : ∀ r : ℕ, M < r →
      ∑ p ∈ nsShell r, |oddExt w p| ≤ 8 * C * (1 / (r : ℝ) ^ (s - 1)) := by
    intro r hr
    have hr1 : 1 ≤ r := by omega
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
    have hterm : ∀ p ∈ nsShell r, |oddExt w p| ≤ C / (r : ℝ) ^ s := by
      intro p hp
      simp only [nsShell, Finset.mem_filter] at hp
      obtain ⟨_, hp1, hp2, hnorm⟩ := hp
      rw [abs_oddExt]
      have hne : ¬(p.1 = 0 ∨ p.2 = 0) := by tauto
      simp only [hne, ↓reduceIte]
      have hk : infNormN (p.1.natAbs, p.2.natAbs) = r := hnorm
      have h := htail (p.1.natAbs, p.2.natAbs) (by omega)
      rwa [hk] at h
    calc ∑ p ∈ nsShell r, |oddExt w p|
        ≤ ∑ _p ∈ nsShell r, (C / (r : ℝ) ^ s) := Finset.sum_le_sum hterm
      _ = ((nsShell r).card : ℝ) * (C / (r : ℝ) ^ s) := by simp
      _ ≤ ((8 * r : ℕ) : ℝ) * (C / (r : ℝ) ^ s) := by
          gcongr; exact_mod_cast card_nsShell_le r hr1
      _ = 8 * C * (1 / (r : ℝ) ^ (s - 1)) := by
          push_cast
          have hpow : (r : ℝ) ^ s = (r : ℝ) * (r : ℝ) ^ (s - 1) := by
            conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
          rw [hpow]; field_simp
  have h1d := tsum_tail_inv_pow (N := M) (s := s - 1) hM (by omega)
  have hB_bound : ∀ F : Finset (ℤ × ℤ), ∑ p ∈ F, g p ≤ 8 * C / (((s - 2 : ℕ) : ℝ) * (M : ℝ) ^ (s - 2)) := by
    intro F
    let R := F.sup infNormZ
    let big := (nsFinBox R).filter fun p => M < infNormZ p ∧ p.1 ≠ 0 ∧ p.2 ≠ 0
    have hF_le : ∑ p ∈ F, g p ≤ ∑ p ∈ big, |oddExt w p| := by
      have h1 : ∑ p ∈ F, g p = ∑ p ∈ F.filter (fun p => M < infNormZ p ∧ p.1 ≠ 0 ∧ p.2 ≠ 0), |oddExt w p| := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro p _
        dsimp [g]
        by_cases hM_lt : M < infNormZ p
        · by_cases hnz : p.1 ≠ 0 ∧ p.2 ≠ 0
          · simp [hM_lt, hnz]
          · have hor : p.1 = 0 ∨ p.2 = 0 := by tauto
            simp [hM_lt, hnz, abs_oddExt, hor]
        · simp [hM_lt]
      rw [h1]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        simp only [Finset.mem_filter] at hp
        simp only [big, Finset.mem_filter, mem_nsFinBox_iff]
        exact ⟨Finset.le_sup (f := infNormZ) hp.1, hp.2⟩
      · intro p _ _; exact abs_nonneg _
    have hbig_eq : big = (Finset.Icc (M + 1) R).biUnion nsShell := by
      ext p
      simp only [big, Finset.mem_filter, mem_nsFinBox_iff, Finset.mem_biUnion, Finset.mem_Icc, nsShell]
      constructor
      · rintro ⟨hR, hMlt, hp1, hp2⟩
        exact ⟨infNormZ p, ⟨by omega, hR⟩, le_rfl, hp1, hp2, rfl⟩
      · rintro ⟨r, ⟨hr1, hr2⟩, _, hp1, hp2, hnorm⟩
        exact ⟨by omega, by omega, hp1, hp2⟩
    have hdisj : Set.PairwiseDisjoint (Finset.Icc (M + 1) R : Set ℕ) nsShell := by
      intro r1 _ r2 _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      simp only [nsShell, Finset.mem_filter] at hp1 hp2
      exact hne (hp1.2.2.2.symm.trans hp2.2.2.2)
    have hsum_big : ∑ p ∈ big, |oddExt w p| ≤ 8 * C * ∑ r ∈ Finset.Icc (M + 1) R, (1 / (r : ℝ) ^ (s - 1)) := by
      rw [hbig_eq, Finset.sum_biUnion hdisj, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro r hr
      simp only [Finset.mem_Icc] at hr
      exact hshell_bound r (by omega)
    have hsum_r_le : ∑ r ∈ Finset.Icc (M + 1) R, (1 / (r : ℝ) ^ (s - 1)) ≤
        ∑' r : ℕ, (if M + 1 ≤ r then (1 : ℝ) / (r : ℝ) ^ (s - 1) else 0) := by
      have h1 : ∑ r ∈ Finset.Icc (M + 1) R, (1 / (r : ℝ) ^ (s - 1)) =
          ∑ r ∈ Finset.Icc (M + 1) R, (if M + 1 ≤ r then (1 : ℝ) / (r : ℝ) ^ (s - 1) else 0) := by
        apply Finset.sum_congr rfl; intro r hr; simp only [Finset.mem_Icc] at hr; simp [show M + 1 ≤ r by omega]
      rw [h1]
      exact h1d.1.sum_le_tsum (Finset.Icc (M + 1) R) (fun r _ => by split_ifs <;> positivity)
    calc ∑ p ∈ F, g p
        ≤ ∑ p ∈ big, |oddExt w p| := hF_le
      _ ≤ 8 * C * ∑ r ∈ Finset.Icc (M + 1) R, (1 / (r : ℝ) ^ (s - 1)) := hsum_big
      _ ≤ 8 * C * (∑' r : ℕ, if M + 1 ≤ r then (1 : ℝ) / (r : ℝ) ^ (s - 1) else 0) := by
          gcongr
      _ ≤ 8 * C * (1 / ((((s - 1) - 1 : ℕ) : ℝ) * (M : ℝ) ^ ((s - 1) - 1))) := by
          gcongr; exact h1d.2
      _ = 8 * C / (((s - 2 : ℕ) : ℝ) * (M : ℝ) ^ (s - 2)) := by
          have hs2 : (s - 1) - 1 = s - 2 := by omega
          rw [hs2]; ring
  have hg_sum : Summable g := summable_of_sum_le hg_nonneg hB_bound
  have htsum_le : ∑' p : ℤ × ℤ, g p ≤ 8 * C / (((s - 2 : ℕ) : ℝ) * (M : ℝ) ^ (s - 2)) :=
    hg_sum.tsum_le_of_sum_le hB_bound
  have hfull_sum : Summable (fun p : ℤ × ℤ => |oddExt w p|) := by
    apply (hg_sum.add (summable_of_ne_finset_zero (s := nsFinBox M)
      (f := fun p => if infNormZ p ≤ M then |oddExt w p| else 0) (fun p hp => by
        rw [mem_nsFinBox_iff] at hp; simp [hp]))).congr
    intro p
    dsimp [g]
    by_cases h : M < infNormZ p
    · have h' : ¬(infNormZ p ≤ M) := by omega
      simp [h, h']
    · have h' : infNormZ p ≤ M := by omega
      simp [h, h']
  exact ⟨hfull_sum, htsum_le⟩


/-! ### Section 3: 2D convolution split, low-mode tail bound, and high-mode tail isolation -/

/-- Finite-block 2D vorticity nonlinearity on modes `nsFinBox M`. -/
def nsFinNonlin (M : ℕ) (w : ℕ × ℕ → ℝ) (k : ℕ × ℕ) : ℝ :=
  (1 / 4 : ℝ) * ∑ p ∈ nsFinBox M,
    if infNormZ ((k.1 : ℤ) - p.1, (k.2 : ℤ) - p.2) ≤ M then nsTerm w k p else 0

/-- Helper: full ℓ¹ norm of `oddExt w` on `ℤ²`. -/
lemma tsum_abs_oddExt_le {M s : ℕ} {C : ℝ} {w : ℕ × ℕ → ℝ}
    (hM : 1 ≤ M) (hs : 3 ≤ s) (hC : 0 ≤ C)
    (htail : ∀ k : ℕ × ℕ, M < infNormN k → |w k| ≤ C / (infNormN k : ℝ) ^ s) :
    Summable (fun p : ℤ × ℤ => |oddExt w p|) ∧
    (∑' p : ℤ × ℤ, |oddExt w p|) ≤
      4 * (∑ j ∈ nsFinModes M, |w j|) + 8 * C / (((s - 2 : ℕ) : ℝ) * (M : ℝ) ^ (s - 2)) := by
  have h1 := summable_abs_oddExt_and_tail_le hM hs hC htail
  refine ⟨h1.1, ?_⟩
  let fLow : ℤ × ℤ → ℝ := fun p => if infNormZ p ≤ M then |oddExt w p| else 0
  let fHi : ℤ × ℤ → ℝ := fun p => if M < infNormZ p then |oddExt w p| else 0
  have hfLow_sum : Summable fLow := summable_of_ne_finset_zero (s := nsFinBox M) fun p hp => by
    rw [mem_nsFinBox_iff] at hp; simp [fLow, hp]
  have hfHi_sum : Summable fHi := by
    refine Summable.of_nonneg_of_le (fun p => by dsimp [fHi]; split_ifs <;> positivity)
      (fun p => by dsimp [fHi]; split_ifs <;> [exact le_rfl; exact abs_nonneg _]) h1.1
  have hsplit : (fun p => |oddExt w p|) = fun p => fLow p + fHi p := funext fun p => by
    dsimp [fLow, fHi]
    by_cases h : infNormZ p ≤ M
    · have h' : ¬(M < infNormZ p) := by omega
      simp [h, h']
    · have h' : M < infNormZ p := by omega
      simp [h, h']
  have hLow_eq : ∑' p : ℤ × ℤ, fLow p = 4 * ∑ j ∈ nsFinModes M, |w j| := by
    rw [tsum_eq_sum (s := nsFinBox M) (fun p hp => by rw [mem_nsFinBox_iff] at hp; simp [fLow, hp])]
    have : ∑ p ∈ nsFinBox M, fLow p =
        ∑ p ∈ nsFinBox M, (if p.1 = 0 ∨ p.2 = 0 then (0 : ℝ) else |w (p.1.natAbs, p.2.natAbs)|) := by
      apply Finset.sum_congr rfl; intro p hp
      rw [mem_nsFinBox_iff] at hp
      simp [fLow, hp, abs_oddExt]
    rw [this, sum_nsFinBox_eq_four_mul M (fun j => |w j|)]
  rw [hsplit, hfLow_sum.tsum_add hfHi_sum, hLow_eq]
  linarith [h1.2]

/-- Translation invariance of `∑' p, |oddExt w (k - p)|`. -/
lemma tsum_abs_oddExt_shift {w : ℕ × ℕ → ℝ} (hsum : Summable (fun p : ℤ × ℤ => |oddExt w p|))
    (k : ℕ × ℕ) :
    Summable (fun p : ℤ × ℤ => |oddExt w ((k.1 : ℤ) - p.1, (k.2 : ℤ) - p.2)|) ∧
    (∑' p : ℤ × ℤ, |oddExt w ((k.1 : ℤ) - p.1, (k.2 : ℤ) - p.2)|) = ∑' p : ℤ × ℤ, |oddExt w p| := by
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p => ((k.1 : ℤ) - p.1, (k.2 : ℤ) - p.2)
      invFun := fun q => ((k.1 : ℤ) - q.1, (k.2 : ℤ) - q.2)
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun ⟨a, b⟩ => by simp }
  exact ⟨hsum.comp_injective e.injective, e.tsum_eq (fun q => |oddExt w q|)⟩

/-- Low-mode convolution split and tail bound: for `k ∈ nsFinModes M`,
`|nsNonlin w k - nsFinNonlin M w k| ≤ ((k.1 + k.2) / 4) * (C / (M + 1)^s) * (L1 / (M + 1) + L1_low_m1)`. -/
theorem nsNonlin_tail_bound {M s : ℕ} {C : ℝ} {w : ℕ × ℕ → ℝ} {k : ℕ × ℕ}
    (hM : 1 ≤ M) (hs : 3 ≤ s) (hC : 0 ≤ C)
    (htail : ∀ j : ℕ × ℕ, M < infNormN j → |w j| ≤ C / (infNormN j : ℝ) ^ s)
    (hsum_term : Summable (nsTerm w k)) :
    |nsNonlin w k - nsFinNonlin M w k| ≤
      (((k.1 + k.2 : ℕ) : ℝ) / 4) * (C / ((M + 1 : ℕ) : ℝ) ^ s) *
        (((4 * (∑ j ∈ nsFinModes M, |w j|) + 8 * C / (((s - 2 : ℕ) : ℝ) * (M : ℝ) ^ (s - 2))) /
          ((M + 1 : ℕ) : ℝ)) +
         4 * (∑ j ∈ nsFinModes M, |w j| / (infNormN j : ℝ))) := by
  have hL1 := tsum_abs_oddExt_le hM hs hC htail
  have hshift := tsum_abs_oddExt_shift hL1.1 k
  set L1_low := 4 * (∑ j ∈ nsFinModes M, |w j|)
  set L1_tail := 8 * C / (((s - 2 : ℕ) : ℝ) * (M : ℝ) ^ (s - 2))
  set L1 := L1_low + L1_tail
  set L1_low_m1 := 4 * (∑ j ∈ nsFinModes M, |w j| / (infNormN j : ℝ))
  let isFin : ℤ × ℤ → Prop := fun p => infNormZ p ≤ M ∧ infNormZ ((k.1 : ℤ) - p.1, (k.2 : ℤ) - p.2) ≤ M
  let finPart : ℤ × ℤ → ℝ := fun p => if isFin p then nsTerm w k p else 0
  let tailPart : ℤ × ℤ → ℝ := fun p => if ¬isFin p then nsTerm w k p else 0
  have hfin_sum : Summable finPart := summable_of_ne_finset_zero (s := nsFinBox M) fun p hp => by
    rw [mem_nsFinBox_iff] at hp; simp [finPart, isFin, hp]
  have htail_eq : tailPart = fun p => nsTerm w k p - finPart p := funext fun p => by
    dsimp [finPart, tailPart]; split_ifs <;> ring
  have htail_sum : Summable tailPart := by rw [htail_eq]; exact hsum_term.sub hfin_sum
  have hfin_tsum : ∑' p, finPart p = ∑ p ∈ nsFinBox M,
      if infNormZ ((k.1 : ℤ) - p.1, (k.2 : ℤ) - p.2) ≤ M then nsTerm w k p else 0 := by
    rw [tsum_eq_sum (s := nsFinBox M) (fun p hp => by rw [mem_nsFinBox_iff] at hp; simp [finPart, isFin, hp])]
    apply Finset.sum_congr rfl; intro p hp
    rw [mem_nsFinBox_iff] at hp; simp [finPart, isFin, hp]
  have hdiff : nsNonlin w k - nsFinNonlin M w k = (1 / 4 : ℝ) * ∑' p, tailPart p := by
    unfold nsNonlin nsFinNonlin
    rw [← hfin_tsum, ← mul_sub, ← hsum_term.tsum_sub hfin_sum, ← htail_eq]
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 4)]
  -- Bound |tailPart p| ≤ u1 p + u2 p where u1 covers infNormZ p > M and u2 covers infNormZ p ≤ M ∧ infNormZ(k-p) > M
  have hM1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M + 1)
  have hM1s_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) ^ s := pow_pos hM1_pos s
  let u1 : ℤ × ℤ → ℝ := fun p =>
    (((k.1 + k.2 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) * (C / ((M + 1 : ℕ) : ℝ) ^ s) *
      |oddExt w ((k.1 : ℤ) - p.1, (k.2 : ℤ) - p.2)|
  let u2 : ℤ × ℤ → ℝ := fun p =>
    if infNormZ p ≤ M then
      if p.1 = 0 ∨ p.2 = 0 then 0
      else (((k.1 + k.2 : ℕ) : ℝ) / (infNormZ p : ℝ)) * |oddExt w p| * (C / ((M + 1 : ℕ) : ℝ) ^ s)
    else 0
  have hu1_sum : Summable u1 := hshift.1.mul_left _
  have hu2_sum : Summable u2 := summable_of_ne_finset_zero (s := nsFinBox M) fun p hp => by
    rw [mem_nsFinBox_iff] at hp; simp [u2, hp]
  have hdom : ∀ p : ℤ × ℤ, ‖tailPart p‖ ≤ u1 p + u2 p := by
    intro p
    rw [Real.norm_eq_abs]
    have hu1_nn : 0 ≤ u1 p := by dsimp [u1]; positivity
    have hu2_nn : 0 ≤ u2 p := by dsimp [u2]; split_ifs <;> positivity
    by_cases hnot : ¬isFin p
    · dsimp only [tailPart]; rw [if_pos hnot]; simp only [nsTerm, abs_mul]
      by_cases hpz : p.1 = 0 ∨ p.2 = 0
      · rcases hpz with h | h <;> simp [oddExt, sgnZ, h] <;> linarith
      · have hpnz : p.1 ≠ 0 ∨ p.2 ≠ 0 := by left; tauto
        have hcoeff := abs_nsCoeff_le_sum_div_inf k.1 k.2 p hpnz
        by_cases hplo : infNormZ p ≤ M
        · -- Case 2: infNormZ p ≤ M, so infNormZ (k - p) > M
          have hqhi : M < infNormZ ((k.1 : ℤ) - p.1, (k.2 : ℤ) - p.2) := by
            simp only [isFin, not_and_or, not_le] at hnot
            rcases hnot with h | h
            · omega
            · exact h
          have hwq : |oddExt w ((k.1 : ℤ) - p.1, (k.2 : ℤ) - p.2)| ≤ C / ((M + 1 : ℕ) : ℝ) ^ s := by
            rw [abs_oddExt]
            split_ifs
            · positivity
            · have h1 := htail (((k.1 : ℤ) - p.1).natAbs, ((k.2 : ℤ) - p.2).natAbs) hqhi
              have hle : ((M + 1 : ℕ) : ℝ) ^ s ≤ (infNormN (((k.1 : ℤ) - p.1).natAbs, ((k.2 : ℤ) - p.2).natAbs) : ℝ) ^ s := by
                gcongr; exact_mod_cast (by unfold infNormN; unfold infNormZ at hqhi; omega : M + 1 ≤ infNormN _)
              exact le_trans h1 (div_le_div_of_nonneg_left hC hM1s_pos hle)
          have hle2 : |nsCoeff k.1 k.2 p| * |oddExt w p| * |oddExt w ((k.1 : ℤ) - p.1, (k.2 : ℤ) - p.2)| ≤ u2 p := by
            simp only [u2, hplo, ↓reduceIte, hpz]
            gcongr
          exact le_trans hle2 (le_add_of_nonneg_left hu1_nn)
        · -- Case 1: infNormZ p > M
          have hphi : M < infNormZ p := by omega
          have hM1_le : ((M + 1 : ℕ) : ℝ) ≤ (infNormZ p : ℝ) := by exact_mod_cast (by omega : M + 1 ≤ infNormZ p)
          have hc1 : |nsCoeff k.1 k.2 p| ≤ ((k.1 + k.2 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) :=
            le_trans hcoeff (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hM1_pos hM1_le)
          have hwp : |oddExt w p| ≤ C / ((M + 1 : ℕ) : ℝ) ^ s := by
            rw [abs_oddExt]; simp only [hpz, ↓reduceIte]
            have h1 := htail (p.1.natAbs, p.2.natAbs) hphi
            have hle : ((M + 1 : ℕ) : ℝ) ^ s ≤ (infNormN (p.1.natAbs, p.2.natAbs) : ℝ) ^ s := by
              gcongr; exact_mod_cast (by unfold infNormN; unfold infNormZ at hphi; omega : M + 1 ≤ infNormN _)
            exact le_trans h1 (div_le_div_of_nonneg_left hC hM1s_pos hle)
          have hle1 : |nsCoeff k.1 k.2 p| * |oddExt w p| * |oddExt w ((k.1 : ℤ) - p.1, (k.2 : ℤ) - p.2)| ≤ u1 p := by
            dsimp [u1]; gcongr
          exact le_trans hle1 (le_add_of_nonneg_right hu2_nn)
    · simp only [tailPart, hnot, ↓reduceIte, abs_zero]; linarith
  have hnorm_sum : Summable (fun p => ‖tailPart p‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdom (hu1_sum.add hu2_sum)
  have hu1_tsum : ∑' p, u1 p ≤ (((k.1 + k.2 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) * (C / ((M + 1 : ℕ) : ℝ) ^ s) * L1 := by
    dsimp [u1]; rw [tsum_mul_left, hshift.2]; gcongr; exact hL1.2
  have hu2_tsum : ∑' p, u2 p = ((k.1 + k.2 : ℕ) : ℝ) * (C / ((M + 1 : ℕ) : ℝ) ^ s) * L1_low_m1 := by
    rw [tsum_eq_sum (s := nsFinBox M) (fun p hp => by rw [mem_nsFinBox_iff] at hp; simp [u2, hp])]
    have h1 : ∑ p ∈ nsFinBox M, u2 p =
        ((k.1 + k.2 : ℕ) : ℝ) * (C / ((M + 1 : ℕ) : ℝ) ^ s) *
          ∑ p ∈ nsFinBox M, (if p.1 = 0 ∨ p.2 = 0 then (0 : ℝ) else |w (p.1.natAbs, p.2.natAbs)| / (infNormN (p.1.natAbs, p.2.natAbs) : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro p hp
      rw [mem_nsFinBox_iff] at hp
      dsimp [u2]; simp only [hp, ↓reduceIte]
      by_cases hpz : p.1 = 0 ∨ p.2 = 0
      · simp [hpz]
      · simp only [hpz, ↓reduceIte, abs_oddExt]; unfold infNormZ infNormN; ring
    rw [h1, sum_nsFinBox_eq_four_mul M (fun j => |w j| / (infNormN j : ℝ))]
  have habs_le : |∑' p, tailPart p| ≤ ∑' p, u1 p + ∑' p, u2 p := by
    calc |∑' p, tailPart p| = ‖∑' p, tailPart p‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' p, ‖tailPart p‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' p, (u1 p + u2 p) := hnorm_sum.tsum_le_tsum hdom (hu1_sum.add hu2_sum)
      _ = ∑' p, u1 p + ∑' p, u2 p := hu1_sum.tsum_add hu2_sum
  calc (1 / 4 : ℝ) * |∑' p, tailPart p|
      ≤ (1 / 4 : ℝ) * (∑' p, u1 p + ∑' p, u2 p) := by gcongr
    _ ≤ (1 / 4 : ℝ) * ((((k.1 + k.2 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) * (C / ((M + 1 : ℕ) : ℝ) ^ s) * L1 +
          ((k.1 + k.2 : ℕ) : ℝ) * (C / ((M + 1 : ℕ) : ℝ) ^ s) * L1_low_m1) := by
        gcongr; exact le_of_eq hu2_tsum
    _ = (((k.1 + k.2 : ℕ) : ℝ) / 4) * (C / ((M + 1 : ℕ) : ℝ) ^ s) * (L1 / ((M + 1 : ℕ) : ℝ) + L1_low_m1) := by
        ring

/-- High-mode sharp 3-part Zgliczyński tail-isolation bound: for any high mode `k = (m, n)`
with `r = max(m, n) > M`, bounds `r^(s - 2) * |nsNonlin w k|` uniformly in `r ≥ M + 1`. -/
theorem nsNonlin_high_mode_bound {M s : ℕ} {C D_half : ℝ} {w : ℕ × ℕ → ℝ} {k : ℕ × ℕ}
    (hM : 1 ≤ M) (hs : 3 ≤ s) (hC : 0 ≤ C) (hC_le_D : C ≤ D_half)
    (hD_half : ∀ j ∈ nsFinModes M, (M + 2) / 2 ≤ infNormN j → (infNormN j : ℝ) ^ s * |w j| ≤ D_half)
    (htail : ∀ j : ℕ × ℕ, M < infNormN j → |w j| ≤ C / (infNormN j : ℝ) ^ s)
    (hk_hi : M < infNormN k) (_hsum_term : Summable (nsTerm w k)) :
    let Mhalf := (M + 2) / 2
    let L1_tail := 8 * C / (((s - 2 : ℕ) : ℝ) * (M : ℝ) ^ (s - 2))
    let L1 := 4 * (∑ j ∈ nsFinModes M, |w j|) + L1_tail
    let W_low := 4 * ∑ j ∈ (nsFinModes M).filter (fun j => infNormN j < Mhalf),
      (((j.1 + j.2 : ℕ) : ℝ) / ((j.1 ^ 2 + j.2 ^ 2 : ℕ) : ℝ)) *
        ((((M + 1 : ℕ) : ℝ) / ((M + 1 - infNormN j : ℕ) : ℝ)) ^ s) * |w j|
    let L1_m1_hi := 4 * ∑ j ∈ (nsFinModes M).filter (fun j => Mhalf ≤ infNormN j),
      (((j.1 + j.2 : ℕ) : ℝ) / ((j.1 ^ 2 + j.2 ^ 2 : ℕ) : ℝ)) * |w j| +
      2 * L1_tail / ((M + 1 : ℕ) : ℝ)
    (infNormN k : ℝ) ^ (s - 2) * |nsNonlin w k| ≤
      (1 / 4 : ℝ) * D_half * (W_low + ((2 ^ s : ℕ) : ℝ) * L1_m1_hi) / ((M + 1 : ℕ) : ℝ) +
        ((2 ^ s : ℕ) : ℝ) * D_half * L1 / (((M + 1 : ℕ) : ℝ) ^ 2) := by
  intro Mhalf L1_tail L1 W_low L1_m1_hi
  set r := infNormN k
  have hr_ge : M + 1 ≤ r := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hM1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M + 1)
  have hD_nn : 0 ≤ D_half := le_trans hC hC_le_D
  have hL1 := tsum_abs_oddExt_le hM hs hC htail
  have htailL1 := summable_abs_oddExt_and_tail_le hM hs hC htail
  have hshift := tsum_abs_oddExt_shift hL1.1 k
  -- Helper: any q ∈ ℤ² with Mhalf ≤ infNormZ q satisfies |oddExt w q| ≤ D_half / (infNormZ q)^s
  have hD_bound : ∀ q : ℤ × ℤ, Mhalf ≤ infNormZ q →
      |oddExt w q| ≤ D_half / (infNormZ q : ℝ) ^ s := by
    intro q hq
    rw [abs_oddExt]
    split_ifs with hqz
    · positivity
    · have hq1 : 1 ≤ q.1.natAbs := Int.natAbs_pos.2 (by tauto)
      have hq2 : 1 ≤ q.2.natAbs := Int.natAbs_pos.2 (by tauto)
      have hqr_pos : (0 : ℝ) < (infNormZ q : ℝ) ^ s := by
        have : (0 : ℝ) < (infNormZ q : ℝ) := by exact_mod_cast (by unfold infNormZ; omega : 0 < infNormZ q)
        positivity
      by_cases hqM : infNormZ q ≤ M
      · have hj_mem : (q.1.natAbs, q.2.natAbs) ∈ nsFinModes M := by
          simp only [nsFinModes, Finset.mem_product, Finset.mem_Icc]
          unfold infNormZ at hqM; omega
        have h1 := hD_half (q.1.natAbs, q.2.natAbs) hj_mem hq
        rw [le_div_iff₀ hqr_pos, mul_comm]; exact h1
      · have hqhi : M < infNormN (q.1.natAbs, q.2.natAbs) := by unfold infNormN; unfold infNormZ at hqM; omega
        exact le_trans (htail (q.1.natAbs, q.2.natAbs) hqhi) (div_le_div_of_nonneg_right hC_le_D hqr_pos.le)
  -- Three dominating functions for |nsTerm w k p|:
  -- uA: infNormZ p < Mhalf
  -- uB: Mhalf ≤ infNormZ p ≤ r / 2
  -- uC: r / 2 < infNormZ p
  let uA : ℤ × ℤ → ℝ := fun p =>
    if infNormZ p < Mhalf then
      if p.1 = 0 ∨ p.2 = 0 then 0
      else (((p.1.natAbs + p.2.natAbs : ℕ) : ℝ) / ((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℝ)) *
        (r : ℝ) * |oddExt w p| *
        (D_half / (r : ℝ) ^ s * ((((M + 1 : ℕ) : ℝ) / ((M + 1 - infNormZ p : ℕ) : ℝ)) ^ s))
    else 0
  let uB : ℤ × ℤ → ℝ := fun p =>
    if Mhalf ≤ infNormZ p then
      if p.1 = 0 ∨ p.2 = 0 then 0
      else (if infNormZ p ≤ M then
              (((p.1.natAbs + p.2.natAbs : ℕ) : ℝ) / ((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℝ))
            else 2 / ((M + 1 : ℕ) : ℝ)) *
        (r : ℝ) * |oddExt w p| * (((2 ^ s : ℕ) : ℝ) * D_half / (r : ℝ) ^ s)
    else 0
  let uC : ℤ × ℤ → ℝ := fun p =>
    4 * (((2 ^ s : ℕ) : ℝ) * D_half / (r : ℝ) ^ s) * |oddExt w ((k.1 : ℤ) - p.1, (k.2 : ℤ) - p.2)|
  have huA_sum : Summable uA := summable_of_ne_finset_zero (s := nsFinBox M) fun p hp => by
    rw [mem_nsFinBox_iff] at hp; have : ¬(infNormZ p < Mhalf) := by omega
    simp [uA, this]
  have huC_sum : Summable uC := hshift.1.mul_left _
  have huB_sum : Summable uB := by
    let cB : ℝ := (max 2 (2 / ((M + 1 : ℕ) : ℝ))) * (r : ℝ) * (((2 ^ s : ℕ) : ℝ) * D_half / (r : ℝ) ^ s)
    refine Summable.of_nonneg_of_le (fun p => by dsimp [uB]; split_ifs <;> positivity) (fun p => ?_) (hL1.1.mul_left cB)
    dsimp [uB]
    split_ifs with h1 h2 h3
    · have : 0 ≤ cB := by dsimp [cB]; positivity
      exact mul_nonneg this (abs_nonneg _)
    · have hpnz : p.1 ≠ 0 ∨ p.2 ≠ 0 := by left; tauto
      have hfac : (((p.1.natAbs + p.2.natAbs : ℕ) : ℝ) / ((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℝ)) ≤ 2 := by
        have h := l1_div_l2_le_two_div_inf p hpnz
        have hge1 : (1 : ℝ) ≤ (infNormZ p : ℝ) := by exact_mod_cast (by omega : 1 ≤ infNormZ p)
        exact le_trans h (by rw [div_le_iff₀ (by linarith)]; linarith)
      have hle_max : (((p.1.natAbs + p.2.natAbs : ℕ) : ℝ) / ((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℝ)) ≤
          max 2 (2 / ((M + 1 : ℕ) : ℝ)) := le_trans hfac (le_max_left _ _)
      dsimp [cB]
      calc (((p.1.natAbs + p.2.natAbs : ℕ) : ℝ) / ((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℝ)) *
            (r : ℝ) * |oddExt w p| * (((2 ^ s : ℕ) : ℝ) * D_half / (r : ℝ) ^ s)
          = (((p.1.natAbs + p.2.natAbs : ℕ) : ℝ) / ((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℝ)) *
            (r : ℝ) * (((2 ^ s : ℕ) : ℝ) * D_half / (r : ℝ) ^ s) * |oddExt w p| := by ring
        _ ≤ max 2 (2 / ((M + 1 : ℕ) : ℝ)) * (r : ℝ) * (((2 ^ s : ℕ) : ℝ) * D_half / (r : ℝ) ^ s) * |oddExt w p| := by
            gcongr
    · have hle_max : 2 / ((M + 1 : ℕ) : ℝ) ≤ max 2 (2 / ((M + 1 : ℕ) : ℝ)) := le_max_right _ _
      dsimp [cB]
      calc 2 / ((M + 1 : ℕ) : ℝ) * (r : ℝ) * |oddExt w p| * (((2 ^ s : ℕ) : ℝ) * D_half / (r : ℝ) ^ s)
          = 2 / ((M + 1 : ℕ) : ℝ) * (r : ℝ) * (((2 ^ s : ℕ) : ℝ) * D_half / (r : ℝ) ^ s) * |oddExt w p| := by ring
        _ ≤ max 2 (2 / ((M + 1 : ℕ) : ℝ)) * (r : ℝ) * (((2 ^ s : ℕ) : ℝ) * D_half / (r : ℝ) ^ s) * |oddExt w p| := by
            gcongr
    · have : 0 ≤ cB := by dsimp [cB]; positivity
      exact mul_nonneg this (abs_nonneg _)
  -- Pointwise domination ‖nsTerm w k p‖ ≤ uA p + uB p + uC p
  have hdom : ∀ p : ℤ × ℤ, ‖nsTerm w k p‖ ≤ uA p + uB p + uC p := by
    intro p
    rw [Real.norm_eq_abs]
    have huA_nn : 0 ≤ uA p := by dsimp [uA]; split_ifs <;> positivity
    have huB_nn : 0 ≤ uB p := by dsimp [uB]; split_ifs <;> positivity
    have huC_nn : 0 ≤ uC p := by dsimp [uC]; positivity
    by_cases hpz : p.1 = 0 ∨ p.2 = 0
    · rcases hpz with h | h <;> simp [nsTerm, oddExt, sgnZ, h] <;> linarith
    · have hpnz : p.1 ≠ 0 ∨ p.2 ≠ 0 := by left; tauto
      have hcoeff := abs_nsCoeff_le_l1_l2 k.1 k.2 p hpnz
      have htri_inf : r ≤ infNormZ p + infNormZ ((k.1 : ℤ) - p.1, (k.2 : ℤ) - p.2) := by
        show infNormN k ≤ infNormZ p + infNormZ ((k.1 : ℤ) - p.1, (k.2 : ℤ) - p.2)
        unfold infNormN infNormZ; omega
      by_cases hA : infNormZ p < Mhalf
      · -- Case A: infNormZ p < Mhalf
        have hq_ge : r - infNormZ p ≤ infNormZ ((k.1 : ℤ) - p.1, (k.2 : ℤ) - p.2) := by omega
        have hq_Mhalf : Mhalf ≤ infNormZ ((k.1 : ℤ) - p.1, (k.2 : ℤ) - p.2) := by omega
        have hwq := hD_bound ((k.1 : ℤ) - p.1, (k.2 : ℤ) - p.2) hq_Mhalf
        have hdiff_pos : (0 : ℝ) < ((r - infNormZ p : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - infNormZ p)
        have hMdiff_pos : (0 : ℝ) < ((M + 1 - infNormZ p : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M + 1 - infNormZ p)
        have hratio : (r : ℝ) / ((r - infNormZ p : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) / ((M + 1 - infNormZ p : ℕ) : ℝ) := by
          rw [div_le_div_iff₀ hdiff_pos hMdiff_pos]
          have h1 : (r : ℝ) * ((M + 1 - infNormZ p : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) * ((r - infNormZ p : ℕ) : ℝ) := by
            have hnat : r * (M + 1 - infNormZ p) ≤ (M + 1) * (r - infNormZ p) := by
              have hle1 : infNormZ p ≤ M + 1 := by omega
              have hle2 : infNormZ p ≤ r := by omega
              zify [hle1, hle2]; nlinarith
            exact_mod_cast hnat
          exact h1
        have hwq_le : |oddExt w ((k.1 : ℤ) - p.1, (k.2 : ℤ) - p.2)| ≤
            D_half / (r : ℝ) ^ s * ((((M + 1 : ℕ) : ℝ) / ((M + 1 - infNormZ p : ℕ) : ℝ)) ^ s) := by
          have h1 : D_half / (infNormZ ((k.1 : ℤ) - p.1, (k.2 : ℤ) - p.2) : ℝ) ^ s ≤
              D_half / ((r - infNormZ p : ℕ) : ℝ) ^ s :=
            div_le_div_of_nonneg_left hD_nn (pow_pos hdiff_pos s) (pow_le_pow_left₀ hdiff_pos.le (by exact_mod_cast hq_ge) s)
          have h2 : D_half / ((r - infNormZ p : ℕ) : ℝ) ^ s =
              D_half / (r : ℝ) ^ s * ((r : ℝ) / ((r - infNormZ p : ℕ) : ℝ)) ^ s := by
            rw [div_pow]; field_simp
          calc |oddExt w ((k.1 : ℤ) - p.1, (k.2 : ℤ) - p.2)|
              ≤ D_half / (infNormZ ((k.1 : ℤ) - p.1, (k.2 : ℤ) - p.2) : ℝ) ^ s := hwq
            _ ≤ D_half / ((r - infNormZ p : ℕ) : ℝ) ^ s := h1
            _ = D_half / (r : ℝ) ^ s * ((r : ℝ) / ((r - infNormZ p : ℕ) : ℝ)) ^ s := h2
            _ ≤ D_half / (r : ℝ) ^ s * ((((M + 1 : ℕ) : ℝ) / ((M + 1 - infNormZ p : ℕ) : ℝ)) ^ s) := by
                gcongr
        have hleA : |nsTerm w k p| ≤ uA p := by
          simp only [nsTerm, abs_mul, uA, hA, ↓reduceIte, hpz]
          have hcoeff' : |nsCoeff k.1 k.2 p| ≤
              (((p.1.natAbs + p.2.natAbs : ℕ) : ℝ) / ((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℝ)) * (r : ℝ) := hcoeff
          gcongr
        linarith
      · by_cases hB : infNormZ p ≤ r / 2
        · -- Case B: Mhalf ≤ infNormZ p ≤ r / 2
          have hMhalf_le : Mhalf ≤ infNormZ p := by omega
          have hq_ge : r ≤ 2 * infNormZ ((k.1 : ℤ) - p.1, (k.2 : ℤ) - p.2) := by omega
          have hq_Mhalf : Mhalf ≤ infNormZ ((k.1 : ℤ) - p.1, (k.2 : ℤ) - p.2) := by omega
          have hwq := hD_bound ((k.1 : ℤ) - p.1, (k.2 : ℤ) - p.2) hq_Mhalf
          have hq_pos : (0 : ℝ) < (infNormZ ((k.1 : ℤ) - p.1, (k.2 : ℤ) - p.2) : ℝ) := by
            exact_mod_cast (by omega : 0 < infNormZ ((k.1 : ℤ) - p.1, (k.2 : ℤ) - p.2))
          have hwq_le : |oddExt w ((k.1 : ℤ) - p.1, (k.2 : ℤ) - p.2)| ≤ ((2 ^ s : ℕ) : ℝ) * D_half / (r : ℝ) ^ s := by
            have h1 : (r : ℝ) ^ s ≤ ((2 ^ s : ℕ) : ℝ) * (infNormZ ((k.1 : ℤ) - p.1, (k.2 : ℤ) - p.2) : ℝ) ^ s := by
              have : (r : ℝ) ≤ 2 * (infNormZ ((k.1 : ℤ) - p.1, (k.2 : ℤ) - p.2) : ℝ) := by exact_mod_cast hq_ge
              calc (r : ℝ) ^ s ≤ (2 * (infNormZ ((k.1 : ℤ) - p.1, (k.2 : ℤ) - p.2) : ℝ)) ^ s := by gcongr
                _ = ((2 ^ s : ℕ) : ℝ) * (infNormZ ((k.1 : ℤ) - p.1, (k.2 : ℤ) - p.2) : ℝ) ^ s := by push_cast; ring
            calc |oddExt w ((k.1 : ℤ) - p.1, (k.2 : ℤ) - p.2)|
                ≤ D_half / (infNormZ ((k.1 : ℤ) - p.1, (k.2 : ℤ) - p.2) : ℝ) ^ s := hwq
              _ ≤ ((2 ^ s : ℕ) : ℝ) * D_half / (r : ℝ) ^ s := by
                  rw [div_le_div_iff₀ (pow_pos hq_pos s) (pow_pos hr_pos s)]
                  nlinarith [hD_nn]
          have hleB : |nsTerm w k p| ≤ uB p := by
            simp only [nsTerm, abs_mul, uB, hMhalf_le, ↓reduceIte, hpz]
            by_cases hpM : infNormZ p ≤ M
            · simp only [hpM, ↓reduceIte]
              have hcoeff' : |nsCoeff k.1 k.2 p| ≤
                  (((p.1.natAbs + p.2.natAbs : ℕ) : ℝ) / ((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℝ)) * (r : ℝ) := hcoeff
              gcongr
            · simp only [hpM, ↓reduceIte]
              have hfac : (((p.1.natAbs + p.2.natAbs : ℕ) : ℝ) / ((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℝ)) ≤
                  2 / ((M + 1 : ℕ) : ℝ) :=
                le_trans (l1_div_l2_le_two_div_inf p hpnz)
                  (div_le_div_of_nonneg_left (by norm_num) hM1_pos (by exact_mod_cast (by omega : M + 1 ≤ infNormZ p)))
              have hc' : |nsCoeff k.1 k.2 p| ≤ 2 / ((M + 1 : ℕ) : ℝ) * (r : ℝ) :=
                le_trans hcoeff (mul_le_mul_of_nonneg_right hfac hr_pos.le)
              gcongr
          linarith
        · -- Case C: r / 2 < infNormZ p
          have hp_gt : r < 2 * infNormZ p := by omega
          have hp_Mhalf : Mhalf ≤ infNormZ p := by omega
          have hwp := hD_bound p hp_Mhalf
          have hp_pos : (0 : ℝ) < (infNormZ p : ℝ) := by exact_mod_cast (by omega : 0 < infNormZ p)
          have hc4 : |nsCoeff k.1 k.2 p| ≤ 4 := by
            calc |nsCoeff k.1 k.2 p|
                ≤ (((p.1.natAbs + p.2.natAbs : ℕ) : ℝ) / ((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℝ)) * (r : ℝ) := hcoeff
              _ ≤ (2 / (infNormZ p : ℝ)) * (r : ℝ) := mul_le_mul_of_nonneg_right (l1_div_l2_le_two_div_inf p hpnz) hr_pos.le
              _ ≤ 4 := by
                  rw [div_mul_eq_mul_div, div_le_iff₀ hp_pos]
                  have : (r : ℝ) ≤ 2 * (infNormZ p : ℝ) := by exact_mod_cast hp_gt.le
                  linarith
          have hwp_le : |oddExt w p| ≤ ((2 ^ s : ℕ) : ℝ) * D_half / (r : ℝ) ^ s := by
            have h1 : (r : ℝ) ^ s ≤ ((2 ^ s : ℕ) : ℝ) * (infNormZ p : ℝ) ^ s := by
              have : (r : ℝ) ≤ 2 * (infNormZ p : ℝ) := by exact_mod_cast hp_gt.le
              calc (r : ℝ) ^ s ≤ (2 * (infNormZ p : ℝ)) ^ s := by gcongr
                _ = ((2 ^ s : ℕ) : ℝ) * (infNormZ p : ℝ) ^ s := by push_cast; ring
            calc |oddExt w p| ≤ D_half / (infNormZ p : ℝ) ^ s := hwp
              _ ≤ ((2 ^ s : ℕ) : ℝ) * D_half / (r : ℝ) ^ s := by
                  rw [div_le_div_iff₀ (pow_pos hp_pos s) (pow_pos hr_pos s)]
                  nlinarith [hD_nn]
          have hleC : |nsTerm w k p| ≤ uC p := by
            simp only [nsTerm, abs_mul, uC]; gcongr
          linarith
  -- Sum uA, uB, uC
  have huA_tsum : ∑' p, uA p = (D_half / (r : ℝ) ^ (s - 1)) * W_low := by
    rw [tsum_eq_sum (s := nsFinBox M) (fun p hp => by
      rw [mem_nsFinBox_iff] at hp; have : ¬(infNormZ p < Mhalf) := by unfold Mhalf; omega
      simp [uA, this])]
    have hpow : (r : ℝ) ^ s = (r : ℝ) * (r : ℝ) ^ (s - 1) := by
      conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
    have h1 : ∑ p ∈ nsFinBox M, uA p = (D_half / (r : ℝ) ^ (s - 1)) *
        ∑ p ∈ nsFinBox M, (if p.1 = 0 ∨ p.2 = 0 then (0 : ℝ) else
          if infNormN (p.1.natAbs, p.2.natAbs) < Mhalf then
            (((p.1.natAbs + p.2.natAbs : ℕ) : ℝ) / ((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℝ)) *
              ((((M + 1 : ℕ) : ℝ) / ((M + 1 - infNormN (p.1.natAbs, p.2.natAbs) : ℕ) : ℝ)) ^ s) *
              |w (p.1.natAbs, p.2.natAbs)|
          else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro p _
      dsimp [uA]
      by_cases hlt : infNormZ p < Mhalf
      · by_cases hpz : p.1 = 0 ∨ p.2 = 0
        · simp [hlt, hpz]
        · have hlt' : infNormN (p.1.natAbs, p.2.natAbs) < Mhalf := hlt
          simp only [hlt, hlt', hpz, ↓reduceIte, abs_oddExt]
          show _ = _
          have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
          unfold infNormZ infNormN at *; rw [hpow]; field_simp
      · have hlt' : ¬(infNormN (p.1.natAbs, p.2.natAbs) < Mhalf) := hlt
        by_cases hpz : p.1 = 0 ∨ p.2 = 0 <;> simp [hlt, hlt', hpz]
    rw [h1, sum_nsFinBox_eq_four_mul M (fun j => if infNormN j < Mhalf then (((j.1 + j.2 : ℕ) : ℝ) / ((j.1 ^ 2 + j.2 ^ 2 : ℕ) : ℝ)) * ((((M + 1 : ℕ) : ℝ) / ((M + 1 - infNormN j : ℕ) : ℝ)) ^ s) * |w j| else 0), ← Finset.sum_filter]
  have huB_tsum : ∑' p, uB p ≤ (((2 ^ s : ℕ) : ℝ) * D_half / (r : ℝ) ^ (s - 1)) * L1_m1_hi := by
    let uB1 : ℤ × ℤ → ℝ := fun p => if infNormZ p ≤ M then uB p else 0
    let uB2 : ℤ × ℤ → ℝ := fun p => if M < infNormZ p then uB p else 0
    have huB1_sum : Summable uB1 := summable_of_ne_finset_zero (s := nsFinBox M) fun p hp => by
      rw [mem_nsFinBox_iff] at hp; simp [uB1, hp]
    have huB2_sum : Summable uB2 := Summable.of_nonneg_of_le
      (fun p => by dsimp [uB2, uB]; split_ifs <;> positivity)
      (fun p => by dsimp [uB2]; split_ifs; exact le_rfl; dsimp [uB]; split_ifs <;> positivity) huB_sum
    have hsplit : uB = fun p => uB1 p + uB2 p := funext fun p => by
      dsimp [uB1, uB2]; by_cases h : infNormZ p ≤ M
      · simp [h, show ¬(M < infNormZ p) by omega]
      · simp [h, show M < infNormZ p by omega]
    have hpow : (r : ℝ) ^ s = (r : ℝ) * (r : ℝ) ^ (s - 1) := by
      conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
    have huB1_eq : ∑' p, uB1 p = (((2 ^ s : ℕ) : ℝ) * D_half / (r : ℝ) ^ (s - 1)) *
        (4 * ∑ j ∈ (nsFinModes M).filter (fun j => Mhalf ≤ infNormN j),
          (((j.1 + j.2 : ℕ) : ℝ) / ((j.1 ^ 2 + j.2 ^ 2 : ℕ) : ℝ)) * |w j|) := by
      rw [tsum_eq_sum (s := nsFinBox M) (fun p hp => by rw [mem_nsFinBox_iff] at hp; simp [uB1, hp])]
      have h1 : ∑ p ∈ nsFinBox M, uB1 p = (((2 ^ s : ℕ) : ℝ) * D_half / (r : ℝ) ^ (s - 1)) *
          ∑ p ∈ nsFinBox M, (if p.1 = 0 ∨ p.2 = 0 then (0 : ℝ) else
            if Mhalf ≤ infNormN (p.1.natAbs, p.2.natAbs) then
              (((p.1.natAbs + p.2.natAbs : ℕ) : ℝ) / ((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℝ)) *
                |w (p.1.natAbs, p.2.natAbs)|
            else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro p hp
        rw [mem_nsFinBox_iff] at hp
        dsimp [uB1, uB]; simp only [hp, ↓reduceIte]
        by_cases hge : Mhalf ≤ infNormZ p
        · by_cases hpz : p.1 = 0 ∨ p.2 = 0
          · simp [hge, hpz]
          · have hge' : Mhalf ≤ infNormN (p.1.natAbs, p.2.natAbs) := hge
            simp only [hge, hge', hpz, ↓reduceIte, abs_oddExt]
            have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
            rw [hpow]; field_simp
        · have hge' : ¬(Mhalf ≤ infNormN (p.1.natAbs, p.2.natAbs)) := hge
          by_cases hpz : p.1 = 0 ∨ p.2 = 0 <;> simp [hge, hge', hpz]
      rw [h1, sum_nsFinBox_eq_four_mul M (fun j => if Mhalf ≤ infNormN j then (((j.1 + j.2 : ℕ) : ℝ) / ((j.1 ^ 2 + j.2 ^ 2 : ℕ) : ℝ)) * |w j| else 0), ← Finset.sum_filter]
    have huB2_le : ∑' p, uB2 p ≤ (((2 ^ s : ℕ) : ℝ) * D_half / (r : ℝ) ^ (s - 1)) * (2 * L1_tail / ((M + 1 : ℕ) : ℝ)) := by
      have hconst_eq : ∀ p, uB2 p = (((2 ^ s : ℕ) : ℝ) * D_half / (r : ℝ) ^ (s - 1)) * (2 / ((M + 1 : ℕ) : ℝ)) *
          (if M < infNormZ p then |oddExt w p| else 0) := by
        intro p
        dsimp [uB2, uB]
        by_cases hhi : M < infNormZ p
        · have hge : Mhalf ≤ infNormZ p := by omega
          have hnotM : ¬(infNormZ p ≤ M) := by omega
          simp only [hhi, hge, hnotM, ↓reduceIte]
          by_cases hpz : p.1 = 0 ∨ p.2 = 0
          · simp [hpz, abs_oddExt]
          · simp only [hpz, ↓reduceIte]
            have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
            rw [hpow]; field_simp
        · simp [hhi]
      have h2 : ∑' p, uB2 p = (((2 ^ s : ℕ) : ℝ) * D_half / (r : ℝ) ^ (s - 1)) * (2 / ((M + 1 : ℕ) : ℝ)) *
          ∑' p, (if M < infNormZ p then |oddExt w p| else 0) := by
        rw [show uB2 = _ from funext hconst_eq, tsum_mul_left]
      rw [h2]
      calc (((2 ^ s : ℕ) : ℝ) * D_half / (r : ℝ) ^ (s - 1)) * (2 / ((M + 1 : ℕ) : ℝ)) *
            ∑' p, (if M < infNormZ p then |oddExt w p| else 0)
          ≤ (((2 ^ s : ℕ) : ℝ) * D_half / (r : ℝ) ^ (s - 1)) * (2 / ((M + 1 : ℕ) : ℝ)) * L1_tail := by
            gcongr; exact htailL1.2
        _ = (((2 ^ s : ℕ) : ℝ) * D_half / (r : ℝ) ^ (s - 1)) * (2 * L1_tail / ((M + 1 : ℕ) : ℝ)) := by ring
    rw [hsplit, huB1_sum.tsum_add huB2_sum, huB1_eq]
    calc _ ≤ _ + (((2 ^ s : ℕ) : ℝ) * D_half / (r : ℝ) ^ (s - 1)) * (2 * L1_tail / ((M + 1 : ℕ) : ℝ)) := by gcongr
      _ = (((2 ^ s : ℕ) : ℝ) * D_half / (r : ℝ) ^ (s - 1)) * L1_m1_hi := by dsimp [L1_m1_hi]; ring
  have huC_tsum : ∑' p, uC p ≤ 4 * (((2 ^ s : ℕ) : ℝ) * D_half / (r : ℝ) ^ s) * L1 := by
    dsimp [uC]; rw [tsum_mul_left, hshift.2]; gcongr; exact hL1.2
  have hnorm_sum : Summable (fun p => ‖nsTerm w k p‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdom ((huA_sum.add huB_sum).add huC_sum)
  have htsum_le : |∑' p, nsTerm w k p| ≤ ∑' p, uA p + ∑' p, uB p + ∑' p, uC p := by
    calc |∑' p, nsTerm w k p| = ‖∑' p, nsTerm w k p‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' p, ‖nsTerm w k p‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' p, (uA p + uB p + uC p) := hnorm_sum.tsum_le_tsum hdom ((huA_sum.add huB_sum).add huC_sum)
      _ = ∑' p, uA p + ∑' p, uB p + ∑' p, uC p := by
          rw [(huA_sum.add huB_sum).tsum_add huC_sum, huA_sum.tsum_add huB_sum]
  have hnonlin_le : |nsNonlin w k| ≤
      (1 / 4 : ℝ) * ((D_half / (r : ℝ) ^ (s - 1)) * (W_low + ((2 ^ s : ℕ) : ℝ) * L1_m1_hi) +
        4 * (((2 ^ s : ℕ) : ℝ) * D_half / (r : ℝ) ^ s) * L1) := by
    unfold nsNonlin
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 4)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc |∑' p, nsTerm w k p| ≤ ∑' p, uA p + ∑' p, uB p + ∑' p, uC p := htsum_le
      _ ≤ (D_half / (r : ℝ) ^ (s - 1)) * W_low +
          (((2 ^ s : ℕ) : ℝ) * D_half / (r : ℝ) ^ (s - 1)) * L1_m1_hi +
          4 * (((2 ^ s : ℕ) : ℝ) * D_half / (r : ℝ) ^ s) * L1 := by linarith [huA_tsum, huB_tsum, huC_tsum]
      _ = (D_half / (r : ℝ) ^ (s - 1)) * (W_low + ((2 ^ s : ℕ) : ℝ) * L1_m1_hi) +
          4 * (((2 ^ s : ℕ) : ℝ) * D_half / (r : ℝ) ^ s) * L1 := by ring
  -- Multiply by r^(s - 2) and use M + 1 ≤ r
  have hpow1 : (r : ℝ) ^ (s - 1) = (r : ℝ) ^ (s - 2) * (r : ℝ) := by
    conv_lhs => rw [show s - 1 = (s - 2) + 1 by omega, pow_succ]
  have hpow2 : (r : ℝ) ^ s = (r : ℝ) ^ (s - 2) * (r : ℝ) ^ 2 := by
    rw [← pow_add, show (s - 2) + 2 = s by omega]
  have hM1_le_r : ((M + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge
  have hW_nn : 0 ≤ W_low := by dsimp [W_low]; positivity
  have hL1m1_nn : 0 ≤ L1_m1_hi := by dsimp [L1_m1_hi]; positivity
  have hL1_nn : 0 ≤ L1 := by dsimp [L1]; positivity
  calc (r : ℝ) ^ (s - 2) * |nsNonlin w k|
      ≤ (r : ℝ) ^ (s - 2) * ((1 / 4 : ℝ) * ((D_half / (r : ℝ) ^ (s - 1)) * (W_low + ((2 ^ s : ℕ) : ℝ) * L1_m1_hi) +
          4 * (((2 ^ s : ℕ) : ℝ) * D_half / (r : ℝ) ^ s) * L1)) := by gcongr
    _ = (1 / 4 : ℝ) * D_half * (W_low + ((2 ^ s : ℕ) : ℝ) * L1_m1_hi) / (r : ℝ) +
        ((2 ^ s : ℕ) : ℝ) * D_half * L1 / ((r : ℝ) ^ 2) := by
        have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
        rw [hpow1, hpow2]; field_simp
    _ ≤ (1 / 4 : ℝ) * D_half * (W_low + ((2 ^ s : ℕ) : ℝ) * L1_m1_hi) / ((M + 1 : ℕ) : ℝ) +
        ((2 ^ s : ℕ) : ℝ) * D_half * L1 / (((M + 1 : ℕ) : ℝ) ^ 2) := by
        gcongr

end RealFP.PDE
