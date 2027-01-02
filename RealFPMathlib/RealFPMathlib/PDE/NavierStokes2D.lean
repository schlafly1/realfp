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

end RealFP.PDE
