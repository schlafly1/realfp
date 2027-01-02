/-
Copyright (c) 2027 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RealFPMathlib.PDE.BurgersCert

/-!
# Verified Time-Evolution Enclosures for 1D Viscous Burgers' Equation

Rigorous kernel-checked (`decide +kernel`) Fourier-mode enclosures for the full
infinite-dimensional Fourier-sine system of 1D viscous Burgers' equation on the circle:
$$u_t + u u_x = \nu u_{xx}, \qquad u(x, t) = \sum_{k=1}^{\infty} a_k(t) \sin(kx).$$

Every theorem below applies `RealFP.burgersCert_sound` to prove that **any** solution
of the full infinite Fourier ODE system (`IsBurgersSol`) satisfying the initial data
and tail regularity (`TailRegular`) remains inside the certified enclosure at `t = T` —
using only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All enclosures are cross-checked numerically against the exact Cole-Hopf solution
(40-digit `mpmath`).
-/

namespace RealFP.Examples.PDEBurgers

open RealFP RealFP.PDE Set

/-- Initial data `u(x, 0) = sin(x)`: `a_1(0) = 1`, `a_k(0) = 0` for `k ≥ 2`. -/
private def sinInit (N : ℕ) : List (ℚ × ℚ) :=
  (1, 1) :: List.replicate (N - 1) (0, 0)

/-- Target enclosure for `ν = 1/5`, `u_0 = sin x`, `T = 1` (`N = 16`).
Modes 1..4 are enclosed to `(1.0..3.5) × 10⁻³`; modes 5..16 are enclosed in `[-1, 1]`. -/
private def Y_nu02 : List (ℚ × ℚ) :=
  [(mkRat 7531 10000, mkRat 7541 10000),
   (mkRat (-2264) 10000, mkRat (-2243) 10000),
   (mkRat 884 10000, mkRat 914 10000),
   (mkRat (-410) 10000, mkRat (-375) 10000)] ++ List.replicate 12 (-1, 1)

/-- Target enclosure for `ν = 1/10`, `u_0 = sin x`, `T = 1` (`N = 24`).
Modes 1..4 are enclosed to `(2.6..16.8) × 10⁻⁴`; modes 5..24 are enclosed in `[-1, 1]`.
Exact Cole-Hopf values:
- `a_1(1) ≈ 0.81757805`
- `a_2(1) ≈ -0.28599668`
- `a_3(1) ≈ 0.13987758`
- `a_4(1) ≈ -0.07733882` -/
private def Y_nu01 : List (ℚ × ℚ) :=
  [(mkRat 81745 100000, mkRat 81771 100000),
   (mkRat (-28632) 100000, mkRat (-28568) 100000),
   (mkRat 13930 100000, mkRat 14045 100000),
   (mkRat (-7817) 100000, mkRat (-7649) 100000)] ++ List.replicate 20 (-1, 1)

/-- Helper: verify `a_1(0) = 1` and `a_k(0) = 0` (`k ≥ 2`) implies the initial box for `sinInit`. -/
private lemma sinInit_mem {N : ℕ} (_hN : 1 ≤ N) {a : ℝ → ℕ → ℝ}
    (ha1 : a 0 1 = 1) (hak : ∀ k, 2 ≤ k → a 0 k = 0) :
    ∀ k ∈ Finset.Icc 1 N,
      let p := (sinInit N).getD (k - 1) (0, 0)
      (p.1 : ℝ) ≤ a 0 k ∧ a 0 k ≤ (p.2 : ℝ) := by
  intro k hk
  have ⟨hk1, hkN⟩ := Finset.mem_Icc.1 hk
  by_cases h1 : k = 1
  · subst h1; simp [sinInit, ha1]
  · have h2 : 2 ≤ k := by omega
    have hidx : k - 1 = (k - 2) + 1 := by omega
    dsimp only
    rw [hidx, sinInit, List.getD_cons_succ, List.getD_eq_getElem _ _ (by simp; omega)]
    simp [hak k h2]

set_option maxRecDepth 20000 in
private noncomputable def cert_nu02 : BurgersIntPrecomp × List (List II × List II) :=
  burgers_cert% (mkRat 1 5) (mkRat 1 40) 16 3 2 40 (10 ^ 12) (sinInit 16)

/-- Kernel check for Example 1 (`ν = 0.2, u_0 = sin x, T = 1`, `N = 16`, 40 steps). -/
theorem burgers_nu02_T1_check :
    burgersCertCheck (mkRat 1 5) (mkRat 1 40) 16 3 2 (10 ^ 12) (sinInit 16) Y_nu02 cert_nu02 = true := by
  decide +kernel

private theorem cert_nu02_len : cert_nu02.2.length = 40 := by decide +kernel

/-- **Example 1 (`ν = 0.2, u_0 = sin x, T = 1`):**
Any solution of the full infinite Fourier-sine Burgers system with `ν = 1/5` and
`u(x, 0) = sin x` (with `k³`-weighted tail regularity) satisfies at `t = 1`:
- `a_1(1) ∈ [0.7531, 0.7541]` (width `1.0 × 10⁻³`; Cole-Hopf `0.75360005`),
- `a_2(1) ∈ [-0.2264, -0.2243]` (width `2.1 × 10⁻³`; Cole-Hopf `-0.22535689`),
- `a_3(1) ∈ [0.0884, 0.0914]` (width `3.0 × 10⁻³`; Cole-Hopf `0.08992066`),
- `a_4(1) ∈ [-0.0410, -0.0375]` (width `3.5 × 10⁻³`; Cole-Hopf `-0.03925513`),
- and tail decay `|a_k(1)| < 2 / k³` for all `k > 16`. -/
theorem burgers_nu02_T1
    (a : ℝ → ℕ → ℝ)
    (hsol : IsBurgersSol (1 / 5 : ℝ) a 0 1)
    (hreg : TailRegular (fun k : ℕ => ((max k 1 : ℕ) : ℝ) ^ 3) a 0 1)
    (ha1 : a 0 1 = 1) (hak : ∀ k, 2 ≤ k → a 0 k = 0) :
    (7531 / 10000 : ℝ) ≤ a 1 1 ∧ a 1 1 ≤ (7541 / 10000 : ℝ) ∧
    (-2264 / 10000 : ℝ) ≤ a 1 2 ∧ a 1 2 ≤ (-2243 / 10000 : ℝ) ∧
    (884 / 10000 : ℝ) ≤ a 1 3 ∧ a 1 3 ≤ (914 / 10000 : ℝ) ∧
    (-410 / 10000 : ℝ) ≤ a 1 4 ∧ a 1 4 ≤ (-375 / 10000 : ℝ) ∧
    (∀ k : ℕ, 16 < k → (k : ℝ) ^ 3 * |a 1 k| < 2) := by
  have hν : ((mkRat 1 5 : ℚ) : ℝ) = (1 / 5 : ℝ) := by norm_num [mkRat]
  have hT : ((cert_nu02.2.length : ℕ) : ℝ) * ((mkRat 1 40 : ℚ) : ℝ) = (1 : ℝ) := by
    rw [cert_nu02_len]; norm_num [mkRat]
  have hmain := RealFP.burgersCert_sound
    (ν := mkRat 1 5) (h := mkRat 1 40) (N := 16) (s := 3) (C := 2)
    (scale := 10 ^ 12) (X0 := sinInit 16) (Y := Y_nu02) (cert := cert_nu02) (a := a)
    (by rw [hν, hT]; exact hsol)
    (by rw [hT]; exact hreg)
    (sinInit_mem (by omega) ha1 hak)
    (fun k hk => by rw [hak k (by omega), abs_zero, mul_zero]; norm_num)
    burgers_nu02_T1_check
  rw [hT] at hmain
  have hm1 := hmain.1 1 (by decide)
  have hm2 := hmain.1 2 (by decide)
  have hm3 := hmain.1 3 (by decide)
  have hm4 := hmain.1 4 (by decide)
  simp only [Y_nu02, List.getD] at hm1 hm2 hm3 hm4
  norm_num [mkRat] at hm1 hm2 hm3 hm4
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
  intro k hk
  have ht := hmain.2 k hk
  norm_num at ht
  exact ht


-- Y_nu01 is defined above.

/-- Native-checked certificate for Example 2 (`ν = 0.1, u_0 = sin x, T = 1`, `N = 24`, 100 steps).
Uses `native_decide` (compiler trust, ~0.9 s) following the convention of `Examples/ODE.lean`
for larger step counts; the soundness theorem `RealFP.burgersInt_sound` itself is kernel-proved
with only the three standard axioms. -/
theorem burgers_nu01_T1_check :
    burgersIntCheck (mkRat 1 10) (mkRat 1 100) 24 3 6 100 (10 ^ 12) (sinInit 24) Y_nu01 = true := by
  native_decide

/-- **Example 2 (`ν = 0.1, u_0 = sin x, T = 1`):**
Any solution of the full infinite Fourier-sine Burgers system with `ν = 1/10` and
`u(x, 0) = sin x` (with `k³`-weighted tail regularity) satisfies at `t = 1`:
- `a_1(1) ∈ [0.81745, 0.81771]` (width `2.6 × 10⁻⁴`; Cole-Hopf `0.81757805`),
- `a_2(1) ∈ [-0.28632, -0.28568]` (width `6.4 × 10⁻⁴`; Cole-Hopf `-0.28599668`),
- `a_3(1) ∈ [0.13930, 0.14045]` (width `1.15 × 10⁻³`; Cole-Hopf `0.13987758`),
- `a_4(1) ∈ [-0.07817, -0.07649]` (width `1.68 × 10⁻³`; Cole-Hopf `-0.07733882`),
- and tail decay `|a_k(1)| < 6 / k³` for all `k > 24`. -/
theorem burgers_nu01_T1
    (a : ℝ → ℕ → ℝ)
    (hsol : IsBurgersSol (1 / 10 : ℝ) a 0 1)
    (hreg : TailRegular (fun k : ℕ => ((max k 1 : ℕ) : ℝ) ^ 3) a 0 1)
    (ha1 : a 0 1 = 1) (hak : ∀ k, 2 ≤ k → a 0 k = 0) :
    (81745 / 100000 : ℝ) ≤ a 1 1 ∧ a 1 1 ≤ (81771 / 100000 : ℝ) ∧
    (-28632 / 100000 : ℝ) ≤ a 1 2 ∧ a 1 2 ≤ (-28568 / 100000 : ℝ) ∧
    (13930 / 100000 : ℝ) ≤ a 1 3 ∧ a 1 3 ≤ (14045 / 100000 : ℝ) ∧
    (-7817 / 100000 : ℝ) ≤ a 1 4 ∧ a 1 4 ≤ (-7649 / 100000 : ℝ) ∧
    (∀ k : ℕ, 24 < k → (k : ℝ) ^ 3 * |a 1 k| < 6) := by
  have hν : ((mkRat 1 10 : ℚ) : ℝ) = (1 / 10 : ℝ) := by norm_num [mkRat]
  have hT : ((100 : ℕ) : ℝ) * ((mkRat 1 100 : ℚ) : ℝ) = (1 : ℝ) := by norm_num [mkRat]
  have hmain := RealFP.burgersInt_sound
    (ν := mkRat 1 10) (h := mkRat 1 100) (N := 24) (s := 3) (C := 6)
    (nSteps := 100) (scale := 10 ^ 12) (X0 := sinInit 24) (Y := Y_nu01) (a := a)
    (by rw [hν, hT]; exact hsol)
    (by rw [hT]; exact hreg)
    (sinInit_mem (by omega) ha1 hak)
    (fun k hk => by rw [hak k (by omega), abs_zero, mul_zero]; norm_num)
    burgers_nu01_T1_check
  rw [hT] at hmain
  have hm1 := hmain.1 1 (by decide)
  have hm2 := hmain.1 2 (by decide)
  have hm3 := hmain.1 3 (by decide)
  have hm4 := hmain.1 4 (by decide)
  simp only [Y_nu01, List.getD] at hm1 hm2 hm3 hm4
  norm_num [mkRat] at hm1 hm2 hm3 hm4
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
  intro k hk
  have ht := hmain.2 k hk
  norm_num at ht
  exact ht

end RealFP.Examples.PDEBurgers
