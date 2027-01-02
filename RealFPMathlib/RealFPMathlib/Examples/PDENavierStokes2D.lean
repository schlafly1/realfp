/-
Copyright (c) 2027 Roger Schlafly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RealFPMathlib.PDE.NavierStokes2DCert

/-!
# Verified Time-Evolution Enclosures for 2D Navier–Stokes Vorticity on T²

Rigorous kernel-checked (`decide +kernel`) Fourier-mode enclosures for the full
infinite-dimensional 2D incompressible Navier–Stokes vorticity equation on `T²`
in the odd-odd sine-sine invariant subspace:
$$\partial_t \omega + (u \cdot \nabla) \omega = \nu \Delta \omega, \qquad
  \omega(x, y, t) = \sum_{m, n \ge 1} w_{m, n}(t) \sin(mx) \sin(ny),$$
with velocity `u = (-\partial_y \psi, \partial_x \psi)` recovered from vorticity via the
Biot–Savart law `-\Delta \psi = \omega`.

Every theorem below applies `RealFP.ns2dCert_sound` to prove that **any** solution of
the full infinite 2D Fourier ODE system (`IsNS2DVortSol`) satisfying the initial data
and `|k|_∞³`-weighted tail regularity (`TailRegular`) remains inside the certified
enclosure at `t = T` — using only the three standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

All enclosures are cross-checked numerically against a 2D spectral RK4 reference solver
(`M_ref = 16`, `dt = 2 × 10⁻⁴`).
-/

namespace RealFP.Examples.PDENavierStokes2D

open RealFP RealFP.PDE Set

/-- Initial data `ω₀(x, y) = 0.1 sin(x) sin(y) + 0.1 sin(2x) sin(y)` on `{1..5} × {1..5}`:
`w(1, 1) = 1/10` (index 0), `w(2, 1) = 1/10` (index 5), all other modes 0. -/
private def init2Mode5 : List (ℚ × ℚ) :=
  (mkRat 1 10, mkRat 1 10) :: List.replicate 4 (0, 0) ++
  (mkRat 1 10, mkRat 1 10) :: List.replicate 19 (0, 0)

/-- Target enclosure at `T = 1/2` for `ν = 1/4`, `M = 5` (25 modes):
- `w(1, 1) ∈ [0.077872, 0.077888]` (idx 0, width `1.6 × 10⁻⁵`; RK4 ref `0.07788016`),
- `w(1, 2) ∈ [0.000519, 0.000547]` (idx 1, width `2.8 × 10⁻⁵`; RK4 ref `0.00053279`, strictly > 0),
- `w(2, 1) ∈ [0.053513, 0.053533]` (idx 5, width `2.0 × 10⁻⁵`; RK4 ref `0.05352319`),
- `w(3, 2) ∈ [-0.000122, -0.000098]` (idx 11, width `2.4 × 10⁻⁵`; RK4 ref `-0.00010996`, strictly < 0),
- all other modes in `{1..5} × {1..5}` enclosed in `[-1, 1]`. -/
private def Y_nu025 : List (ℚ × ℚ) :=
  [ (mkRat 77872 1000000, mkRat 77888 1000000),
    (mkRat 519 1000000, mkRat 547 1000000),
    (-1, 1), (-1, 1), (-1, 1),
    (mkRat 53513 1000000, mkRat 53533 1000000),
    (-1, 1), (-1, 1), (-1, 1), (-1, 1), (-1, 1),
    (mkRat (-122) 1000000, mkRat (-98) 1000000) ] ++ List.replicate 13 (-1, 1)

private lemma init2Mode5_mem {w : ℝ → ℕ × ℕ → ℝ}
    (hw11 : w 0 (1, 1) = 1 / 10) (hw21 : w 0 (2, 1) = 1 / 10)
    (hw_other : ∀ k : ℕ × ℕ, k ≠ (1, 1) → k ≠ (2, 1) → w 0 k = 0) :
    ∀ k ∈ nsFinModes 5,
      let p := init2Mode5.getD (nsIdx 5 k.1 k.2) (0, 0)
      (p.1 : ℝ) ≤ w 0 k ∧ w 0 k ≤ (p.2 : ℝ) := by
  intro k hk
  by_cases h1 : k = (1, 1)
  · subst h1; dsimp only; norm_num [nsIdx, init2Mode5, hw11, mkRat]
  · by_cases h2 : k = (2, 1)
    · subst h2; dsimp only; norm_num [nsIdx, init2Mode5, hw21, mkRat]
    · have h0 := hw_other k h1 h2
      have hp : init2Mode5.getD (nsIdx 5 k.1 k.2) (0, 0) = (0, 0) := by
        simp only [nsFinModes, Finset.mem_product, Finset.mem_Icc] at hk
        rcases k with ⟨m, n⟩; obtain ⟨⟨hm1, hm5⟩, ⟨hn1, hn5⟩⟩ := hk
        interval_cases m <;> interval_cases n <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl
      dsimp only; rw [hp, h0]; norm_num

set_option maxRecDepth 40000 in
private noncomputable def cert_nu025 : NS2DPrecomp × List (List II × List II) :=
  ns2d_cert% (mkRat 1 4) (mkRat 1 20) 5 3 (mkRat 1 100) 10 (10 ^ 12) init2Mode5

/-- Kernel check for 2D Navier–Stokes vorticity (`ν = 1/4, T = 1/2, M = 5, 10 steps`). -/
theorem ns2d_nu025_T05_check :
    ns2dCertCheck (mkRat 1 4) (mkRat 1 20) 5 3 (mkRat 1 100) (10 ^ 12)
      init2Mode5 Y_nu025 cert_nu025 = true := by
  decide +kernel

private theorem cert_nu025_len : cert_nu025.2.length = 10 := by decide +kernel

/-- **2D Navier–Stokes Vorticity Example (`ν = 1/4`, `ω₀ = 0.1 sin(x)sin(y) + 0.1 sin(2x)sin(y)`, `T = 1/2`):**
Any solution of the full infinite 2D Navier–Stokes vorticity system on `T²` with `ν = 1/4`
and `|k|_∞³`-weighted tail regularity satisfies at `t = 1/2`:
- `w(1, 1)(1/2) ∈ [0.077872, 0.077888]` (width `1.6 × 10⁻⁵`; RK4 ref `0.07788016`),
- `w(2, 1)(1/2) ∈ [0.053513, 0.053533]` (width `2.0 × 10⁻⁵`; RK4 ref `0.05352319`),
- `w(1, 2)(1/2) ∈ [0.000519, 0.000547]` (width `2.8 × 10⁻⁵`; RK4 ref `0.00053279` — strictly positive nonlinear cascade),
- `w(3, 2)(1/2) ∈ [-0.000122, -0.000098]` (width `2.4 × 10⁻⁵`; RK4 ref `-0.00010996` — strictly negative nonlinear cascade),
- and uniform tail decay `|k|_∞³ |w(k)(1/2)| < 1/100` for all high modes `|k|_∞ > 5`. -/
theorem ns2d_nu025_T05
    (w : ℝ → ℕ × ℕ → ℝ)
    (hsol : IsNS2DVortSol (1 / 4 : ℝ) w 0 (1 / 2 : ℝ))
    (hreg : TailRegular (fun k : ℕ × ℕ => ((max (infNormN k) 1 : ℕ) : ℝ) ^ 3) w 0 (1 / 2 : ℝ))
    (hw11 : w 0 (1, 1) = 1 / 10) (hw21 : w 0 (2, 1) = 1 / 10)
    (hw_other : ∀ k : ℕ × ℕ, k ≠ (1, 1) → k ≠ (2, 1) → w 0 k = 0) :
    (77872 / 1000000 : ℝ) ≤ w (1 / 2) (1, 1) ∧ w (1 / 2) (1, 1) ≤ (77888 / 1000000 : ℝ) ∧
    (53513 / 1000000 : ℝ) ≤ w (1 / 2) (2, 1) ∧ w (1 / 2) (2, 1) ≤ (53533 / 1000000 : ℝ) ∧
    (519 / 1000000 : ℝ) ≤ w (1 / 2) (1, 2) ∧ w (1 / 2) (1, 2) ≤ (547 / 1000000 : ℝ) ∧
    (-122 / 1000000 : ℝ) ≤ w (1 / 2) (3, 2) ∧ w (1 / 2) (3, 2) ≤ (-98 / 1000000 : ℝ) ∧
    (∀ k : ℕ × ℕ, 1 ≤ k.1 → 1 ≤ k.2 → 5 < infNormN k → (infNormN k : ℝ) ^ 3 * |w (1 / 2) k| < 1 / 100) := by
  have hν : ((mkRat 1 4 : ℚ) : ℝ) = (1 / 4 : ℝ) := by norm_num [mkRat]
  have hT : ((cert_nu025.2.length : ℕ) : ℝ) * ((mkRat 1 20 : ℚ) : ℝ) = (1 / 2 : ℝ) := by
    rw [cert_nu025_len]; norm_num [mkRat]
  have hmain := RealFP.ns2dCert_sound
    (ν := mkRat 1 4) (h := mkRat 1 20) (M := 5) (s := 3) (C := mkRat 1 100)
    (scale := 10 ^ 12) (X0 := init2Mode5) (Y := Y_nu025) (cert := cert_nu025)
    ns2d_nu025_T05_check w
    (by rw [hν, hT]; exact hsol)
    (by rw [hT]; exact hreg)
    (init2Mode5_mem hw11 hw21 hw_other)
    (fun k hk1 hk2 hk5 => by
      have hne1 : k ≠ (1, 1) := by intro h; subst h; simp [infNormN] at hk5
      have hne2 : k ≠ (2, 1) := by intro h; subst h; simp [infNormN] at hk5
      rw [hw_other k hne1 hne2, abs_zero, mul_zero]; norm_num [mkRat])
  rw [hT] at hmain
  have hm11 := hmain.1 (1, 1) (by decide)
  have hm12 := hmain.1 (1, 2) (by decide)
  have hm21 := hmain.1 (2, 1) (by decide)
  have hm32 := hmain.1 (3, 2) (by decide)
  simp only [nsIdx, Y_nu025, List.getD] at hm11 hm12 hm21 hm32
  norm_num [mkRat] at hm11 hm12 hm21 hm32
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
  intro k hk1 hk2 hk5
  have ht := hmain.2 k hk1 hk2 hk5
  norm_num [mkRat] at ht
  exact ht

end RealFP.Examples.PDENavierStokes2D
