/-
Multi-argument `@[realfp_fn]` examples:
1. Built-in 2-arg extension `Real.logb` (`Extensions/Logb.lean`): bounds, integrals in both
   arguments (testing both partial derivatives), roots, and optimisation.
2. User-defined 2-arg extension `logSumExp2` via `ExtSound2`.
3. User-defined 3-arg extension `logSumExp3` via `ExtSound3`.

All theorems are kernel-checked (`decide +kernel`, standard axioms only).
-/
import RealFPMathlib.Extensions.Logb
import RealFPMathlib.Front

open Real RealFP
open Interval64 Interval64.KF

namespace RealFP.Examples.MultiArgExt

/-! ### 1. Built-in 2-argument `Real.logb` -/

-- `logb 3 10 ≈ 2.095903274`
theorem logb_point : (2.0959 : ℝ) < logb 3 10 ∧ logb 3 10 < 2.0960 := by realfp

-- 2-variable box bound: `b ∈ [2, 4]`, `x ∈ [5, 8]` ⇒ `1.15 ≤ logb b x ≤ 3.01`
theorem logb_box (b x : ℝ) (hb0 : 2 ≤ b) (hb1 : b ≤ 4) (hx0 : 5 ≤ x) (hx1 : x ≤ 8) :
    (1.15 : ℝ) ≤ logb b x ∧ logb b x ≤ 3.01 := by realfp

-- Integral in the second argument (`∂₁ logb`): `∫₁³ logb 3 x dx = (3 log 3 - 2) / log 3 ≈ 1.17952`
theorem logb_integral_arg2 :
    (∫ x in (1 : ℝ)..3, logb 3 x) ∈ Set.Icc (1.178 : ℝ) 1.181 := by integral_bound

-- Integral in the base (`∂₀ logb`): `∫₂⁴ logb b 8 db ≈ 4.1856`
theorem logb_integral_base :
    (∫ b in (2 : ℝ)..4, logb b 8) ∈ Set.Icc (3.99 : ℝ) 4.01 := by integral_bound

-- One-line form shown in `docs/TUTORIAL.md`
example : (∫ b in (2 : ℝ)..4, logb b 8) ∈ Set.Icc (3.99 : ℝ) 4.01 := by integral_bound

-- Root of a 2-argument composition: `logb (x + 2) (x + 5) = 3 / 2` at `x ≈ 1.383`
theorem logb_root : ∃ x ∈ Set.Icc (1 : ℝ) 2, logb (x + 2) (x + 5) = 3 / 2 := by root_exists

-- Optimisation of a 2-argument composition: `logb (x + 2) (x + 4) - x / 4` on `[0, 2]`
theorem logb_opt_ub : ∀ x ∈ Set.Icc (0 : ℝ) 2, logb (x + 2) (x + 4) - x / 4 ≤ 2.01 := by realfp

/-! ### 2. User-defined 2-argument function: `logSumExp2` -/

noncomputable def logSumExp2 (x y : ℝ) : ℝ := Real.log (Real.exp x + Real.exp y)

private def lse2E : IExpr := .log (.add (.exp (.var 0)) (.exp (.var 1)))

def lse2Ext : ExtFnN where
  name := "logSumExp2"
  arity := 2
  evK := fun Xs => match Xs with
    | [X, Y] => evalK [X, Y] lse2E
    | _ => KI.whole
  domK := fun _ => true
  derivs := [
    .div (.exp (.var 0)) (.add (.exp (.var 0)) (.exp (.var 1))),
    .div (.exp (.var 1)) (.add (.exp (.var 0)) (.exp (.var 1)))
  ]

@[realfp_fn] theorem lse2_sound :
    ExtSound2 logSumExp2 (fun _ _ => True) lse2Ext where
  arity := rfl
  enc X Y hX _ _ hY _ _ _ x y hx hy := by
    have hwf : ∀ Z ∈ [X, Y], WF Z := by intro Z hZ; rcases List.mem_cons.1 hZ with rfl | hZ <;> simp_all
    have hmem : List.Forall₂ (fun r Z => r ∈ (toI Z).toSet) [x, y] [X, Y] :=
      List.Forall₂.cons hx (List.Forall₂.cons hy List.Forall₂.nil)
    have h := (evalK_toI hwf lse2E).1
    have hs := eval_sound (forall2_map hmem) lse2E
    rw [← h] at hs
    simpa [lse2Ext, lse2E, logSumExp2, IExpr.denote] using hs
  dom _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  derivs_len := rfl
  derivs_extFree := rfl
  deriv {x₀ g₀ g₁ g₀' g₁'} _ hg₀ hg₁ := by
    have hpos : Real.exp (g₀ x₀) + Real.exp (g₁ x₀) ≠ 0 :=
      (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
    have h := (hg₀.exp.add hg₁.exp).log hpos
    refine h.congr_deriv ?_
    simp only [lse2Ext, List.getD_cons_zero, List.getD_cons_succ, IExpr.denoteB, Pi.add_apply]
    ring

theorem lse2_bound (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (0.69 : ℝ) ≤ logSumExp2 x y ∧ logSumExp2 x y ≤ 1.70 := by realfp

theorem lse2_integral :
    (∫ x in (0 : ℝ)..1, logSumExp2 x (2 * x)) ∈ Set.Icc (1.48 : ℝ) 1.49 := by integral_bound

/-! ### 3. User-defined 3-argument function: `logSumExp3` -/

noncomputable def logSumExp3 (x y z : ℝ) : ℝ :=
  Real.log (Real.exp x + Real.exp y + Real.exp z)

private def lse3E : IExpr := .log (.add (.add (.exp (.var 0)) (.exp (.var 1))) (.exp (.var 2)))
private def lse3Den : IExpr := .add (.add (.exp (.var 0)) (.exp (.var 1))) (.exp (.var 2))

def lse3Ext : ExtFnN where
  name := "logSumExp3"
  arity := 3
  evK := fun Xs => match Xs with
    | [X, Y, Z] => evalK [X, Y, Z] lse3E
    | _ => KI.whole
  domK := fun _ => true
  derivs := [
    .div (.exp (.var 0)) lse3Den,
    .div (.exp (.var 1)) lse3Den,
    .div (.exp (.var 2)) lse3Den
  ]

@[realfp_fn] theorem lse3_sound :
    ExtSound3 logSumExp3 (fun _ _ _ => True) lse3Ext where
  arity := rfl
  enc X Y Z hX _ _ hY _ _ hZ _ _ _ x y z hx hy hz := by
    have hwf : ∀ W ∈ [X, Y, Z], WF W := by
      intro W hW; rcases List.mem_cons.1 hW with rfl | hW
      · exact hX
      · rcases List.mem_cons.1 hW with rfl | hW <;> simp_all
    have hmem : List.Forall₂ (fun r W => r ∈ (toI W).toSet) [x, y, z] [X, Y, Z] :=
      List.Forall₂.cons hx (List.Forall₂.cons hy (List.Forall₂.cons hz List.Forall₂.nil))
    have h := (evalK_toI hwf lse3E).1
    have hs := eval_sound (forall2_map hmem) lse3E
    rw [← h] at hs
    simpa [lse3Ext, lse3E, logSumExp3, IExpr.denote] using hs
  dom _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  derivs_len := rfl
  derivs_extFree := rfl
  deriv {x₀ g₀ g₁ g₂ g₀' g₁' g₂'} _ hg₀ hg₁ hg₂ := by
    have hpos : Real.exp (g₀ x₀) + Real.exp (g₁ x₀) + Real.exp (g₂ x₀) ≠ 0 :=
      (add_pos (add_pos (Real.exp_pos _) (Real.exp_pos _)) (Real.exp_pos _)).ne'
    have h := ((hg₀.exp.add hg₁.exp).add hg₂.exp).log hpos
    refine h.congr_deriv ?_
    simp only [lse3Ext, lse3Den, List.getD_cons_zero, List.getD_cons_succ, IExpr.denoteB, Pi.add_apply]
    ring

theorem lse3_bound (x y z : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    (1.09 : ℝ) ≤ logSumExp3 x y z ∧ logSumExp3 x y z ≤ 2.10 := by realfp

theorem lse3_integral :
    (∫ x in (0 : ℝ)..1, logSumExp3 x (x ^ 2) (1 - x)) ∈ Set.Icc (1.58 : ℝ) 1.59 := by integral_bound

#print axioms logb_point
#print axioms logb_box
#print axioms logb_integral_arg2
#print axioms logb_integral_base
#print axioms logb_root
#print axioms logb_opt_ub
#print axioms lse2_bound
#print axioms lse2_integral
#print axioms lse3_bound
#print axioms lse3_integral

end RealFP.Examples.MultiArgExt
