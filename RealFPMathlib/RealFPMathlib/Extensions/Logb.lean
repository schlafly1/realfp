/-
`Real.logb : ℝ → ℝ → ℝ` (variable-base logarithm `Real.logb b x = Real.log x / Real.log b`)
as a 2-argument realfp extension (`@[realfp_fn]` via `ExtSound2`).

`IExpr` natively handles `Real.logb 2` and `Real.logb 10`; importing this module extends all
realfp tactics (`interval`, `realfp`, `integral_bound`, `root_exists`, `opt`, …) to arbitrary
variable bases `b > 0, b ≠ 1` and `x > 0`, including both partial derivatives:
* `∂₀ (logb b x) = -(log x) / (b · (log b)²)`
* `∂₁ (logb b x) = 1 / (x · log b)`
-/
import RealFPMathlib.Registry

open Real
open Interval64 Interval64.KF

namespace RealFP.Logb

/-- Kernel enclosure of `Real.logb b x = log x / log b`. -/
def evK : List KI → KI
  | [B, X] =>
    if posK B && posK X && nzK (logK B) then KI.mul (logK X) (KI.invTotal (logK B))
    else KI.whole
  | _ => KI.whole

/-- Domain test: `b > 0`, `x > 0`, and `log b ≠ 0` (hence `b ≠ 1`). -/
def domK : List KI → Bool
  | [B, X] => posK B && posK X && nzK (logK B)
  | _ => false

/-- `∂₀ (logb b x) = -(log x) / (b * (log b)²)` in `var 0 = b`, `var 1 = x`. -/
def deriv0 : IExpr :=
  .neg (.div (.log (.var 1)) (.mul (.var 0) (.pow (.log (.var 0)) 2)))

/-- `∂₁ (logb b x) = 1 / (x * log b)` in `var 0 = b`, `var 1 = x`. -/
def deriv1 : IExpr :=
  .div (.rat 1) (.mul (.var 1) (.log (.var 0)))

theorem evK_mem {B X : KI} (hB : WF B) (hX : WF X) {b x : ℝ}
    (hb : b ∈ (toI B).toSet) (hx : x ∈ (toI X).toSet) :
    Real.logb b x ∈ (toI (evK [B, X])).toSet := by
  dsimp only [evK]
  split_ifs with h
  · have hLB := logK_toI hB
    have hLX := logK_toI hX
    have hInv := invTotal_toI hLB.2
    have hMul := mul_toI hLX.2 (invTotal_wf hLB.2)
    rw [hMul, hLX.1, hInv, hLB.1]
    rw [Real.logb, div_eq_mul_inv]
    exact mem_toSet_mul (logI_mem hx) (mem_invTotal (logI_mem hb))
  · rw [toI_whole]; exact mem_toSet_whole _

theorem domK_sound {B X : KI} (hB : WF B) (hX : WF X) (h : domK [B, X] = true)
    {b x : ℝ} (hb : b ∈ (toI B).toSet) (hx : x ∈ (toI X).toSet) :
    0 < b ∧ b ≠ 1 ∧ 0 < x := by
  simp only [domK, Bool.and_eq_true] at h
  obtain ⟨⟨hBp, hXp⟩, hLnz⟩ := h
  have hbpos : 0 < b := pos_of_posK hB hBp hb
  have hxpos : 0 < x := pos_of_posK hX hXp hx
  have hLB := logK_toI hB
  have hlogmem : Real.log b ∈ (toI (logK B)).toSet := by rw [hLB.1]; exact logI_mem hb
  have hlogne : Real.log b ≠ 0 := ne_of_nzK hLB.2 hLnz hlogmem
  have hbne1 : b ≠ 1 := fun e => hlogne (by simp [e])
  exact ⟨hbpos, hbne1, hxpos⟩

end RealFP.Logb

namespace RealFP
open Logb

/-- The 2-argument kernel implementation of `Real.logb`. -/
def logbExt : ExtFnN where
  name := "logb"
  arity := 2
  evK := Logb.evK
  domK := Logb.domK
  derivs := [Logb.deriv0, Logb.deriv1]

/-- Registers `Real.logb : ℝ → ℝ → ℝ` for all realfp tactics. -/
@[realfp_fn] theorem logb_sound :
    ExtSound2 Real.logb (fun b x => 0 < b ∧ b ≠ 1 ∧ 0 < x) logbExt where
  arity := rfl
  enc _ _ hB _ _ hX _ _ _ _ _ hb hx := evK_mem hB hX hb hx
  dom _ _ hB _ _ hX _ _ h _ _ hb hx := domK_sound hB hX h hb hx
  derivs_len := rfl
  derivs_extFree := rfl
  deriv {x₀ g₀ g₁ g₀' g₁'} hD hg₀ hg₁ := by
    obtain ⟨hbpos, hbne1, hxpos⟩ := hD
    have hlogne : Real.log (g₀ x₀) ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hbpos hbne1
    have h := (hg₁.log hxpos.ne').div (hg₀.log hbpos.ne') hlogne
    refine h.congr_deriv ?_
    simp only [logbExt, List.getD_cons_zero, List.getD_cons_succ, Logb.deriv0, Logb.deriv1,
      IExpr.denoteB, Rat.cast_one]
    have hbne : g₀ x₀ ≠ 0 := hbpos.ne'
    have hxne : g₁ x₀ ≠ 0 := hxpos.ne'
    field_simp [hbne, hxne, hlogne]
    ring

end RealFP
