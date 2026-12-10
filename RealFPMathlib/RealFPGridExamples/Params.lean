import RealFPGrid

/-! Parameters: `interval_grid (param := x)` (`docs/Flyspeck.md`, "Named constants"). A real
known only by an enclosure (Flyspeck's `hminus`, a root known to 13 digits) enters as an interval
that is used whole in every evaluation and never split, not as one more search variable. The
certificate is an ordinary format-4 certificate whose `d` counts the search variables only;
`RealFP.Grid.proveV` holds for any `d` (the parameter stays in the box list `bs`). -/

open Real

namespace RealFP.Grid.ParamExamples

/-- A thin parameter given as a bound variable. -/
theorem thin_var : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
    ∀ hm ∈ Set.Icc (12317544220903 / 10 ^ 13 : ℝ) (12317544220904 / 10 ^ 13),
    hm * (x * y - x ^ 2) ≤ 1 / 3 := by
  interval_grid (tool := none) (param := hm)

/-- A named constant with a proved enclosure (here `√2`, as a stand-in for a root): put the
enclosure in the context and name the constant; it is generalized to a parameter. -/
noncomputable def c0 : ℝ := Real.sqrt 2

theorem c0_mem : c0 ∈ Set.Icc (1414 / 1000 : ℝ) (1415 / 1000) := by
  unfold c0
  constructor
  · rw [show (1414 / 1000 : ℝ) = Real.sqrt ((1414 / 1000) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  · rw [show (1415 / 1000 : ℝ) = Real.sqrt ((1415 / 1000) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)

theorem const_param : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
    c0 * x * y - x ^ 2 ≤ 1 / 2 + 1 / 100 ∨ x ≤ -1 := by
  intro x hx y hy
  have hc := c0_mem
  interval_grid (tool := none) (param := c0)

/-- With the tool (if built) and fast mode: the problem file carries `split 2`. -/
theorem thin_fast : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
    ∀ hm ∈ Set.Icc (12317544220903 / 10 ^ 13 : ℝ) (12317544220904 / 10 ^ 13),
    hm * x * y - hm * x ^ 2 + hm * hm * y ≤ 1 / 3 + 3 / 2 := by
  interval_grid (fast := true) (check := cpu) (param := hm)

end RealFP.Grid.ParamExamples

-- no axioms beyond the usual three and native_decide's `Lean.ofReduceBool`
#print axioms RealFP.Grid.ParamExamples.thin_var
#print axioms RealFP.Grid.ParamExamples.const_param
