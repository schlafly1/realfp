import RealFPGrid

/-! `interval_grid` with elementary functions (docs/GPU.md, "Elementary functions"). Each one is
proved by the same C checker as the polynomial examples: `exp`, `log` and `atan` run in C with
realfp's CORE-MATH kernels, `sin` and `cos` with a C test for the critical points, all following
realfp's proved interval functions (`Interval64.exp`, `KF.logI`, `Interval64.sin`, …). -/

/-- Convexity of `exp`: `exp x + exp y ≥ 2 exp ((x + y) / 2)`, up to 1/64, on `[-1, 1]²`. -/
theorem exp_convex (x y : ℝ) (hx : -1 ≤ x) (hx' : x ≤ 1) (hy : -1 ≤ y) (hy' : y ≤ 1) :
    -1 / 64 ≤ Real.exp x + Real.exp y - 2 * Real.exp ((x + y) / 2) := by
  interval_grid (cert := "certs/exp_convex.cert")

/-- Concavity of `log`: `log x + log y ≤ 2 log ((x + y) / 2)`, up to 1/64, on `[1, 3]²`. -/
theorem log_concave (x y : ℝ) (hx : 1 ≤ x) (hx' : x ≤ 3) (hy : 1 ≤ y) (hy' : y ≤ 3) :
    Real.log x + Real.log y - 2 * Real.log ((x + y) / 2) ≤ 1 / 64 := by
  interval_grid (cert := "certs/log_concave.cert")

/-- `sin x cos y + cos x sin y = sin (x + y) ≤ 1`, up to 1/64, on `[-3, 3]²`. -/
theorem sin_add_le (x y : ℝ) (hx : -3 ≤ x) (hx' : x ≤ 3) (hy : -3 ≤ y) (hy' : y ≤ 3) :
    Real.sin x * Real.cos y + Real.cos x * Real.sin y ≤ 1 + 1 / 64 := by
  interval_grid (cert := "certs/sin_add_le.cert")

/-- `cos x ≥ 1 - x² / 2`, up to 1/1000, on `[-2, 2]`. -/
theorem cos_ge (x : ℝ) (hx : -2 ≤ x) (hx' : x ≤ 2) : -1 / 1000 ≤ Real.cos x - 1 + x ^ 2 / 2 := by
  interval_grid (cert := "certs/cos_ge.cert")

/-- `arctan` is 1-Lipschitz: `arctan x - arctan y ≤ x - y` for `x ≥ y`, here up to 1/64 over the
whole square `[-2, 2]²` with `x - y` replaced by its absolute value. -/
theorem atan_lipschitz (x y : ℝ) (hx : -2 ≤ x) (hx' : x ≤ 2) (hy : -2 ≤ y) (hy' : y ≤ 2) :
    Real.arctan x - Real.arctan y - |x - y| ≤ 1 / 64 := by
  interval_grid (cert := "certs/atan_lipschitz.cert")

#print axioms exp_convex
#print axioms log_concave
#print axioms sin_add_le
#print axioms cos_ge
#print axioms atan_lipschitz
