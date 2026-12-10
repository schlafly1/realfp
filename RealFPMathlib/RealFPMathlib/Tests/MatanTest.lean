/-
Tests for `RealFP.matan` (Flyspeck's `matan`, `IExpr.matan`) in the `interval` tactic: the
enclosure at single points (series near `0`, `arctan` form for `x > 1/8`, `artanh` form for
`-1 < x < -1/8`, near `-1`, large `x`), checked against 20-digit reference values (mpmath), and
on boxes, including boxes that contain `0`. Every proof is one `decide +kernel` evaluation
(no `native_decide`).
-/
import RealFPMathlib.Front

namespace RealFP.MatanTests

-- points: series (|x| ≤ 1/8); reference values ± 1e-13 (relative)
theorem p01 : matan 0 ≤ 1 ∧ 1 ≤ matan 0 := by interval
theorem p02 : 0.9996668665239 ≤ matan (1/1000) ∧ matan (1/1000) ≤ 0.9996668665240 := by interval
theorem p03 : 1.0003335334763 ≤ matan (-1/1000) ∧ matan (-1/1000) ≤ 1.0003335334764 := by interval
theorem p04 : 0.9685340823403 ≤ matan (1/10) ∧ matan (1/10) ≤ 0.9685340823404 := by interval
theorem p05 : 1.0354882949140 ≤ matan (-1/10) ∧ matan (-1/10) ≤ 1.0354882949141 := by interval
theorem p06 : 0.9612039326899 ≤ matan (1/8) ∧ matan (1/8) ≤ 0.9612039326900 := by interval
theorem p07 : 1.0451009147609 ≤ matan (-1/8) ∧ matan (-1/8) ≤ 1.0451009147610 := by interval
-- points: arctan form (x > 1/8), large x
theorem p08 : 0.9068996821171 ≤ matan (1/3) ∧ matan (1/3) ≤ 0.9068996821172 := by interval
theorem p09 : 0.7853981633974 ≤ matan 1 ∧ matan 1 ≤ 0.7853981633975 := by interval
theorem p10 : 0.1471127674303 ≤ matan 100 ∧ matan 100 ≤ 0.1471127674304 := by interval
theorem p11 : 0.001569796327128 ≤ matan (10 ^ 6) ∧ matan (10 ^ 6) ≤ 0.001569796327129 := by
  interval
-- points: artanh form (-1 < x < -1/8), near -1
theorem p12 : 1.2464504802804 ≤ matan (-1/2) ∧ matan (-1/2) ≤ 1.2464504802805 := by interval
theorem p13 : 1.9168108714139 ≤ matan (-9/10) ∧ matan (-9/10) ≤ 1.9168108714140 := by interval
theorem p14 : 3.0083021498548 ≤ matan (-99/100) ∧ matan (-99/100) ≤ 3.0083021498549 := by interval
theorem p15 : 4.148849669949 ≤ matan (-999/1000) ∧ matan (-999/1000) ≤ 4.148849669950 := by
  interval

-- boxes (decreasing: the image of [a, b] is [matan b, matan a])
theorem b01 (x : ℝ) (h0 : -1/2 ≤ x) (h1 : x ≤ 2) : matan x ≤ 1.2465 := by interval
theorem b02 (x : ℝ) (h0 : -1/2 ≤ x) (h1 : x ≤ 2) : 0.6755 ≤ matan x := by interval
theorem b03 (x : ℝ) (h0 : -1/100 ≤ x) (h1 : x ≤ 1/100) : matan x ∈ Set.Icc (0.9966 : ℝ) 1.0034 := by
  interval
theorem b04 (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 10 ^ 6) : 0 ≤ matan x ∧ matan x ≤ 1 := by interval
theorem b05 (x : ℝ) (h0 : -0.9 ≤ x) (h1 : x ≤ 3) : 0.6045 ≤ matan x ∧ matan x ≤ 1.9169 := by
  interval
theorem b06 (x y : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1/2) :
    matan (x - y) ≤ 1.2465 := by interval

end RealFP.MatanTests
