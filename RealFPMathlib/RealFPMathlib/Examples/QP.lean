/-
Convex QP and SOCP certificates (`docs/Optimization.md`): dual multipliers from Clarabel
(`qp/realfp_qp.py`), checked in Lean by `native_decide` (`RealFP.QP.checkQP`): weak duality with
the cone multipliers checked exactly in rationals and the curvature of the quadratic form checked
by interval Cholesky. A feasible rational point gives the upper end of the enclosure of the minimum.

Data in `qpdata/` (`realfp-qp-data 1`); certificates `qpdata/*.cert` (written by the tool when
missing). `qp/gen_qp.py` makes the random instances.
-/
import RealFPMathlib.QP.Tactic

namespace RealFP.Examples.QP

open RealFP.QP RealFP.LP.F

/-! ### Small QPs -/

/-- `min x₀² + x₁² + x₀x₁ - 2x₀ - 4x₁` on `x₀ + x₁ ≤ 2`, `0 ≤ x ≤ 3`: minimum `-4` at `(0, 2)`. -/
def small : RatQP := parseQP (include_str "qpdata/small.qp")

theorem small_min : small.minVal ∈ Set.Icc (-4.0000001 : ℝ) (-3.9999999) := by
  realfp_qp (cert := "qpdata/small.cert")

/-- Projection of `(1, 2, 3)` onto the simplex-like set `x ≥ 0, Σ x = 3` (one-sided bounds and an
    equality row): `min ‖x‖² - 2·(1,2,3)·x = -11`. -/
def lsq : RatQP := parseQP (include_str "qpdata/lsq.qp")

theorem lsq_min : lsq.minVal ∈ Set.Icc (-11.000001 : ℝ) (-10.999999) := by
  realfp_qp (cert := "qpdata/lsq.cert")

/-- Free variables, positive definite form (the residual is bounded by completing the square). -/
def freeQP : RatQP := parseQP (include_str "qpdata/free.qp")

theorem freeQP_ge : ∀ x, freeQP.lp.inBox x → freeQP.feasible x → (-2.0000001 : ℝ) ≤ freeQP.objVal x := by
  realfp_qp (cert := "qpdata/free.cert")

/-! ### Markowitz portfolio (20 assets, factor covariance) -/

def portfolio20 : RatQP := parseQP (include_str "qpdata/portfolio20.qp")

theorem portfolio20_min : portfolio20.minVal ∈ Set.Icc (-0.171394 : ℝ) (-0.171392) := by
  realfp_qp (cert := "qpdata/portfolio20.cert")

/-! ### Sparse box QPs with rows -/

def boxqp60 : RatQP := parseQP (include_str "qpdata/boxqp60.qp")

theorem boxqp60_min : boxqp60.minVal ∈ Set.Icc (-105.54960 : ℝ) (-105.54958) := by
  realfp_qp (cert := "qpdata/boxqp60.cert")

def boxqp150 : RatQP := parseQP (include_str "qpdata/boxqp150.qp")

theorem boxqp150_min : boxqp150.minVal ∈ Set.Icc (-249.0908 : ℝ) (-249.0907) := by
  realfp_qp (cert := "qpdata/boxqp150.cert")

/-! ### Second-order cones -/

/-- `min x₀ + x₁` on the unit disc: `-√2`. -/
def disc : RatQP := parseQP (include_str "qpdata/socp.qp")

theorem disc_min : disc.minVal ∈ Set.Icc (-1.4142136 : ℝ) (-1.4142135) := by
  realfp_qp (cert := "qpdata/socp.cert")

/-- The Fermat–Weber point of 6 points (sum of Euclidean distances). -/
def fermat6 : RatQP := parseQP (include_str "qpdata/fermat6.qp")

theorem fermat6_min : fermat6.minVal ∈ Set.Icc (73.006121 : ℝ) 73.006122 := by
  realfp_qp (cert := "qpdata/fermat6.cert")

/-- The unit disc misses the half-plane `x₀ + x₁ ≥ 2`. -/
def discInf : RatQP := parseQP (include_str "qpdata/infeas.qp")

theorem discInf_empty : ¬ ∃ x, discInf.lp.inBox x ∧ discInf.feasible x := by
  realfp_qp (cert := "qpdata/infeas.cert")

end RealFP.Examples.QP
