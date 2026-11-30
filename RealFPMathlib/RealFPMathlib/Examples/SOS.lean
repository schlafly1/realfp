/-
Sum-of-squares certificates (`realfp_sos`, `docs/SOS.md`).

Each proof checks an exact rational certificate `q · p = eps + Σ g_K σ_K` (`σ_K` weighted sums
of squares, `g_K` products of hypotheses, `q > 0` a multiplier) with `decide +kernel`, so only
Lean's kernel is trusted, except `hurwitz6`, which uses `(native := true)` to show that mode.

The certificates were found by the untrusted tool `sos/realfp_sos.py` (an SDP solver, exact
rounding); they are given inline or in `sos_certs/`, so this file builds without the tool. To
redo a search, delete the `(cert := …)` (inline) or the certificate file and set `REALFP_SOS`
(see `docs/SOS.md`).

    cd RealFPMathlib && lake lean RealFPMathlib/Examples/SOS.lean
-/
import RealFPMathlib.SOS.Tactic

namespace RealFP.Examples.SOS

/-- `2xy ≤ x² + y²`, from `(x - y)²`. -/
theorem two_mul_le (x y : ℝ) : 2 * x * y ≤ x ^ 2 + y ^ 2 := by
  realfp_sos (cert := "realfp-sos-cert 1
qc 1
eps 0
block -
sq 1 1@0,1 -1@1")

/-- The Motzkin polynomial is `≥ 0` on all of `ℝ²`. It is not a sum of squares, but
`(1 + x² + y²) · M` is: the certificate has the multiplier `q = 1 + x² + y²` (found with
`--mult 1`; the tool tries it after a plain SOS fails). Its zeros `(±1, ±1)` are handled by
facial reduction in the tool. Compare `Examples/Motzkin.lean`, which proves `M ≥ 0` on a box
by interval arithmetic. -/
theorem motzkin (x y : ℝ) : 0 ≤ x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 - 3 * x ^ 2 * y ^ 2 + 1 := by
  realfp_sos (cert := "sos_certs/motzkin.cert")

/-- AM–GM for four reals, degree 4, global. -/
theorem amgm4 (a b c d : ℝ) : 4 * a * b * c * d ≤ a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 := by
  realfp_sos (cert := "sos_certs/amgm4.cert")

/-- AM–GM for three nonnegative reals (`x³ + y³ + z³ - 3xyz` is not `≥ 0` on all of `ℝ³`): a
Positivstellensatz certificate with the hypotheses as multipliers. -/
theorem amgm3 (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    3 * x * y * z ≤ x ^ 3 + y ^ 3 + z ^ 3 := by
  realfp_sos (cert := "sos_certs/amgm3.cert")

/-- Schur's inequality of degree 4 holds on all of `ℝ³` (a ternary quartic, so SOS by Hilbert). -/
theorem schur4 (x y z : ℝ) :
    0 ≤ x ^ 2 * (x - y) * (x - z) + y ^ 2 * (y - x) * (y - z) + z ^ 2 * (z - x) * (z - y) := by
  realfp_sos (cert := "sos_certs/schur4.cert")

/-- Nesbitt's inequality with the denominators cleared. -/
theorem nesbitt_poly (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a ^ 2 * b + a ^ 2 * c + b ^ 2 * a + b ^ 2 * c + c ^ 2 * a + c ^ 2 * b
      ≤ 2 * (a ^ 3 + b ^ 3 + c ^ 3) := by
  realfp_sos (cert := "sos_certs/nesbitt.cert")

/-- Nesbitt's inequality, exact (the `interval_grid` showcase proves it with a `1/32` margin on
`[1, 3]³`; here for all positive reals and without margin). -/
theorem nesbitt (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    3 / 2 ≤ a / (b + c) + b / (c + a) + c / (a + b) := by
  have h := nesbitt_poly a b c ha.le hb.le hc.le
  rw [div_add_div _ _ (by positivity) (by positivity),
    div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
  nlinarith [h]

/-- A bound on a box that is attained (at `(±1/2, ±1)`): `1/4 - xy + x² = (x - y/2)² +
(1 + y)(1 - y)/4`, with the product of two box constraints as multiplier. -/
theorem saddle : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
    x * y - x ^ 2 ≤ 1 / 4 := by
  realfp_sos (cert := "realfp-sos-cert 1
qc 1
eps 0
block -
sq 1 -1/2@0,1 1@1
block 2,3
sq 1/4 1@")

/-- The Chebyshev polynomial `T₄` is `≤ 1` on `[-1, 1]` (touching at `0` and `±1`). -/
theorem cheb4 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 8 * x ^ 4 - 8 * x ^ 2 + 1 ≤ 1 := by
  realfp_sos (cert := "realfp-sos-cert 1
qc 1
eps 0
block 0,1
sq 8 1@1")

/-- A strict inequality: the certificate has `eps = 1/4 > 0`. -/
theorem strict (x : ℝ) : 0 < x ^ 4 - x + 1 := by
  realfp_sos (cert := "realfp-sos-cert 1
qc 1
eps 1/4
block -
sq 3/4 1@ -2/3@1 -8/15@2
sq 7/15 1@1 -4/7@2
sq 111/175 1@2")

/-- On the unit cube, with products of three constraints (Schmüdgen-style, `--products 3`):
the certificate is `1 - (x + y + z - xy - yz - zx) = xyz + (1 - x)(1 - y)(1 - z)`. -/
theorem box3 : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (0 : ℝ) 1,
    x + y + z - x * y - y * z - z * x ≤ 1 := by
  realfp_sos (cert := "sos_certs/box3.cert")

/-- Cauchy–Schwarz in `ℝ⁴` (8 variables); the tool finds Lagrange's identity. -/
theorem cauchy_schwarz4 (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ) :
    (a₁ * b₁ + a₂ * b₂ + a₃ * b₃ + a₄ * b₄) ^ 2
      ≤ (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2) * (b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2 + b₄ ^ 2) := by
  realfp_sos (cert := "sos_certs/cs4.cert")

/-- AM–GM for six reals, degree 6 (Hurwitz 1891: the difference is a sum of squares), checked
with `native_decide` (`(native := true)`). -/
theorem hurwitz6 (a b c d e f : ℝ) :
    6 * a * b * c * d * e * f ≤ a ^ 6 + b ^ 6 + c ^ 6 + d ^ 6 + e ^ 6 + f ^ 6 := by
  realfp_sos (cert := "sos_certs/hurwitz6.cert") (native := true)

end RealFP.Examples.SOS
