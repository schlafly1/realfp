/-
Gram-matrix SOS certificates (`realfp_sos (float := true)`, `docs/SOS.md`, "Gram certificates").

A `realfp-sos-gram 1` certificate gives, per block, a basis `b` and a rational Gram matrix `Q`
with `σ = bᵀ Q b`; Lean checks the coefficient identity `q · p = eps + Σ g_K σ_K` exactly over
`ℚ` and `Q ≻ 0` by interval Cholesky (`Interval64.Mat.isPD`), all by `native_decide` (so the
compiler is trusted, as for every `native_decide` proof). There is no exact `LDLᵀ`, so the
certificates stay small when the Gram matrices get big; the price is that `Q` must be
positive *definite* with a little margin.

The certificates were written by the untrusted tool `sos/realfp_sos.py --gram` into
`sos_certs/*.gram`, so this file builds without it. Lower bounds such as `lower_quartic` and
`box_lower` come from `realfp_sos.py --lower` (or `realfp sos --lower` / `realfp.SOS.lower_bound`
in Python): the best `γ` with `p - γ` SOS, rounded down to 6 digits.

    cd RealFPMathlib && lake lean RealFPMathlib/Examples/SOSGram.lean
-/
import RealFPMathlib.SOS.Tactic

namespace RealFP.Examples.SOSGram

/-- `2xy ≤ x² + y²` with an inline Gram certificate (basis `y - x`, `Q = [1]`). -/
theorem two_mul_le (x y : ℝ) : 2 * x * y ≤ x ^ 2 + y ^ 2 := by
  realfp_sos (cert := "realfp-sos-gram 1
qc 1
eps 0
gram -
b 1@0,1 -1@1
q 0 0 1")

/-- A lower bound of a quartic (the minimum is `-5/4`, at `x² = 3/2`); `γ` found by `--lower`. -/
theorem lower_quartic (x : ℝ) : -125001 / 100000 ≤ x ^ 4 - 3 * x ^ 2 + 1 := by
  realfp_sos (cert := "sos_certs/lower_quartic.gram") (float := true)

/-- A lower bound on a box: `x³ + y³ - 3xy ≥ -1.00001` on `[0, 2]²` (the minimum `-1` is at
`(1, 1)`, inside the box); Putinar/Schmüdgen certificate with products of two constraints. -/
theorem box_lower : ∀ x ∈ Set.Icc (0 : ℝ) 2, ∀ y ∈ Set.Icc (0 : ℝ) 2,
    -100001 / 100000 ≤ x ^ 3 + y ^ 3 - 3 * x * y := by
  realfp_sos (cert := "sos_certs/box_lower.gram") (float := true)

/-- A strict inequality (`eps > 0`). -/
theorem strict (x : ℝ) : 0 < x ^ 4 - x + 1 := by
  realfp_sos (cert := "sos_certs/strict.gram") (float := true)

/-- AM–GM for four reals. -/
theorem amgm4 (a b c d : ℝ) : 4 * a * b * c * d ≤ a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 := by
  realfp_sos (cert := "sos_certs/amgm4.gram") (float := true)

/-- Schur's inequality of degree 4. -/
theorem schur4 (x y z : ℝ) :
    0 ≤ x ^ 2 * (x - y) * (x - z) + y ^ 2 * (y - x) * (y - z) + z ^ 2 * (z - x) * (z - y) := by
  realfp_sos (cert := "sos_certs/schur4.gram") (float := true)

/-- Cauchy–Schwarz in `ℝ⁴`. -/
theorem cauchy_schwarz4 (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ) :
    (a₁ * b₁ + a₂ * b₂ + a₃ * b₃ + a₄ * b₄) ^ 2
      ≤ (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2) * (b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2 + b₄ ^ 2) := by
  realfp_sos (cert := "sos_certs/cs4.gram") (float := true)

/-- The Motzkin polynomial, with the multiplier `1 + x² + y²` (`--mult 1`) and facial
reduction at its zeros `(±1, ±1)`: the Gram basis is then a set of polynomials, not monomials. -/
theorem motzkin (x y : ℝ) : 0 ≤ x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 - 3 * x ^ 2 * y ^ 2 + 1 := by
  realfp_sos (cert := "sos_certs/motzkin.gram") (float := true) (args := "--mult 1")

/-- AM–GM for six reals (Hurwitz). Compare `Examples/SOS.lean`'s exact `hurwitz6`. -/
theorem hurwitz6 (a b c d e f : ℝ) :
    6 * a * b * c * d * e * f ≤ a ^ 6 + b ^ 6 + c ^ 6 + d ^ 6 + e ^ 6 + f ^ 6 := by
  realfp_sos (cert := "sos_certs/hurwitz6.gram") (float := true)

/-- A dense quartic-variable sextic (`1 + Σ xᵢ⁶ +` six random squares): one `35 × 35` Gram
block with no zeros to reduce. The Gram certificate is 5.5 kB; the exact `LDLᵀ` one
(`dense4_exact`, `sos_certs/dense4.cert`) is 44 kB. -/
theorem dense4 (a b c d : ℝ) :
    0 ≤ 1 + 4 * d ^ 4 - 4 * d ^ 5 + 10 * d ^ 6 - 4 * c * d ^ 2 + 10 * c * d ^ 3 + 4 * c * d ^ 4 - 8 * c * d ^ 5 + 10 * c ^ 2 + 4 * c ^ 2 * d + 5 * c ^ 2 * d ^ 2 - 4 * c ^ 2 * d ^ 3 + 8 * c ^ 2 * d ^ 4 + 2 * c ^ 4 + 4 * c ^ 4 * d + 2 * c ^ 6 + 8 * b * d ^ 3 - 8 * b * d ^ 4 - 8 * b * c - 4 * b * c * d - 8 * b * c * d ^ 2 - 2 * b * c ^ 2 - 4 * b * c ^ 2 * d - 2 * b * c ^ 4 + 8 * b ^ 2 + 4 * b ^ 2 * d ^ 2 - 4 * b ^ 2 * d ^ 4 - 8 * b ^ 2 * c - 2 * b ^ 2 * c * d ^ 2 + 4 * b ^ 2 * c * d ^ 3 + 9 * b ^ 2 * c ^ 2 + 8 * b ^ 3 - 4 * b ^ 3 * d - 8 * b ^ 3 * c + 4 * b ^ 4 + b ^ 4 * d ^ 2 - 8 * b ^ 4 * c + 4 * b ^ 4 * c ^ 2 + b ^ 6 + 4 * a * d ^ 2 - 2 * a * d ^ 3 - 2 * a * c - 8 * a * c * d ^ 2 + 4 * a * b * c * d + 8 * a * b * c ^ 2 - 8 * a * b ^ 2 * c - 8 * a * b ^ 2 * c * d ^ 2 - 8 * a * b ^ 3 * c + 8 * a * b ^ 3 * c ^ 2 + a ^ 2 - 8 * a ^ 2 * d ^ 3 - 8 * a ^ 2 * d ^ 4 - 4 * a ^ 2 * c - 12 * a ^ 2 * c * d + 8 * a ^ 2 * c * d ^ 2 + 5 * a ^ 2 * c ^ 2 - 8 * a ^ 2 * b + 8 * a ^ 2 * b * d ^ 2 + 8 * a ^ 2 * b * c * d ^ 2 + 4 * a ^ 2 * b ^ 2 * d + 4 * a ^ 2 * b ^ 2 * c ^ 2 + 4 * a ^ 2 * b ^ 4 + 4 * a ^ 3 * c * d - 4 * a ^ 3 * c * d ^ 2 - 8 * a ^ 3 * b ^ 3 + 4 * a ^ 4 + 4 * a ^ 4 * d ^ 2 + 8 * a ^ 4 * b ^ 2 - 4 * a ^ 5 * b + 2 * a ^ 6 := by
  realfp_sos (cert := "sos_certs/dense4.gram") (float := true)

/-- `dense4` with the exact certificate, by `native_decide` (`decide +kernel` runs out of heartbeats). -/
theorem dense4_exact (a b c d : ℝ) :
    0 ≤ 1 + 4 * d ^ 4 - 4 * d ^ 5 + 10 * d ^ 6 - 4 * c * d ^ 2 + 10 * c * d ^ 3 + 4 * c * d ^ 4 - 8 * c * d ^ 5 + 10 * c ^ 2 + 4 * c ^ 2 * d + 5 * c ^ 2 * d ^ 2 - 4 * c ^ 2 * d ^ 3 + 8 * c ^ 2 * d ^ 4 + 2 * c ^ 4 + 4 * c ^ 4 * d + 2 * c ^ 6 + 8 * b * d ^ 3 - 8 * b * d ^ 4 - 8 * b * c - 4 * b * c * d - 8 * b * c * d ^ 2 - 2 * b * c ^ 2 - 4 * b * c ^ 2 * d - 2 * b * c ^ 4 + 8 * b ^ 2 + 4 * b ^ 2 * d ^ 2 - 4 * b ^ 2 * d ^ 4 - 8 * b ^ 2 * c - 2 * b ^ 2 * c * d ^ 2 + 4 * b ^ 2 * c * d ^ 3 + 9 * b ^ 2 * c ^ 2 + 8 * b ^ 3 - 4 * b ^ 3 * d - 8 * b ^ 3 * c + 4 * b ^ 4 + b ^ 4 * d ^ 2 - 8 * b ^ 4 * c + 4 * b ^ 4 * c ^ 2 + b ^ 6 + 4 * a * d ^ 2 - 2 * a * d ^ 3 - 2 * a * c - 8 * a * c * d ^ 2 + 4 * a * b * c * d + 8 * a * b * c ^ 2 - 8 * a * b ^ 2 * c - 8 * a * b ^ 2 * c * d ^ 2 - 8 * a * b ^ 3 * c + 8 * a * b ^ 3 * c ^ 2 + a ^ 2 - 8 * a ^ 2 * d ^ 3 - 8 * a ^ 2 * d ^ 4 - 4 * a ^ 2 * c - 12 * a ^ 2 * c * d + 8 * a ^ 2 * c * d ^ 2 + 5 * a ^ 2 * c ^ 2 - 8 * a ^ 2 * b + 8 * a ^ 2 * b * d ^ 2 + 8 * a ^ 2 * b * c * d ^ 2 + 4 * a ^ 2 * b ^ 2 * d + 4 * a ^ 2 * b ^ 2 * c ^ 2 + 4 * a ^ 2 * b ^ 4 + 4 * a ^ 3 * c * d - 4 * a ^ 3 * c * d ^ 2 - 8 * a ^ 3 * b ^ 3 + 4 * a ^ 4 + 4 * a ^ 4 * d ^ 2 + 8 * a ^ 4 * b ^ 2 - 4 * a ^ 5 * b + 2 * a ^ 6 := by
  realfp_sos (cert := "sos_certs/dense4.cert") (native := true)

end RealFP.Examples.SOSGram
