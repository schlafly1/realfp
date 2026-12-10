/-
Tests for `realfp_lp`'s float mode on hypothesis-style goals (`docs/LP.md`, phase 2b): real
variables, linear hypotheses in the context, goal `≤` / `<` / `≥` / `>` / `False`. Every
certificate is inline (no tool needed). Covered: strict and reversed goals, equality and
conjunction hypotheses, unused hypotheses, signed boxes, infeasibility, the automatic choice
of float mode from the certificate, the fallback to exact mode when a box is missing,
`=` goals (exact only), and rejected certificates. The checks use `native_decide`, so the tests
live under `RealFP.Examples` (the axiom audit allows compiler trust only there).
-/
import RealFPMathlib.LP.Tactic

namespace RealFP.Examples.LPFloatHypsTests

set_option linter.unusedVariables false

-- `≤`: multiplier 1 on `h₃` plus the box term 3 · 6
theorem le2 (x y : ℝ) (h₁ : x ≤ 4) (h₂ : 2 * y ≤ 12) (h₃ : 3 * x + 2 * y ≤ 18)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 3 * x + 5 * y ≤ 36 := by
  realfp_lp (float := true) (cert := "y 0000000000000000 0000000000000000 3ff0000000000000 0000000000000000 0000000000000000")

-- the same certificate is recognised as a float one without `(float := true)`
example (x y : ℝ) (h₁ : x ≤ 4) (h₂ : 2 * y ≤ 12) (h₃ : 3 * x + 2 * y ≤ 18)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 3 * x + 5 * y ≤ 36 := by
  realfp_lp (cert := "y 0000000000000000 0000000000000000 3ff0000000000000 0000000000000000 0000000000000000")

-- `realfp-lpf-cert` file format, inline
example (x y : ℝ) (h₁ : x ≤ 4) (h₂ : 2 * y ≤ 12) (h₃ : 3 * x + 2 * y ≤ 18)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 3 * x + 5 * y ≤ 36 := by
  realfp_lp (cert := "realfp-lpf-cert 1\nsense le\nbound 36\ny 0000000000000000 0000000000000000 3ff0000000000000 0000000000000000 0000000000000000\n")

-- strict goal (float mode reads strict hypotheses as `≤`, so the bound must be strictly below)
example (x y : ℝ) (h₁ : x ≤ 4) (h₂ : 2 * y ≤ 12) (h₃ : 3 * x + 2 * y < 18)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 3 * x + 5 * y < 36.001 := by
  realfp_lp (float := true) (cert := "y 0000000000000000 0000000000000000 3ff0000000000000 0000000000000000 0000000000000000")

-- `≥` with a signed box
example (x y z : ℝ) (h₁ : x + y + z ≥ 3) (hx : -2 ≤ x) (hy : -2 ≤ y) (hz : -2 ≤ z)
    (ux : x ≤ 5) (uy : y ≤ 5) (uz : z ≤ 5) : 2 * x + 2 * y + 2 * z ≥ 5.9999999 := by
  realfp_lp (float := true) (cert := "y 4000000000000000 0000000000000000 0000000000000000 0000000000000000 0000000000000000 0000000000000000 0000000000000000")

-- `>` with decimals; the hypothesis `x + y ≥ 1.5 ∧ x ≤ 1` gives two rows
example (x y : ℝ) (h₁ : x + y ≥ 1.5 ∧ x ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (uy : y ≤ 1) :
    x + y + 0.25 > 1.7 := by
  realfp_lp (float := true) (cert := "y 3ff0000000000000 0000000000000000 0000000000000000 0000000000000000 0000000000000000")

-- infeasible hypotheses
example (x y : ℝ) (h₁ : x + y ≤ 1) (h₂ : 1 ≤ x) (h₃ : 1 ≤ y) (h4 : x ≤ 5) (h5 : y ≤ 5) : False := by
  realfp_lp (float := true) (cert := "y 3ff0000000000000 3ff0000000000000 3ff0000000000000 0000000000000000 0000000000000000")

-- equality hypothesis with a negative multiplier
example (x y : ℝ) (h₁ : x - y = 1) (hx : -3 ≤ x) (ux : x ≤ 3) (hy : -3 ≤ y) (uy : y ≤ 3) :
    y ≤ 2.0000001 := by
  realfp_lp (float := true) (cert := "y bff0000000000000 0000000000000000 0000000000000000 0000000000000000 0000000000000000")

-- three variables, equality row, unused rows, inexact multipliers 1/3 and 2/3 (rounded)
example (a b c : ℝ) (h1 : a + 2 * b - c ≤ 3) (h2 : 0.5 * c + a = 2) (h3 : b - c ≥ -1)
    (h4 : a + b + c ≤ 7) (la : -1 ≤ a) (ua : a ≤ 2) (lb : -1 ≤ b) (ub : b ≤ 2) (lc : -1 ≤ c)
    (uc : c ≤ 2) : a + b ≤ 3.5 := by
  realfp_lp (float := true) (cert := "y 3fd5555555555555 3fe5555555555555 0000000000000000 0000000000000000 0000000000000000 0000000000000000 0000000000000000 0000000000000000 0000000000000000 0000000000000000")

-- no upper bound for `y`: float mode falls back to exact mode (with an info message)
example (x y : ℝ) (h₁ : x ≤ 4) (h₃ : 3 * x + 2 * y ≤ 18) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    3 * x ≤ 12 := by
  realfp_lp (float := true) (cert := "y 3 0 0 0")

-- `=` goals stay in exact mode (two certificate lines)
example (x y : ℝ) (h₁ : x + y ≤ 2) (h₂ : x + y ≥ 2) (h3 : 0 ≤ x) (h4 : x ≤ 2) (h5 : 0 ≤ y)
    (h6 : y ≤ 2) : x + y = 2 := by
  realfp_lp (cert := "realfp-lp-cert 1\ny 1 0 0 0 0 0\ny 0 1 0 0 0 0\n")

/-! ### Rejections -/

-- too strong a goal: the certificate gives 36
example (x y : ℝ) (h₁ : x ≤ 4) (h₂ : 2 * y ≤ 12) (h₃ : 3 * x + 2 * y ≤ 18)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : True := by
  fail_if_success
    have : 3 * x + 5 * y ≤ 35.9 := by
      realfp_lp (float := true) (cert := "y 0000000000000000 0000000000000000 3ff0000000000000 0000000000000000 0000000000000000")
  trivial

-- strict goal exactly at the bound
example (x y : ℝ) (h₁ : x ≤ 4) (h₂ : 2 * y ≤ 12) (h₃ : 3 * x + 2 * y ≤ 18)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : True := by
  fail_if_success
    have : 3 * x + 5 * y < 36 := by
      realfp_lp (float := true) (cert := "y 0000000000000000 0000000000000000 3ff0000000000000 0000000000000000 0000000000000000")
  trivial

-- negative multiplier on an inequality
example (x y : ℝ) (h₁ : x ≤ 4) (h₂ : 2 * y ≤ 12) (h₃ : 3 * x + 2 * y ≤ 18)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : True := by
  fail_if_success
    have : 3 * x + 5 * y ≤ 100 := by
      realfp_lp (float := true) (cert := "y bff0000000000000 0000000000000000 0000000000000000 0000000000000000 0000000000000000")
  trivial

-- not a Farkas certificate (bound 0, not < 0)
example (x y : ℝ) (h₁ : x + y ≤ 2) (h₂ : 1 ≤ x) (h₃ : 1 ≤ y) (h4 : x ≤ 5) (h5 : y ≤ 5) : True := by
  fail_if_success
    have : False := by
      realfp_lp (float := true) (cert := "y 3ff0000000000000 3ff0000000000000 3ff0000000000000 0000000000000000 0000000000000000")
  trivial

-- since lp2 a float certificate no longer needs a box: `y` has no upper bound, and its reduced
-- cost `0 - 0 = 0` is `≤ 0` (before lp2 this certificate was rejected)
example (x y : ℝ) (h₁ : x ≤ 4) (h₃ : 3 * x + 2 * y ≤ 18) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    3 * x ≤ 12 := by
  realfp_lp (cert := "y 4008000000000000 0000000000000000 0000000000000000 0000000000000000")

-- … but the sign condition is checked: with the objective `3 x + y` the reduced cost of the
-- unbounded `y` is `1 - 0 > 0`: rejected
example (x y : ℝ) (h₁ : x ≤ 4) (h₃ : 3 * x + 2 * y ≤ 18) (hx : 0 ≤ x) (hy : 0 ≤ y) : True := by
  fail_if_success
    have : 3 * x + y ≤ 12 := by
      realfp_lp (float := true) (cert := "y 4008000000000000 0000000000000000 0000000000000000 0000000000000000")
  trivial

-- an exact certificate with `(float := true)` (the box is present)
example (x y : ℝ) (h₁ : x ≤ 4) (h₂ : 2 * y ≤ 12) (h₃ : 3 * x + 2 * y ≤ 18)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : True := by
  fail_if_success
    have : 3 * x + 5 * y ≤ 36 := by
      realfp_lp (float := true) (cert := "y 0 0 1 0 0")
  trivial

-- `=` goals have no float mode
example (x y : ℝ) (h₁ : x + y ≤ 2) (h₂ : x + y ≥ 2) (h3 : 0 ≤ x) (h4 : x ≤ 2) (h5 : 0 ≤ y)
    (h6 : y ≤ 2) : True := by
  fail_if_success
    have : x + y = 2 := by realfp_lp (float := true) (cert := "y 1 0 0 0 0 0")
  trivial

end RealFP.Examples.LPFloatHypsTests
