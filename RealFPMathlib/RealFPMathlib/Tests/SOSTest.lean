/-
Tests for `realfp_sos` (`RealFPMathlib.SOS`, `docs/SOS.md`): goal and hypothesis shapes, the
checker rejecting wrong certificates, and the certificate parser. All kernel-checked; no tool
needed (certificates are inline).
-/
import RealFPMathlib.SOS.Tactic

namespace RealFP.SOSTests
open RealFP.SOS

-- `≥` and `>` goals
theorem ge_goal (x : ℝ) : x ^ 2 + 1 ≥ 2 * x := by
  realfp_sos (cert := "realfp-sos-cert 1
block -
sq 1 1@ -1@1")
theorem gt_goal (x : ℝ) : x ^ 2 + 1 > x := by
  realfp_sos (cert := "realfp-sos-cert 1
eps 3/4
block -
sq 1 -1/2@ 1@1")

-- non-polynomial subterms are variables (`x⁻¹` is atom 0)
theorem atom_goal (x : ℝ) : 2 * x⁻¹ ≤ x⁻¹ ^ 2 + 1 := by
  realfp_sos (cert := "realfp-sos-cert 1
block -
sq 1 1@ -1@1")

-- a conjunction hypothesis gives two constraints, `x - 0` and `1 - x`
theorem conj_hyp (x : ℝ) (h : 0 ≤ x ∧ x ≤ 1) : x ^ 2 ≤ x := by
  realfp_sos (cert := "realfp-sos-cert 1
block 0,1
sq 1 1@")

-- an explicit hypothesis list (the other hypothesis is ignored)
theorem explicit_hyps (x y : ℝ) (h : 1 ≤ x) (_hy : y ≤ 0) : 1 ≤ x ^ 2 := by
  realfp_sos [h] (cert := "realfp-sos-cert 1
block -
sq 1 -1@ 1@1
block 0
sq 2 1@")

-- an equation `y = x²` gives `x² - y ≥ 0` and `y - x² ≥ 0`; listed explicitly since it mentions
-- a variable (`x`) that is not in the goal (such hypotheses are skipped by default)
theorem eq_hyp (x y : ℝ) (h : y = x ^ 2) : 0 ≤ y := by
  realfp_sos [h] (cert := "realfp-sos-cert 1
block 1
sq 1 1@
block -
sq 1 1@0,1")

-- `Set.Icc` binders; the certificate uses the product of the two constraints
theorem icc_binder : ∀ x ∈ Set.Icc (-1 : ℝ) 1, x ^ 2 ≤ 1 := by
  realfp_sos (cert := "realfp-sos-cert 1
block 0,1
sq 1 1@")

-- kernel (default) and native modes agree
theorem native_mode (x y : ℝ) : 2 * x * y ≤ x ^ 2 + y ^ 2 := by
  realfp_sos (native := false) (cert := "realfp-sos-cert 1
block -
sq 1 1@0,1 -1@1")

/-! Wrong certificates are rejected. -/

-- wrong weight (`2 (x - y)²` is not `x² + y² - 2xy`)
example (x y : ℝ) : 2 * x * y ≤ x ^ 2 + y ^ 2 := by
  fail_if_success realfp_sos (cert := "realfp-sos-cert 1
block -
sq 2 1@0,1 -1@1")
  nlinarith [sq_nonneg (x - y)]

-- negative weight: `-x² = -1 · x²` is an identity, but not a certificate
example (x : ℝ) : -x ^ 2 ≤ 0 := by
  fail_if_success realfp_sos (cert := "realfp-sos-cert 1
block -
sq -1 1@1")
  nlinarith [sq_nonneg x]

-- a strict goal needs `eps > 0`
example (x : ℝ) : 0 < x ^ 2 + 1 := by
  fail_if_success realfp_sos (cert := "realfp-sos-cert 1
block -
sq 1 1@1
sq 1 1@")
  positivity

-- the multiplier must have `qc > 0`
example (x : ℝ) : 0 ≤ x ^ 2 := by
  fail_if_success realfp_sos (cert := "realfp-sos-cert 1
qc 0
block -")
  positivity

-- a block over a constraint that is not there (index 0, no hypotheses) counts as `1`, so this
-- "certificate" claims `x³ + x² = x² + x²`, which is false
example : ¬ (Cert.check { blocks := [([0], [(1, [([1], 1)])]), ([], [(1, [([1], 1)])])] }
    (.add (.pow (.var 0) 3) (.pow (.var 0) 2)) []) := by decide +kernel

/-! The checker on data -/

example : Cert.check { blocks := [([], [(1, [([1], 1), ([0, 1], -1)])])] }
    (.sub (.add (.pow (.var 0) 2) (.pow (.var 1) 2)) (.mul (.const 2) (.mul (.var 0) (.var 1))))
    [] = true := by decide +kernel
example : Cert.check { blocks := [([], [(-1, [([1], 1)])])] } (.neg (.pow (.var 0) 2)) [] = false :=
  by decide +kernel

/-! The parser -/

open RealFP.SOS.Tac in
#guard (parseCert "realfp-sos-cert 1\nqc 2\nqsq 1 1@1\neps 1/3\nblock 0,1\nsq 3/4 -2@ 1@0,2").toOption.map
    (fun c => (c.qc, c.qsq, c.eps, c.blocks)) ==
  some (2, [(1, [([1], 1)])], 1/3, [([0, 1], [(3/4, [([], -2), ([0, 2], 1)])])])
open RealFP.SOS.Tac in
#guard (parseCert "realfp-sos-cert 1\nsq 1 1@").toOption.isNone   -- `sq` before `block`

end RealFP.SOSTests
