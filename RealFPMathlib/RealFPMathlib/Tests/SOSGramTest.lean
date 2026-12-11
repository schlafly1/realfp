/-
Tests for Gram-matrix SOS certificates (`realfp-sos-gram 1`, `RealFPMathlib.SOS.Gram`,
`docs/SOS.md`): goal shapes, constraints, explicit squares mixed with Gram blocks, the checker
rejecting wrong certificates (identity, sign, indefinite or singular `Q`, asymmetric data,
strict goal without `eps`), and the parser. Certificates are inline; no tool needed. The Gram
checks use `native_decide` (so the namespace is under `RealFP.Examples`, where the axiom audit
allows it).
-/
import RealFPMathlib.SOS.Tactic

namespace RealFP.Examples.SOSGramTests
open RealFP.SOS

-- `≥` and `>` goals; `Q` off-diagonal entries are given once (`i < j`)
theorem ge_goal (x : ℝ) : x ^ 2 + 2 ≥ 2 * x := by
  realfp_sos (cert := "realfp-sos-gram 1
gram -
b 1@
b 1@1
q 0 0 2
q 0 1 -1
q 1 1 1")

theorem gt_goal (x : ℝ) : x ^ 2 + 1 > x := by
  realfp_sos (cert := "realfp-sos-gram 1
eps 1/2
gram -
b 1@
b 1@1
q 0 0 1/2
q 0 1 -1/2
q 1 1 1")

-- a box constraint as a Gram multiplier (`g₀ = x`, `g₁ = 1 - x`; `x - x² = g₀ g₁`)
theorem box_goal : ∀ x ∈ Set.Icc (0 : ℝ) 1, x ^ 2 ≤ x := by
  realfp_sos (cert := "realfp-sos-gram 1
gram 0,1
b 1@
q 0 0 1")

-- explicit squares and Gram blocks together, and a multiplier `q = 1 + x²`
theorem mixed (x y : ℝ) : 2 * x * y ≤ x ^ 2 + y ^ 2 + (x - y) ^ 2 := by
  realfp_sos (cert := "realfp-sos-gram 1
block -
sq 1 1@0,1 -1@1
gram -
b 1@0,1 -1@1
q 0 0 1")

theorem with_mult (x : ℝ) : 0 ≤ x ^ 2 := by
  realfp_sos (cert := "realfp-sos-gram 1
qc 1
qsq 1 1@1
gram -
b 1@1
b 1@2
q 0 0 1
q 1 1 1")

-- wrong identity
example (x y : ℝ) : 2 * x * y ≤ x ^ 2 + y ^ 2 := by
  fail_if_success realfp_sos (cert := "realfp-sos-gram 1
gram -
b 1@0,1 -1@1
q 0 0 2")
  realfp_sos (cert := "realfp-sos-gram 1
gram -
b 1@0,1 -1@1
q 0 0 1")

-- indefinite `Q` with the right identity: `x² + y² + 4xy` is not `≥ 0`, nor is `Q`
example : GCert.checkText "realfp-sos-gram 1
gram -
b 1@1
b 1@0,1
q 0 0 1
q 0 1 2
q 1 1 1" (.add (.add (.pow (.var 0) 2) (.pow (.var 1) 2))
      (.mul (.mul (.const 4) (.var 0)) (.var 1))) [] = false := by native_decide

-- singular `Q` (PSD but not PD) is rejected: use the exact certificate (or a smaller basis)
example (x : ℝ) : x ^ 2 + 1 ≥ 2 * x := by
  fail_if_success realfp_sos (cert := "realfp-sos-gram 1
gram -
b 1@
b 1@1
q 0 0 1
q 0 1 -1
q 1 1 1")
  realfp_sos (cert := "realfp-sos-gram 1
gram -
b 1@1 -1@
q 0 0 1")
example : GCert.checkText "realfp-sos-gram 1
gram -
b 1@1
b 1@0,1
q 0 0 1
q 0 1 -1
q 1 1 1" (.pow (.sub (.var 0) (.var 1)) 2) [] = false := by native_decide

-- a negative explicit weight, `qc ≤ 0`, and a bad header are rejected
example : GCert.checkText "realfp-sos-gram 1
block -
sq -1 1@1" (.neg (.pow (.var 0) 2)) [] = false := by native_decide
example : GCert.checkText "realfp-sos-gram 1
qc 0
gram -
b 1@1
q 0 0 1" (.const 0) [] = false := by native_decide
example : GCert.checkText "realfp-sos-cert 1
gram -
b 1@1
q 0 0 1" (.pow (.var 0) 2) [] = false := by native_decide

-- strict goal needs `eps > 0`
example (x : ℝ) : 0 < x ^ 2 + 1 := by
  fail_if_success realfp_sos (cert := "realfp-sos-gram 1
gram -
b 1@
b 1@1
q 0 0 1
q 1 1 1")
  realfp_sos (cert := "realfp-sos-gram 1
eps 1/2
gram -
b 1@
b 1@1
q 0 0 1/2
q 1 1 1")

-- parser: entries out of range, `q` before `gram`, `b` after `q` lines are fine
example : (parseGCert? "realfp-sos-gram 1\ngram -\nb 1@1\nq 0 1 1").isNone := by native_decide
example : (parseGCert? "realfp-sos-gram 1\nq 0 0 1").isNone := by native_decide
example : (parseGCert? "realfp-sos-gram 1\nqc 1\neps 0\ngram 0,1\nb 1@ 2@1,1\nq 0 0 3/4").isSome := by
  native_decide
example : (parseGCert? "realfp-sos-gram 1\ngram -\nb 1@1\nb 1@0,1\nq 1 0 5").map
    (fun c => c.grams.map (·.Q)) = some [[[0, 5], [5, 0]]] := by native_decide

-- the Gram polynomial `bᵀ Q b`
example : GramBlock.poly ⟨[], [[([1], 1)], [([0, 1], 1)]], [[1, -1], [-1, 1]]⟩ =
    Poly.norm [([2], 1), ([1, 1], -2), ([0, 2], 1)] := by native_decide

end RealFP.Examples.SOSGramTests
