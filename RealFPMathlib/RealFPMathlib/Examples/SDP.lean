/-
SDP weak-duality bounds (`realfp_sdp`, `docs/SDP.md`, phase 3).

* `p3`: a 3 × 3 SDP from text, `λ_max` of the path `P₃` (`√2`): upper and lower bound, both
  checkers.
* `c5cut`: the Goemans–Williamson max-cut relaxation of the 5-cycle, `≤ 4.5226`
  (`25/8 + 5√5/8 ≈ 4.5225`).
* `c5theta`: the Lovász theta function of `C₅`, `ϑ(C₅) ≤ 2.23607` (`= √5`).
* A polynomial lower bound by the existing SOS checker (`realfp_sos`, a Gram-matrix SDP
  certificate checked exactly).
* Moderately large: max-cut on random graphs with 60 and 100 vertices and theta on a 40-vertex
  random graph (float checker, `native_decide`), with timings.

Certificates (`sdpdata/*.cert`) came from `sdp/realfp_sdp.py` (cvxpy + Clarabel); the tactic
reruns the tool when a file is missing. Nothing from the tool is trusted.
-/
import RealFPMathlib.SDP.Tactic
import RealFPMathlib.SOS.Tactic

namespace RealFP.Examples.SDP

open RealFP.SDP

/-! ### A small SDP from text -/

/-- `max X₀₁ + X₁₀ + X₁₂ + X₂₁` over `X ⪰ 0`, `tr X = 1`: `λ_max(A(P₃)) = √2`. -/
def p3 : RatSDP := parse "realfp-sdp-data 1
size 3
obj 0:1:1 1:2:1
row eq 1 0:0:1 1:1:1 2:2:1
"

theorem p3_le : ∀ X : p3.Mat, X.PosSemidef → p3.feasible X → p3.objVal X ≤ 1.4143 := by
  realfp_sdp (cert := "realfp-sdp-cert 1
lambda -1/57144082
y 1236734/874503
mu 1")

theorem p3_ge : ∀ X : p3.Mat, X.PosSemidef → p3.feasible X → -1.4143 ≤ p3.objVal X := by
  realfp_sdp (cert := "realfp-sdpf-cert 1
lambda be52ca42a06fe8f8
y 3ff6a09e65988239
mu 1")

/-! ### Max-cut of the 5-cycle -/

def c5cut : RatSDP := maxcut 5 (cycle 5)

theorem c5cut_exact : ∀ X : c5cut.Mat, X.PosSemidef → c5cut.feasible X →
    c5cut.objVal X ≤ 4.5226 := by
  realfp_sdp (cert := "sdpdata/c5cut.cert") (timing := true)

theorem c5cut_float : ∀ X : c5cut.Mat, X.PosSemidef → c5cut.feasible X →
    c5cut.objVal X ≤ 4.5226 := by
  realfp_sdp (cert := "sdpdata/c5cut.sdpf.cert") (float := true) (timing := true)

/-! ### Lovász theta of the 5-cycle -/

def c5theta : RatSDP := theta 5 (cycle 5)

theorem c5theta_le : ∀ X : c5theta.Mat, X.PosSemidef → c5theta.feasible X →
    c5theta.objVal X ≤ 2.23607 := by
  realfp_sdp (cert := "sdpdata/c5theta.cert") (timing := true)

/-! ### Polynomial lower bound (SOS / Gram-matrix certificate, `realfp_sos`)

`x⁴ - 4x ≥ -3` (tight at `x = 1`): `x⁴ - 4x + 3 = (x² - 1)² + 2 (x - 1)²`, found by the SOS
tool's Gram SDP and checked exactly. -/
theorem quartic_lb (x : ℝ) : -3 ≤ x ^ 4 - 4 * x := by
  realfp_sos (cert := "realfp-sos-cert 1
qc 1
eps 0
block -
sq 1 1@2 -1@
sq 2 1@1 -1@")

/-! ### Moderately large (float checker) -/

def cut60 : RatSDP := maxcut 60 (randomGraph 60 20 7)

theorem cut60_le : ∀ X : cut60.Mat, X.PosSemidef → cut60.feasible X →
    cut60.objVal X ≤ 258.7124 := by
  realfp_sdp (cert := "sdpdata/cut60.sdpf.cert") (timing := true)

def cut100 : RatSDP := maxcut 100 (randomGraph 100 10 3)

theorem cut100_le : ∀ X : cut100.Mat, X.PosSemidef → cut100.feasible X →
    cut100.objVal X ≤ 358.8512 := by
  realfp_sdp (cert := "sdpdata/cut100.sdpf.cert") (timing := true)

def th40 : RatSDP := theta 40 (randomGraph 40 30 5)

theorem th40_le : ∀ X : th40.Mat, X.PosSemidef → th40.feasible X →
    th40.objVal X ≤ 10.262 := by
  realfp_sdp (cert := "sdpdata/th40.sdpf.cert") (timing := true)

end RealFP.Examples.SDP
