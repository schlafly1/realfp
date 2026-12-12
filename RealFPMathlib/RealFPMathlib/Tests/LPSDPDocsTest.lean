/-
The Lean examples of `docs/LP.md` and `docs/SDP.md`, compiled (certificates inline, so no tool is
needed). If a doc example changes, change it here too.
-/
import RealFPMathlib

namespace RealFP.Examples.LPSDPDocs

/-! ### docs/LP.md: quick start (exact) -/

example (x y : ℝ) (_h₁ : x ≤ 4) (h₂ : 2 * y ≤ 12) (h₃ : 3 * x + 2 * y ≤ 18)
    (_hx : 0 ≤ x) (_hy : 0 ≤ y) : 3 * x + 5 * y ≤ 36 := by realfp_lp (cert := "y 0 3/2 1 0 0")
example (x y : ℝ) (h₁ : x + y ≤ 1) (h₂ : 1 ≤ x) (h₃ : 1 ≤ y) : False := by
  realfp_lp (cert := "y 1 1 1")
example (x y : ℝ) (h₁ : x < 1) (h₂ : y ≤ 2) : x + y < 3 := by realfp_lp (cert := "y 1 1")

/-! ### docs/LP.md: quick start (float) -/

open RealFP.LP.F in
def lp1 : RatLP := parse "realfp-lp-data 1
vars 2
boxall 0 10
row le 4 0:1
row le 12 1:2
row le 18 0:3 1:2
obj 0:3 1:5
"

open RealFP.LP.F in
theorem lp1_max : ∀ x, lp1.inBox x → lp1.feasible x → lp1.objVal x ≤ 36.0000001 := by
  realfp_lp (cert := "realfp-lpf-cert 1
y 0000000000000000 3ff8000000000000 3ff0000000000000")

/-! ### docs/LP.md: matrix statements -/

open RealFP.LP Matrix in
example (x : Fin 2 → ℝ)
    (hx : matOf 5 2 [[1, 0], [0, 2], [3, 2], [-1, 0], [0, -1]] *ᵥ x ≤ vecOf 5 [4, 12, 18, 0, 0]) :
    vecOf 2 [3, 5] ⬝ᵥ x ≤ (36 : ℚ) :=
  le_of_checkM (ys := [0, 3/2, 1, 0, 0]) (by decide +kernel) x hx

/-! ### docs/SDP.md: quick start -/

open RealFP.SDP

def c5cut : RatSDP := maxcut 5 (cycle 5)

theorem c5cut_le : ∀ X : c5cut.Mat, X.PosSemidef → c5cut.feasible X →
    c5cut.objVal X ≤ 4.5226 := by
  realfp_sdp (cert := "realfp-sdp-cert 1
lambda -1/99463742
y 588608/650749 588608/650749 588608/650749 588608/650749 588608/650749
mu 1 1 1 1 1")

def p3 : RatSDP := parse "realfp-sdp-data 1
size 3
obj 0:1:1 1:2:1
row eq 1 0:0:1 1:1:1 2:2:1
"
theorem p3_ge : ∀ X : p3.Mat, X.PosSemidef → p3.feasible X → -1.4143 ≤ p3.objVal X := by
  realfp_sdp (cert := "realfp-sdpf-cert 1
lambda be52ca42a06fe8f8
y 3ff6a09e65988239
mu 1")

/-! ### docs/SDP.md: polynomial bound -/

theorem quartic_lb (x : ℝ) : -3 ≤ x ^ 4 - 4 * x := by
  realfp_sos (cert := "realfp-sos-cert 1
qc 1
eps 0
block -
sq 1 1@2 -1@
sq 2 1@1 -1@")

end RealFP.Examples.LPSDPDocs
