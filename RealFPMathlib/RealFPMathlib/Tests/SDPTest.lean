/-
Tests for the SDP certificates (`RealFPMathlib.SDP`, `docs/SDP.md` phase 3): goal shapes, both
checkers, `≤`/`≥`/`=` rows, infeasibility, rejection of bad certificates, and the parsers.
Certificates are inline (no tool needed). The float checks use `native_decide`, so the tests
live under `RealFP.Examples` (the axiom audit allows compiler trust only there).
-/
import RealFPMathlib.SDP.Tactic

namespace RealFP.Examples.SDPTests

open RealFP.SDP

/-- `max 2X₀₁ + 2X₁₂`, `tr X = 1` (`√2`), as a structure literal (kernel-reducible). -/
def q3 : RatSDP :=
  { n := 3, obj := [(0, 1, 1), (1, 2, 1)], rows := #[[(0, 0, 1), (1, 1, 1), (2, 2, 1)]],
    rhs := #[1], isEq := #[true] }

def q3cert : String := "realfp-sdp-cert 1
lambda -1/57144082
y 1236734/874503
mu 1"

def q3fcert : String := "realfp-sdpf-cert 1
lambda be52ca42a06fe8f8
y 3ff6a09e65988239
mu 1"

-- exact (decide +kernel) and float (native_decide), all goal shapes
theorem q3_le : ∀ X : q3.Mat, X.PosSemidef → q3.feasible X → q3.objVal X ≤ 1.4143 := by
  realfp_sdp (cert := "realfp-sdp-cert 1
lambda -1/57144082
y 1236734/874503
mu 1")
theorem q3_lt : ∀ X : q3.Mat, X.PosSemidef → q3.feasible X → q3.objVal X < 1.4143 := by
  realfp_sdp (cert := "realfp-sdp-cert 1
lambda -1/57144082
y 1236734/874503
mu 1")
theorem q3_ge : ∀ X : q3.Mat, X.PosSemidef → q3.feasible X → q3.objVal X ≥ -1.4143 := by
  realfp_sdp (cert := "realfp-sdp-cert 1
lambda -1/57144082
y 1236734/874503
mu 1")
theorem q3_le_f : ∀ X : q3.Mat, X.PosSemidef → q3.feasible X → q3.objVal X ≤ ((1.4143 : ℚ) : ℝ) := by
  realfp_sdp (cert := "realfp-sdpf-cert 1
lambda be52ca42a06fe8f8
y 3ff6a09e65988239
mu 1")
theorem q3_lt_f : ∀ X : q3.Mat, X.PosSemidef → q3.feasible X → q3.objVal X < 1.4143 := by
  realfp_sdp (cert := "realfp-sdpf-cert 1
lambda be52ca42a06fe8f8
y 3ff6a09e65988239
mu 1")
theorem q3_ge_f : ∀ X : q3.Mat, X.PosSemidef → q3.feasible X → -1.4143 ≤ q3.objVal X := by
  realfp_sdp (cert := "realfp-sdpf-cert 1
lambda be52ca42a06fe8f8
y 3ff6a09e65988239
mu 1")
-- a loose bound with `λ ≥ 0` needs no `mu`: `y = 2`, `Z = 2I - A ≻ 0.5 I`
theorem q3_loose : ∀ X : q3.Mat, X.PosSemidef → q3.feasible X → q3.objVal X ≤ 2 := by
  realfp_sdp (cert := "realfp-sdp-cert 1
lambda 1/2
y 2")

-- the checker directly
theorem q3_chk : checkFLt q3 (RealFP.LP.F.parseFloats "3ff6a09e65988239")
    (Float.ofBits 0xbe52ca42a06fe8f8) #[1] 1.4143 = true := by native_decide
example (X : q3.Mat) (hX : X.PosSemidef) (hf : q3.feasible X) : q3.objVal X < (1.4143 : ℚ) :=
  lt_of_checkFLt q3_chk hX hf

/-- Mixed rows: `max X₀₀ - 2X₀₂ + 2X₁₁` with `tr X ≤ 2`, `X₂₂ ≥ 1/2`, `X₀₁ = 0`. -/
def mix3 : RatSDP := parse "realfp-sdp-data 1
size 3
obj 0:0:1 0:2:-1 1:1:2
row le 2 0:0:1 1:1:1 2:2:1
row ge 1/2 2:2:1
row eq 0 0:1:1
"

theorem mix3_le : ∀ X : mix3.Mat, X.PosSemidef → mix3.feasible X → mix3.objVal X ≤ 3.5001 := by
  realfp_sdp (quiet := true) (cert := "realfp-sdp-cert 1
lambda -1/38548408
y 2 1 0
mu 1 0 0")
theorem mix3_ge : ∀ X : mix3.Mat, X.PosSemidef → mix3.feasible X → -1.2361 ≤ mix3.objVal X := by
  realfp_sdp (quiet := true) (cert := "realfp-sdp-cert 1
lambda -2/74094837
y 483365/782101 0 0
mu 1 0 0")

/-- Infeasible: `X₀₀ + X₁₁ ≤ -1`. -/
def inf3 : RatSDP :=
  { n := 3, obj := [(0, 1, 1)], rows := #[[(0, 0, 1), (1, 1, 1)], [(2, 2, 1)]],
    rhs := #[-1, 1], isEq := #[false, true] }

theorem inf3_q : ¬ ∃ X : inf3.Mat, X.PosSemidef ∧ inf3.feasible X := by
  realfp_sdp (cert := "realfp-sdp-cert 1
lambda 56284953/86087366
y 933476/564439 381583/583628")
theorem inf3_f : ¬ ∃ X : inf3.Mat, X.PosSemidef ∧ inf3.feasible X := by
  realfp_sdp (cert := "realfp-sdpf-cert 1
lambda 3fe4ec07251883fd
y 3ffa7603966a7606 3fe4ec072df97f5d")

/-! ### Rejected certificates -/

example : True := by
  -- bound too tight (the true optimum is √2 ≈ 1.41421356)
  fail_if_success
    have : ∀ X : q3.Mat, X.PosSemidef → q3.feasible X → q3.objVal X ≤ 1.4142 := by
      realfp_sdp (cert := "realfp-sdp-cert 1
lambda -1/57144082
y 1236734/874503
mu 1")
  fail_if_success
    have : ∀ X : q3.Mat, X.PosSemidef → q3.feasible X → q3.objVal X ≤ 1.4142 := by
      realfp_sdp (cert := "realfp-sdpf-cert 1
lambda be52ca42a06fe8f8
y 3ff6a09e65988239
mu 1")
  -- `λ` above `λ_min(Z)` (`Z = √2 I - A` is singular)
  fail_if_success
    have : ∀ X : q3.Mat, X.PosSemidef → q3.feasible X → q3.objVal X ≤ 2 := by
      realfp_sdp (cert := "realfp-sdp-cert 1
lambda 1/2
y 1236734/874503")
  fail_if_success
    have : ∀ X : q3.Mat, X.PosSemidef → q3.feasible X → q3.objVal X ≤ 2 := by
      realfp_sdp (cert := "realfp-sdpf-cert 1
lambda 3fe0000000000000
y 3ff6a09e65988239")
  -- `λ < 0` without `mu`, and a wrong `mu` (`Σ μᵢ Aᵢ = 2I ≠ I`)
  fail_if_success
    have : ∀ X : q3.Mat, X.PosSemidef → q3.feasible X → q3.objVal X ≤ 1.4143 := by
      realfp_sdp (cert := "realfp-sdp-cert 1
lambda -1/57144082
y 1236734/874503")
  fail_if_success
    have : ∀ X : q3.Mat, X.PosSemidef → q3.feasible X → q3.objVal X ≤ 1.4143 := by
      realfp_sdp (cert := "realfp-sdpf-cert 1
lambda be52ca42a06fe8f8
y 3ff6a09e65988239
mu 2")
  -- a negative multiplier on a `≤` row
  fail_if_success
    have : ∀ X : mix3.Mat, X.PosSemidef → mix3.feasible X → mix3.objVal X ≤ 100 := by
      realfp_sdp (cert := "realfp-sdp-cert 1
lambda 0
y -1 100 0")
  -- infeasibility with a nonnegative Farkas value
  fail_if_success
    have : ¬ ∃ X : q3.Mat, X.PosSemidef ∧ q3.feasible X := by
      realfp_sdp (cert := "realfp-sdp-cert 1
lambda 1
y 1")
  -- malformed certificate text, and a non-SDP goal
  fail_if_success
    have : ∀ X : q3.Mat, X.PosSemidef → q3.feasible X → q3.objVal X ≤ 2 := by
      realfp_sdp (cert := "realfp-sdp-cert 1
lambda x
y 2")
  fail_if_success
    have : (1 : ℝ) ≤ 2 := by realfp_sdp (cert := "realfp-sdp-cert 1
lambda 1
y 1")
  trivial

-- out-of-range index: `idxOk` rejects, so the checkers return `false`
def bad3 : RatSDP := { q3 with obj := [(0, 3, 1)] }
#guard !idxOk bad3
#guard !checkQ bad3 #[2] (1/2) #[] [[2, -1, 0], [-1, 2, -1], [0, -1, 2]] [] 2
#guard !checkF bad3 (RealFP.LP.F.parseFloats "4000000000000000") 0.5 #[] 2

/-! ### Parsers and generators -/

#guard (maxcut 5 (cycle 5)).stats == (5, 5, 15)
#guard (theta 5 (cycle 5)).stats == (5, 6, 25)
#guard (parse? "realfp-sdp-data 1\nsize 2\nobj 0:1:1/2\nrow ge 1 0:0:1\n").toOption.map
  (fun D => (D.n, D.b 0, D.eq 0)) == some (2, -1, false)
#guard (parse? "realfp-sdp-data 1\nsize 2\nrow eq 1 0:x:1\n").toOption.isNone
#guard (parse mix3.toText).toText == mix3.toText
#guard (certQ? q3cert).isSome && (certF? q3fcert).isSome && (certF? q3cert).isNone

end RealFP.Examples.SDPTests
