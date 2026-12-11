/-
Tests for block-diagonal SDP certificates (`RatBSDP`, `RealFPMathlib/SDP/Block.lean`,
`docs/SDP.md`): goal shapes, both checkers, a `1 × 1` block, infeasibility, rejection of bad
certificates, block indices, and the parser. Certificates are inline (no tool needed). The float
checks use `native_decide`, so the tests live under `RealFP.Examples` (the axiom audit allows
compiler trust only there).
-/
import RealFPMathlib.SDP.Tactic

namespace RealFP.Examples.SDPBlockTests

open RealFP.SDP

/-- `max 2 X₀[0,1] + X₁/2` s.t. `tr X₀ + X₁ = 1`, `X₀[0,0] ≤ 3` (optimum 1, minimum -1),
    as a structure literal (kernel-reducible). -/
def b2 : RatBSDP :=
  { sizes := #[2, 1], obj := [(0, 0, 1, 1), (1, 0, 0, 1/2)],
    rows := #[[(0, 0, 0, 1), (0, 1, 1, 1), (1, 0, 0, 1)], [(0, 0, 0, 1)]],
    rhs := #[1, 3], isEq := #[true, false] }

-- exact (decide +kernel): `y = (1001/1000, 0)`, `Z₀ = 1.001 I - [[0,1],[1,0]] ≻ 1/2000 I`
theorem b2_le : ∀ X : b2.Mat, (∀ k, (X k).PosSemidef) → b2.feasible X → b2.objVal X ≤ 1.001 := by
  realfp_sdp (cert := "realfp-sdp-cert 1
lambda 1/2000
y 1001/1000 0")
theorem b2_lt : ∀ X : b2.Mat, (∀ k, (X k).PosSemidef) → b2.feasible X → b2.objVal X < 1.002 := by
  realfp_sdp (cert := "realfp-sdp-cert 1
lambda 1/2000
y 1001/1000 0")
theorem b2_ge : ∀ X : b2.Mat, (∀ k, (X k).PosSemidef) → b2.feasible X → b2.objVal X ≥ -1.001 := by
  realfp_sdp (cert := "realfp-sdp-cert 1
lambda 1/2000
y 1001/1000 0")
-- float (native_decide)
theorem b2_le_f : ∀ X : b2.Mat, (∀ k, (X k).PosSemidef) → b2.feasible X →
    b2.objVal X ≤ ((1001/1000 : ℚ) : ℝ) := by
  realfp_sdp (cert := "realfp-sdpf-cert 1
lambda 3f40624dd2f1a9fc
y 3ff004189374bc6a 0000000000000000")
theorem b2_ge_f : ∀ X : b2.Mat, (∀ k, (X k).PosSemidef) → b2.feasible X → -1.001 ≤ b2.objVal X := by
  realfp_sdp (cert := "realfp-sdpf-cert 1
lambda 3f40624dd2f1a9fc
y 3ff004189374bc6a 0000000000000000")
-- negative `λ` with the trace weights `μ = (1, 0)`
theorem b2_mu : ∀ X : b2.Mat, (∀ k, (X k).PosSemidef) → b2.feasible X → b2.objVal X ≤ 1.0001 := by
  realfp_sdp (cert := "realfp-sdp-cert 1
lambda -1/100000
y 1 0
mu 1 0")

/-- The same problem from text. -/
def b2t : RatBSDP := parseB "realfp-sdp-data 1
blocks 2 1
obj 0:0:1:1 1:0:0:1/2
row eq 1 0:0:0:1 0:1:1:1 1:0:0:1
row le 3 0:0:0:1
"

theorem b2t_le : ∀ X : b2t.Mat, (∀ k, (X k).PosSemidef) → b2t.feasible X → b2t.objVal X ≤ 1.001 := by
  realfp_sdp (quiet := true) (cert := "realfp-sdpf-cert 1
lambda 3f40624dd2f1a9fc
y 3ff004189374bc6a 0000000000000000")

/-- Infeasible: `X₀ + X₁ = -1`, both `⪰ 0` (`y = 1` gives `Z = I`, Farkas value `-1`). -/
def binf : RatBSDP :=
  { sizes := #[1, 1], obj := [], rows := #[[(0, 0, 0, 1), (1, 0, 0, 1)]], rhs := #[-1],
    isEq := #[true] }

theorem binf_q : ¬ ∃ X : binf.Mat, (∀ k, (X k).PosSemidef) ∧ binf.feasible X := by
  realfp_sdp (cert := "realfp-sdp-cert 1
lambda 1/2
y 1")
theorem binf_f : ¬ ∃ X : binf.Mat, (∀ k, (X k).PosSemidef) ∧ binf.feasible X := by
  realfp_sdp (cert := "realfp-sdpf-cert 1
lambda 3fe0000000000000
y 3ff0000000000000")

-- the theorems also apply directly
example (X : b2.Mat) (hX : ∀ k, (X k).PosSemidef) (hf : b2.feasible X) : b2.objVal X ≤ 1.001 :=
  b2_le X hX hf

/-! ### Rejections -/

-- `y = 0.9` leaves `Z₀` indefinite
example : checkBF b2 (RealFP.LP.F.parseFloats "3feccccccccccccd 0000000000000000")
    (Float.ofBits 0) #[] 1 = false := by native_decide
-- a correct `Z₀` but the bound misses
example : checkBF b2 (RealFP.LP.F.parseFloats "3ff004189374bc6a 0000000000000000")
    (Float.ofBits 0x3f40624dd2f1a9fc) #[] 1 = false := by native_decide
-- `λ < 0` without trace weights
example : checkBF b2 (RealFP.LP.F.parseFloats "3ff0000000000000 0000000000000000")
    (Float.ofBits 0xbee4f8b588e368f1) #[] 2 = false := by native_decide
-- an entry in a block that does not exist
example : RatBSDP.blkOk { b2 with obj := [(2, 0, 0, 1)] } = false := by decide
-- no blocks at all
example : checkBF { b2 with sizes := #[] } (RealFP.LP.F.parseFloats "3ff004189374bc6a 0000000000000000")
    (Float.ofBits 0x3f40624dd2f1a9fc) #[] 2 = false := by native_decide

/-! ### Parser -/

example : (parseB "realfp-sdp-data 1\nblocks 2 1\nobj 0:0:1:1 1:0:0:1/2\n").sizes = #[2, 1] := by
  native_decide
-- a single-block file reads as one block (`p:q:v` is block 0)
example : (parseB "realfp-sdp-data 1\nsize 3\nobj 0:1:1\nrow eq 1 0:0:1 1:1:1 2:2:1\n").toText =
    (RatBSDP.ofSDP (parse "realfp-sdp-data 1\nsize 3\nobj 0:1:1\nrow eq 1 0:0:1 1:1:1 2:2:1\n")).toText := by
  native_decide
example : (parseB? "realfp-sdp-data 1\nobj 0:0:1\n").toBool = false := by native_decide

end RealFP.Examples.SDPBlockTests
