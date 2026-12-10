/-
Block-diagonal SDP bounds (`realfp_sdp` on `RatBSDP`, `docs/SDP.md`, "Multi-block SDPs").

* `b2`: two blocks, a `2 × 2` matrix and a `1 × 1` block (a nonnegative scalar, i.e. an LP
  variable): `max 2 X₀[0,1] + X₁/2` with `tr X₀ + X₁ = 1` has optimum `1`, minimum `-1`.
* `c5x3`: three copies of the max-cut relaxation of the 5-cycle, one per block: `3 · 4.5225…`
  (exact checker, `decide +kernel`, standard axioms only).
* `binf`: an infeasible block SDP (`X₀ + X₁ = -1` with both `⪰ 0`), both checkers.
* `rg20`: twenty independent 12-vertex random max-cut relaxations as 20 blocks of size 12
  (float checker), against the same problem as one `240 × 240` block (`rg20one`): the block
  check costs `Σ nₖ³` instead of `(Σ nₖ)³`.

Certificates (`sdpdata/*.cert`) came from `sdp/realfp_sdp.py`; nothing from the tool is trusted.
-/
import RealFPMathlib.SDP.Tactic

namespace RealFP.Examples.SDPBlock

open RealFP.SDP

/-- Two blocks: `X₀` (`2 × 2`) and `X₁` (`1 × 1`). -/
def b2 : RatBSDP := parseB "realfp-sdp-data 1
blocks 2 1
obj 0:0:1:1 1:0:0:1/2
row eq 1 0:0:0:1 0:1:1:1 1:0:0:1
row le 3 0:0:0:1
"

theorem b2_le : ∀ X : b2.Mat, (∀ k, (X k).PosSemidef) → b2.feasible X → b2.objVal X ≤ 1.0001 := by
  realfp_sdp (cert := "sdpdata/b2_le.cert")

theorem b2_ge : ∀ X : b2.Mat, (∀ k, (X k).PosSemidef) → b2.feasible X → -1.0001 ≤ b2.objVal X := by
  realfp_sdp (float := true) (cert := "sdpdata/b2_ge.sdpf.cert")

/-- Three blocks, each the Goemans–Williamson relaxation of `C₅`. -/
def c5x3 : RatBSDP := maxcutBlocks 3 5 (cycle 5)

theorem c5x3_le : ∀ X : c5x3.Mat, (∀ k, (X k).PosSemidef) → c5x3.feasible X →
    c5x3.objVal X ≤ 13.568 := by
  realfp_sdp (cert := "sdpdata/c5x3.cert")

/-- `X₀ + X₁ = -1` has no solution with `X₀, X₁ ⪰ 0`. -/
def binf : RatBSDP := parseB "realfp-sdp-data 1
blocks 1 1
row eq -1 0:0:0:1 1:0:0:1
"

theorem binf_float : ¬ ∃ X : binf.Mat, (∀ k, (X k).PosSemidef) ∧ binf.feasible X := by
  realfp_sdp (float := true) (cert := "sdpdata/binf.sdpf.cert")

theorem binf_exact : ¬ ∃ X : binf.Mat, (∀ k, (X k).PosSemidef) ∧ binf.feasible X := by
  realfp_sdp (float := false) (cert := "sdpdata/binf.cert")

/-! ### Many blocks against one big block -/

/-- Twenty random 12-vertex graphs, one max-cut relaxation per block. -/
def rg20 : RatBSDP := Id.run do
  let mut D : RatBSDP := ⟨#[], [], #[], #[], #[]⟩
  for k in [0:20] do
    let G := maxcut 12 (randomGraph 12 40 (k + 1))
    D := ⟨D.sizes.push 12, D.obj ++ G.obj.map ((k : Nat), ·), D.rows ++ G.rows.map (·.map ((k : Nat), ·)),
      D.rhs ++ G.rhs, D.isEq ++ G.isEq⟩
  return D

set_option maxRecDepth 4000 in
theorem rg20_le : ∀ X : rg20.Mat, (∀ k, (X k).PosSemidef) → rg20.feasible X →
    rg20.objVal X ≤ 422.4 := by
  realfp_sdp (cert := "sdpdata/rg20.sdpf.cert")

/-- The same problem as a single `240 × 240` block (the disjoint union of the graphs). -/
def rg20one : RatSDP := Id.run do
  let mut es : List (Nat × Nat) := []
  for k in [0:20] do
    es := es ++ (randomGraph 12 40 (k + 1)).map fun (a, b) => (12 * k + a, 12 * k + b)
  return maxcut 240 es

theorem rg20one_le : ∀ X : rg20one.Mat, X.PosSemidef → rg20one.feasible X →
    rg20one.objVal X ≤ 422.4 := by
  realfp_sdp (cert := "sdpdata/rg20one.sdpf.cert")

end RealFP.Examples.SDPBlock
