/-
Floating-point LP certificates (`docs/LP.md`, phase 2): Neumaier–Shcherbina bounds from binary64
dual vectors, checked by `native_decide`.

* `rand500`, `rand1000`, `rand2000`, `rand5000`: random packing LPs `RealFP.LP.F.randomLP`
  (generated inside Lean; `lp/gen_float_bench.py` writes the same data for the tool).
* `mixed150`: signed decimal data with equality rows, box `[-5, 5]` (`lpdata/mixed150.lp`):
  upper and lower bound.
* `infeas60`: infeasibility (`lpdata/infeas60.lp`).

The certificates (`lpdata/*.cert`, 16 hex digits per float) came from `lp/realfp_lp.py` (HiGHS);
`realfp_lp` reruns the tool when a file is missing.
-/
import RealFPMathlib.LP.FloatTactic

namespace RealFP.Examples.LPFloat

open RealFP.LP.F

/-! ### The checker directly: `le_of_check` + `native_decide` -/

def rand500 : RatLP := randomLP 500 500 10 5

theorem rand500_check :
    check rand500 (certFloats (include_str "lpdata/rand500.cert")) (4036159471681 / 10000000000) =
      true := by native_decide

/-- `max c·x ≤ 403.6159471681` over the 500 × 500 packing LP (25 000 nonzeros). -/
theorem rand500_bound (x : ℕ → ℝ) (hb : rand500.inBox x) (hf : rand500.feasible x) :
    rand500.objVal x ≤ 403.6159471681 := by
  refine (le_of_check rand500_check hb hf).trans (le_of_eq ?_)
  norm_num

/-! ### The tactic -/

theorem rand500_tac : ∀ x, rand500.inBox x → rand500.feasible x →
    rand500.objVal x ≤ 403.6159471681 := by
  realfp_lp (cert := "lpdata/rand500.cert")

def rand1000 : RatLP := randomLP 1000 1000 10 7

theorem rand1000_bound : ∀ x, rand1000.inBox x → rand1000.feasible x →
    rand1000.objVal x ≤ 344.7489253617 := by
  realfp_lp (cert := "lpdata/rand1000.cert")

def rand2000 : RatLP := randomLP 2000 2000 20 9

theorem rand2000_bound : ∀ x, rand2000.inBox x → rand2000.feasible x →
    rand2000.objVal x ≤ 677.5485112117 := by
  realfp_lp (cert := "lpdata/rand2000.cert")

def rand5000 : RatLP := randomLP 5000 5000 50 13

theorem rand5000_bound : ∀ x, rand5000.inBox x → rand5000.feasible x →
    rand5000.objVal x ≤ 1715.039929658 := by
  realfp_lp (cert := "lpdata/rand5000.cert")

/-! ### Data from a file: signed decimals, equality rows -/

def mixed150 : RatLP := parse (include_str "lpdata/mixed150.lp")

theorem mixed150_upper : ∀ x, mixed150.inBox x → mixed150.feasible x →
    mixed150.objVal x ≤ 263.58782795 := by
  realfp_lp (cert := "lpdata/mixed150_le.cert")

theorem mixed150_lower : ∀ x, mixed150.inBox x → mixed150.feasible x →
    -318.22415742 ≤ mixed150.objVal x := by
  realfp_lp (cert := "lpdata/mixed150_ge.cert")

/-! ### Infeasibility -/

def infeas60 : RatLP := parse (include_str "lpdata/infeas60.lp")

theorem infeas60_empty : ¬ ∃ x, infeas60.inBox x ∧ infeas60.feasible x := by
  realfp_lp (cert := "lpdata/infeas60.cert")

end RealFP.Examples.LPFloat
