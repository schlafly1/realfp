/-
Mathlib-free and precompiled: a tiny LP built from rows with `IntLP.ofRows`, checked by
`native_decide` against a sparse certificate (`ys idx:hex ...`, read by `certsOf`).

The LP: `0 ≤ x₀, x₁ ≤ 1`, rows `x₀ + x₁ ≤ 1` and `-x₀ - x₁ ≤ -2`. Infeasible.
-/
import RealFPIntLP
import RealFPLPITree
import RealFPLPBatch

namespace LPPre

open RealFP.LP.F

/-- The two rows. -/
def rows : Array IRow := #[
  { es := [(0, 1, 1), (1, 1, 1)], lo := 1, hi := 1 },
  { es := [(0, -1, -1), (1, -1, -1)], lo := -2, hi := -2 }]

/-- The LP, built in linear time from the rows and the box. -/
def mkLP : IntLP := IntLP.ofRows 2 #[0, 0] #[1, 1] rows

/-- A sparse certificate: multipliers `(1, 1)`, written as `ys 0:… 1:…`. -/
def certs : String := "realfp-lpf-cert 1\nsense inf\nys 0:3ff0000000000000 1:3ff0000000000000\n"

def y : FloatArray := (certsOf certs).getD 0 (FloatArray.emptyWithCapacity 0)

/-- The compiled check. -/
theorem checked : mkLP.checkInf y = true := by native_decide

/-- The same certificate written densely gives the same vector (checked too). -/
theorem checked_dense : mkLP.checkInf ((certsOf "y 3ff0000000000000 3ff0000000000000").getD 0
    (FloatArray.emptyWithCapacity 0)) = true := by native_decide

end LPPre
