/-
Linear case-split trees (`docs/LP.md`, "Split trees"): a tree of splits `a·x ≤ t | a·x ≥ t`
on linear forms, with a binary64 Farkas vector at each leaf for the LP plus the rows of its path.

`tri`: `x₀ + 2x₁ ≤ 1`, `2x₀ + x₁ ≤ 1`, `x₀ + x₁ ≥ 0.9` on `[0, 1]²`. The split on
`x₀ - x₁ ≤ 0 | ≥ 0` gives two leaves; each uses only one of the first two rows together with
its split row (left: `2/3·row₀ + row₂ + 1/3·(x₀ - x₁ ≤ 0)`). (For a plain LP a single Farkas
vector always exists too; a tree mirrors a case analysis and keeps leaf certificates local.)
-/
import RealFPMathlib.LP.BatchTactic

namespace RealFP.Examples.LPTree

open RealFP.LP.F

def tri : RatLP := parse "realfp-lp-data 1
vars 2
boxall 0 1
row le 1 0:1 1:2
row le 1 0:2 1:1
row le -0.9 0:-1 1:-1
"

/-- The tree: one split on the linear form `x₀ - x₁`. -/
def triTree : String := "realfp-lpt-cert 1
split 0 0:1 1:-1
y 3fe5555555555555 0000000000000000 3ff0000000000000 3fd5555555555555
y 0000000000000000 3fe5555555555555 3ff0000000000000 3fd5555555555555
"

/-- The checker directly. -/
theorem tri_check : checkTree tri (parseTree triTree) = true := by native_decide

theorem tri_inf : ¬ ∃ x, tri.inBox x ∧ tri.feasible x := not_exists_of_checkTree tri_check

/-- The tactic, with the tree inline (or `(cert := "file")` with a `realfp-lpt-cert 1` file
    from `lp/realfp_lptree.py`). -/
theorem tri_tac : ¬ ∃ x, tri.inBox x ∧ tri.feasible x := by
  realfp_lp (cert := "realfp-lpt-cert 1
split 0 0:1 1:-1
y 3fe5555555555555 0000000000000000 3ff0000000000000 3fd5555555555555
y 0000000000000000 3fe5555555555555 3ff0000000000000 3fd5555555555555
")

/-- The left leaf's vector without its split row is not a certificate for `tri`. -/
example : checkInf tri (parseFloats "3fe5555555555555 0000000000000000 3ff0000000000000") = false := by
  native_decide

/-- The leaf bounds, for `#eval`. -/
example : (treeBounds tri (parseTree triTree)).all (· < 0) = true := by native_decide

end RealFP.Examples.LPTree
