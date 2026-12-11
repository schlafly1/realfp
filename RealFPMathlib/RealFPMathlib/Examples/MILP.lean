/-
Mixed-integer LP certificates (`docs/Optimization.md`): branch-and-bound trees whose leaves are
LP dual bounds, found by `milp/realfp_milp.py` (HiGHS via scipy) and checked in Lean.

* Float mode (default): binary64 duals at the leaves, checked by `native_decide`.
* Exact mode (`(exact := true)`): rational duals, `decide +kernel`, standard axioms only.

Data in `milpdata/` (`realfp-milp-data 1`); certificates `milpdata/*.cert` (written by the tool when
missing). `milp/gen_milp.py` makes the random instances.
-/
import RealFPMathlib.MILP.Tactic

namespace RealFP.Examples.MILP

open RealFP.MILP RealFP.LP.F

/-! ### 0-1 knapsack -/

def knap10 : RatMILP := parseMILP (include_str "milpdata/knap10.milp")

/-- The optimum of the 10-item knapsack is exactly `92`. -/
theorem knap10_opt : knap10.optVal = 92 := by
  realfp_milp (cert := "milpdata/knap10.cert")

/-- 30 correlated items: optimum `910` (513 nodes). -/
def knap30 : RatMILP := parseMILP (include_str "milpdata/knap30.milp")

theorem knap30_opt : knap30.optVal = 910 := by
  realfp_milp (cert := "milpdata/knap30.cert")

theorem knap30_le : ∀ x, knap30.inBox x → knap30.feasible x → knap30.integral x →
    knap30.objVal x ≤ 910 := by
  realfp_milp (cert := "milpdata/knap30.cert")

/-- 60 items: optimum `2027` (425 nodes). -/
def knap60 : RatMILP := parseMILP (include_str "milpdata/knap60.milp")

theorem knap60_opt : knap60.optVal = 2027 := by
  realfp_milp (cert := "milpdata/knap60.cert")

/-! ### Weighted set cover (minimum) -/

def cover30 : RatMILP := parseMILP (include_str "milpdata/cover30.milp")

theorem cover30_min : cover30.minVal = 45 := by
  realfp_milp (cert := "milpdata/cover30.cert")

def cover60 : RatMILP := parseMILP (include_str "milpdata/cover60.milp")

theorem cover60_min : cover60.minVal = 64 := by
  realfp_milp (cert := "milpdata/cover60.cert")

theorem cover60_ge : ∀ x, cover60.inBox x → cover60.feasible x → cover60.integral x →
    64 ≤ cover60.objVal x := by
  realfp_milp (cert := "milpdata/cover60.cert")

/-! ### Mixed integer: facility location (6 binary sites, 90 continuous flows, equality rows) -/

def facility : RatMILP := parseMILP (include_str "milpdata/facility.milp")

theorem facility_min : facility.minVal = 1014 := by
  realfp_milp (cert := "milpdata/facility.cert")

/-- A small mixed problem with a fractional optimum `127/4`. -/
def mixed : RatMILP := parseMILP (include_str "milpdata/mixed.milp")

theorem mixed_opt : mixed.optVal ∈ Set.Icc 31.75 31.75 := by
  realfp_milp (cert := "milpdata/mixed.cert")

/-! ### Infeasibility: `2x + 2y = 3` has no integer solution in `[-10, 10]²` -/

def parity : RatMILP := parseMILP (include_str "milpdata/infeas.milp")

theorem parity_empty : ¬ ∃ x, parity.inBox x ∧ parity.feasible x ∧ parity.integral x := by
  realfp_milp (cert := "milpdata/infeas.cert")

/-! ### Exact mode: rational duals, `decide +kernel` (standard axioms only)

The data must be a term the kernel evaluates: a structure literal. -/

/-- The 10-item knapsack as a literal. -/
def knap10Q : RatMILP where
  lp := { n := 10, rows := #[[(0, 23), (1, 31), (2, 29), (3, 44), (4, 53), (5, 38), (6, 63),
            (7, 85), (8, 89), (9, 82)]], rhs := #[50], isEq := #[false],
          obj := [(0, 92), (1, 57), (2, 49), (3, 68), (4, 60), (5, 43), (6, 67), (7, 84), (8, 87),
            (9, 72)],
          lo := Array.replicate 10 0, hi := Array.replicate 10 1 }
  isInt := Array.replicate 10 true

theorem knap10Q_opt : knap10Q.optVal = 92 := by
  realfp_milp (exact := true) (cert := "milpdata/knap10Q.cert")

/-- `2x + 2y = 3` (exact). -/
def parityQ : RatMILP where
  lp := { n := 2, rows := #[[(0, 2), (1, 2)]], rhs := #[3], isEq := #[true], obj := [],
          lo := #[-4, -4], hi := #[4, 4] }
  isInt := #[true, true]

theorem parityQ_empty : ¬ ∃ x, parityQ.inBox x ∧ parityQ.feasible x ∧ parityQ.integral x := by
  realfp_milp (exact := true) (cert := "milpdata/parityQ.cert")

/-- A mixed problem with a continuous variable and an equality row (exact). -/
def mixQ : RatMILP where
  lp := { n := 3, rows := #[[(0, 3), (1, 2), (2, 1)], [(0, 1), (1, 3), (2, -1)], [(0, 1), (1, -1)]],
          rhs := #[35/2, 49/4, 7/2], isEq := #[false, false, false],
          obj := [(0, 5), (1, 4), (2, 3/2)], lo := #[0, 0, 0], hi := #[10, 10, 5] }
  isInt := #[true, true, false]

theorem mixQ_opt : mixQ.optVal ∈ Set.Icc 31.75 31.75 := by
  realfp_milp (exact := true) (cert := "milpdata/mixQ.cert")

end RealFP.Examples.MILP
