/-
Decimal output with a direction (`docs/REFERENCE.md`, "Display"): printing an interval so that the
decimal text itself encloses it, and one string with the digits `lo` and `hi` share.

* `decimalOfRatDir q sig up`, `decimalOfFloatDown f sig`, `decimalOfFloatUp f sig`: round toward −∞ / +∞
  at `sig` significant digits.
* `X.toStringOutward sig`: `[lo↓, hi↑]`. The numeric core is proved (`decVal_down_le`,
  `decVal_up_ge`, `toSet_subset_outward`, standard axioms only); the formatting is tested
  (`RealFPMathlib/Tests/DecimalOutTest.lean`).
* `X.toStringCommon`, `X.commonDecimal`: a rounded value, **not** an enclosure.
The `native_decide` examples below only check printed strings.
-/
import RealFPMathlib.DecimalOut

open Interval64

namespace RealFP.Examples.DecimalOut

/-- Rounding down never goes above the exact value, for any rational and any digit count. -/
theorem down_le (q : ℚ) (sig : Nat) :
    decVal sig (decParts q sig (dirRnd false)) ≤ q := RealFP.DecimalOut.decVal_down_le q sig

/-- Rounding up never goes below it. -/
theorem le_up (q : ℚ) (sig : Nat) :
    q ≤ decVal sig (decParts q sig (dirRnd true)) := RealFP.DecimalOut.decVal_up_ge q sig

/-- The outward decimal interval of an interval with finite endpoints contains all its reals. -/
theorem outward_encloses {X : Interval64} {l h : ℚ}
    (hl : Spec.bitsToRat? X.lo.toBits = some l) (hh : Spec.bitsToRat? X.hi.toBits = some h)
    (sig : Nat) :
    X.toSet ⊆ Set.Icc ((decVal sig (decParts l sig (dirRnd false)) : ℚ) : ℝ)
      ((decVal sig (decParts h sig (dirRnd true)) : ℚ) : ℝ) :=
  RealFP.DecimalOut.toSet_subset_outward hl hh sig

-- Directed rounding of rationals (sig = 3): 1/3 and -1/3.
#eval (decimalOfRatDir (1 / 3) 3 false, decimalOfRatDir (1 / 3) 3 true)      -- ("0.333", "0.334")
#eval (decimalOfRatDir (-1 / 3) 3 false, decimalOfRatDir (-1 / 3) 3 true)    -- ("-0.334", "-0.333")

-- A double: 0.1 is 0.1000000000000000055…, so down is "0.1" and up is one digit more.
#eval (decimalOfFloatDown 0.1, decimalOfFloatUp 0.1)  -- ("0.1", "0.10000000000000001")
#eval (decimalOfFloatDown (-0.1) 5, decimalOfFloatUp (-0.1) 5)  -- ("-0.10001", "-0.1")

-- The interval of the decimal literal 0.1 (the two doubles around 1/10).
#eval (0.1 : Interval64).toString          -- [0.099999999999999992, 0.10000000000000001]  (nearest)
#eval (0.1 : Interval64).toStringOutward   -- [0.099999999999999991, 0.10000000000000001]  (encloses)
#eval (0.1 : Interval64).toStringOutward 6 -- [0.0999999, 0.100001]
#eval (0.1 : Interval64).toStringCommon    -- 0.1
#eval (0.1 : Interval64).commonDecimal     -- some ("0.1", 15)

#eval (Interval64.mk 3.14159 3.1416).toStringCommon     -- 3.1416
#eval (Interval64.mk 0.5 0.5).toStringCommon            -- 0.5
#eval (Interval64.mk 0.1 0.1).toStringCommon            -- 0.10000000000000001  (a point: all 17 digits)
#eval (Interval64.mk 0.9999999999999999 1.0000000000000002).toStringCommon  -- 1
#eval (Interval64.mk 1 2).toStringCommon                -- [1, 2]  (no common digit: outward form)
#eval (Interval64.mk (-1e-10) 2e-10).toStringCommon     -- straddles 0: outward form
#eval (Interval64.mk (-0.0) 0.0).toStringCommon         -- 0  (±0 are equal)
#eval (Interval64.mk (-1.0 / 0.0) 3).toStringOutward    -- [-inf, 3]
#eval Interval64.invalid.toStringOutward                -- [NaN, NaN]

theorem outward_01 : (0.1 : Interval64).toStringOutward =
    "[0.099999999999999991, 0.10000000000000001]" := by native_decide

theorem common_01 : (0.1 : Interval64).toStringCommon = "0.1" := by native_decide

theorem common_pi : (Interval64.mk 3.14159 3.1416).toStringCommon = "3.1416" := by native_decide

theorem common_wide : (Interval64.mk 1 2).toStringCommon = "[1, 2]" := by native_decide

theorem outward_inf : (Interval64.mk (-1.0 / 0.0) 3).toStringOutward = "[-inf, 3]" := by
  native_decide

end RealFP.Examples.DecimalOut
