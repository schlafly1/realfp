/-
Choice of double output formats (`docs/REFERENCE.md`, "Output formats"; `Interval64/FloatFormat.lean`).

* `hexOfFloat f` (C99 `%a`; `pad := true` for Python `float.hex`) and `parseHex? s`: exact, proved to
  read back bit for bit (`parseHexBits?_hexOfBits`).
* `shortestOfFloat f`: fewest digits that read back as `f` (like Python `repr`); proved to lie in the
  round-to-nearest interval of `f` (`shortest_nearest`).
* `exactDecimal? f maxDigits`, `exactOrElse f maxDigits fallback`: the exact value when short; proved
  exact (`exactParts_val`, `exactDecimal?_spec`).
* `formatFloat fmt f`, `X.toStringWith fmt` with `fmt : FloatFormat`.
The theorems below are restatements (standard axioms only); the `native_decide` examples only check
printed strings.
-/
import RealFPMathlib.FloatFormat

open Interval64 Interval64.FloatFormat

namespace RealFP.Examples.FloatFormat

/-- Hex text reads back to the same bits, for every double that is not NaN or ±∞ (so `-0` too). -/
theorem hex_roundtrip (f : Float) (hf : expField f.toBits ≠ 2047) (pad : Bool) :
    (parseHex? (hexOfFloat f pad)).map Float.toBits = some f.toBits :=
  RealFP.FloatFormat.parseHex?_hexOfFloat f hf pad

/-- The shortest decimal is nearer to `f` than to any other double (ties only for even significands,
where round-to-nearest-even also picks `f`). -/
theorem shortest_reads_back (b : UInt64) (hb : expField b ≠ 2047) (hnz : magIndex b ≠ 0) {x : ℚ}
    (hx : Spec.bitsToRat? b = some x) (y : UInt64) {r : ℚ} (hy : Spec.bitsToRat? y = some r) :
    |partsVal (shortestParts b) - x| < |partsVal (shortestParts b) - r| ∨ r = x ∨
      (|partsVal (shortestParts b) - x| = |partsVal (shortestParts b) - r| ∧ b.toNat % 2 = 0) :=
  RealFP.FloatFormat.shortest_nearest b hb hnz hx y hy

/-- The exact decimal is the value of the double. -/
theorem exact_is_exact (b : UInt64) (hb : expField b ≠ 2047) {x : ℚ}
    (hx : Spec.bitsToRat? b = some x) : partsVal (exactParts b) = x :=
  RealFP.FloatFormat.exactParts_val b hb hx

#eval hexOfFloat 0.1                    -- "0x1.999999999999ap-4"
#eval hexOfFloat 1.25                   -- "0x1.4p+0"
#eval hexOfFloat 1.25 (pad := true)     -- "0x1.4000000000000p+0"  (Python float.hex)
#eval hexOfFloat 5e-324                 -- "0x0.0000000000001p-1022"
#eval parseHex? "0x1.999999999999ap-4"  -- some 0.100000
#eval shortestOfFloat 0.1               -- "0.1"
#eval shortestOfFloat (0.1 + 0.2)       -- "0.30000000000000004"
#eval shortestOfFloat 1e23              -- "1e23"
#eval decimalOfFloat 1e23               -- "9.9999999999999992e22"  (the default, unchanged)
#eval exactDecimal? 1.25                -- some "1.25"
#eval exactDecimal? 0.1                 -- none  (55 digits)
#eval exactOrElse 0.1 17 .hex           -- "0x1.999999999999ap-4"
#eval (0.1 : Interval64).toStringWith .hex       -- "[0x1.9999999999999p-4, 0x1.999999999999ap-4]"  (exactly X)
#eval (0.1 : Interval64).toStringWith .shortest  -- "[0.09999999999999999, 0.1]"  (rounded, not an enclosure)
#eval [FloatFormat.dec17, .shortest, .exact, .hex].map (formatFloat · 3.0)  -- ["3", "3", "3", "0x1.8p+1"]

theorem hex_01 : hexOfFloat 0.1 = "0x1.999999999999ap-4" := by native_decide
theorem shortest_01 : shortestOfFloat 0.1 = "0.1" := by native_decide
theorem shortest_1e23 : shortestOfFloat 1e23 = "1e23" := by native_decide
theorem exact_125 : exactDecimal? 1.25 = some "1.25" := by native_decide

end RealFP.Examples.FloatFormat
