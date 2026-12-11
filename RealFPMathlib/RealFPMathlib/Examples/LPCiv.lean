/-
The fast rational → binary64 conversion `civ` (`docs/LP.md`, "Profile"): the candidate is checked
exactly, so `civ q` is the tightest enclosure `Interval64.ofRat q` for the usual coefficients, and
sound for every `q` (`RealFP.LP.F.mem_civ`, standard axioms only).
-/
import RealFPMathlib.LP.Civ

namespace RealFP.Examples.LPCiv

open RealFP.LP.F

/-- Soundness for every rational: no `native_decide`. -/
theorem civ_sound (q : ℚ) : (q : ℝ) ∈ (civ q).toSet := mem_civ q

/-- The interval `[lo, hi]` of a rational interval encloses it. -/
theorem ivQ_sound {lo hi : ℚ} {x : ℝ} (h1 : (lo : ℝ) ≤ x) (h2 : x ≤ (hi : ℝ)) :
    x ∈ (ivQ lo hi).toSet := mem_ivQ h1 h2

/-- Equality of intervals as bit patterns. -/
def sameBits (a b : Interval64) : Bool := a.lo.toBits == b.lo.toBits && a.hi.toBits == b.hi.toBits

/-- Integers, dyadics, decimals, `π`-like decimals, tiny, huge and subnormal values. -/
def testQs : List Rat :=
  [0, 1, -1, 2, 3, 1 / 2, -3 / 8, 2 ^ 53, -(2 ^ 53), 2 ^ 53 + 1, 2 ^ 100, 1 / 2 ^ 60,
   152 / 1000, -3639 / 10000, 1 / 3, -2 / 3, 1 / 10, 3141592653589793 / 1000000000000000,
   -1175479656091822 / 1000000000000000, 10 ^ 30, -(10 ^ 30), 1 / 10 ^ 30, 10 ^ 300, 10 ^ 400,
   -(10 ^ 400), 1 / 10 ^ 320, 1 / 2 ^ 1075, 3 / 2 ^ 1074, 1 / 10 ^ 400]

/-- The fast conversion is exactly `ofRat` on all of them. (It is not always the *tightest*
    interval: for a denominator above `2^1023`, e.g. `1 / 2^1074`, the hardware candidate is `0`
    and `civ` returns `[0, 2^-1074]`, still sound; the sound-but-wider cases never arise for
    coefficients of ordinary size.) -/
theorem civ_eq_ofRat : testQs.all (fun q => sameBits (civ q) (Interval64.ofRat q)) = true := by
  native_decide

end RealFP.Examples.LPCiv
