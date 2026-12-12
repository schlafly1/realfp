/-
Soundness of the directed decimal output of `Interval64/Display.lean` (numeric core).

`decimalOfRatDir q sig up` formats the triple `decParts q sig (dirRnd up) = (neg, m, e)`, whose
rational value is `decVal sig (neg, m, e) = (-1)^neg · m · 10^(e-(sig-1))`. Proved here, for every
rational `q` and every `sig` (no hypothesis on the exponent routine `decExp`):

* `decVal_down_le` : rounding down gives a value `≤ q`;
* `decVal_up_ge`   : rounding up gives a value `≥ q`;
* `toSet_subset_outward` : for an interval with finite endpoints, the decimal interval
  `[val(lo↓), val(hi↑)]` (as reals) contains `X.toSet`.

The step from the triple to the string (`decFmt`: placing the point, zeros, exponent) is *not*
proved; `RealFPMathlib/Tests/DecimalOutTest.lean` parses the strings back exactly (`ratOfDecimal?`)
and checks them against the triple and against `q` on many values.
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic
import RealFPMathlib.Basic

open Interval64 Interval64.Spec

namespace RealFP.DecimalOut

/-- Properties of an integer rounding `rnd` of `a/b`: below, resp. above. -/
def RndLe (rnd : Nat → Nat → Nat) : Prop := ∀ a b : Nat, 0 < b → (rnd a b : ℚ) ≤ (a : ℚ) / b
def RndGe (rnd : Nat → Nat → Nat) : Prop := ∀ a b : Nat, 0 < b → (a : ℚ) / b ≤ (rnd a b : ℚ)

theorem rndLe_divFloor : RndLe divFloor := by
  intro a b hb
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  rw [le_div_iff₀ hb']
  unfold divFloor
  exact_mod_cast Nat.div_mul_le_self a b

theorem rndGe_divCeil : RndGe divCeil := by
  intro a b hb
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb']
  unfold divCeil
  have h3 : a ≤ ((a + b - 1) / b) * b := by
    have h1 := Nat.div_add_mod (a + b - 1) b
    have h2 := Nat.mod_lt (a + b - 1) hb
    rw [Nat.mul_comm]
    omega
  exact_mod_cast h3

/-- The scaled numerator and denominator in `decMant` represent `(n/d)·10^(sig-1-e)`. -/
theorem decMant_scale (n d sig : Nat) (e : Int) (hd : 0 < d) :
    ∃ num den : Nat, 0 < den ∧ (num : ℚ) / den = (n : ℚ) / d * (10 : ℚ) ^ ((sig : Int) - 1 - e)
      ∧ (if ((sig : Int) - 1 - e) ≥ 0 then (n * 10 ^ ((sig : Int) - 1 - e).toNat, d)
          else (n, d * 10 ^ (-((sig : Int) - 1 - e)).toNat)) = (num, den) := by
  by_cases hk : ((sig : Int) - 1 - e) ≥ 0
  · refine ⟨n * 10 ^ ((sig : Int) - 1 - e).toNat, d, hd, ?_, by simp only [hk, ↓reduceIte]⟩
    have : (10 : ℚ) ^ ((sig : Int) - 1 - e) = (10 : ℚ) ^ (((sig : Int) - 1 - e).toNat) := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hk]
    rw [this]; push_cast; ring
  · refine ⟨n, d * 10 ^ (-((sig : Int) - 1 - e)).toNat, by positivity, ?_,
      by simp only [hk, ↓reduceIte]⟩
    have hk' : 0 ≤ -((sig : Int) - 1 - e) := by omega
    have : (10 : ℚ) ^ ((sig : Int) - 1 - e) = ((10 : ℚ) ^ ((-((sig : Int) - 1 - e)).toNat))⁻¹ := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hk', zpow_neg, inv_inv]
    rw [this]; push_cast
    field_simp

private theorem e_rel (e : Int) (sig : Nat) :
    (10 : ℚ) ^ (e - ((sig : Int) - 1)) = ((10 : ℚ) ^ ((sig : Int) - 1 - e))⁻¹ := by
  rw [← zpow_neg]; congr 1; ring

private theorem e_succ (e : Int) (sig : Nat) :
    (10 : ℚ) ^ (e + 1 - ((sig : Int) - 1)) = (10 : ℚ) ^ (e - ((sig : Int) - 1)) * 10 := by
  rw [show e + 1 - ((sig : Int) - 1) = (e - ((sig : Int) - 1)) + 1 by ring,
    zpow_add₀ (by norm_num)]; simp

/-- Scaling step with a rounding below: the value `m·10^(e'-(sig-1))` is `≤ n/d`. -/
theorem decMant_le {rnd : Nat → Nat → Nat} (hr : RndLe rnd) (n d sig : Nat) (e : Int)
    (hd : 0 < d) :
    ((decMant n d sig e rnd).1 : ℚ) * (10 : ℚ) ^ ((decMant n d sig e rnd).2 - ((sig : Int) - 1))
      ≤ (n : ℚ) / d := by
  obtain ⟨num, den, hden, hq, hpair⟩ := decMant_scale n d sig e hd
  unfold decMant
  simp only [hpair]
  have hm := hr num den hden
  have h10 : (0 : ℚ) < (10 : ℚ) ^ ((sig : Int) - 1 - e) := by positivity
  have hrel : ((rnd num den : Nat) : ℚ) * (10 : ℚ) ^ (e - ((sig : Int) - 1)) ≤ (n : ℚ) / d := by
    rw [e_rel, ← div_eq_mul_inv, div_le_iff₀ h10]
    calc (rnd num den : ℚ) ≤ (num : ℚ) / den := hm
      _ = _ := hq
  split_ifs with hc
  · have hm2 := hr (rnd num den) 10 (by norm_num)
    have hp : (0 : ℚ) < (10 : ℚ) ^ (e - ((sig : Int) - 1)) := by positivity
    simp only
    rw [e_succ]
    calc ((rnd (rnd num den) 10 : Nat) : ℚ) * ((10 : ℚ) ^ (e - ((sig : Int) - 1)) * 10)
        = ((rnd (rnd num den) 10 : Nat) : ℚ) * 10 * (10 : ℚ) ^ (e - ((sig : Int) - 1)) := by ring
      _ ≤ ((rnd num den : Nat) : ℚ) * (10 : ℚ) ^ (e - ((sig : Int) - 1)) := by
          apply mul_le_mul_of_nonneg_right _ hp.le
          have : ((rnd (rnd num den) 10 : Nat) : ℚ) ≤ (rnd num den : ℚ) / 10 := by exact_mod_cast hm2
          linarith
      _ ≤ _ := hrel
  · simpa using hrel

/-- Scaling step with a rounding above: the value `m·10^(e'-(sig-1))` is `≥ n/d`. -/
theorem decMant_ge {rnd : Nat → Nat → Nat} (hr : RndGe rnd) (n d sig : Nat) (e : Int)
    (hd : 0 < d) :
    (n : ℚ) / d ≤
      ((decMant n d sig e rnd).1 : ℚ) * (10 : ℚ) ^ ((decMant n d sig e rnd).2 - ((sig : Int) - 1)) := by
  obtain ⟨num, den, hden, hq, hpair⟩ := decMant_scale n d sig e hd
  unfold decMant
  simp only [hpair]
  have hm := hr num den hden
  have h10 : (0 : ℚ) < (10 : ℚ) ^ ((sig : Int) - 1 - e) := by positivity
  have hrel : (n : ℚ) / d ≤ ((rnd num den : Nat) : ℚ) * (10 : ℚ) ^ (e - ((sig : Int) - 1)) := by
    rw [e_rel, ← div_eq_mul_inv, le_div_iff₀ h10]
    calc (n : ℚ) / d * (10 : ℚ) ^ ((sig : Int) - 1 - e) = (num : ℚ) / den := hq.symm
      _ ≤ _ := hm
  split_ifs with hc
  · have hm2 := hr (rnd num den) 10 (by norm_num)
    have hp : (0 : ℚ) < (10 : ℚ) ^ (e - ((sig : Int) - 1)) := by positivity
    simp only
    rw [e_succ]
    calc (n : ℚ) / d ≤ ((rnd num den : Nat) : ℚ) * (10 : ℚ) ^ (e - ((sig : Int) - 1)) := hrel
      _ ≤ ((rnd (rnd num den) 10 : Nat) : ℚ) * 10 * (10 : ℚ) ^ (e - ((sig : Int) - 1)) := by
          apply mul_le_mul_of_nonneg_right _ hp.le
          have : (rnd num den : ℚ) / 10 ≤ ((rnd (rnd num den) 10 : Nat) : ℚ) := by exact_mod_cast hm2
          linarith
      _ = _ := by ring
  · simpa using hrel

/-- The magnitude `n/d` of a nonzero rational. -/
private theorem abs_eq (a : ℚ) (ha : 0 < a) : (a.num.natAbs : ℚ) / a.den = a := by
  have h1 : (a.num.natAbs : ℤ) = a.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr ha.le)
  have h2 : (a.num.natAbs : ℚ) = (a.num : ℚ) := by rw [← Int.cast_natCast, h1]
  rw [h2]; exact Rat.num_div_den a

/-- **Soundness, down.** The decimal printed by `decimalOfRatDir q sig false` (before formatting:
`decVal sig (decParts …)`) is `≤ q`, for every rational `q` (negative too) and every `sig`. -/
theorem decVal_down_le (q : ℚ) (sig : Nat) :
    decVal sig (decParts q sig (dirRnd false)) ≤ q := by
  by_cases h0 : q == 0
  · have : q = 0 := by simpa using h0
    subst this; simp [decParts, decVal]
  · have hq : q ≠ 0 := by simpa using h0
    unfold decVal decParts
    simp only [h0, Bool.false_eq_true, ↓reduceIte]
    rcases lt_or_gt_of_ne hq with hn | hp
    · have ha : 0 < -q := by linarith
      have key := decMant_ge (rnd := divCeil) rndGe_divCeil (-q).num.natAbs (-q).den
        (max sig 1) (decExp (-q).num.natAbs (-q).den) (Rat.den_pos _)
      rw [abs_eq _ ha] at key
      simp [dirRnd, hn]
      simp at key
      linarith [key]
    · have key := decMant_le (rnd := divFloor) rndLe_divFloor q.num.natAbs q.den
        (max sig 1) (decExp q.num.natAbs q.den) (Rat.den_pos _)
      rw [abs_eq _ hp] at key
      simp [dirRnd, not_lt.mpr hp.le]
      simp at key
      linarith [key]

/-- **Soundness, up.** The decimal printed by `decimalOfRatDir q sig true` is `≥ q`. -/
theorem decVal_up_ge (q : ℚ) (sig : Nat) :
    q ≤ decVal sig (decParts q sig (dirRnd true)) := by
  by_cases h0 : q == 0
  · have : q = 0 := by simpa using h0
    subst this; simp [decParts, decVal]
  · have hq : q ≠ 0 := by simpa using h0
    unfold decVal decParts
    simp only [h0, Bool.false_eq_true, ↓reduceIte]
    rcases lt_or_gt_of_ne hq with hn | hp
    · have ha : 0 < -q := by linarith
      have key := decMant_le (rnd := divFloor) rndLe_divFloor (-q).num.natAbs (-q).den
        (max sig 1) (decExp (-q).num.natAbs (-q).den) (Rat.den_pos _)
      rw [abs_eq _ ha] at key
      simp [dirRnd, hn]
      simp at key
      linarith [key]
    · have key := decMant_ge (rnd := divCeil) rndGe_divCeil q.num.natAbs q.den
        (max sig 1) (decExp q.num.natAbs q.den) (Rat.den_pos _)
      rw [abs_eq _ hp] at key
      simp [dirRnd, not_lt.mpr hp.le]
      simp at key
      linarith [key]

/-- The string of `decimalOfRatDir` is the formatting of the proved triple (`q ≠ 0`). -/
theorem decimalOfRatDir_eq (q : ℚ) (hq : q ≠ 0) (sig : Nat) (up : Bool) :
    decimalOfRatDir q sig up =
      decFmt (decParts q sig (dirRnd up)).1 (decParts q sig (dirRnd up)).2.1
        (decParts q sig (dirRnd up)).2.2 (max sig 1) := by
  unfold decimalOfRatDir decimalOfRatWith
  have : (q == 0) = false := by simpa using hq
  simp [this]

/-- **The outward decimal interval encloses `X`** (finite endpoints): `toStringOutward` prints
`lo` rounded down and `hi` rounded up, and the real numbers of those two decimals (as given by
the triples before formatting) bracket every point of `X.toSet`. -/
theorem toSet_subset_outward {X : Interval64} {l h : ℚ}
    (hl : bitsToRat? X.lo.toBits = some l) (hh : bitsToRat? X.hi.toBits = some h) (sig : Nat) :
    X.toSet ⊆ Set.Icc ((decVal sig (decParts l sig (dirRnd false)) : ℚ) : ℝ)
      ((decVal sig (decParts h sig (dirRnd true)) : ℚ) : ℝ) := by
  rw [toSet_eq_Icc hl hh]
  intro x ⟨hx1, hx2⟩
  exact ⟨le_trans (by exact_mod_cast decVal_down_le l sig) hx1,
    le_trans hx2 (by exact_mod_cast decVal_up_ge h sig)⟩

end RealFP.DecimalOut
