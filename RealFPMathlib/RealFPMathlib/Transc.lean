/-
Real enclosures for the directed `exp` / `log` of `Interval64.Transc`.

* `expBounds_spec`, `logBounds_spec` : the rational bounds of the Lean spec
  enclose `Real.exp q` / `Real.log q` (Taylor remainder `Real.exp_bound`,
  log series remainder `Real.abs_log_sub_add_sum_range_le`).
* `expDown_loR` … `logUp_hiR` : pointwise lifting to floats (any input, the
  extended-real reading of `loR` / `hiR`).
* `exp_mem_toSet`, `log_mem_toSet` : interval enclosure.

The Ziv loop only selects *which* precision's bound is rounded, so validity
does not depend on fuel or on convergence (`ziv_eq`).
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Rat.Floor
import RealFPMathlib.Basic
import RealFPMathlib.Tight

open Interval64 Interval64.Spec Interval64.Transc
open Interval64Proofs.Value Interval64Proofs.AddBits Interval64Proofs.FloatBits
open Interval64Proofs.Pow2
open Finset

namespace RealFP.Transc

/-! ### Rational & dyadic helpers -/

theorem fact_eq (n : ℕ) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fact, Nat.factorial, ih]

theorem mkDyadicAux_eq (num : ℤ) (w : ℕ) :
    ((mkDyadicAux num w : ℚ) : ℝ) = (num : ℝ) / (2 : ℝ) ^ w := by
  induction w generalizing num with
  | zero => simp [mkDyadicAux]
  | succ w ih =>
    unfold mkDyadicAux
    split_ifs with h
    · rw [ih]
      have h2 : (2 : ℤ) ∣ num := by
        rw [← Int.natAbs_dvd_natAbs]; exact Nat.dvd_of_mod_eq_zero h
      have hed : num.ediv 2 * 2 = num := Int.ediv_mul_cancel h2
      have hedR : ((num.ediv 2 : ℤ) : ℝ) * 2 = (num : ℝ) := by exact_mod_cast hed
      rw [pow_succ]
      field_simp
      linarith
    · rw [Rat.cast_def]
      push_cast
      rfl

theorem mkDyadic_eq (num : ℤ) (w : ℕ) :
    ((mkDyadic num w : ℚ) : ℝ) = (num : ℝ) / (2 : ℝ) ^ w := by
  unfold mkDyadic
  split_ifs with h
  · simp [h]
  · exact mkDyadicAux_eq num w

theorem idivFloor_le (x : ℤ) {d : ℕ} (hd : 0 < d) :
    (idivFloor x d : ℝ) * d ≤ x := by
  unfold idivFloor
  have hd0 : (d : ℤ) ≠ 0 := by omega
  have h : x.ediv d * d ≤ x := by
    have hm : (d : ℤ) * x.ediv d + x.emod d = x := Int.mul_ediv_add_emod x d
    have hnn : 0 ≤ x.emod d := Int.emod_nonneg x hd0
    linarith [Int.mul_comm (x.ediv d) d]
  exact_mod_cast h

theorem le_idivCeil (x : ℤ) {d : ℕ} (hd : 0 < d) :
    (x : ℝ) ≤ (idivCeil x d : ℝ) * d := by
  unfold idivCeil
  have h := idivFloor_le (-x) hd
  unfold idivFloor at h
  push_cast at h ⊢
  linarith

theorem ivMulDiv_spec {lo hi a : ℤ} {d : ℕ} (hd : 0 < d) {x : ℝ}
    (hlo : (lo : ℝ) ≤ x) (hhi : x ≤ hi) :
    ((ivMulDiv lo hi a d).1 : ℝ) ≤ x * a / d ∧ x * a / d ≤ (ivMulDiv lo hi a d).2 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  unfold ivMulDiv
  split_ifs with ha
  · have haR : (0 : ℝ) ≤ a := by exact_mod_cast ha
    have h1 : (lo : ℝ) * a ≤ x * a := mul_le_mul_of_nonneg_right hlo haR
    have h2 : x * a ≤ (hi : ℝ) * a := mul_le_mul_of_nonneg_right hhi haR
    have hf : (idivFloor (lo * a) d : ℝ) * d ≤ (lo : ℝ) * a := by
      simpa [Int.cast_mul] using idivFloor_le (lo * a) hd
    have hc : (hi : ℝ) * a ≤ (idivCeil (hi * a) d : ℝ) * d := by
      simpa [Int.cast_mul] using le_idivCeil (hi * a) hd
    exact ⟨(le_div_iff₀ hdR).mpr (le_trans hf h1), (div_le_iff₀ hdR).mpr (le_trans h2 hc)⟩
  · have haR : (a : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp ha).le
    have h1 : (hi : ℝ) * a ≤ x * a := mul_le_mul_of_nonpos_right hhi haR
    have h2 : x * a ≤ (lo : ℝ) * a := mul_le_mul_of_nonpos_right hlo haR
    have hf : (idivFloor (hi * a) d : ℝ) * d ≤ (hi : ℝ) * a := by
      simpa [Int.cast_mul] using idivFloor_le (hi * a) hd
    have hc : (lo : ℝ) * a ≤ (idivCeil (lo * a) d : ℝ) * d := by
      simpa [Int.cast_mul] using le_idivCeil (lo * a) hd
    exact ⟨(le_div_iff₀ hdR).mpr (le_trans hf h1), (div_le_iff₀ hdR).mpr (le_trans h2 hc)⟩

theorem floorP_le (q : ℚ) (p : ℕ) : floorP q p ≤ q := by
  have hR : ((floorP q p : ℚ) : ℝ) ≤ (q : ℝ) := by
    unfold floorP
    rw [mkDyadic_eq]
    have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
    have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
    have hf := idivFloor_le (q.num * (2 ^ p : ℕ)) q.den_pos
    have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by rw [Rat.cast_def]
    rw [hq, div_le_div_iff₀ h2p hd]
    push_cast at hf ⊢
    nlinarith
  exact_mod_cast hR

theorem le_ceilP (q : ℚ) (p : ℕ) : q ≤ ceilP q p := by
  unfold ceilP
  linarith [floorP_le (-q) p]

theorem ratAbs'_eq (q : ℚ) : ratAbs' q = |q| := by
  unfold ratAbs'
  split_ifs with h
  · exact (abs_of_neg h).symm
  · exact (abs_of_nonneg (not_lt.mp h)).symm

theorem pow2_cast (e : ℤ) : ((pow2 e : ℚ) : ℝ) = (2 : ℝ) ^ e := by
  rw [pow2_eq_zpow]; push_cast; rfl

/-! ### exp -/

theorem expTaylor_eq (r : ℚ) (n : ℕ) :
    (expTaylor r n : ℝ) = ∑ m ∈ range n, (r : ℝ) ^ m / m.factorial := by
  induction n with
  | zero => simp [expTaylor]
  | succ n ih => rw [expTaylor, sum_range_succ, ← ih, fact_eq]; push_cast; ring

theorem expErrFast_ge {r : ℚ} (hr : |r| ≤ 1) {n : ℕ} (hn : 0 < n) (extra : ℕ) :
    (expErr (ratAbs' r) n : ℝ) ≤ (expErrFast r n extra : ℝ) := by
  unfold expErrFast
  split_ifs with h0
  · have hr0 : r = 0 := Rat.num_eq_zero.mp h0
    subst hr0
    simp [expErr, ratAbs', zero_pow hn.ne']
  · set k := Nat.log2 r.den - Nat.log2 r.num.natAbs
    set shift := if k ≤ 1 then 0 else min ((k - 1) * n) (5 * k + 200)
    have hpow : |(r : ℝ)| ^ n ≤ 1 / (2 : ℝ) ^ shift := by
      have hrR : |(r : ℝ)| ≤ 1 := by exact_mod_cast hr
      by_cases hk : k ≤ 1
      · simp only [shift, hk, ↓reduceIte, pow_zero, div_one]
        exact pow_le_one₀ (abs_nonneg _) hrR
      · simp only [shift, hk, ↓reduceIte]
        have ha_pos : 0 < r.num.natAbs := Int.natAbs_pos.mpr h0
        have ha_lt : r.num.natAbs < 2 ^ (Nat.log2 r.num.natAbs + 1) := Nat.lt_log2_self
        have hb_ge : 2 ^ Nat.log2 r.den ≤ r.den := Nat.log2_self_le r.den_pos.ne'
        have habs : |(r : ℝ)| = (r.num.natAbs : ℝ) / (r.den : ℝ) := by
          rw [Rat.cast_def, abs_div, Nat.abs_cast]
          congr 1
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        have h1 : |(r : ℝ)| ≤ 1 / (2 : ℝ) ^ (k - 1) := by
          rw [habs, div_le_div_iff₀ (by exact_mod_cast r.den_pos) (by positivity)]
          have hsub : Nat.log2 r.num.natAbs + 1 + (k - 1) = Nat.log2 r.den := by omega
          have hltR : (r.num.natAbs : ℝ) < (2 : ℝ) ^ (Nat.log2 r.num.natAbs + 1) := by
            exact_mod_cast ha_lt
          have hgeR : (2 : ℝ) ^ Nat.log2 r.den ≤ (r.den : ℝ) := by exact_mod_cast hb_ge
          calc (r.num.natAbs : ℝ) * (2 : ℝ) ^ (k - 1)
              ≤ (2 : ℝ) ^ (Nat.log2 r.num.natAbs + 1) * (2 : ℝ) ^ (k - 1) :=
                mul_le_mul_of_nonneg_right hltR.le (by positivity)
            _ = (2 : ℝ) ^ (Nat.log2 r.num.natAbs + 1 + (k - 1)) := (pow_add 2 _ _).symm
            _ = (2 : ℝ) ^ Nat.log2 r.den := by rw [hsub]
            _ ≤ 1 * (r.den : ℝ) := by linarith
        calc |(r : ℝ)| ^ n ≤ (1 / (2 : ℝ) ^ (k - 1)) ^ n :=
              pow_le_pow_left₀ (abs_nonneg _) h1 n
          _ = 1 / (2 : ℝ) ^ ((k - 1) * n) := by rw [one_div_pow, ← pow_mul]
          _ ≤ 1 / (2 : ℝ) ^ min ((k - 1) * n) (5 * k + 200) := by
              apply one_div_le_one_div_of_le (by positivity)
              exact pow_le_pow_right₀ (by norm_num) (Nat.min_le_left _ _)
    rw [mkDyadic_eq]
    have hden_pos : 0 < fact n * n := Nat.mul_pos (by rw [fact_eq]; exact Nat.factorial_pos n) hn
    have hceil := le_idivCeil ((n + 1 : ℕ) * (2 ^ extra : ℕ)) hden_pos
    have hdenR : (0 : ℝ) < (fact n * n : ℕ) := by exact_mod_cast hden_pos
    have h2e : (0 : ℝ) < (2 : ℝ) ^ extra := by positivity
    have h2s : (0 : ℝ) < (2 : ℝ) ^ shift := by positivity
    have hcoef : ((n + 1 : ℕ) : ℝ) / ((fact n : ℝ) * (n : ℝ)) ≤
        (idivCeil ((n + 1 : ℕ) * (2 ^ extra : ℕ)) (fact n * n) : ℝ) / (2 : ℝ) ^ extra := by
      have hfnR : (0 : ℝ) < (fact n : ℝ) * (n : ℝ) := by exact_mod_cast hden_pos
      rw [div_le_div_iff₀ hfnR h2e]
      push_cast at hceil ⊢
      linarith
    have he : (expErr (ratAbs' r) n : ℝ) = |(r : ℝ)| ^ n * (((n + 1 : ℕ) : ℝ) / ((fact n : ℝ) * (n : ℝ))) := by
      simp [expErr, ratAbs'_eq]
    rw [he, pow_add]
    calc |(r : ℝ)| ^ n * (((n + 1 : ℕ) : ℝ) / ((fact n : ℝ) * (n : ℝ)))
        ≤ (1 / (2 : ℝ) ^ shift) *
          ((idivCeil ((n + 1 : ℕ) * (2 ^ extra : ℕ)) (fact n * n) : ℝ) / (2 : ℝ) ^ extra) :=
          mul_le_mul hpow hcoef (by positivity) (by positivity)
      _ = (idivCeil ((n + 1 : ℕ) * (2 ^ extra : ℕ)) (fact n * n) : ℝ) / ((2 : ℝ) ^ shift * (2 : ℝ) ^ extra) := by
          ring

theorem expTaylorLoop_spec (r : ℚ) (W : ℕ) :
    ∀ (rem m : ℕ) (tLo tHi sLo sHi : ℤ),
      (tLo : ℝ) ≤ (2 : ℝ) ^ W * ((r : ℝ) ^ m / m.factorial) →
      (2 : ℝ) ^ W * ((r : ℝ) ^ m / m.factorial) ≤ tHi →
      (sLo : ℝ) ≤ (2 : ℝ) ^ W * ∑ k ∈ range m, (r : ℝ) ^ k / k.factorial →
      (2 : ℝ) ^ W * ∑ k ∈ range m, (r : ℝ) ^ k / k.factorial ≤ sHi →
      ((expTaylorLoop r.num r.den rem m tLo tHi sLo sHi).1 : ℝ) ≤
        (2 : ℝ) ^ W * ∑ k ∈ range (m + rem), (r : ℝ) ^ k / k.factorial ∧
      (2 : ℝ) ^ W * ∑ k ∈ range (m + rem), (r : ℝ) ^ k / k.factorial ≤
        ((expTaylorLoop r.num r.den rem m tLo tHi sLo sHi).2 : ℝ)
  | 0, m, tLo, tHi, sLo, sHi, _, _, hs1, hs2 => by
      simpa [expTaylorLoop] using ⟨hs1, hs2⟩
  | rem + 1, m, tLo, tHi, sLo, sHi, ht1, ht2, hs1, hs2 => by
      simp only [expTaylorLoop]
      have hd : 0 < (m + 1) * r.den := Nat.mul_pos (Nat.succ_pos m) r.den_pos
      have hnext : (2 : ℝ) ^ W * ((r : ℝ) ^ (m + 1) / (m + 1).factorial) =
          ((2 : ℝ) ^ W * ((r : ℝ) ^ m / m.factorial)) * (r.num : ℝ) / (((m + 1) * r.den : ℕ) : ℝ) := by
        have hq : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by rw [Rat.cast_def]
        rw [pow_succ, Nat.factorial_succ, hq]
        push_cast
        have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
        have hden : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_pos.ne'
        field_simp
      obtain ⟨ht1', ht2'⟩ := ivMulDiv_spec hd ht1 ht2
      rw [← hnext] at ht1' ht2'
      have hsum : (2 : ℝ) ^ W * ∑ k ∈ range (m + 1), (r : ℝ) ^ k / k.factorial =
          (2 : ℝ) ^ W * ∑ k ∈ range m, (r : ℝ) ^ k / k.factorial +
          (2 : ℝ) ^ W * ((r : ℝ) ^ m / m.factorial) := by
        rw [sum_range_succ, mul_add]
      have hs1' : ((sLo + tLo : ℤ) : ℝ) ≤ (2 : ℝ) ^ W * ∑ k ∈ range (m + 1), (r : ℝ) ^ k / k.factorial := by
        rw [hsum]; push_cast; linarith
      have hs2' : (2 : ℝ) ^ W * ∑ k ∈ range (m + 1), (r : ℝ) ^ k / k.factorial ≤ ((sHi + tHi : ℤ) : ℝ) := by
        rw [hsum]; push_cast; linarith
      have key := expTaylorLoop_spec r W rem (m + 1) _ _ (sLo + tLo) (sHi + tHi) ht1' ht2' hs1' hs2'
      rwa [show m + 1 + rem = m + (rem + 1) by omega] at key

theorem expSmall_spec {r : ℚ} (h0 : 0 ≤ r) (h1 : r ≤ 1) {n : ℕ} (hn : 0 < n) :
    ((expSmall r n).1 : ℝ) ≤ Real.exp r ∧ Real.exp r ≤ (expSmall r n).2 := by
  have h0' : (0 : ℝ) ≤ r := by exact_mod_cast h0
  have hr : |r| ≤ 1 := by rw [abs_of_nonneg h0]; exact h1
  have hb := Real.exp_bound (x := (r : ℝ)) (by rw [abs_of_nonneg h0']; exact_mod_cast h1) hn
  have he : (expErr (ratAbs' r) n : ℝ) = |(r : ℝ)| ^ n * (n.succ / (n.factorial * n)) := by
    simp [expErr, fact_eq, ratAbs'_eq]
  rw [← he] at hb
  obtain ⟨hl, hh⟩ := abs_le.mp hb
  set extra := 20 * n + 40
  set W := extra + 3 * min (ratShift r) 1080
  have h2W : (0 : ℝ) < (2 : ℝ) ^ W := by positivity
  obtain ⟨hs1, hs2⟩ := expTaylorLoop_spec r W n 0 (2 ^ W : ℕ) (2 ^ W : ℕ) 0 0
    (by simp) (by simp) (by simp) (by simp)
  simp only [zero_add] at hs1 hs2
  have hs1' : ((mkDyadic (expTaylorLoop r.num r.den n 0 (2 ^ W : ℕ) (2 ^ W : ℕ) 0 0).1 W : ℚ) : ℝ) ≤
      ∑ k ∈ range n, (r : ℝ) ^ k / k.factorial := by
    rw [mkDyadic_eq, div_le_iff₀ h2W]; linarith
  have hs2' : ∑ k ∈ range n, (r : ℝ) ^ k / k.factorial ≤
      ((mkDyadic (expTaylorLoop r.num r.den n 0 (2 ^ W : ℕ) (2 ^ W : ℕ) 0 0).2 W : ℚ) : ℝ) := by
    rw [mkDyadic_eq, le_div_iff₀ h2W]; linarith
  have heFast := expErrFast_ge hr hn extra
  change ((mkDyadic (expTaylorLoop r.num r.den n 0 (2 ^ W : ℕ) (2 ^ W : ℕ) 0 0).1 W - expErrFast r n extra : ℚ) : ℝ) ≤ Real.exp r ∧
    Real.exp r ≤ ((mkDyadic (expTaylorLoop r.num r.den n 0 (2 ^ W : ℕ) (2 ^ W : ℕ) 0 0).2 W + expErrFast r n extra : ℚ) : ℝ)
  rw [Rat.cast_sub, Rat.cast_add]
  constructor <;> linarith

theorem sqIterNat_spec (p : ℕ) : ∀ (s : ℕ) (l u : ℕ) (x : ℝ),
    (l : ℝ) / (2 : ℝ) ^ p ≤ Real.exp x → Real.exp x ≤ (u : ℝ) / (2 : ℝ) ^ p →
    ((sqIterNat p s l u).1 : ℝ) / (2 : ℝ) ^ p ≤ Real.exp (2 ^ s * x) ∧
    Real.exp (2 ^ s * x) ≤ ((sqIterNat p s l u).2 : ℝ) / (2 : ℝ) ^ p
  | 0, l, u, x, h1, h2 => by simpa [sqIterNat] using ⟨h1, h2⟩
  | s + 1, l, u, x, h1, h2 => by
      simp only [sqIterNat]
      have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
      have hx2 : Real.exp (2 * x) = Real.exp x * Real.exp x := by
        rw [← Real.exp_add]; ring_nf
      have hep := Real.exp_pos x
      have hlo : (((l * l) >>> p : ℕ) : ℝ) / (2 : ℝ) ^ p ≤ Real.exp (2 * x) := by
        rw [Nat.shiftRight_eq_div_pow]
        have hdiv : ((l * l / 2 ^ p : ℕ) : ℝ) * (2 : ℝ) ^ p ≤ (l * l : ℕ) := by
          exact_mod_cast Nat.div_mul_le_self (l * l) (2 ^ p)
        have hsq : ((l * l / 2 ^ p : ℕ) : ℝ) / (2 : ℝ) ^ p ≤ ((l : ℝ) / (2 : ℝ) ^ p) * ((l : ℝ) / (2 : ℝ) ^ p) := by
          rw [div_mul_div_comm, div_le_div_iff₀ h2p (by positivity)]
          push_cast at hdiv ⊢
          nlinarith
        calc ((l * l / 2 ^ p : ℕ) : ℝ) / (2 : ℝ) ^ p
            ≤ ((l : ℝ) / (2 : ℝ) ^ p) * ((l : ℝ) / (2 : ℝ) ^ p) := hsq
          _ ≤ Real.exp x * Real.exp x := mul_le_mul h1 h1 (by positivity) hep.le
          _ = Real.exp (2 * x) := hx2.symm
      have hhi : Real.exp (2 * x) ≤ (((u * u + 2 ^ p - 1) >>> p : ℕ) : ℝ) / (2 : ℝ) ^ p := by
        rw [Nat.shiftRight_eq_div_pow]
        have hposN : 0 < 2 ^ p := Nat.two_pow_pos p
        have hdiv : u * u ≤ ((u * u + 2 ^ p - 1) / 2 ^ p) * 2 ^ p := by
          have hm := Nat.div_add_mod (u * u + 2 ^ p - 1) (2 ^ p)
          rw [Nat.mul_comm] at hm
          have hlt := Nat.mod_lt (u * u + 2 ^ p - 1) hposN
          omega
        have hdivR : (u : ℝ) * u ≤ (((u * u + 2 ^ p - 1) / 2 ^ p : ℕ) : ℝ) * (2 : ℝ) ^ p := by
          exact_mod_cast hdiv
        have hsq : ((u : ℝ) / (2 : ℝ) ^ p) * ((u : ℝ) / (2 : ℝ) ^ p) ≤
            (((u * u + 2 ^ p - 1) / 2 ^ p : ℕ) : ℝ) / (2 : ℝ) ^ p := by
          rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) h2p]
          nlinarith
        calc Real.exp (2 * x) = Real.exp x * Real.exp x := hx2
          _ ≤ ((u : ℝ) / (2 : ℝ) ^ p) * ((u : ℝ) / (2 : ℝ) ^ p) :=
              mul_le_mul h2 h2 hep.le (by positivity)
          _ ≤ (((u * u + 2 ^ p - 1) / 2 ^ p : ℕ) : ℝ) / (2 : ℝ) ^ p := hsq
      have key := sqIterNat_spec p s ((l * l) >>> p) ((u * u + 2 ^ p - 1) >>> p) (2 * x) hlo hhi
      rwa [show (2 : ℝ) ^ (s + 1) * x = 2 ^ s * (2 * x) by ring]

theorem sqIter_spec (p : ℕ) : ∀ (s : ℕ) (b : ℚ × ℚ) (x : ℝ),
    (b.1 : ℝ) ≤ Real.exp x → Real.exp x ≤ b.2 →
    ((sqIter p s b).1 : ℝ) ≤ Real.exp (2 ^ s * x) ∧ Real.exp (2 ^ s * x) ≤ (sqIter p s b).2
  | 0, b, x, h1, h2 => by simpa [sqIter] using ⟨h1, h2⟩
  | s + 1, b, x, h1, h2 => by
      simp only [sqIter]
      have hep := Real.exp_pos x
      have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
      set l0 : ℚ := if b.1 < 0 then 0 else b.1
      set u0 : ℚ := if b.2 < 0 then 0 else b.2
      have hl0_nn : 0 ≤ l0 := by
        dsimp [l0]; split_ifs with h
        · exact le_refl 0
        · exact not_lt.mp h
      have hu0_nn : 0 ≤ u0 := by
        dsimp [u0]; split_ifs with h
        · exact le_refl 0
        · exact not_lt.mp h
      have hl0_le : (l0 : ℝ) ≤ Real.exp x := by
        dsimp [l0]; split_ifs with h
        · simpa using hep.le
        · exact h1
      have hu0_ge : Real.exp x ≤ (u0 : ℝ) := by
        dsimp [u0]; split_ifs with h
        · have : (b.2 : ℝ) < 0 := by exact_mod_cast h
          linarith
        · exact h2
      have hlNum_nn : 0 ≤ idivFloor (l0.num * (2 ^ p : ℕ)) l0.den := by
        unfold idivFloor
        exact Int.ediv_nonneg (mul_nonneg (Rat.num_nonneg.mpr hl0_nn) (by positivity))
          (Int.natCast_nonneg _)
      have huNum_nn : 0 ≤ idivCeil (u0.num * (2 ^ p : ℕ)) u0.den := by
        have hc := le_idivCeil (u0.num * (2 ^ p : ℕ)) u0.den_pos
        have hnn : (0 : ℝ) ≤ ((u0.num * (2 ^ p : ℕ) : ℤ) : ℝ) := by
          exact_mod_cast mul_nonneg (Rat.num_nonneg.mpr hu0_nn) (by positivity)
        have hd : (0 : ℝ) < u0.den := by exact_mod_cast u0.den_pos
        have hR : (0 : ℝ) ≤ (idivCeil (u0.num * (2 ^ p : ℕ)) u0.den : ℝ) := by nlinarith
        exact_mod_cast hR
      have hl_cast : (((idivFloor (l0.num * (2 ^ p : ℕ)) l0.den).toNat : ℕ) : ℝ) =
          (idivFloor (l0.num * (2 ^ p : ℕ)) l0.den : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hlNum_nn
      have hu_cast : (((idivCeil (u0.num * (2 ^ p : ℕ)) u0.den).toNat : ℕ) : ℝ) =
          (idivCeil (u0.num * (2 ^ p : ℕ)) u0.den : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg huNum_nn
      have hlo : (((idivFloor (l0.num * (2 ^ p : ℕ)) l0.den).toNat : ℕ) : ℝ) / (2 : ℝ) ^ p ≤ Real.exp x := by
        rw [hl_cast]
        have hf := idivFloor_le (l0.num * (2 ^ p : ℕ)) l0.den_pos
        have hq : (l0 : ℝ) = (l0.num : ℝ) / (l0.den : ℝ) := by rw [Rat.cast_def]
        have hd : (0 : ℝ) < l0.den := by exact_mod_cast l0.den_pos
        have hle : (idivFloor (l0.num * (2 ^ p : ℕ)) l0.den : ℝ) / (2 : ℝ) ^ p ≤ (l0 : ℝ) := by
          rw [hq, div_le_div_iff₀ h2p hd]; push_cast at hf ⊢; nlinarith
        exact le_trans hle hl0_le
      have hhi : Real.exp x ≤ (((idivCeil (u0.num * (2 ^ p : ℕ)) u0.den).toNat : ℕ) : ℝ) / (2 : ℝ) ^ p := by
        rw [hu_cast]
        have hc := le_idivCeil (u0.num * (2 ^ p : ℕ)) u0.den_pos
        have hq : (u0 : ℝ) = (u0.num : ℝ) / (u0.den : ℝ) := by rw [Rat.cast_def]
        have hd : (0 : ℝ) < u0.den := by exact_mod_cast u0.den_pos
        have hge : (u0 : ℝ) ≤ (idivCeil (u0.num * (2 ^ p : ℕ)) u0.den : ℝ) / (2 : ℝ) ^ p := by
          rw [hq, div_le_div_iff₀ hd h2p]; push_cast at hc ⊢; nlinarith
        exact le_trans hu0_ge hge
      obtain ⟨k1, k2⟩ := sqIterNat_spec p (s + 1) _ _ x hlo hhi
      rw [mkDyadic_eq, mkDyadic_eq]
      exact ⟨by simpa using k1, by simpa using k2⟩

theorem expTerms_pos (p : ℕ) : 0 < expTerms p := by unfold expTerms; omega

theorem lt_two_pow_expShift {t : ℚ} (ht : 0 ≤ t) : t < 2 ^ expShift t := by
  have hnum : (0 : ℤ) ≤ t.num := Rat.num_nonneg.mpr ht
  have h1 : t ≤ (t.num : ℚ) := by
    have hd : (1 : ℚ) ≤ t.den := by exact_mod_cast t.den_pos
    have hn : (0 : ℚ) ≤ t.num := by exact_mod_cast hnum
    calc t = (t.num : ℚ) / t.den := (Rat.num_div_den t).symm
      _ ≤ (t.num : ℚ) / 1 := div_le_div_of_nonneg_left hn one_pos hd
      _ = t.num := by simp
  have h2 : (t.num.toNat : ℚ) = t.num := by exact_mod_cast Int.toNat_of_nonneg hnum
  have h3 : t.num.toNat < 2 ^ (t.num.toNat.log2 + 1) := Nat.lt_log2_self
  have h4 : 2 ^ (t.num.toNat.log2 + 1) ≤ 2 ^ expShift t :=
    Nat.pow_le_pow_right (by norm_num) (by unfold expShift; omega)
  have h5 : ((t.num.toNat : ℕ) : ℚ) < ((2 ^ expShift t : ℕ) : ℚ) := by exact_mod_cast lt_of_lt_of_le h3 h4
  push_cast at h5
  linarith

theorem expPosBounds_spec {t : ℚ} (ht : 0 ≤ t) (p : ℕ) :
    ((expPosBounds t p).1 : ℝ) ≤ Real.exp t ∧ Real.exp t ≤ (expPosBounds t p).2 := by
  unfold expPosBounds
  split_ifs with hsmall
  · refine expSmall_spec ht ?_ (expTerms_pos p)
    have : (1 : ℚ) / 2 ^ 20 ≤ 1 := by norm_num
    linarith
  · have hpos : (0 : ℚ) < 2 ^ expShift t := by positivity
    have hr0 : 0 ≤ t / 2 ^ expShift t := div_nonneg ht hpos.le
    have hr1 : t / 2 ^ expShift t ≤ 1 := by
      rw [div_le_one hpos]; exact (lt_two_pow_expShift ht).le
    obtain ⟨h1, h2⟩ := expSmall_spec hr0 hr1 (expTerms_pos p)
    have key := sqIter_spec p (expShift t) _ _ h1 h2
    have he : (2 : ℝ) ^ expShift t * ((t / 2 ^ expShift t : ℚ) : ℝ) = t := by
      push_cast; field_simp
    rwa [he] at key

theorem expBounds_spec (q : ℚ) (p : ℕ) :
    ((expBounds q p).1 : ℝ) ≤ Real.exp q ∧ Real.exp q ≤ (expBounds q p).2 := by
  unfold expBounds
  dsimp only
  by_cases hq : 0 ≤ q
  · simp only [hq, ↓reduceIte]; exact expPosBounds_spec hq p
  · simp only [hq, ↓reduceIte]
    have hq' : 0 ≤ -q := by linarith [not_le.mp hq]
    obtain ⟨h1, h2⟩ := expPosBounds_spec hq' p
    push_cast at h1 h2
    have hinv : Real.exp (q : ℝ) = 1 / Real.exp (-(q : ℝ)) := by
      rw [Real.exp_neg]; simp
    have hpos := Real.exp_pos (-(q : ℝ))
    constructor
    · by_cases hb : 0 < (expPosBounds (-q) p).2
      · simp only [hb, ↓reduceIte]; push_cast; rw [hinv]
        exact one_div_le_one_div_of_le hpos h2
      · simp only [hb, ↓reduceIte]; push_cast; exact (Real.exp_pos _).le
    · by_cases hb : 0 < (expPosBounds (-q) p).1
      · simp only [hb, ↓reduceIte]; push_cast; rw [hinv]
        exact one_div_le_one_div_of_le (by exact_mod_cast hb) h1
      · simp only [hb, ↓reduceIte]; push_cast
        exact Real.exp_le_one_iff.mpr (by exact_mod_cast (not_le.mp hq).le)

/-! ### log -/

theorem logSeries_eq (y : ℚ) (n : ℕ) :
    (logSeries y n : ℝ) = ∑ i ∈ range n, (y : ℝ) ^ (i + 1) / (i + 1) := by
  induction n with
  | zero => simp [logSeries]
  | succ n ih => rw [logSeries, sum_range_succ, ← ih]; push_cast; ring

/-- `log (1 - y)` lies within `logErr y n` of `-logSeries y n`. -/
theorem log_one_sub_bounds {y : ℚ} (hy : |y| ≤ 1 / 2) (n : ℕ) :
    ((-logSeries y n - logErr y n : ℚ) : ℝ) ≤ Real.log (1 - y) ∧
      Real.log (1 - y) ≤ ((-logSeries y n + logErr y n : ℚ) : ℝ) := by
  have hy' : |(y : ℝ)| < 1 := by
    have : ((|y| : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := Rat.cast_le.mpr hy
    rw [Rat.cast_abs] at this
    push_cast at this
    linarith
  have hb := Real.abs_log_sub_add_sum_range_le hy' n
  have he : (logErr y n : ℝ) = |(y : ℝ)| ^ (n + 1) / (1 - |(y : ℝ)|) := by
    simp [logErr, ratAbs'_eq]
  rw [← logSeries_eq, ← he] at hb
  obtain ⟨hl, hh⟩ := abs_le.mp hb
  push_cast
  constructor <;> linarith

theorem logSeriesLoop_spec (y : ℚ) (W : ℕ) :
    ∀ (rem i : ℕ) (pLo pHi sLo sHi : ℤ),
      (pLo : ℝ) ≤ (2 : ℝ) ^ W * (y : ℝ) ^ i →
      (2 : ℝ) ^ W * (y : ℝ) ^ i ≤ pHi →
      (sLo : ℝ) ≤ (2 : ℝ) ^ W * ∑ k ∈ range i, (y : ℝ) ^ (k + 1) / (k + 1) →
      (2 : ℝ) ^ W * ∑ k ∈ range i, (y : ℝ) ^ (k + 1) / (k + 1) ≤ sHi →
      let r := logSeriesLoop y.num y.den rem i pLo pHi sLo sHi
      (r.1 : ℝ) ≤ (2 : ℝ) ^ W * (y : ℝ) ^ (i + rem) ∧
      (2 : ℝ) ^ W * (y : ℝ) ^ (i + rem) ≤ r.2.1 ∧
      (r.2.2.1 : ℝ) ≤ (2 : ℝ) ^ W * ∑ k ∈ range (i + rem), (y : ℝ) ^ (k + 1) / (k + 1) ∧
      (2 : ℝ) ^ W * ∑ k ∈ range (i + rem), (y : ℝ) ^ (k + 1) / (k + 1) ≤ r.2.2.2
  | 0, i, pLo, pHi, sLo, sHi, hp1, hp2, hs1, hs2 => by
      simpa [logSeriesLoop] using ⟨hp1, hp2, hs1, hs2⟩
  | rem + 1, i, pLo, pHi, sLo, sHi, hp1, hp2, hs1, hs2 => by
      simp only [logSeriesLoop]
      have hnext : (2 : ℝ) ^ W * (y : ℝ) ^ (i + 1) =
          ((2 : ℝ) ^ W * (y : ℝ) ^ i) * (y.num : ℝ) / (y.den : ℝ) := by
        have hq : (y : ℝ) = (y.num : ℝ) / (y.den : ℝ) := by rw [Rat.cast_def]
        rw [pow_succ, hq]; ring
      obtain ⟨hp1', hp2'⟩ := ivMulDiv_spec y.den_pos hp1 hp2
      rw [← hnext] at hp1' hp2'
      have hi1 : 0 < i + 1 := Nat.succ_pos i
      have hi1R : (0 : ℝ) < (i + 1 : ℕ) := by exact_mod_cast hi1
      have ht1 : (idivFloor (ivMulDiv pLo pHi y.num y.den).1 (i + 1) : ℝ) ≤
          (2 : ℝ) ^ W * ((y : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) := by
        have hf := idivFloor_le (ivMulDiv pLo pHi y.num y.den).1 hi1
        rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
        push_cast at hf ⊢
        linarith
      have ht2 : (2 : ℝ) ^ W * ((y : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) ≤
          (idivCeil (ivMulDiv pLo pHi y.num y.den).2 (i + 1) : ℝ) := by
        have hc := le_idivCeil (ivMulDiv pLo pHi y.num y.den).2 hi1
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        push_cast at hc ⊢
        linarith
      have hsum : (2 : ℝ) ^ W * ∑ k ∈ range (i + 1), (y : ℝ) ^ (k + 1) / (k + 1) =
          (2 : ℝ) ^ W * ∑ k ∈ range i, (y : ℝ) ^ (k + 1) / (k + 1) +
          (2 : ℝ) ^ W * ((y : ℝ) ^ (i + 1) / ((i : ℝ) + 1)) := by
        rw [sum_range_succ, mul_add]
      have hs1' : ((sLo + idivFloor (ivMulDiv pLo pHi y.num y.den).1 (i + 1) : ℤ) : ℝ) ≤
          (2 : ℝ) ^ W * ∑ k ∈ range (i + 1), (y : ℝ) ^ (k + 1) / (k + 1) := by
        rw [hsum]; push_cast; linarith
      have hs2' : (2 : ℝ) ^ W * ∑ k ∈ range (i + 1), (y : ℝ) ^ (k + 1) / (k + 1) ≤
          ((sHi + idivCeil (ivMulDiv pLo pHi y.num y.den).2 (i + 1) : ℤ) : ℝ) := by
        rw [hsum]; push_cast; linarith
      have key := logSeriesLoop_spec y W rem (i + 1) _ _ _ _ hp1' hp2' hs1' hs2'
      rwa [show i + 1 + rem = i + (rem + 1) by omega] at key

theorem logSeriesBounds_spec {y : ℚ} (hy : |y| ≤ 1 / 2) (n p : ℕ) :
    ((logSeriesBounds y n p).1 : ℝ) ≤ -Real.log (1 - y) ∧
    -Real.log (1 - y) ≤ ((logSeriesBounds y n p).2 : ℝ) := by
  obtain ⟨h1, h2⟩ := log_one_sub_bounds hy n
  push_cast at h1 h2
  set W := p + 24 + min (ratShift y) 1080
  have h2W : (0 : ℝ) < (2 : ℝ) ^ W := by positivity
  obtain ⟨hp1, hp2, hs1, hs2⟩ := logSeriesLoop_spec y W n 0 (2 ^ W : ℕ) (2 ^ W : ℕ) 0 0
    (by simp) (by simp) (by simp) (by simp)
  simp only [zero_add] at hp1 hp2 hs1 hs2
  set r := logSeriesLoop y.num y.den n 0 (2 ^ W : ℕ) (2 ^ W : ℕ) 0 0
  have hyn : (2 : ℝ) ^ W * |(y : ℝ)| ^ n ≤ (max (-r.1) r.2.1 : ℤ) := by
    rw [← abs_pow, ← abs_of_pos h2W, ← abs_mul, abs_le]
    push_cast
    constructor
    · have : (-r.1 : ℝ) ≤ max (-r.1 : ℝ) (r.2.1 : ℝ) := le_max_left _ _
      linarith
    · exact le_trans hp2 (le_max_right _ _)
  have habs_y : |(y : ℝ)| = (y.num.natAbs : ℝ) / (y.den : ℝ) := by
    rw [Rat.cast_def, abs_div, Nat.abs_cast]
    congr 1
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have hdR : (0 : ℝ) < y.den := by exact_mod_cast y.den_pos
  have herr_pow : (2 : ℝ) ^ W * |(y : ℝ)| ^ (n + 1) ≤
      (idivCeil (max (-r.1) r.2.1 * (y.num.natAbs : ℤ)) y.den : ℝ) := by
    have hc := le_idivCeil (max (-r.1) r.2.1 * (y.num.natAbs : ℤ)) y.den_pos
    rw [Int.cast_mul, Int.cast_natCast] at hc
    have hmul : (2 : ℝ) ^ W * |(y : ℝ)| ^ (n + 1) * (y.den : ℝ) =
        ((2 : ℝ) ^ W * |(y : ℝ)| ^ n) * (y.num.natAbs : ℝ) := by
      rw [pow_succ, habs_y]; field_simp
    have hle : ((2 : ℝ) ^ W * |(y : ℝ)| ^ n) * (y.num.natAbs : ℝ) ≤
        ((max (-r.1) r.2.1 : ℤ) : ℝ) * (y.num.natAbs : ℝ) :=
      mul_le_mul_of_nonneg_right hyn (by positivity)
    nlinarith
  have hyR : |(y : ℝ)| ≤ 1 / 2 := by
    have : ((|y| : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := Rat.cast_le.mpr hy
    simpa [Rat.cast_abs] using this
  have hlogErr : (logErr y n : ℝ) ≤
      (2 * (idivCeil (max (-r.1) r.2.1 * (y.num.natAbs : ℤ)) y.den : ℝ)) / (2 : ℝ) ^ W := by
    have he : (logErr y n : ℝ) = |(y : ℝ)| ^ (n + 1) / (1 - |(y : ℝ)|) := by
      simp [logErr, ratAbs'_eq]
    rw [he, div_le_div_iff₀ (by linarith) h2W]
    have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ W * |(y : ℝ)| ^ (n + 1) := by positivity
    nlinarith
  rw [logSeries_eq] at h1 h2
  have hs1' : (r.2.2.1 : ℝ) / (2 : ℝ) ^ W ≤ ∑ k ∈ range n, (y : ℝ) ^ (k + 1) / (k + 1) := by
    rw [div_le_iff₀ h2W]; linarith
  have hs2' : ∑ k ∈ range n, (y : ℝ) ^ (k + 1) / (k + 1) ≤ (r.2.2.2 : ℝ) / (2 : ℝ) ^ W := by
    rw [le_div_iff₀ h2W]; linarith
  have h1' : ((logSeriesBounds y n p).1 : ℝ) =
      (r.2.2.1 : ℝ) / (2 : ℝ) ^ W -
        2 * (idivCeil (max (-r.1) r.2.1 * (y.num.natAbs : ℤ)) y.den : ℝ) / (2 : ℝ) ^ W := by
    unfold logSeriesBounds
    dsimp only
    rw [mkDyadic_eq]
    change (((r.2.2.1 - 2 * idivCeil (max (-r.1) r.2.1 * (y.num.natAbs : ℤ)) y.den : ℤ) : ℝ) / (2 : ℝ) ^ W) = _
    rw [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, sub_div]
  have h2' : ((logSeriesBounds y n p).2 : ℝ) =
      (r.2.2.2 : ℝ) / (2 : ℝ) ^ W +
        2 * (idivCeil (max (-r.1) r.2.1 * (y.num.natAbs : ℤ)) y.den : ℝ) / (2 : ℝ) ^ W := by
    unfold logSeriesBounds
    dsimp only
    rw [mkDyadic_eq]
    change (((r.2.2.2 + 2 * idivCeil (max (-r.1) r.2.1 * (y.num.natAbs : ℤ)) y.den : ℤ) : ℝ) / (2 : ℝ) ^ W) = _
    rw [Int.cast_add, Int.cast_mul, Int.cast_ofNat, add_div]
  rw [h1', h2']
  constructor <;> linarith

theorem ln2Check_spec (p : ℕ) :
    ((ln2Check p).1 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (ln2Check p).2 := by
  obtain ⟨h1, h2⟩ := logSeriesBounds_spec (y := 1 / 2) (by norm_num) (p + 2) p
  have hl : -Real.log (1 - ((1 / 2 : ℚ) : ℝ)) = Real.log 2 := by
    rw [show (1 : ℝ) - ((1 / 2 : ℚ) : ℝ) = (2 : ℝ)⁻¹ by push_cast; norm_num, Real.log_inv, neg_neg]
  rw [hl] at h1 h2
  exact ⟨h1, h2⟩

theorem ln2Cache_spec {i : ℕ} {t : Thunk (ℚ × ℚ)} (h : ln2Cache[i]? = some t) :
    ∃ p, t.get = ln2Check p := by
  simp only [ln2Cache, Array.getElem?_map, List.getElem?_toArray] at h
  cases h' : (List.range 5)[i]? with
  | none => simp [h'] at h
  | some j =>
    simp only [h', Option.map_some, Option.some.injEq] at h
    subst h
    exact ⟨zivPrec j, rfl⟩

theorem ln2Bounds_spec (p : ℕ) :
    ((ln2Bounds p).1 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (ln2Bounds p).2 := by
  unfold ln2Bounds
  split_ifs
  · cases h : ln2Cache[Nat.log2 (p / 128)]? with
    | none => exact ln2Check_spec p
    | some t =>
      dsimp only
      obtain ⟨p', hp'⟩ := ln2Cache_spec h
      rw [hp']
      exact ln2Check_spec p'
  · exact ln2Check_spec p

theorem logBounds_spec {q : ℚ} (hq : 0 < q) (p : ℕ) :
    ((logBounds q p).1 : ℝ) ≤ Real.log q ∧ Real.log q ≤ (logBounds q p).2 := by
  unfold logBounds
  dsimp only
  by_cases hy : ratAbs' (1 - q / pow2 (logRedExp q)) ≤ 1 / 2
  · simp only [hy, ↓reduceIte]
    set e := logRedExp q
    set y : ℚ := 1 - q / pow2 e with hydef
    rw [ratAbs'_eq] at hy
    obtain ⟨hB1, hB2⟩ := logSeriesBounds_spec hy (logTerms y p) p
    obtain ⟨hL1, hL2⟩ := ln2Bounds_spec p
    have h2e : (0 : ℝ) < (2 : ℝ) ^ e := zpow_pos (by norm_num) e
    have hlog : Real.log q = Real.log (1 - (y : ℝ)) + e * Real.log 2 := by
      have : (1 : ℝ) - y = (q : ℝ) / (2 : ℝ) ^ e := by
        rw [hydef]; push_cast; rw [pow2_cast]; ring
      rw [this, Real.log_div (by exact_mod_cast hq.ne') h2e.ne', Real.log_zpow]; ring
    rw [hlog]
    by_cases he : 0 ≤ e
    · simp only [he, ↓reduceIte]
      have he' : (0 : ℝ) ≤ e := by exact_mod_cast he
      have := mul_le_mul_of_nonneg_left hL1 he'
      have := mul_le_mul_of_nonneg_left hL2 he'
      push_cast
      constructor <;> linarith
    · simp only [he, ↓reduceIte]
      have he' : (e : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp he).le
      have := mul_le_mul_of_nonpos_left hL1 he'
      have := mul_le_mul_of_nonpos_left hL2 he'
      push_cast
      constructor <;> linarith
  · simp only [hy, ↓reduceIte]
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    push_cast
    constructor
    · have := Real.one_sub_inv_le_log_of_pos hq'
      simpa [one_div] using this
    · exact Real.log_le_sub_one_of_pos hq'


/-! ### Ziv loop and rounding -/

theorem ziv_eq (f : ℕ → ℚ × ℚ) (rnd : ℚ → UInt64) (pick : ℚ × ℚ → ℚ) :
    ∀ fuel k, ∃ p, (ziv f rnd pick k fuel).1 = rnd (pick (f p))
  | 0, k => ⟨_, rfl⟩
  | fuel + 1, k => by
    simp only [ziv]
    split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · exact ziv_eq f rnd pick fuel (k + 1)

theorem zivDown_loR {f : ℕ → ℚ × ℚ} {y : ℝ} (hf : ∀ p, ((f p).1 : ℝ) ≤ y) :
    loR (bitsToEVal (zivDown f).1) y := by
  obtain ⟨p, hp⟩ := ziv_eq f ofRatDown Prod.fst zivFuel 0
  unfold zivDown; rw [hp]
  exact loR_mono (ofRatDown_isRoundDownR _).1 (hf p)

theorem zivUp_hiR {f : ℕ → ℚ × ℚ} {y : ℝ} (hf : ∀ p, y ≤ ((f p).2 : ℝ)) :
    hiR (bitsToEVal (zivUp f).1) y := by
  obtain ⟨p, hp⟩ := ziv_eq f ofRatUp Prod.snd zivFuel 0
  unfold zivUp; rw [hp]
  exact hiR_mono (ofRatUp_isRoundUpR _).1 (hf p)

theorem ofRatDown_loR {c : ℚ} {y : ℝ} (h : (c : ℝ) ≤ y) : loR (bitsToEVal (ofRatDown c)) y :=
  loR_mono (ofRatDown_isRoundDownR c).1 h

theorem ofRatUp_hiR {c : ℚ} {y : ℝ} (h : y ≤ (c : ℝ)) : hiR (bitsToEVal (ofRatUp c)) y :=
  hiR_mono (ofRatUp_isRoundUpR c).1 h

theorem bitsToEVal_posInf : bitsToEVal posInf = some .posInf := by decide
theorem bitsToEVal_negInf : bitsToEVal negInf = some .negInf := by decide

theorem loR_ofBits {B : UInt64} {y : ℝ} (h : loR (bitsToEVal B) y) :
    loR (bitsToEVal (Float.ofBits B).toBits) y := by
  rcases hB : bitsToEVal B with _ | ev
  · rw [hB] at h; exact h.elim
  · rw [bitsToEVal_toBits_ofBits hB, ← hB]; exact h

theorem hiR_ofBits {B : UInt64} {y : ℝ} (h : hiR (bitsToEVal B) y) :
    hiR (bitsToEVal (Float.ofBits B).toBits) y := by
  rcases hB : bitsToEVal B with _ | ev
  · rw [hB] at h; exact h.elim
  · rw [bitsToEVal_toBits_ofBits hB, ← hB]; exact h

/-! ### Overflow / underflow thresholds -/

theorem two_pow_eq_exp (n : ℕ) : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by
  rw [← Real.log_pow, Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 2) n)]

theorem expOvfBound_le_exp {q : ℝ} (hq : 710 < q) : (expOvfBound : ℝ) ≤ Real.exp q := by
  rw [expOvfBound, Rat.cast_pow, Rat.cast_ofNat, two_pow_eq_exp, Real.exp_le_exp]
  have := Real.log_two_lt_d9
  push_cast
  linarith

theorem exp_le_expUnfBound {q : ℝ} (hq : q < -746) : Real.exp q ≤ (expUnfBound : ℝ) := by
  rw [expUnfBound, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat, two_pow_eq_exp,
    one_div, ← Real.exp_neg, Real.exp_le_exp]
  have := Real.log_two_lt_d9
  push_cast
  linarith

/-! ### Rational-input lemmas -/

-- Keep the elaborator from evaluating `2^1024` / the rounding functions.
attribute [local irreducible] expOvfBound expUnfBound ofRatDown ofRatUp

theorem expRat_down (q : ℚ) : loR (bitsToEVal (expRat q false).1) (Real.exp q) := by
  unfold expRat
  by_cases h1 : 710 < q
  · simp only [h1, ↓reduceIte, Bool.false_eq_true]
    exact ofRatDown_loR (expOvfBound_le_exp (by exact_mod_cast h1))
  · by_cases h2 : q < -746
    · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]
      exact ofRatDown_loR (by push_cast; exact (Real.exp_pos _).le)
    · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]
      exact zivDown_loR (fun p => (expBounds_spec q p).1)

theorem expRat_up (q : ℚ) : hiR (bitsToEVal (expRat q true).1) (Real.exp q) := by
  unfold expRat
  by_cases h1 : 710 < q
  · simp only [h1, ↓reduceIte]
    rw [bitsToEVal_posInf]; trivial
  · by_cases h2 : q < -746
    · simp only [h1, h2, ↓reduceIte]
      exact ofRatUp_hiR (exp_le_expUnfBound (by exact_mod_cast h2))
    · simp only [h1, h2, ↓reduceIte]
      exact zivUp_hiR (fun p => (expBounds_spec q p).2)

theorem logRat_down {q : ℚ} {x : ℝ} (hq : 0 ≤ q) (hqx : (q : ℝ) ≤ x) :
    loR (bitsToEVal (logRat q false).1) (Real.log x) := by
  unfold logRat
  have hn : ¬ q < 0 := not_lt.mpr hq
  by_cases h0 : q = 0
  · simp only [h0, lt_self_iff_false, ↓reduceIte]
    rw [bitsToEVal_negInf]; trivial
  · have hq0 : 0 < q := lt_of_le_of_ne hq (Ne.symm h0)
    have hlog : Real.log q ≤ Real.log x := Real.log_le_log (by exact_mod_cast hq0) hqx
    by_cases h1 : q = 1
    · subst h1
      simp only [hn, ↓reduceIte, Bool.false_eq_true, one_ne_zero]
      exact ofRatDown_loR (by simpa using hlog)
    · simp only [hn, h0, h1, ↓reduceIte, Bool.false_eq_true]
      exact zivDown_loR (fun p => le_trans (logBounds_spec hq0 p).1 hlog)

theorem logRat_up {q : ℚ} {x : ℝ} (hxq : x ≤ (q : ℝ)) (hx : 0 < x) :
    hiR (bitsToEVal (logRat q true).1) (Real.log x) := by
  have hq0 : 0 < q := by exact_mod_cast lt_of_lt_of_le hx hxq
  unfold logRat
  have hn : ¬ q < 0 := not_lt.mpr hq0.le
  have h0 : q ≠ 0 := hq0.ne'
  have hlog : Real.log x ≤ Real.log q := Real.log_le_log hx hxq
  by_cases h1 : q = 1
  · subst h1
    simp only [hn, ↓reduceIte, one_ne_zero]
    exact ofRatUp_hiR (by simpa using hlog)
  · simp only [hn, h0, h1, ↓reduceIte]
    exact zivUp_hiR (fun p => le_trans hlog (logBounds_spec hq0 p).2)


/-! ### Bit-level and float-level lifting -/

theorem bitsToEVal_of_finite {b : UInt64} {s : Float.Model.UnpackedFloat.Sign} {m : ℕ} {e : ℤ} {hm : 0 < m}
    (hu : unpackBits b = .finite s m e hm) : bitsToEVal b = some (.rat (signedVal s m e)) := by
  simp [bitsToEVal, hu, toEVal]

theorem bitsToRat?_of_finite {b : UInt64} {s : Float.Model.UnpackedFloat.Sign} {m : ℕ} {e : ℤ} {hm : 0 < m}
    (hu : unpackBits b = .finite s m e hm) : bitsToRat? b = some (signedVal s m e) := by
  simp only [bitsToRat?, hu, toRat?_finite _ _ _ hm]

theorem isNaN_false_of_loR {f : Float} {x : ℝ} (h : loR (bitsToEVal f.toBits) x) :
    f.isNaN = false := by
  rcases hb : bitsToEVal f.toBits with _ | ev
  · rw [hb] at h; exact h.elim
  · exact not_isNaN_of_bitsToEVal hb

theorem isNaN_false_of_hiR {f : Float} {x : ℝ} (h : hiR (bitsToEVal f.toBits) x) :
    f.isNaN = false := by
  rcases hb : bitsToEVal f.toBits with _ | ev
  · rw [hb] at h; exact h.elim
  · exact not_isNaN_of_bitsToEVal hb

theorem expDownBits_loR {b : UInt64} {x : ℝ} (h : loR (bitsToEVal b) x) :
    loR (bitsToEVal (expDownBits b)) (Real.exp x) := by
  unfold expDownBits expBitsD
  cases hu : unpackBits b with
  | notANumber => simp [bitsToEVal, hu, toEVal, loR] at h
  | infinity s =>
    cases s with
    | negative =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ofRatDown_loR (by push_cast; exact (Real.exp_pos x).le)
    | positive => simp [bitsToEVal, hu, toEVal, loR] at h
  | zero s =>
    have h0 : (0 : ℝ) ≤ x := by simpa [bitsToEVal, hu, toEVal, loR] using h
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ofRatDown_loR (by push_cast; exact Real.one_le_exp h0)
  | finite s m e hm =>
    have hq : ((signedVal s m e : ℚ) : ℝ) ≤ x := by
      rw [bitsToEVal_of_finite hu] at h; exact h
    simp only [bitsToRat?_of_finite hu]
    exact loR_mono (expRat_down _) (Real.exp_le_exp.mpr hq)

theorem expUpBits_hiR {b : UInt64} {x : ℝ} (h : hiR (bitsToEVal b) x) :
    hiR (bitsToEVal (expUpBits b)) (Real.exp x) := by
  unfold expUpBits expBitsD
  cases hu : unpackBits b with
  | notANumber => simp [bitsToEVal, hu, toEVal, hiR] at h
  | infinity s =>
    cases s with
    | negative => simp [bitsToEVal, hu, toEVal, hiR] at h
    | positive => show hiR (bitsToEVal posInf) _; rw [bitsToEVal_posInf]; trivial
  | zero s =>
    have h0 : x ≤ 0 := by simpa [bitsToEVal, hu, toEVal, hiR] using h
    simp only [↓reduceIte]
    exact ofRatUp_hiR (by push_cast; exact Real.exp_le_one_iff.mpr h0)
  | finite s m e hm =>
    have hq : x ≤ ((signedVal s m e : ℚ) : ℝ) := by
      rw [bitsToEVal_of_finite hu] at h; exact h
    simp only [bitsToRat?_of_finite hu]
    exact hiR_mono (expRat_up _) (Real.exp_le_exp.mpr hq)

/-- `expDown` is a lower bound for `exp` (any input, extended reals). -/
theorem expDown_loR {a : Float} {x : ℝ} (h : loR (bitsToEVal a.toBits) x) :
    loR (bitsToEVal (Directed.expDown a).toBits) (Real.exp x) :=
  loR_ofBits (expDownBits_loR h)

/-- `expUp` is an upper bound for `exp` (any input, extended reals). -/
theorem expUp_hiR {a : Float} {x : ℝ} (h : hiR (bitsToEVal a.toBits) x) :
    hiR (bitsToEVal (Directed.expUp a).toBits) (Real.exp x) :=
  hiR_ofBits (expUpBits_hiR h)

theorem negInf_loR {x : ℝ} : loR (bitsToEVal (Float.ofBits negInf).toBits) x := by
  apply loR_ofBits; rw [bitsToEVal_negInf]; trivial

theorem posInf_hiR {x : ℝ} : hiR (bitsToEVal (Float.ofBits posInf).toBits) x := by
  apply hiR_ofBits; rw [bitsToEVal_posInf]; trivial

/-- Lower endpoint of the interval `log`: `logLo a ≤ log x` whenever `a ≤ x`
    (`logLo a = logDown a` for `a > 0`, `-∞` for `a ≤ 0`). -/
theorem logLo_loR {a : Float} {x : ℝ} (h : loR (bitsToEVal a.toBits) x) :
    loR (bitsToEVal (Interval64.logLo a).toBits) (Real.log x) := by
  unfold Interval64.logLo
  cases hu : unpackBits a.toBits with
  | notANumber => simp [bitsToEVal, hu, toEVal, loR] at h
  | infinity s =>
    cases s with
    | negative => exact negInf_loR
    | positive => simp [bitsToEVal, hu, toEVal, loR] at h
  | zero s => exact negInf_loR
  | finite s m e hm =>
    cases s with
    | negative => exact negInf_loR
    | positive =>
      have hq : ((signedVal .positive m e : ℚ) : ℝ) ≤ x := by
        rw [bitsToEVal_of_finite hu] at h; exact h
      apply loR_ofBits
      unfold logDownBits logBitsD
      rw [hu]
      simp only [bitsToRat?_of_finite hu]
      exact logRat_down (by simpa [signedVal] using mag_nonneg m e) hq

/-- `logUp a ≥ log x` whenever `x ≤ a` and `x > 0`. -/
theorem logUp_hiR {a : Float} {x : ℝ} (h : hiR (bitsToEVal a.toBits) x) (hx : 0 < x) :
    hiR (bitsToEVal (Directed.logUp a).toBits) (Real.log x) := by
  apply hiR_ofBits
  unfold logUpBits logBitsD
  cases hu : unpackBits a.toBits with
  | notANumber => simp [bitsToEVal, hu, toEVal, hiR] at h
  | infinity s =>
    cases s with
    | negative => simp [bitsToEVal, hu, toEVal, hiR] at h
    | positive => show hiR (bitsToEVal posInf) _; rw [bitsToEVal_posInf]; trivial
  | zero s =>
    have : x ≤ 0 := by simpa [bitsToEVal, hu, toEVal, hiR] using h
    linarith
  | finite s m e hm =>
    have hq : x ≤ ((signedVal s m e : ℚ) : ℝ) := by
      rw [bitsToEVal_of_finite hu] at h; exact h
    simp only [bitsToRat?_of_finite hu]
    exact logRat_up hq hx

/-! ### Interval enclosures -/

/-- `exp` interval enclosure: no finiteness assumption. -/
theorem exp_mem_toSet {X : Interval64} {x : ℝ} (hx : x ∈ X.toSet) :
    Real.exp x ∈ (Interval64.exp X).toSet := by
  unfold Interval64.exp
  rw [isNaN_false_of_loR hx.1, isNaN_false_of_hiR hx.2]
  exact ⟨expDown_loR hx.1, expUp_hiR hx.2⟩

/-- `log` interval enclosure for every positive member. -/
theorem log_mem_toSet {X : Interval64} {x : ℝ} (hx : x ∈ X.toSet) (hx0 : 0 < x) :
    Real.log x ∈ (Interval64.log X).toSet := by
  unfold Interval64.log
  rw [isNaN_false_of_loR hx.1, isNaN_false_of_hiR hx.2]
  have h2 := hx.2
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  cases hu : unpackBits X.hi.toBits with
  | notANumber => simp [bitsToEVal, hu, toEVal, hiR] at h2
  | infinity s =>
    cases s with
    | negative => simp [bitsToEVal, hu, toEVal, hiR] at h2
    | positive => exact ⟨logLo_loR hx.1, posInf_hiR⟩
  | zero s =>
    have : x ≤ 0 := by simpa [bitsToEVal, hu, toEVal, hiR] using h2
    linarith
  | finite s m e hm =>
    cases s with
    | negative =>
      have : x ≤ ((signedVal .negative m e : ℚ) : ℝ) := by
        rw [bitsToEVal_of_finite hu] at h2; exact h2
      have hneg : ((signedVal .negative m e : ℚ) : ℝ) ≤ 0 := by
        have := mag_nonneg m e
        simp [signedVal]; exact_mod_cast this
      linarith
    | positive => exact ⟨logLo_loR hx.1, logUp_hiR h2 hx0⟩

end RealFP.Transc
