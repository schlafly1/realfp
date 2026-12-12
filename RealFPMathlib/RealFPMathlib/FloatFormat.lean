import Mathlib.Tactic
import Interval64.FloatFormat
import Interval64Proofs.KernelFloat
import Interval64Proofs.FloatBits
import RealFPMathlib.LP.Civ

open Interval64 Interval64.FloatFormat

namespace RealFP.FloatFormat

/-! ## Hex: digits -/

theorem hexCharVal_hexDigitChar {d : Nat} (h : d < 16) : hexCharVal? (hexDigitChar d) = some d := by
  interval_cases d <;> decide

theorem isHexChar_hexDigitChar {d : Nat} (h : d < 16) : isHexChar (hexDigitChar d) = true := by
  simp [isHexChar, hexCharVal_hexDigitChar h]

theorem nibbles_lt (k m : Nat) : ∀ d ∈ nibbles k m, d < 16 := by
  induction k generalizing m with
  | zero => simp [nibbles]
  | succ k ih =>
    intro d hd
    simp only [nibbles, List.mem_append, List.mem_singleton] at hd
    rcases hd with hd | rfl
    · exact ih _ d hd
    · exact Nat.mod_lt _ (by norm_num)

theorem nibbles_length (k m : Nat) : (nibbles k m).length = k := by
  induction k generalizing m with
  | zero => simp [nibbles]
  | succ k ih => simp [nibbles, ih]

/-- The base-16 fold. -/
def hfold (a : Nat) (l : List Nat) : Nat := l.foldl (fun acc d => 16 * acc + d) a

theorem hfold_nibbles (k m a : Nat) : hfold a (nibbles k m) = a * 16 ^ k + m % 16 ^ k := by
  induction k generalizing m with
  | zero => simp [hfold, nibbles, Nat.mod_one]
  | succ k ih =>
    have h := ih (m / 16)
    simp only [hfold] at h ⊢
    simp only [nibbles, List.foldl_append, h, List.foldl_cons, List.foldl_nil]
    rw [pow_succ', Nat.mod_mul]
    ring

theorem hfold_replicate (a : Nat) (l : List Nat) (j : Nat) :
    hfold a (l ++ List.replicate j 0) = hfold a l * 16 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    simp only [hfold] at ih ⊢
    rw [List.replicate_succ', ← List.append_assoc, List.foldl_append, ih]
    simp [pow_succ]; ring

theorem dropTrailingZeros_spec (l : List Nat) :
    ∃ j, l = dropTrailingZeros l ++ List.replicate j 0 := by
  refine ⟨(l.reverse.takeWhile (· == 0)).length, ?_⟩
  have hall : ∀ x ∈ l.reverse.takeWhile (· == 0), x = 0 := by
    intro x hx
    have key : ∀ (l' : List Nat), ∀ y ∈ l'.takeWhile (· == 0), y = 0 := by
      intro l'
      induction l' with
      | nil => simp
      | cons a t ih =>
        intro y hy
        rw [List.takeWhile_cons] at hy
        split at hy
        · rename_i ha
          rcases List.mem_cons.1 hy with rfl | hy
          · simpa using ha
          · exact ih y hy
        · simp at hy
    exact key _ x hx
  have hrep : l.reverse.takeWhile (· == 0) = List.replicate (l.reverse.takeWhile (· == 0)).length 0 :=
    List.eq_replicate_iff.2 ⟨rfl, hall⟩
  have h := List.takeWhile_append_dropWhile (p := (· == 0)) (l := l.reverse)
  unfold dropTrailingZeros
  conv_lhs => rw [← List.reverse_reverse l, ← h, List.reverse_append, hrep]
  simp

theorem hfoldChar (lv : Nat) (ds : List Nat) (h : ∀ d ∈ ds, d < 16) :
    (ds.map hexDigitChar).foldl (fun acc c => 16 * acc + (hexCharVal? c).getD 0) lv = hfold lv ds := by
  induction ds generalizing lv with
  | nil => simp [hfold]
  | cons d ds ih =>
    simp only [List.map_cons, List.foldl_cons, hfold]
    rw [hexCharVal_hexDigitChar (h d (by simp))]
    simp only [Option.getD_some]
    exact ih _ (fun x hx => h x (by simp [hx]))

/-! ## Decimal exponent -/

theorem decListVal_toDigits (n : Nat) : decListVal (Nat.toDigits 10 n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [Nat.toDigits_eq_ite (by norm_num)]
    split
    · rename_i h
      simp [decListVal, Nat.toNat_digitChar_sub_48_of_lt_ten h]
    · rename_i h
      have h1 : n / 10 < n := Nat.div_lt_self (by omega) (by norm_num)
      have := ih _ h1
      simp only [decListVal] at this ⊢
      rw [List.foldl_append, this]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [Nat.toNat_digitChar_sub_48_of_lt_ten (Nat.mod_lt _ (by norm_num))]
      omega

theorem parseDecNat_toDigits (n : Nat) : parseDecNat? (Nat.toDigits 10 n) = some n := by
  have hne : (Nat.toDigits 10 n).isEmpty = false := by
    have := Nat.length_toDigits_pos (b := 10) (n := n)
    cases h : Nat.toDigits 10 n with
    | nil => simp [h] at this
    | cons _ _ => rfl
  have hall : (Nat.toDigits 10 n).all Char.isDigit = true := by
    rw [List.all_eq_true]
    intro c hc
    exact Nat.isDigit_of_mem_toDigits (by norm_num) (by norm_num) hc
  simp [parseDecNat?, hne, hall, decListVal_toDigits]

theorem parseExp_expChars (e : Int) : parseExp? (expChars e) = some e := by
  unfold expChars
  by_cases he : e < 0
  · simp [he, parseExp?, parseDecNat_toDigits, abs_of_neg he]
  · simp [he, parseExp?, parseDecNat_toDigits]
    omega

/-! ## The body parser on printed text -/

theorem parseHexBody_print (neg : Bool) (lead : Char) (lv : Nat) (hl : hexCharVal? lead = some lv)
    (ds : List Nat) (hds : ∀ d ∈ ds, d < 16) (e : Int) :
    parseHexBody? neg (lead :: ((if ds.isEmpty then [] else '.' :: ds.map hexDigitChar) ++
      'p' :: expChars e)) =
      some (signedBits neg (encodeMag (hfold lv ds) (e - 4 * (ds.length : Int)))) := by
  have hlead : isHexChar lead = true := by simp [isHexChar, hl]
  have hdot : isHexChar '.' = false := by decide
  have hp : isHexChar 'p' = false := by decide
  have hmap : ∀ c ∈ ds.map hexDigitChar, isHexChar c = true := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    exact isHexChar_hexDigitChar (hds d hd)
  have hval : hexListVal (lead :: ds.map hexDigitChar) = hfold lv ds := by
    unfold hexListVal
    rw [List.foldl_cons, hl]
    simpa using hfoldChar lv ds hds
  cases ds with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte, List.nil_append] at hval ⊢
    unfold parseHexBody?
    simp [hlead, hp, parseExp_expChars]
    simp [hexListVal, hfold, hl]
  | cons d ds' =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.cons_append] at hval ⊢
    unfold parseHexBody?
    have htw : List.takeWhile isHexChar (List.map hexDigitChar (d :: ds') ++ 'p' :: expChars e) =
        List.map hexDigitChar (d :: ds') := by
      rw [List.takeWhile_append_of_pos hmap]; simp [hp]
    have hdw : List.dropWhile isHexChar (List.map hexDigitChar (d :: ds') ++ 'p' :: expChars e) =
        'p' :: expChars e := by
      rw [List.dropWhile_append_of_pos hmap]; simp [hp]
    simp only [List.map_cons, List.cons_append] at htw hdw
    simp [hlead, hdot, htw, hdw, parseExp_expChars, ← hval]

/-! ## Encoding -/

theorem log2_mul_two_pow {N : Nat} (hN : N ≠ 0) (j : Nat) : (N * 2 ^ j).log2 = N.log2 + j := by
  rw [Nat.log2_eq_iff (by positivity)]
  have h1 := Nat.log2_self_le hN
  have h2 := Nat.lt_log2_self (n := N)
  constructor
  · rw [pow_add]; exact Nat.mul_le_mul_right _ h1
  · rw [show N.log2 + j + 1 = (N.log2 + 1) + j by ring, pow_add]
    exact Nat.mul_lt_mul_of_pos_right h2 (by positivity)

theorem encodeMag_zero (x : Int) : encodeMag 0 x = 0 := by simp [encodeMag]

/-- Exact case of `encodeMag`: no rounding when the lowest bit position is at or below the input's. -/
theorem encodeMag_shift (N j : Nat) (x0 : Int) (hN : 0 < N)
    (hlsb : max (x0 + ((N * 2 ^ j).log2 : Int) - 52) (-1074) = x0)
    (hcap : (x0 + 1074).toNat * 2 ^ 52 + N * 2 ^ j < 2047 * 2 ^ 52) :
    encodeMag N (x0 + j) = (x0 + 1074).toNat * 2 ^ 52 + N * 2 ^ j := by
  rw [log2_mul_two_pow hN.ne'] at hlsb
  have hl : max (x0 + (j : Int) + (N.log2 : Int) - 52) (-1074) = x0 := by
    have : x0 + (j : Int) + (N.log2 : Int) - 52 = x0 + ((N.log2 + j : Nat) : Int) - 52 := by
      push_cast; ring
    rw [this, hlsb]
  have h1 : x0 ≤ x0 + j := by omega
  have h2 : (x0 + j - x0).toNat = j := by omega
  unfold encodeMag
  simp only [hN.ne', ↓reduceIte, hl, h1, h2]
  rw [ite_eq_right_iff.2 (fun h => absurd h (by omega))]

/-! ## Bit layout -/

theorem toNat_decomp (b : UInt64) :
    b.toNat = (if signBit b then 2 ^ 63 else 0) + expField b * 2 ^ 52 + fracField b := by
  have := b.toNat_lt
  unfold signBit expField fracField
  norm_num at this ⊢
  split <;> omega

theorem signedBits_eq (b : UInt64) (mag : Nat) (h : mag = expField b * 2 ^ 52 + fracField b) :
    signedBits (signBit b) mag = b := by
  apply UInt64.toNat_inj.1
  have hlt := b.toNat_lt
  unfold signedBits signBit
  rw [UInt64.toNat_ofNat']
  unfold expField fracField at h
  by_cases hs : 2 ^ 63 ≤ b.toNat
  · simp only [hs, decide_true, ↓reduceIte]; norm_num at *; omega
  · simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte]; norm_num at *; omega

/-- `Float.ofBits` keeps every non-NaN bit pattern (it only canonicalises NaNs). -/
theorem toBits_ofBits_of_not_nan (b : UInt64) (hb : ¬ (expField b = 2047 ∧ fracField b ≠ 0)) :
    (Float.ofBits b).toBits = b := by
  rw [Interval64Proofs.FloatBits.toBits_ofBits, Interval64.KF.unpackBits_eq]
  apply UInt64.toNat_inj.1
  rw [Interval64.KF.packBits_unpackN b.toNat_lt]
  unfold Interval64.KF.canon
  split
  · rename_i h; exact absurd ((Interval64.KF.isNaN_iff _).1 h) hb
  · rfl

/-! ## Hex round trip -/

theorem hfold_zeros (ds : List Nat) (h : ∀ d ∈ ds, d = 0) : hfold 0 ds = 0 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [hfold, List.foldl_cons] at ih ⊢
    rw [h d (by simp)]
    exact ih (fun x hx => h x (by simp [hx]))

theorem parseHexBody_hexChars (b : UInt64) (hb : expField b ≠ 2047) (pad : Bool) :
    ∃ R, hexCharsFinite b pad = (if signBit b then ['-'] else []) ++ '0' :: 'x' :: R ∧
      parseHexBody? (signBit b) R = some b := by
  have hE : expField b < 2048 := Nat.mod_lt _ (by norm_num)
  have hM : fracField b < 2 ^ 52 := Nat.mod_lt _ (by positivity)
  unfold hexCharsFinite
  by_cases hz : expField b = 0 ∧ fracField b = 0
  · simp only [hz, and_self, ↓reduceIte]
    refine ⟨'0' :: ((if (if pad then [0] else []).isEmpty then [] else
        '.' :: (if pad then [0] else []).map hexDigitChar) ++ 'p' :: expChars 0), ?_, ?_⟩
    · cases pad <;> simp [hexDigitChar]
    · have h0 : ∀ d ∈ (if pad then [0] else []), d < 16 := by cases pad <;> simp
      rw [parseHexBody_print _ '0' 0 (by decide) _ h0, hfold_zeros _ (by cases pad <;> simp),
        encodeMag_zero]
      exact congrArg some (signedBits_eq b 0 (by rw [hz.1, hz.2]; ring))
  · simp only [hz, ↓reduceIte]
    set E := expField b with hEdef
    set M := fracField b with hMdef
    set lv : Nat := if E = 0 then 0 else 1 with hlv
    set lead : Char := if E = 0 then '0' else '1' with hlead
    have hl : hexCharVal? lead = some lv := by
      rw [hlead, hlv]; split <;> decide
    set ds := (if pad then nibbles 13 M else dropTrailingZeros (nibbles 13 M)) with hds
    set e : Int := if E = 0 then -1022 else (E : Int) - 1023 with he
    have hds16 : ∀ d ∈ ds, d < 16 := by
      intro d hd
      rw [hds] at hd
      split at hd
      · exact nibbles_lt _ _ d hd
      · obtain ⟨j, hj⟩ := dropTrailingZeros_spec (nibbles 13 M)
        exact nibbles_lt 13 M d (by rw [hj]; exact List.mem_append_left _ hd)
    refine ⟨lead :: ((if ds.isEmpty then [] else '.' :: ds.map hexDigitChar) ++ 'p' :: expChars e),
      by simp, ?_⟩
    rw [parseHexBody_print _ lead lv hl ds hds16 e]
    -- the digits: `hfold lv ds · 16^j = lv·16^13 + M`, `|ds| + j = 13`
    obtain ⟨j, hj1, hj2⟩ : ∃ j, hfold lv ds * 16 ^ j = lv * 16 ^ 13 + M ∧ ds.length + j = 13 := by
      have hn := hfold_nibbles 13 M lv
      have hMm : M % 16 ^ 13 = M := Nat.mod_eq_of_lt (by norm_num at hM ⊢; omega)
      rw [hMm] at hn
      by_cases hp : pad
      · refine ⟨0, ?_, ?_⟩
        · simp [hds, hp, hn]
        · simp [hds, hp, nibbles_length]
      · obtain ⟨j, hj⟩ := dropTrailingZeros_spec (nibbles 13 M)
        refine ⟨j, ?_, ?_⟩
        · simp only [hds, hp, Bool.false_eq_true, ↓reduceIte]
          rw [← hfold_replicate, ← hj, hn]
        · have := congrArg List.length hj
          simp only [List.length_append, List.length_replicate, nibbles_length] at this
          simp only [hds, hp, Bool.false_eq_true, ↓reduceIte]
          omega
    have h16 : (16 : Nat) ^ j = 2 ^ (4 * j) := by rw [pow_mul]; norm_num
    have h1613 : (16 : Nat) ^ 13 = 2 ^ 52 := by norm_num
    rw [h16, h1613] at hj1
    set N := hfold lv ds with hN
    have hS : 0 < lv * 2 ^ 52 + M := by
      rw [hlv]; split
      · rename_i h0; have : M ≠ 0 := fun hm => hz ⟨h0, hm⟩
        omega
      · positivity
    have hNpos : 0 < N := by
      rcases Nat.eq_zero_or_pos N with h | h
      · rw [h] at hj1; omega
      · exact h
    have hx : e - 4 * (ds.length : Int) = (e - 52) + ((4 * j : Nat) : Int) := by
      push_cast; omega
    rw [hx, encodeMag_shift N (4 * j) (e - 52) hNpos]
    · congr 1
      apply signedBits_eq
      rw [hj1, he, hlv]
      split
      · rename_i h0; rw [← hEdef, ← hMdef, h0]; simp
      · rename_i h0
        have : ((E : Int) - 1023 - 52 + 1074).toNat = E - 1 := by omega
        rw [this]
        have : E - 1 + 1 = E := by omega
        calc (E - 1) * 2 ^ 52 + (1 * 2 ^ 52 + M) = (E - 1 + 1) * 2 ^ 52 + M := by ring
          _ = E * 2 ^ 52 + M := by rw [this]
    · rw [hj1, he, hlv]
      split
      · rename_i h0
        have hM0 : M ≠ 0 := fun hm => hz ⟨h0, hm⟩
        have : (0 * 2 ^ 52 + M).log2 < 52 := by
          rw [Nat.log2_lt (by omega)]; omega
        omega
      · rename_i h0
        have : (1 * 2 ^ 52 + M).log2 = 52 := by
          rw [Nat.log2_eq_iff (by positivity)]; constructor
          · norm_num
          · norm_num at hM ⊢; omega
        rw [this]; omega
    · rw [hj1, he, hlv]
      split
      · rename_i h0; norm_num at hM ⊢; omega
      · rename_i h0
        have : ((E : Int) - 1023 - 52 + 1074).toNat = E - 1 := by omega
        rw [this]
        have hE2 : E ≤ 2046 := by omega
        norm_num at hM ⊢
        omega

/-- **Hex round trip** (bit equality): for every bit pattern that is not NaN or ±∞, reading back
the hex text, in either style, gives the same bits (so `-0` stays `-0`). -/
theorem parseHexBits?_hexOfBits (b : UInt64) (hb : expField b ≠ 2047) (pad : Bool) :
    parseHexBits? (hexOfBits b pad) = some b := by
  obtain ⟨R, hR, hbody⟩ := parseHexBody_hexChars b hb pad
  unfold hexOfBits parseHexBits?
  simp only [hb, ↓reduceIte]
  rw [String.toList_ofList, hR]
  generalize signBit b = s at hbody ⊢
  cases s <;> simpa [splitSign] using hbody

/-- The same for a `Float`: not NaN, not ±∞ (`f.toBits` has exponent field ≠ 2047). -/
theorem parseHex?_hexOfFloat (f : Float) (hf : expField f.toBits ≠ 2047) (pad : Bool) :
    (parseHex? (hexOfFloat f pad)).map Float.toBits = some f.toBits := by
  unfold parseHex? hexOfFloat
  rw [parseHexBits?_hexOfBits _ hf]
  simp only [Option.map_some, Option.some.injEq]
  exact toBits_ofBits_of_not_nan _ (fun h => hf h.1)

/-! ## Values of doubles -/

theorem pow2_eq (e : ℤ) : Interval64.Spec.pow2 e = (2 : ℚ) ^ e := by
  unfold Interval64.Spec.pow2
  split
  · rename_i h; rw [← zpow_natCast, Int.toNat_of_nonneg h]
  · rename_i h
    have : e = -((e.natAbs : ℕ) : ℤ) := by omega
    conv_rhs => rw [this, zpow_neg, zpow_natCast]
    simp

/-- Significand and exponent of the double with magnitude bits `n`. -/
def sigOf (n : Nat) : Nat := if n / 2 ^ 52 = 0 then n % 2 ^ 52 else 2 ^ 52 + n % 2 ^ 52
def expOf (n : Nat) : ℤ := ((max (n / 2 ^ 52) 1 : Nat) : ℤ) - 1075

theorem magVal_eq (n : Nat) : magVal n = (sigOf n : ℚ) * (2 : ℚ) ^ expOf n := by
  unfold magVal sigOf expOf; rw [pow2_eq]

theorem magVal_zero : magVal 0 = 0 := by simp [magVal_eq, sigOf]

theorem magVal_nonneg (n : Nat) : 0 ≤ magVal n := by
  rw [magVal_eq]; positivity

/-- Consecutive doubles: the gap above magnitude bits `n` is `2^(expOf n)`. -/
theorem magVal_succ (n : Nat) : magVal (n + 1) = magVal n + (2 : ℚ) ^ expOf n := by
  rw [magVal_eq, magVal_eq]
  have K : (2 : ℕ) ^ 52 = 4503599627370496 := by norm_num
  by_cases hA : n % 2 ^ 52 + 1 < 2 ^ 52
  · have h1 : (n + 1) / 2 ^ 52 = n / 2 ^ 52 := by rw [K] at hA ⊢; omega
    have h2 : (n + 1) % 2 ^ 52 = n % 2 ^ 52 + 1 := by rw [K] at hA ⊢; omega
    have he : expOf (n + 1) = expOf n := by unfold expOf; rw [h1]
    rw [he]
    unfold sigOf; rw [h1, h2]
    split <;> push_cast <;> ring
  · have h1 : (n + 1) / 2 ^ 52 = n / 2 ^ 52 + 1 := by
      have := Nat.mod_lt n (show 0 < 2 ^ 52 by positivity); rw [K] at hA this ⊢; omega
    have h2 : (n + 1) % 2 ^ 52 = 0 := by
      have := Nat.mod_lt n (show 0 < 2 ^ 52 by positivity); rw [K] at hA this ⊢; omega
    have h3 : n % 2 ^ 52 = 2 ^ 52 - 1 := by
      have := Nat.mod_lt n (show 0 < 2 ^ 52 by positivity); rw [K] at hA this ⊢; omega
    unfold sigOf expOf; rw [h1, h2, h3]
    set E := n / 2 ^ 52 with hEd
    by_cases hE : E = 0
    · simp only [hE, ↓reduceIte, Nat.zero_add, Nat.max_self, show max 0 1 = 1 from rfl]
      generalize (2 : ℚ) ^ (((1 : ℕ) : ℤ) - 1075) = t
      have h52 : ((2 ^ 52 - 1 : ℕ) : ℚ) = 2 ^ 52 - 1 := by norm_num
      rw [h52]; push_cast; ring
    · simp only [hE, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      have hm1 : max (E + 1) 1 = E + 1 := by omega
      have hm0 : max E 1 = E := by omega
      rw [hm1, hm0]
      rw [show (((E + 1 : ℕ)) : ℤ) - 1075 = ((E : ℕ) : ℤ) - 1075 + 1 by push_cast; ring,
        zpow_add_one₀ (by norm_num)]
      norm_num
      ring

theorem magVal_lt_succ (n : Nat) : magVal n < magVal (n + 1) := by
  rw [magVal_succ]; have : (0 : ℚ) < 2 ^ expOf n := by positivity
  linarith

theorem magVal_strictMono {a c : Nat} (h : a < c) : magVal a < magVal c := by
  induction c with
  | zero => omega
  | succ c ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | rfl
    · exact (ih h').trans (magVal_lt_succ c)
    · exact magVal_lt_succ a

theorem magVal_mono {a c : Nat} (h : a ≤ c) : magVal a ≤ magVal c := by
  rcases h.lt_or_eq with h | rfl
  · exact (magVal_strictMono h).le
  · exact le_rfl

theorem magVal_pos {n : Nat} (h : 0 < n) : 0 < magVal n := by
  have := magVal_strictMono h; rwa [magVal_zero] at this

/-! ## Nearest: a decimal in the round-to-nearest interval -/

theorem inRN_iff (n : Nat) (d : ℚ) : inRN n d = true ↔
    (rnLo n < d ∨ (n % 2 = 0 ∧ rnLo n = d)) ∧ (d < rnHi n ∨ (n % 2 = 0 ∧ d = rnHi n)) := by
  unfold inRN; simp [beq_iff_eq]

/-- **Nearest, same sign.** If `d` is in the round-to-nearest interval of magnitude bits `n ≥ 1`,
every other non-negative double `magVal c` is strictly farther from `d`, except at a tie (`d` an end
of the interval, which is included only when `n` is even). -/
theorem near_mag {n : Nat} (hn : 1 ≤ n) {d : ℚ} (hd : inRN n d = true) (c : Nat) :
    |d - magVal n| < |d - magVal c| ∨ c = n ∨
      (|d - magVal n| = |d - magVal c| ∧ n % 2 = 0) := by
  rw [inRN_iff] at hd
  obtain ⟨hlo, hhi⟩ := hd
  unfold rnLo at hlo; unfold rnHi at hhi
  have hv1 := magVal_lt_succ n
  have hv0 : magVal (n - 1) < magVal n := by
    have := magVal_lt_succ (n - 1); rwa [Nat.sub_add_cancel hn] at this
  rcases lt_trichotomy c n with hc | rfl | hc
  · have hw : magVal c ≤ magVal (n - 1) := magVal_mono (by omega)
    rcases hlo with hlo | ⟨hev, hlo⟩
    · left
      rw [abs_of_nonneg (by linarith : 0 ≤ d - magVal c), abs_sub_lt_iff]
      constructor <;> linarith
    · rcases hw.lt_or_eq with hw | hw
      · left
        rw [abs_of_nonneg (by linarith : 0 ≤ d - magVal c), abs_sub_lt_iff]
        constructor <;> linarith
      · right; right
        refine ⟨?_, hev⟩
        rw [abs_of_nonneg (by linarith : 0 ≤ d - magVal c), abs_of_nonpos (by linarith)]
        linarith
  · right; left; rfl
  · have hw : magVal (n + 1) ≤ magVal c := magVal_mono (by omega)
    rcases hhi with hhi | ⟨hev, hhi⟩
    · left
      rw [abs_of_nonpos (by linarith : d - magVal c ≤ 0), abs_sub_lt_iff]
      constructor <;> linarith
    · rcases hw.lt_or_eq with hw | hw
      · left
        rw [abs_of_nonpos (by linarith : d - magVal c ≤ 0), abs_sub_lt_iff]
        constructor <;> linarith
      · right; right
        refine ⟨?_, hev⟩
        rw [abs_of_nonpos (by linarith : d - magVal c ≤ 0), abs_of_nonneg (by linarith)]
        linarith

/-- **Nearest, opposite sign.** Such a `d` is positive and strictly closer to `magVal n` than to any
non-positive number `-w`. -/
theorem near_mag_neg {n : Nat} (hn : 1 ≤ n) {d : ℚ} (hd : inRN n d = true) {w : ℚ} (hw : 0 ≤ w) :
    0 < d ∧ |d - magVal n| < d + w := by
  rw [inRN_iff] at hd
  obtain ⟨hlo, -⟩ := hd
  unfold rnLo at hlo
  have hv := magVal_pos (n := n) (by omega)
  have hp := magVal_nonneg (n - 1)
  have h2 : magVal n < 2 * d := by
    rcases hlo with hlo | ⟨hev, hlo⟩
    · linarith
    · have hn2 : 2 ≤ n := by omega
      have : 0 < magVal (n - 1) := magVal_pos (by omega)
      linarith
  refine ⟨by linarith, ?_⟩
  rw [abs_sub_lt_iff]; constructor <;> linarith

/-! ## Exact decimal of a double -/

theorem stripTen_val (fuel m : Nat) (k : ℤ) :
    ((stripTen fuel m k).1 : ℚ) * (10 : ℚ) ^ (-(stripTen fuel m k).2) = (m : ℚ) * (10 : ℚ) ^ (-k) := by
  induction fuel generalizing m k with
  | zero => simp [stripTen]
  | succ fuel ih =>
    unfold stripTen
    split
    · rename_i h
      rw [ih]
      have hm : (m : ℚ) = ((m / 10 : ℕ) : ℚ) * 10 := by
        have := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h.2)
        exact_mod_cast this.symm
      rw [hm, show -(k - 1) = -k + 1 by ring, zpow_add_one₀ (by norm_num)]
      ring
    · rfl

theorem exactMK_eq (n : Nat) : exactMK n = if 0 ≤ expOf n then (sigOf n * 2 ^ (expOf n).toNat, (0 : ℤ))
    else (sigOf n * 5 ^ (-expOf n).toNat, -expOf n) := rfl

theorem exactMK_val (n : Nat) : ((exactMK n).1 : ℚ) * (10 : ℚ) ^ (-(exactMK n).2) = magVal n := by
  rw [magVal_eq, exactMK_eq]
  generalize sigOf n = S
  generalize expOf n = x
  split
  · rename_i h
    simp only [neg_zero, zpow_zero, mul_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← zpow_natCast (2 : ℚ), Int.toNat_of_nonneg h]
  · rename_i h
    simp only [neg_neg, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hk : ((-x).toNat : ℤ) = -x := Int.toNat_of_nonneg (by omega)
    rw [← zpow_natCast (5 : ℚ), hk]
    have : (10 : ℚ) ^ x = (5 : ℚ) ^ x * (2 : ℚ) ^ x := by
      rw [show (10 : ℚ) = 5 * 2 by norm_num, mul_zpow]
    rw [this]
    have h5 : (5 : ℚ) ^ (-x) * (5 : ℚ) ^ x = 1 := by
      rw [← zpow_add₀ (by norm_num)]; simp
    calc _ = _ * ((5 : ℚ) ^ (-x) * (5 : ℚ) ^ x) * (2 : ℚ) ^ x := by ring
      _ = _ := by rw [h5]; ring

/-- **Exact decimal**: `exactMag n = (m, e, s)` has value exactly `magVal n`. -/
theorem exactMag_val (n : Nat) :
    decVal (exactMag n).2.2 (false, (exactMag n).1, (exactMag n).2.1) = magVal n := by
  rw [← exactMK_val, ← stripTen_val ((toString (exactMK n).1).length)]
  unfold exactMag decVal
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
  congr 1
  have hs : max (max (toString (stripTen (toString (exactMK n).1).length (exactMK n).1
      (exactMK n).2).1).length 1) 1 = max (toString (stripTen (toString (exactMK n).1).length
      (exactMK n).1 (exactMK n).2).1).length 1 := by omega
  rw [hs]
  congr 1
  push_cast
  ring

/-! ## Shortest -/

theorem shortestCand_spec {n a d : Nat} {e10 : ℤ} {s : Nat} {t : Nat × ℤ × Nat}
    (h : shortestCand n a d e10 s = some t) :
    inRN n (decVal t.2.2 (false, t.1, t.2.1)) = true := by
  unfold shortestCand at h
  simp only at h
  split_ifs at h with h1 h2 h3 h4 <;>
    (simp only [Option.some.injEq] at h; subst h; simp only [Bool.and_eq_true] at *; tauto)

theorem inRN_magVal {n : Nat} (hn : 1 ≤ n) : inRN n (magVal n) = true := by
  rw [inRN_iff]
  have hv1 := magVal_lt_succ n
  have hv0 : magVal (n - 1) < magVal n := by
    have := magVal_lt_succ (n - 1); rwa [Nat.sub_add_cancel hn] at this
  unfold rnLo rnHi
  constructor <;> left <;> linarith

/-- **Shortest round trip (magnitude)**: the decimal `shortestMag n` lies in the round-to-nearest
interval of the double with magnitude bits `n ≥ 1`. -/
theorem shortestMag_inRN {n : Nat} (hn : 1 ≤ n) :
    inRN n (decVal (shortestMag n).2.2 (false, (shortestMag n).1, (shortestMag n).2.1)) = true := by
  unfold shortestMag
  simp only
  split
  · rename_i t ht
    obtain ⟨i, -, hi⟩ := List.exists_of_findSome?_eq_some ht
    exact shortestCand_spec hi
  · rw [exactMag_val]; exact inRN_magVal hn

/-! ## Bits and values (via `decBits` of `RealFPMathlib/LP/Civ.lean`) -/

theorem decBits_fields (b : UInt64) :
    ((b >>> 52) &&& 0x7FF).toNat = expField b ∧ (b &&& 0xFFFFFFFFFFFFF).toNat = fracField b ∧
      ((b >>> 63) != 0) = signBit b := by
  have hlt := b.toNat_lt
  refine ⟨?_, ?_, ?_⟩
  · rw [RealFP.LP.F.toNat_and_mask _ 11 _ (by decide), UInt64.toNat_shiftRight]
    simp [expField, Nat.shiftRight_eq_div_pow]
  · rw [RealFP.LP.F.toNat_and_mask _ 52 _ (by decide)]; rfl
  · unfold signBit
    have h63 : (b >>> 63).toNat = b.toNat / 2 ^ 63 := by
      rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
    rw [Bool.eq_iff_iff]
    simp only [bne_iff_ne, ne_eq, decide_eq_true_eq]
    constructor
    · intro h
      have : (b >>> 63).toNat ≠ 0 := fun h' => h (UInt64.toNat_inj.1 (by simpa using h'))
      norm_num at hlt this h63 ⊢; omega
    · intro h h'
      have : (b >>> 63).toNat = 0 := by rw [h']; rfl
      norm_num at hlt this h63 h; omega

theorem magIndex_fields (b : UInt64) :
    magIndex b / 2 ^ 52 = expField b ∧ magIndex b % 2 ^ 52 = fracField b := by
  have := b.toNat_lt
  unfold magIndex expField fracField
  have h52 : (2 : ℕ) ^ 52 = 4503599627370496 := by norm_num
  have h63 : (2 : ℕ) ^ 63 = 9223372036854775808 := by norm_num
  have h64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  rw [h52, h63]; rw [h64] at this
  exact ⟨by omega, by omega⟩

/-- The value of a non-NaN, non-infinite bit pattern: `±magVal (magIndex b)`. -/
theorem bitsToRat?_eq_magVal (b : UInt64) (hb : expField b ≠ 2047) :
    Interval64.Spec.bitsToRat? b =
      some (if signBit b then -magVal (magIndex b) else magVal (magIndex b)) := by
  obtain ⟨hE, hM, hS⟩ := decBits_fields b
  obtain ⟨h1, h2⟩ := magIndex_fields b
  rw [RealFP.LP.F.bitsToRat?_eq_decBits]
  unfold RealFP.LP.F.decBits
  simp only [hE, hM, hS]
  have hb' : (expField b == 2047) = false := by simpa using hb
  simp only [hb', Bool.false_eq_true, ↓reduceIte]
  unfold magVal
  rw [h1, h2]
  by_cases h0 : expField b = 0
  · have : (expField b == 0) = true := by simpa using h0
    simp only [↓reduceIte, h0]
    unfold RealFP.LP.F.decVal
    cases signBit b <;> simp
  · have : (expField b == 0) = false := by simpa using h0
    have hm : max (expField b) 1 = expField b := by omega
    simp only [this, Bool.false_eq_true, ↓reduceIte, Option.map_some, h0, hm]
    unfold RealFP.LP.F.decVal
    norm_num
    split <;> ring

theorem expField_of_bitsToRat? {y : UInt64} {r : ℚ} (hy : Interval64.Spec.bitsToRat? y = some r) :
    expField y ≠ 2047 := by
  intro h
  obtain ⟨hE, -, -⟩ := decBits_fields y
  rw [RealFP.LP.F.bitsToRat?_eq_decBits] at hy
  unfold RealFP.LP.F.decBits at hy
  simp [hE, h] at hy

theorem decVal_sign (s : Nat) (neg : Bool) (m : Nat) (e : ℤ) :
    decVal s (neg, m, e) = if neg then -decVal s (false, m, e) else decVal s (false, m, e) := by
  unfold decVal; cases neg <;> simp

/-! ## Main theorems -/

/-- **Shortest decimal round trip.** For a finite nonzero double `b` (value `x`), the decimal
`d = partsVal (shortestParts b)` (the number `shortestOfFloat` prints) is nearer to `x` than to the
value `r` of any other double `y`; the only exception is an exact tie, which can happen only when the
significand of `b` is even, and then round-to-nearest-even also picks `b`. So reading `d` back with
round to nearest, ties to even, gives `b`. -/
theorem shortest_nearest (b : UInt64) (hb : expField b ≠ 2047) (hnz : magIndex b ≠ 0) {x : ℚ}
    (hx : Interval64.Spec.bitsToRat? b = some x) (y : UInt64) {r : ℚ}
    (hy : Interval64.Spec.bitsToRat? y = some r) :
    |partsVal (shortestParts b) - x| < |partsVal (shortestParts b) - r| ∨ r = x ∨
      (|partsVal (shortestParts b) - x| = |partsVal (shortestParts b) - r| ∧ b.toNat % 2 = 0) := by
  have hy' := expField_of_bitsToRat? hy
  rw [bitsToRat?_eq_magVal b hb, Option.some.injEq] at hx
  rw [bitsToRat?_eq_magVal y hy', Option.some.injEq] at hy
  have hn : 1 ≤ magIndex b := Nat.one_le_iff_ne_zero.2 hnz
  have hin := shortestMag_inRN hn
  have hpar : magIndex b % 2 = b.toNat % 2 := by
    unfold magIndex; exact Nat.mod_mod_of_dvd _ (by norm_num)
  set d0 := decVal (shortestMag (magIndex b)).2.2
    (false, (shortestMag (magIndex b)).1, (shortestMag (magIndex b)).2.1) with hd0
  have hP : partsVal (shortestParts b) = if signBit b then -d0 else d0 := by
    unfold partsVal shortestParts; simp only; rw [decVal_sign]
  rw [hP, ← hx, ← hy]
  have hnear := near_mag hn hin (magIndex y)
  obtain ⟨hdpos, hneg⟩ := near_mag_neg hn hin (magVal_nonneg (magIndex y))
  rw [hpar] at hnear
  have hw := magVal_nonneg (magIndex y)
  cases signBit b <;> cases signBit y <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rcases hnear with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [h]))
    · exact Or.inr (Or.inr h)
  · left
    rw [show d0 - -magVal (magIndex y) = d0 + magVal (magIndex y) by ring,
      abs_of_nonneg (show (0 : ℚ) ≤ d0 + magVal (magIndex y) by linarith)]
    exact hneg
  · left
    rw [show -d0 - -magVal (magIndex b) = -(d0 - magVal (magIndex b)) by ring, abs_neg,
      show -d0 - magVal (magIndex y) = -(d0 + magVal (magIndex y)) by ring, abs_neg,
      abs_of_nonneg (show (0 : ℚ) ≤ d0 + magVal (magIndex y) by linarith)]
    exact hneg
  · rw [show -d0 - -magVal (magIndex b) = -(d0 - magVal (magIndex b)) by ring, abs_neg,
      show -d0 - -magVal (magIndex y) = -(d0 - magVal (magIndex y)) by ring, abs_neg]
    rcases hnear with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [h]))
    · exact Or.inr (Or.inr h)

/-- The text of `shortestOfFloat` for a finite nonzero double is the formatted `shortestParts`. -/
theorem shortestOfFloat_eq (f : Float) (hb : expField f.toBits ≠ 2047) (hnz : magIndex f.toBits ≠ 0) :
    shortestOfFloat f = fmtParts (shortestParts f.toBits).1 (shortestParts f.toBits).2.1
      (shortestParts f.toBits).2.2.1 (shortestParts f.toBits).2.2.2 := by
  unfold shortestOfFloat specialStr?
  simp [hb, hnz]

/-- **Exact decimal.** For a finite double (value `x`), `exactParts` has value exactly `x`. -/
theorem exactParts_val (b : UInt64) (hb : expField b ≠ 2047) {x : ℚ}
    (hx : Interval64.Spec.bitsToRat? b = some x) : partsVal (exactParts b) = x := by
  rw [bitsToRat?_eq_magVal b hb, Option.some.injEq] at hx
  rw [← hx]
  unfold partsVal exactParts
  simp only
  rw [decVal_sign, exactMag_val]

/-- When `exactDecimal? f maxDigits` returns a string, it is the exact value of `f`: either `f = ±0`
and the string is `0` / `-0`, or the string formats `exactParts`, whose value is exactly that of
`f` and which has at most `maxDigits` digits. -/
theorem exactDecimal?_spec (f : Float) (k : Nat) (s : String) (h : exactDecimal? f k = some s) :
    ∃ x, Interval64.Spec.bitsToRat? f.toBits = some x ∧
      (((s = "0" ∨ s = "-0") ∧ x = 0) ∨
        (s = fmtParts (exactParts f.toBits).1 (exactParts f.toBits).2.1 (exactParts f.toBits).2.2.1
          (exactParts f.toBits).2.2.2 ∧ partsVal (exactParts f.toBits) = x ∧
          (exactParts f.toBits).2.2.2 ≤ k)) := by
  unfold exactDecimal? at h
  by_cases hb : expField f.toBits = 2047
  · simp [hb] at h
  · refine ⟨_, bitsToRat?_eq_magVal _ hb, ?_⟩
    simp only [hb, ↓reduceIte] at h
    unfold specialStr? at h
    simp only [hb, ↓reduceIte] at h
    by_cases hz : magIndex f.toBits = 0
    · left
      simp only [hz, ↓reduceIte, Option.some.injEq] at h
      rw [hz, magVal_zero]
      refine ⟨?_, by simp⟩
      by_cases hs : signBit f.toBits = true <;> simp only [hs, ↓reduceIte, Bool.false_eq_true] at h <;> simp [← h]
    · right
      simp only [hz, ↓reduceIte] at h
      split at h
      · simp at h
      split at h
      · rename_i hk
        refine ⟨(Option.some.inj h).symm, exactParts_val _ hb (bitsToRat?_eq_magVal _ hb), hk⟩
      · simp at h

/-- `parseHexBits?` also reads back `inf` and `-inf`. -/
theorem parseHexBits?_inf : parseHexBits? (hexOfBits Interval64.Spec.posInf) = some Interval64.Spec.posInf ∧
    parseHexBits? (hexOfBits Interval64.Spec.negInf) = some Interval64.Spec.negInf := by
  decide

end RealFP.FloatFormat
