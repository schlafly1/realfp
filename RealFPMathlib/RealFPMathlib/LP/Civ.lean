/-
Soundness of the fast rational → binary64 enclosure `RealFP.LP.F.civ` (`RealFPLPFloat`,
`docs/LP.md` "Profile"): `civ` computes an untrusted candidate with the hardware (float quotient
and its bit-neighbour) and verifies it with exact integer arithmetic on the decoded bits
(`decBits`, `scaledCmp`); on a failed check it falls back to `Interval64.ofRat`.

* `decBits_eq`, `bitsToRat?_eq_decBits`: `decBits` is the specification decoding
  (`Interval64.Spec.bitsToRat?`);
* `scaledCmp_spec`: the cross-multiplied integers compare as the value and `q` do;
* `mem_civ`: `(q : ℝ) ∈ (civ q).toSet`;
* `mem_ivQ`: the outer ends of `civ` enclose any real in `[lo, hi]`.

Standard axioms only (no `native_decide`; the candidate float is never trusted).
-/
import RealFPLPFloat
import RealFPMathlib.Tight
import RealFPMathlib.Mem
import RealFPMathlib.Ext
import RealFPMathlib.Basic

namespace RealFP.LP.F

open Interval64.Spec Interval64Proofs.Value Interval64Proofs.FloatBits Float.Model
open Interval64Proofs.Pack Interval64Proofs.PackFinite Interval64Proofs.AddBits Interval64Proofs.Canonical

theorem toNat_and_mask (b : UInt64) (k : Nat) (c : UInt64) (hc : c.toNat = 2^k - 1) :
    (b &&& c).toNat = b.toNat % 2^k := by
  rw [UInt64.toNat_and, hc, Nat.and_two_pow_sub_one_eq_mod]

theorem fldE (b : UInt64) : (BitVec.extractLsb' 52 11 b.toBitVec).toNat = ((b >>> 52) &&& 0x7FF).toNat := by
  rw [toNat_and_mask _ 11 _ (by decide), BitVec.extractLsb'_toNat, UInt64.toNat_shiftRight]
  simp [Nat.shiftRight_eq_div_pow]

theorem fldM (b : UInt64) : (BitVec.extractLsb' 0 52 b.toBitVec).toNat = (b &&& 0xFFFFFFFFFFFFF).toNat := by
  rw [toNat_and_mask _ 52 _ (by decide), BitVec.extractLsb'_toNat]
  simp

theorem fldS (b : UInt64) : (BitVec.extractLsb' 63 1 b.toBitVec).toNat = (b >>> 63).toNat := by
  rw [BitVec.extractLsb'_toNat, UInt64.toNat_shiftRight]
  have := b.toNat_lt
  simp only [UInt64.reduceToNat, Nat.reduceMod]
  simp [Nat.shiftRight_eq_div_pow]
  omega

theorem bv_neg1 (x : BitVec 11) : x = -1#11 ↔ x.toNat = 2047 := by
  constructor
  · rintro rfl; decide
  · intro h; apply BitVec.eq_of_toNat_eq; rw [h]; decide

theorem bv_zero {n : Nat} (x : BitVec n) : x = 0#n ↔ x.toNat = 0 := by
  constructor
  · rintro rfl; simp
  · intro h; apply BitVec.eq_of_toNat_eq; simpa using h

theorem sign_neg (x : BitVec 1) :
    (UnpackedFloat.Sign.ofBitVec x == UnpackedFloat.Sign.negative) = (x.toNat != 0) := by
  unfold UnpackedFloat.Sign.ofBitVec
  rw [Bool.eq_iff_iff]
  by_cases h : x = 0#1
  · subst h; simp
  · have : x.toNat ≠ 0 := fun h' => h ((bv_zero x).2 h')
    simp [h, this]

theorem bias64 : spec64.exponentBias = 1023 := by decide

theorem decBits_eq (b : UInt64) : decBits b = (match unpackBits b with
  | .finite s m e _ => some (s == .negative, m, e)
  | .zero s => some (s == .negative, 0, -1074)
  | _ => none) := by
  unfold decBits unpackBits UnpackedFloat.unpack
  simp only [UnpackedFloat.unpackExponent, UnpackedFloat.unpackMantissa, UnpackedFloat.unpackSign]
  have hsh : ((b >>> 63).toNat != 0) = (b >>> 63 != 0) := by
    rw [Bool.eq_iff_iff]
    simp only [bne_iff_ne, ne_eq]
    constructor
    · intro h h'; apply h; simp [h']
    · intro h h'; apply h; exact UInt64.toNat_inj.1 (by simpa using h')
  have hs : (UnpackedFloat.Sign.ofBitVec (BitVec.extractLsb' 63 1 b.toBitVec) == UnpackedFloat.Sign.negative)
      = (b >>> 63 != 0) := by
    rw [sign_neg, fldS, hsh]
  have happ : (1#1 ++ BitVec.extractLsb' 0 52 b.toBitVec).toNat
      = (b &&& 4503599627370495).toNat + 4503599627370496 := by
    rw [BitVec.toNat_append_eq_mul_add, show (4503599627370495 : UInt64) = 0xFFFFFFFFFFFFF from rfl, ← fldM]
    simp
    omega
  simp only [bv_neg1, bv_zero, Nat.reduceAdd, fldE, fldM, bias64]
  simp only [happ]
  generalize (b >>> 52 &&& 2047).toNat = ex
  simp only [beq_iff_eq]
  have h02 : ¬ ((0 : ℕ) = 2047) := by decide
  have hc : ((1023 : ℕ) : ℤ) + ((52 : ℕ) : ℤ) = 1075 := by norm_num
  by_cases h1 : ex = 2047
  · simp only [h1, ↓reduceIte]
    split_ifs <;> simp only
  · by_cases h0 : ex = 0
    · by_cases hm : (b &&& 4503599627370495).toNat = 0
      · simp only [h1, h0, hm, h02, ↓reduceIte, ↓reduceDIte, hs]
      · simp only [h1, h0, hm, h02, ↓reduceIte, ↓reduceDIte, hs]
        rw [hc]; rfl
    · simp only [h1, h0, hs, ↓reduceIte, hc]

/-- Value of a decoded float. -/
def decVal (p : Bool × Nat × Int) : Rat :=
  if p.1 then -(Rat.ofInt (Int.ofNat p.2.1) * pow2 p.2.2) else Rat.ofInt (Int.ofNat p.2.1) * pow2 p.2.2

theorem bitsToRat?_eq_decBits (b : UInt64) : bitsToRat? b = (decBits b).map decVal := by
  rw [decBits_eq]
  unfold bitsToRat? toRat?
  generalize unpackBits b = u
  cases u with
  | zero s => cases s <;> simp [decVal]
  | finite s m e h => cases s <;> simp [decVal]
  | infinity s => simp
  | notANumber => simp

theorem scaledCmp_spec (neg : Bool) (m : Nat) (e : Int) (q : Rat) :
    ∃ k : ℚ, 0 < k ∧ ((scaledCmp neg m e q).1 : ℚ) = k * decVal (neg, m, e) ∧
      ((scaledCmp neg m e q).2 : ℚ) = k * q := by
  have hq : (q.den : ℚ) * q = q.num := by
    have := Rat.mul_den_eq_num q
    rw [mul_comm]; exact_mod_cast this
  have hd : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  unfold scaledCmp decVal pow2
  by_cases he : 0 ≤ e
  · refine ⟨q.den, hd, ?_, ?_⟩
    · simp only [he, ↓reduceIte]
      cases neg <;> simp <;> push_cast <;> ring
    · simp only [he, ↓reduceIte]; exact hq.symm
  · refine ⟨q.den * 2 ^ e.natAbs, by positivity, ?_, ?_⟩
    · simp only [he, ↓reduceIte]
      cases neg <;> simp <;> push_cast <;> field_simp
    · simp only [he, ↓reduceIte]
      push_cast; rw [← hq]; ring

theorem decBits_spec {b : UInt64} {t : Bool × Nat × Int} (hb : decBits b = some t) (q : ℚ) :
    bitsToRat? b = some (decVal t) ∧
    ((scaledCmp t.1 t.2.1 t.2.2 q).1 ≤ (scaledCmp t.1 t.2.1 t.2.2 q).2 → decVal t ≤ q) ∧
    ((scaledCmp t.1 t.2.1 t.2.2 q).2 ≤ (scaledCmp t.1 t.2.1 t.2.2 q).1 → q ≤ decVal t) ∧
    ((scaledCmp t.1 t.2.1 t.2.2 q).1 = (scaledCmp t.1 t.2.1 t.2.2 q).2 → decVal t = q) := by
  obtain ⟨s, m, e⟩ := t
  refine ⟨by rw [bitsToRat?_eq_decBits, hb]; rfl, ?_⟩
  obtain ⟨k, hk, h1, h2⟩ := scaledCmp_spec s m e q
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h' : (((scaledCmp s m e q).1 : ℤ) : ℚ) ≤ ((scaledCmp s m e q).2 : ℤ) := by exact_mod_cast h
    rw [h1, h2] at h'; exact le_of_mul_le_mul_left h' hk
  · have h' : (((scaledCmp s m e q).2 : ℤ) : ℚ) ≤ ((scaledCmp s m e q).1 : ℤ) := by exact_mod_cast h
    rw [h1, h2] at h'; exact le_of_mul_le_mul_left h' hk
  · have h' : (((scaledCmp s m e q).1 : ℤ) : ℚ) = ((scaledCmp s m e q).2 : ℤ) := by exact_mod_cast h
    rw [h1, h2] at h'; exact mul_left_cancel₀ hk.ne' h'

/-- `Float.ofBits` keeps a finite value (it only canonicalises NaNs). -/
theorem bitsToRat?_toBits_ofBits {b : UInt64} {r : ℚ} (h : bitsToRat? b = some r) :
    bitsToRat? (Float.ofBits b).toBits = some r := by
  rw [toBits_ofBits]
  unfold bitsToRat? at h ⊢
  cases hu : unpackBits b with
  | notANumber => rw [hu] at h; simp [toRat?] at h
  | infinity s => rw [hu] at h; simp [toRat?] at h
  | zero s => rw [hu] at h; rw [unpackBits_zero]; exact h
  | finite s m e hm =>
    have hc : IsCanonicalFinite m e := by
      simp [unpackBits] at hu
      exact unpack_finite_is_canonical hu
    rw [hu] at h
    cases hc with
    | inl hs => rw [unpackBits_pack_subnormal s hm hs]; exact h
    | inr hn => rw [unpackBits_pack_normal s hm hn]; exact h

/-- A float whose bits decode to a rational `r1 ≤ x` and a float with `x ≤ r2` bracket `x`. -/
theorem mem_of_bits {lo hi : Float} {r1 r2 : ℚ} (h1 : bitsToRat? lo.toBits = some r1)
    (h2 : bitsToRat? hi.toBits = some r2) {x : ℝ} (hx1 : (r1 : ℝ) ≤ x) (hx2 : x ≤ (r2 : ℝ)) :
    x ∈ (⟨lo, hi⟩ : Interval64).toSet :=
  mem_toSet_of_toE (I := ⟨lo, hi⟩) (isNaN_false_of_bitsToRat? h1) (isNaN_false_of_bitsToRat? h2)
    (by rw [show (⟨lo, hi⟩ : Interval64).lo = lo from rfl, toE_of_bitsToRat? h1]
        exact EReal.coe_le_coe_iff.2 hx1)
    (by rw [show (⟨lo, hi⟩ : Interval64).hi = hi from rfl, toE_of_bitsToRat? h2]
        exact EReal.coe_le_coe_iff.2 hx2)

theorem rat_mem (q : ℚ) : (q : ℝ) ∈ (q : Interval64).toSet := RealFP.mem_toSet_ofRat q

theorem mem_pt {f : Float} {q : ℚ} (h : bitsToRat? f.toBits = some q) : Float.toReal f ∈ (pt f).toSet := by
  rw [toReal_of_bitsToRat? h]
  exact mem_toSet_of_toE (I := pt f) (isNaN_false_of_bitsToRat? h) (isNaN_false_of_bitsToRat? h)
    (le_of_eq (toE_of_bitsToRat? h)) (ge_of_eq (toE_of_bitsToRat? h))

/-- The walk returns an adjacent-side pair: `c` on the near side of `q` (`≤ q` going up, `≥ q`
    going down) and `d` on the far side, both finite. -/
theorem climb_spec (q : ℚ) (up : Bool) : ∀ (n : ℕ) (b c d : UInt64),
    (∃ r, bitsToRat? b = some r ∧ (up = true → r ≤ q) ∧ (up = false → q ≤ r)) →
    climb q up n b = some (c, d) →
    (∃ r1, bitsToRat? c = some r1 ∧ (up = true → r1 ≤ q) ∧ (up = false → q ≤ r1)) ∧
    (∃ r2, bitsToRat? d = some r2 ∧ (up = true → q ≤ r2) ∧ (up = false → r2 ≤ q))
  | 0, b, c, d, _, h => by simp [climb] at h
  | n + 1, b, c, d, hb, h => by
    simp only [climb] at h
    rcases hd : decBits (nextBits up b) with _ | ⟨s, m, e⟩
    · simp only [hd] at h; cases h
    · simp only [hd] at h
      obtain ⟨hbr, hle, hge, heq⟩ := decBits_spec hd q
      by_cases he : ((scaledCmp s m e q).1 == (scaledCmp s m e q).2) = true
      · rw [if_pos he] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hq := heq (beq_iff_eq.1 he)
        exact ⟨⟨decVal (s, m, e), hbr, fun _ => hq.le, fun _ => hq.ge⟩,
          ⟨decVal (s, m, e), hbr, fun _ => hq.ge, fun _ => hq.le⟩⟩
      rw [if_neg he] at h
      by_cases hc : (if up = true then decide ((scaledCmp s m e q).2 ≤ (scaledCmp s m e q).1)
          else decide ((scaledCmp s m e q).1 ≤ (scaledCmp s m e q).2)) = true
      · rw [if_pos hc] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨hb, decVal (s, m, e), hbr, fun hu => ?_, fun hu => ?_⟩
        · subst hu; simp only [↓reduceIte] at hc; exact hge (of_decide_eq_true hc)
        · subst hu; simp only [Bool.false_eq_true, ↓reduceIte] at hc; exact hle (of_decide_eq_true hc)
      · rw [if_neg hc] at h
        refine climb_spec q up n _ c d ⟨decVal (s, m, e), hbr, fun hu => ?_, fun hu => ?_⟩ h
        · subst hu; simp only [↓reduceIte] at hc
          have : ¬ (scaledCmp s m e q).2 ≤ (scaledCmp s m e q).1 := by simpa using hc
          exact hle (le_of_lt (not_le.1 this))
        · subst hu; simp only [Bool.false_eq_true, ↓reduceIte] at hc
          have : ¬ (scaledCmp s m e q).1 ≤ (scaledCmp s m e q).2 := by simpa using hc
          exact hge (le_of_lt (not_le.1 this))

/-- The fast conversion encloses the rational. -/
theorem mem_civ (q : ℚ) : (q : ℝ) ∈ (civ q).toSet := by
  unfold civ
  dsimp only
  generalize intF q.num / natF q.den = f
  rcases hd : decBits f.toBits with _ | ⟨s, m, e⟩
  · simp only [hd]; exact rat_mem q
  · simp only [hd]
    obtain ⟨hb, hle, hge, heq⟩ := decBits_spec hd q
    by_cases hp : ((scaledCmp s m e q).1 == (scaledCmp s m e q).2) = true
    · simp only [hp, ↓reduceIte]
      have h := heq (beq_iff_eq.1 hp)
      rw [← h] at *
      have := mem_pt hb
      rwa [toReal_of_bitsToRat? hb] at this
    · simp only [hp, ↓reduceIte, Bool.false_eq_true]
      generalize hbl : decide ((scaledCmp s m e q).1 < (scaledCmp s m e q).2) = below
      have hb0 : ∃ r, bitsToRat? f.toBits = some r ∧ (below = true → r ≤ q) ∧ (below = false → q ≤ r) := by
        refine ⟨decVal (s, m, e), hb, fun hu => ?_, fun hu => ?_⟩
        · subst hu; exact hle (le_of_lt (of_decide_eq_true hbl))
        · subst hu
          have : ¬ (scaledCmp s m e q).1 < (scaledCmp s m e q).2 := by simpa using hbl
          exact hge (not_lt.1 this)
      rcases hcl : climb q below 4 f.toBits with _ | ⟨c, d⟩
      · exact rat_mem q
      · obtain ⟨⟨r1, h1, h1u, h1d⟩, ⟨r2, h2, h2u, h2d⟩⟩ := climb_spec q below 4 _ c d hb0 hcl
        have h1' := bitsToRat?_toBits_ofBits h1
        have h2' := bitsToRat?_toBits_ofBits h2
        cases hbb : below
        · simp only [hbb, Bool.false_eq_true, ↓reduceIte]
          exact mem_of_bits h2' h1' (by exact_mod_cast h2d hbb) (by exact_mod_cast h1d hbb)
        · simp only [hbb, ↓reduceIte]
          exact mem_of_bits h1' h2' (by exact_mod_cast h1u hbb) (by exact_mod_cast h2u hbb)

theorem mem_ivQ {lo hi : ℚ} {x : ℝ} (h1 : (lo : ℝ) ≤ x) (h2 : x ≤ (hi : ℝ)) :
    x ∈ (ivQ lo hi).toSet := by
  obtain ⟨⟨hl, hl'⟩, -⟩ := mem_toSet_iff_toE.1 (mem_civ lo)
  obtain ⟨-, ⟨hh, hh'⟩⟩ := mem_toSet_iff_toE.1 (mem_civ hi)
  exact mem_toSet_of_toE (I := ivQ lo hi) hl hh
    (hl'.trans (EReal.coe_le_coe_iff.2 h1)) ((EReal.coe_le_coe_iff.2 h2).trans hh')

end RealFP.LP.F
