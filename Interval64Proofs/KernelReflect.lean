/-
`evalK` (kernel fast path) computes the same interval as `evalI` (`Interval64` semantics).
-/
import Interval64Proofs.KernelInterval
import Interval64.Kernel.Reflect

set_option linter.unusedSimpArgs false

namespace Interval64.KF

theorem toI_zeroK : toI zeroK = zeroI := by
  show (⟨toF 0, toF 0⟩ : Interval64) = ⟨0, 0⟩; rw [toF_zero]

theorem wf_zeroK : WF zeroK := ⟨zero_lt, zero_lt⟩

theorem getD_toI (env : List KI) (i : Nat) :
    toI (env.getD i zeroK) = (env.map toI).getD i zeroI := by
  induction env generalizing i with
  | nil => simp [toI_zeroK]
  | cons X t ih =>
    cases i with
    | zero => simp
    | succ n => simp only [List.getD_cons_succ, List.map_cons]; exact ih n

theorem getD_wf {env : List KI} (h : ∀ X ∈ env, WF X) (i : Nat) : WF (env.getD i zeroK) := by
  induction env generalizing i with
  | nil => exact wf_zeroK
  | cons X t ih =>
    cases i
    · exact h X (by simp)
    · exact ih (fun Y hY => h Y (by simp [hY])) _

theorem sqrtK_toI {X : KI} (h : WF X) : toI (sqrtK X) = sqrtI (toI X) ∧ WF (sqrtK X) := by
  unfold sqrtK sqrtI
  have e : decide ((toI X).lo < 0) = lt X.lo 0 := by
    show decide (toF X.lo < 0) = _; rw [← toF_zero, lt_toF h.1 zero_lt]
  rw [e]
  cases lt X.lo 0
  · exact ⟨sqrt_toI h, sqrt_wf h⟩
  · simp only [Bool.cond_true, ite_true]
    exact ⟨by rw [hull_toI wf_zeroK (sqrt_wf h), toI_zeroK, sqrt_toI h],
      hull_wf wf_zeroK (sqrt_wf h)⟩

theorem logK_toI {X : KI} (h : WF X) : toI (logK X) = logI (toI X) ∧ WF (logK X) := by
  unfold logK logI
  have e : decide (0 < (toI X).lo) = lt 0 X.lo := by
    show decide (0 < toF X.lo) = _; rw [← toF_zero, lt_toF zero_lt h.1]
  rw [e]
  cases lt 0 X.lo
  · exact ⟨toI_whole, wf_whole⟩
  · exact log_toI h

theorem atan_toI {a : KI} (ha : WF a) : toI (KI.atan a) = Interval64.atan (toI a) ∧ WF (KI.atan a) := by
  unfold Interval64.atan KI.atan
  simp only [toI, isNaN_toF ha.1, isNaN_toF ha.2]
  cases h : (isNaN a.lo || isNaN a.hi)
  · simp only [Bool.cond_false, Bool.false_eq_true, ite_false]
    simp only [Bool.or_eq_false_iff] at h
    refine ⟨?_, UInt64.toNat_lt _, UInt64.toNat_lt _⟩
    simp only [Directed.atanDown, Directed.atanUp, Directed.atanDownSpec, Directed.atanUpSpec,
      toBits_toF_of_not_nan ha.1 h.1, toBits_toF_of_not_nan ha.2 h.2, toF_ofBits]
  · simp only [Bool.cond_true, ite_true]; exact ⟨toI_invalid, wf_invalid⟩

theorem sinh_toI {a : KI} (ha : WF a) : toI (KI.sinh a) = Interval64.sinh (toI a) ∧ WF (KI.sinh a) := by
  unfold Interval64.sinh KI.sinh
  simp only [toI, isNaN_toF ha.1, isNaN_toF ha.2]
  cases h : (isNaN a.lo || isNaN a.hi)
  · simp only [Bool.cond_false, Bool.false_eq_true, ite_false]
    simp only [Bool.or_eq_false_iff] at h
    refine ⟨?_, UInt64.toNat_lt _, UInt64.toNat_lt _⟩
    simp only [Directed.sinhDown, Directed.sinhUp, Directed.sinhDownSpec, Directed.sinhUpSpec,
      toBits_toF_of_not_nan ha.1 h.1, toBits_toF_of_not_nan ha.2 h.2, toF_ofBits]
  · simp only [Bool.cond_true, ite_true]; exact ⟨toI_invalid, wf_invalid⟩

theorem tanh_toI {a : KI} (ha : WF a) : toI (KI.tanh a) = Interval64.tanh (toI a) ∧ WF (KI.tanh a) := by
  unfold Interval64.tanh KI.tanh
  simp only [toI, isNaN_toF ha.1, isNaN_toF ha.2]
  cases h : (isNaN a.lo || isNaN a.hi)
  · simp only [Bool.cond_false, Bool.false_eq_true, ite_false]
    simp only [Bool.or_eq_false_iff] at h
    refine ⟨?_, UInt64.toNat_lt _, UInt64.toNat_lt _⟩
    simp only [Directed.tanhDown, Directed.tanhUp, Directed.tanhDownSpec, Directed.tanhUpSpec,
      toBits_toF_of_not_nan ha.1 h.1, toBits_toF_of_not_nan ha.2 h.2, toF_ofBits]
  · simp only [Bool.cond_true, ite_true]; exact ⟨toI_invalid, wf_invalid⟩

theorem coshD_toF {x : Nat} (hx : x < 2 ^ 64) (hn : isNaN x = false) :
    Directed.coshDown (toF x) = toF (KI.coshD x) := by
  simp only [KI.coshD, Directed.coshDown, Directed.coshDownSpec, toBits_toF_of_not_nan hx hn, toF_ofBits]

theorem coshU_toF {x : Nat} (hx : x < 2 ^ 64) (hn : isNaN x = false) :
    Directed.coshUp (toF x) = toF (KI.coshU x) := by
  simp only [KI.coshU, Directed.coshUp, Directed.coshUpSpec, toBits_toF_of_not_nan hx hn, toF_ofBits]

theorem cosh_toI {a : KI} (ha : WF a) : toI (KI.cosh a) = Interval64.cosh (toI a) ∧ WF (KI.cosh a) := by
  unfold Interval64.cosh KI.cosh
  simp only [toI, isNaN_toF ha.1, isNaN_toF ha.2]
  cases h : (isNaN a.lo || isNaN a.hi)
  · simp only [Bool.cond_false, Bool.false_eq_true, ite_false]
    simp only [Bool.or_eq_false_iff] at h
    have b1 : KI.coshD a.lo < 2 ^ 64 := UInt64.toNat_lt _
    have b2 : KI.coshD a.hi < 2 ^ 64 := UInt64.toNat_lt _
    have b3 : KI.coshU a.lo < 2 ^ 64 := UInt64.toNat_lt _
    have b4 : KI.coshU a.hi < 2 ^ 64 := UInt64.toNat_lt _
    have o1 : KI.oneDown < 2 ^ 64 := UInt64.toNat_lt _
    simp only [← toF_zero, le_toF zero_lt ha.1, le_toF ha.2 zero_lt, coshD_toF ha.1 h.1,
      coshD_toF ha.2 h.2, coshU_toF ha.1 h.1, coshU_toF ha.2 h.2, fmax_toF b3 b4]
    cases le 0 a.lo
    · cases le a.hi 0
      · refine ⟨?_, o1, fmax_lt b3 b4⟩
        simp only [Bool.cond_false, Bool.false_eq_true, ite_false, decide_false]
        rw [KI.oneDown, toF_toNat]
      · exact ⟨by simp, b2, b3⟩
    · exact ⟨by simp, b1, b4⟩
  · simp only [Bool.cond_true, ite_true]; exact ⟨toI_invalid, wf_invalid⟩

theorem logBLo_toF (ten : Bool) {x : Nat} (hx : x < 2 ^ 64) (hn : isNaN x = false) :
    logBLo ten (toF x) = toF (KI.logBLo ten x) ∧ KI.logBLo ten x < 2 ^ 64 := by
  unfold logBLo KI.logBLo
  rw [toBits_toF_of_not_nan hx hn]
  have hb : (Hyp.logBBitsD ten (UInt64.ofNat x) false).1.toNat < 2 ^ 64 := UInt64.toNat_lt _
  generalize Spec.unpackBits (UInt64.ofNat x) = u
  cases u
  all_goals first | (rename_i s m e h; cases s) | (rename_i s; cases s) | skip
  all_goals cases ten
  all_goals simp [Directed.log2Down, Directed.log2DownSpec, Directed.log10Down,
      Directed.log10DownSpec, Hyp.log2DownBits, Hyp.log10DownBits, toF_ofBits,
      toBits_toF_of_not_nan hx hn, posInf_toNat, negInf_toNat, qNaN_toNat, hb]
  all_goals decide

theorem logB_toI (ten : Bool) {a : KI} (ha : WF a) :
    toI (KI.logB ten a) = Interval64.logB ten (toI a) ∧ WF (KI.logB ten a) := by
  unfold Interval64.logB KI.logB
  simp only [toI, isNaN_toF ha.1, isNaN_toF ha.2]
  cases h : (isNaN a.lo || isNaN a.hi)
  · simp only [Bool.cond_false, Bool.false_eq_true, ite_false]
    simp only [Bool.or_eq_false_iff] at h
    rw [toBits_toF_of_not_nan ha.2 h.2]
    have hl := logBLo_toF ten ha.1 h.1
    have hb : (Hyp.logBBitsD ten (UInt64.ofNat a.hi) true).1.toNat < 2 ^ 64 := UInt64.toNat_lt _
    generalize Spec.unpackBits (UInt64.ofNat a.hi) = u
    cases u
    all_goals first | (rename_i s m e h'; cases s) | (rename_i s; cases s) | skip
    all_goals cases ten
    all_goals simp [Directed.log2Up, Directed.log2UpSpec, Directed.log10Up, Directed.log10UpSpec,
        Hyp.log2UpBits, Hyp.log10UpBits, toF_ofBits, toBits_toF_of_not_nan ha.2 h.2,
        posInf_toNat, negInf_toNat, qNaN_toNat, hb, hl.1, hl.2, toI_invalid, toI, KI.invalid,
        toF_qNaN, invalid, WF]
    all_goals decide
  · simp only [Bool.cond_true, ite_true]; exact ⟨toI_invalid, wf_invalid⟩

theorem const_toI (l h : UInt64) : toI ⟨l.toNat, h.toNat⟩ = ⟨Float.ofBits l, Float.ofBits h⟩ ∧
    WF ⟨l.toNat, h.toNat⟩ := by
  refine ⟨?_, UInt64.toNat_lt _, UInt64.toNat_lt _⟩
  simp only [toI, toF_ofBits]

theorem pi_toI : toI KI.pi = Interval64.pi ∧ WF KI.pi := const_toI _ _
theorem halfPi_toI : toI KI.halfPi = halfPi ∧ WF KI.halfPi := const_toI _ _
theorem negHalfPi_toI : toI KI.negHalfPi = negHalfPi ∧ WF KI.negHalfPi := const_toI _ _
theorem argHull_toI : toI KI.argHull = argHull ∧ WF KI.argHull := const_toI _ _

theorem tan_toI {a : KI} (ha : WF a) : toI (KI.tan a) = Interval64.tan (toI a) ∧ WF (KI.tan a) := by
  unfold Interval64.tan KI.tan
  simp only [toI, isNaN_toF ha.1, isNaN_toF ha.2]
  cases h : (isNaN a.lo || isNaN a.hi)
  · simp only [Bool.cond_false, Bool.false_eq_true, ite_false]
    simp only [Bool.or_eq_false_iff] at h
    simp only [toBits_toF_of_not_nan ha.1 h.1, toBits_toF_of_not_nan ha.2 h.2]
    generalize Spec.bitsToRat? (UInt64.ofNat a.lo) = qa
    generalize Spec.bitsToRat? (UInt64.ofNat a.hi) = qb
    rcases qa with _ | x <;> rcases qb with _ | y
    · exact ⟨toI_whole, wf_whole⟩
    · exact ⟨toI_whole, wf_whole⟩
    · exact ⟨toI_whole, wf_whole⟩
    · dsimp only
      cases Trig.avoids x y 1 && Trig.avoids x y 3
      · exact ⟨toI_whole, wf_whole⟩
      · refine ⟨?_, UInt64.toNat_lt _, UInt64.toNat_lt _⟩
        simp only [toI, Directed.tanDown, Directed.tanUp, Directed.tanDownSpec, Directed.tanUpSpec,
          toBits_toF_of_not_nan ha.1 h.1, toBits_toF_of_not_nan ha.2 h.2, toF_ofBits, ite_true]
  · simp only [Bool.cond_true, ite_true]; exact ⟨toI_invalid, wf_invalid⟩

theorem lo_toI' (X : KI) : (toI X).lo = toF X.lo := rfl
theorem hi_toI' (X : KI) : (toI X).hi = toF X.hi := rfl

theorem negOne_toF : (-1 : Float) = toF KI.negOneBits := by
  rw [← toF_one, neg_toF oneBits_lt]; rfl

theorem negOneBits_lt : KI.negOneBits < 2 ^ 64 := negBits_lt oneBits_lt

theorem asinLo_toF {x : Nat} (hx : x < 2 ^ 64) (hn : isNaN x = false) :
    asinLo (toF x) = toF (KI.asinLo x) ∧ KI.asinLo x < 2 ^ 64 := by
  unfold asinLo KI.asinLo
  simp only [negOne_toF]
  simp only [← toF_one]
  rw [lt_toF hx negOneBits_lt, lt_toF oneBits_lt hx]
  cases lt x KI.negOneBits <;> cases lt KI.oneBits x
  · rw [Bool.cond_false, Bool.cond_false, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true), ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)]
    refine ⟨?_, UInt64.toNat_lt _⟩
    simp only [Directed.asinDown, Directed.asinDownSpec, toBits_toF_of_not_nan hx hn, toF_ofBits]
  · rw [Bool.cond_false, Bool.cond_true, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    exact ⟨(show halfPi.lo = toF KI.halfPi.lo by rw [← halfPi_toI.1, lo_toI']), halfPi_toI.2.1⟩
  · rw [Bool.cond_true, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    exact ⟨(show negHalfPi.lo = toF KI.negHalfPi.lo by rw [← negHalfPi_toI.1, lo_toI']), negHalfPi_toI.2.1⟩
  · rw [Bool.cond_true, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    exact ⟨(show negHalfPi.lo = toF KI.negHalfPi.lo by rw [← negHalfPi_toI.1, lo_toI']), negHalfPi_toI.2.1⟩

theorem asinHi_toF {x : Nat} (hx : x < 2 ^ 64) (hn : isNaN x = false) :
    asinHi (toF x) = toF (KI.asinHi x) ∧ KI.asinHi x < 2 ^ 64 := by
  unfold asinHi KI.asinHi
  simp only [negOne_toF]
  simp only [← toF_one]
  rw [lt_toF hx negOneBits_lt, lt_toF oneBits_lt hx]
  cases lt x KI.negOneBits <;> cases lt KI.oneBits x
  · rw [Bool.cond_false, Bool.cond_false, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true), ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)]
    refine ⟨?_, UInt64.toNat_lt _⟩
    simp only [Directed.asinUp, Directed.asinUpSpec, toBits_toF_of_not_nan hx hn, toF_ofBits]
  · rw [Bool.cond_false, Bool.cond_true, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    exact ⟨(show halfPi.hi = toF KI.halfPi.hi by rw [← halfPi_toI.1, hi_toI']), halfPi_toI.2.2⟩
  · rw [Bool.cond_true, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    exact ⟨(show negHalfPi.hi = toF KI.negHalfPi.hi by rw [← negHalfPi_toI.1, hi_toI']), negHalfPi_toI.2.2⟩
  · rw [Bool.cond_true, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    exact ⟨(show negHalfPi.hi = toF KI.negHalfPi.hi by rw [← negHalfPi_toI.1, hi_toI']), negHalfPi_toI.2.2⟩

theorem acosLo_toF {x : Nat} (hx : x < 2 ^ 64) (hn : isNaN x = false) :
    acosLo (toF x) = toF (KI.acosLo x) ∧ KI.acosLo x < 2 ^ 64 := by
  unfold acosLo KI.acosLo
  simp only [negOne_toF]
  simp only [← toF_one]
  rw [lt_toF hx negOneBits_lt, lt_toF oneBits_lt hx]
  cases lt x KI.negOneBits <;> cases lt KI.oneBits x
  · rw [Bool.cond_false, Bool.cond_false, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true), ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)]
    refine ⟨?_, UInt64.toNat_lt _⟩
    simp only [Directed.acosDown, Directed.acosDownSpec, toBits_toF_of_not_nan hx hn, toF_ofBits]
  · rw [Bool.cond_false, Bool.cond_true, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    exact ⟨(show (0 : Float) = toF 0 from toF_zero.symm), zero_lt⟩
  · rw [Bool.cond_true, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    exact ⟨(show pi.lo = toF KI.pi.lo by rw [← pi_toI.1, lo_toI']), pi_toI.2.1⟩
  · rw [Bool.cond_true, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    exact ⟨(show pi.lo = toF KI.pi.lo by rw [← pi_toI.1, lo_toI']), pi_toI.2.1⟩

theorem acosHi_toF {x : Nat} (hx : x < 2 ^ 64) (hn : isNaN x = false) :
    acosHi (toF x) = toF (KI.acosHi x) ∧ KI.acosHi x < 2 ^ 64 := by
  unfold acosHi KI.acosHi
  simp only [negOne_toF]
  simp only [← toF_one]
  rw [lt_toF hx negOneBits_lt, lt_toF oneBits_lt hx]
  cases lt x KI.negOneBits <;> cases lt KI.oneBits x
  · rw [Bool.cond_false, Bool.cond_false, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true), ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)]
    refine ⟨?_, UInt64.toNat_lt _⟩
    simp only [Directed.acosUp, Directed.acosUpSpec, toBits_toF_of_not_nan hx hn, toF_ofBits]
  · rw [Bool.cond_false, Bool.cond_true, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    exact ⟨(show (0 : Float) = toF 0 from toF_zero.symm), zero_lt⟩
  · rw [Bool.cond_true, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    exact ⟨(show pi.hi = toF KI.pi.hi by rw [← pi_toI.1, hi_toI']), pi_toI.2.2⟩
  · rw [Bool.cond_true, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    exact ⟨(show pi.hi = toF KI.pi.hi by rw [← pi_toI.1, hi_toI']), pi_toI.2.2⟩

theorem asin_toI {a : KI} (ha : WF a) : toI (KI.asin a) = Interval64.asin (toI a) ∧ WF (KI.asin a) := by
  unfold Interval64.asin KI.asin
  simp only [toI, isNaN_toF ha.1, isNaN_toF ha.2]
  cases h : (isNaN a.lo || isNaN a.hi)
  · simp only [Bool.cond_false, Bool.false_eq_true, ite_false]
    simp only [Bool.or_eq_false_iff] at h
    have l := asinLo_toF ha.1 h.1
    have u := asinHi_toF ha.2 h.2
    exact ⟨by rw [l.1, u.1], l.2, u.2⟩
  · simp only [Bool.cond_true, ite_true]; exact ⟨toI_invalid, wf_invalid⟩

theorem acos_toI {a : KI} (ha : WF a) : toI (KI.acos a) = Interval64.acos (toI a) ∧ WF (KI.acos a) := by
  unfold Interval64.acos KI.acos
  simp only [toI, isNaN_toF ha.1, isNaN_toF ha.2]
  cases h : (isNaN a.lo || isNaN a.hi)
  · simp only [Bool.cond_false, Bool.false_eq_true, ite_false]
    simp only [Bool.or_eq_false_iff] at h
    have l := acosLo_toF ha.2 h.2
    have u := acosHi_toF ha.1 h.1
    exact ⟨by rw [l.1, u.1], l.2, u.2⟩
  · simp only [Bool.cond_true, ite_true]; exact ⟨toI_invalid, wf_invalid⟩


theorem logBK_toI (ten : Bool) {X : KI} (h : WF X) :
    toI (logBK ten X) = logBI ten (toI X) ∧ WF (logBK ten X) := by
  unfold logBK logBI
  have e : decide (0 < (toI X).lo) = lt 0 X.lo := by
    show decide (0 < toF X.lo) = _; rw [← toF_zero, lt_toF zero_lt h.1]
  rw [e]
  cases lt 0 X.lo
  · exact ⟨toI_whole, wf_whole⟩
  · exact logB_toI ten h

theorem atan2K_toI {y x : KI} (hy : WF y) (hx : WF x) :
    toI (atan2K y x) = atan2I (toI y) (toI x) ∧ WF (atan2K y x) := by
  unfold atan2K atan2I
  rw [anyNan_toI hy hx]
  have e1 : decide (0 < (toI x).lo) = lt 0 x.lo := by
    show decide (0 < toF x.lo) = _; rw [← toF_zero, lt_toF zero_lt hx.1]
  have e2 : decide (0 < (toI y).lo) = lt 0 y.lo := by
    show decide (0 < toF y.lo) = _; rw [← toF_zero, lt_toF zero_lt hy.1]
  have e3 : decide ((toI y).hi < 0) = lt y.hi 0 := by
    show decide (toF y.hi < 0) = _; rw [← toF_zero, lt_toF hy.2 zero_lt]
  rw [e1, e2, e3]
  have hyx := mul_wf hy (inv_wf hx)
  have hxy := mul_wf hx (inv_wf hy)
  cases KI.anyNan y x
  · simp only [Bool.cond_false, Bool.false_eq_true, ite_false]
    cases lt 0 x.lo
    · simp only [Bool.cond_false, Bool.false_eq_true, ite_false]
      cases lt 0 y.lo
      · simp only [Bool.cond_false, Bool.false_eq_true, ite_false]
        cases lt y.hi 0
        · exact argHull_toI
        · simp only [Bool.cond_true, ite_true]
          refine ⟨?_, sub_wf negHalfPi_toI.2 (atan_toI hxy).2⟩
          rw [sub_toI negHalfPi_toI.2 (atan_toI hxy).2, negHalfPi_toI.1, (atan_toI hxy).1,
            mul_toI hx (inv_wf hy), inv_toI hy]
      · simp only [Bool.cond_true, ite_true]
        refine ⟨?_, sub_wf halfPi_toI.2 (atan_toI hxy).2⟩
        rw [sub_toI halfPi_toI.2 (atan_toI hxy).2, halfPi_toI.1, (atan_toI hxy).1,
          mul_toI hx (inv_wf hy), inv_toI hy]
    · simp only [Bool.cond_true, ite_true]
      refine ⟨?_, (atan_toI hyx).2⟩
      rw [(atan_toI hyx).1, mul_toI hy (inv_wf hx), inv_toI hx]
  · simp only [Bool.cond_true, ite_true]; exact ⟨toI_invalid, wf_invalid⟩

theorem toNat_toBits_lt (f : Float) : f.toBits.toNat < 2 ^ 64 := f.toBits.toNat_lt

theorem isNaN_toBits (f : Float) : isNaN f.toBits.toNat = f.isNaN := by
  have hx := toNat_toBits_lt f
  rw [← isNaN_toF hx]
  show (Spec.unpackBits (toF _).toBits).isNaN = (Spec.unpackBits f.toBits).isNaN
  rw [unpack_toF hx, ← unpackBits_ofNat hx, UInt64.ofNat_toNat]

theorem toBits_toF_toBits {f : Float} (h : f.isNaN = false) :
    (toF f.toBits.toNat).toBits = f.toBits := by
  rw [toBits_toF_of_not_nan (toNat_toBits_lt f) (by rw [isNaN_toBits]; exact h),
    UInt64.ofNat_toNat]

theorem ofI_wf (X : Interval64) : WF (ofI X) := ⟨toNat_toBits_lt _, toNat_toBits_lt _⟩

theorem toIv_eq (X : KI) : toIv X = toI X := rfl

theorem extK_toI [ExtTbl] (k : Nat) {Y : KI} (hY : WF Y) :
    toI (extK k Y) = extI k (toI Y) ∧ WF (extK k Y) := by
  have hs : ∀ Z : KI, WF (sanitizeK Z) := by
    intro Z; unfold sanitizeK
    cases h1 : Nat.blt Z.lo (2 ^ 64) <;> cases h2 : Nat.blt Z.hi (2 ^ 64) <;>
      simp only [Bool.and_true, Bool.and_false, Bool.cond_true, Bool.cond_false]
    all_goals first | exact wf_whole | exact ⟨Nat.blt_eq ▸ h1, Nat.blt_eq ▸ h2⟩
  unfold extK extI
  simp only [toI, isNaN_toF hY.1, isNaN_toF hY.2]
  cases hl : isNaN Y.lo <;> cases hh : isNaN Y.hi <;>
    simp only [Bool.or_true, Bool.or_false, Bool.cond_true, Bool.cond_false, ite_true,
      Bool.false_eq_true, ite_false]
  · have e : ofI ⟨toF Y.lo, toF Y.hi⟩ = Y := by
      cases Y with
      | mk lo hi =>
        simp only [ofI, toBits_toF_of_not_nan hY.1 hl, toBits_toF_of_not_nan hY.2 hh,
          UInt64.toNat_ofNat_of_lt' hY.1, UInt64.toNat_ofNat_of_lt' hY.2]
    rw [e]; exact ⟨rfl, hs _⟩
  all_goals exact ⟨toI_whole, wf_whole⟩

theorem matanHornerK_toI {X : KI} (hX : WF X) : ∀ Cs : List KI, (∀ C ∈ Cs, WF C) →
    toI (matanHornerK X Cs) = matanHornerI (toI X) (Cs.map toI) ∧ WF (matanHornerK X Cs)
  | [], _ => ⟨by simp only [matanHornerK, matanHornerI, List.map_nil, (ofRat_toI 0).1],
      (ofRat_toI 0).2⟩
  | C :: Cs, h => by
    have ih := matanHornerK_toI hX Cs (fun D hD => h D (List.mem_cons_of_mem _ hD))
    have hC := h C List.mem_cons_self
    refine ⟨?_, add_wf hC (mul_wf hX ih.2)⟩
    simp only [matanHornerK, matanHornerI, List.map_cons]
    rw [add_toI hC (mul_wf hX ih.2), mul_toI hX ih.2, ih.1]

theorem matanCoeffsK_wf : ∀ C ∈ matanCoeffsK, WF C := by
  intro C hC
  simp only [matanCoeffsK, List.mem_map] at hC
  obtain ⟨c, -, rfl⟩ := hC
  exact (ofRat_toI c).2

theorem matanCoeffsK_toI : matanCoeffsK.map toI = matanCoeffsI := by
  simp only [matanCoeffsK, matanCoeffsI, List.map_map]
  congr 1; funext c; exact (ofRat_toI c).1

theorem matanPt_toI {b : Nat} (hb : b < 2 ^ 64) (hn : isNaN b = false) :
    toI (matanPt b) = matanPtI (toF b) ∧ WF (matanPt b) := by
  have hP : WF (⟨b, b⟩ : KI) := ⟨hb, hb⟩
  have eP : toI (⟨b, b⟩ : KI) = ⟨toF b, toF b⟩ := rfl
  have o1 := ofRat_toI 1
  have o2 := ofRat_toI 2
  unfold matanPt matanPtI
  rw [toBits_toF_of_not_nan hb hn]
  cases Spec.bitsToRat? (UInt64.ofNat b) with
  | none => exact ⟨toI_whole, wf_whole⟩
  | some q =>
    dsimp only
    by_cases h1 : q ≤ -1
    · simp only [h1, ↓reduceIte]; exact ⟨toI_whole, wf_whole⟩
    simp only [h1, ↓reduceIte]
    by_cases h2 : q < -1/8
    · simp only [h2, ↓reduceIte]
      -- `log ((1 + s)/(1 - s)) / (2 s)`
      have hN := neg_wf hP
      have hS := sqrtK_toI hN
      have hA := add_wf o1.2 hS.2
      have hB := sub_wf o1.2 hS.2
      have hM := mul_wf hA (invTotal_wf hB)
      have hL := logK_toI hM
      have hT := mul_wf o2.2 hS.2
      refine ⟨?_, mul_wf hL.2 (invTotal_wf hT)⟩
      simp only [matanNegK, matanNegI]
      rw [mul_toI hL.2 (invTotal_wf hT), hL.1, mul_toI hA (invTotal_wf hB), invTotal_toI hB, invTotal_toI hT,
        add_toI o1.2 hS.2, sub_toI o1.2 hS.2, mul_toI o2.2 hS.2, hS.1, neg_toI hP, o1.1, o2.1, eP]
    simp only [h2, ↓reduceIte]
    by_cases h3 : q ≤ 1/8
    · simp only [h3, ↓reduceIte]
      -- series
      have hH := matanHornerK_toI hP matanCoeffsK matanCoeffsK_wf
      have hp := pown_toI hP 18
      have oc := ofRat_toI matanErrC
      have hE := mul_wf oc.2 hp.2
      have hA := sub_wf hH.2 hE
      have hB := add_wf hH.2 hE
      unfold matanSerK matanSerI
      refine ⟨?_, ⟨hA.1, hB.2⟩⟩
      have e1 : toI (KI.sub (matanHornerK ⟨b, b⟩ matanCoeffsK)
          (KI.mul (KI.ofRat matanErrC) (KI.pown ⟨b, b⟩ 18))) =
          matanHornerI ⟨toF b, toF b⟩ matanCoeffsI - ofRat matanErrC * pown ⟨toF b, toF b⟩ 18 := by
        rw [sub_toI hH.2 hE, mul_toI oc.2 hp.2, hH.1, hp.1, oc.1, matanCoeffsK_toI, eP]
      have e2 : toI (KI.add (matanHornerK ⟨b, b⟩ matanCoeffsK)
          (KI.mul (KI.ofRat matanErrC) (KI.pown ⟨b, b⟩ 18))) =
          matanHornerI ⟨toF b, toF b⟩ matanCoeffsI + ofRat matanErrC * pown ⟨toF b, toF b⟩ 18 := by
        rw [add_toI hH.2 hE, mul_toI oc.2 hp.2, hH.1, hp.1, oc.1, matanCoeffsK_toI, eP]
      rw [← e1, ← e2]; rfl
    simp only [h3, ↓reduceIte]
    have hS := sqrtK_toI hP
    have hT := atan_toI hS.2
    refine ⟨?_, mul_wf hT.2 (invTotal_wf hS.2)⟩
    simp only [matanPosK, matanPosI]
    rw [mul_toI hT.2 (invTotal_wf hS.2), hT.1, invTotal_toI hS.2, hS.1, eP]

theorem matanKs_toI {Y : KI} (hY : WF Y) :
    toI (matanKs Y) = matanI (toI Y) ∧ WF (matanKs Y) := by
  unfold matanKs matanI
  simp only [toI, isNaN_toF hY.1, isNaN_toF hY.2]
  cases hl : isNaN Y.lo <;> cases hh : isNaN Y.hi <;>
    simp only [Bool.or_true, Bool.or_false, Bool.cond_true, Bool.cond_false, ite_true,
      Bool.false_eq_true, ite_false]
  · unfold matanK
    rw [toBits_toF_of_not_nan hY.1 hl, toBits_toF_of_not_nan hY.2 hh]
    have pl := matanPt_toI hY.1 hl
    have ph := matanPt_toI hY.2 hh
    cases Spec.bitsToRat? (UInt64.ofNat Y.lo) <;> cases Spec.bitsToRat? (UInt64.ofNat Y.hi) <;>
      dsimp only
    all_goals first
      | exact ⟨toI_whole, wf_whole⟩
      | rename_i a _
        by_cases ha : -1 < a
        · simp only [ha, ↓reduceIte]
          exact ⟨by rw [← pl.1, ← ph.1]; rfl, ⟨ph.2.1, pl.2.2⟩⟩
        · simp only [ha, ↓reduceIte]; exact ⟨toI_whole, wf_whole⟩
      | rename_i a
        by_cases ha : -1 < a
        · simp only [ha, ↓reduceIte]
          exact ⟨by rw [← pl.1, ← toF_zero]; rfl, ⟨show (0 : Nat) < 2 ^ 64 by decide, pl.2.2⟩⟩
        · simp only [ha, ↓reduceIte]; exact ⟨toI_whole, wf_whole⟩
  all_goals exact ⟨toI_whole, wf_whole⟩

section
variable [ExtTbl]


theorem extNK_toI (k : Nat) {Ys : List KI} (hYs : ∀ Y ∈ Ys, WF Y) :
    toI (extNK k Ys) = extNI k (Ys.map toI) ∧ WF (extNK k Ys) := by
  have hs : ∀ Z : KI, WF (sanitizeK Z) := by
    intro Z; unfold sanitizeK
    cases h1 : Nat.blt Z.lo (2 ^ 64) <;> cases h2 : Nat.blt Z.hi (2 ^ 64) <;>
      simp only [Bool.and_true, Bool.and_false, Bool.cond_true, Bool.cond_false]
    all_goals first | exact wf_whole | exact ⟨Nat.blt_eq ▸ h1, Nat.blt_eq ▸ h2⟩
  have hany : (Ys.map toI).any (fun X => X.lo.isNaN || X.hi.isNaN) =
      Ys.any (fun X => isNaN X.lo || isNaN X.hi) := by
    induction Ys with
    | nil => rfl
    | cons Y rest ih =>
      have hY := hYs Y (by simp)
      simp only [List.map_cons, List.any_cons, toI, isNaN_toF hY.1, isNaN_toF hY.2,
        ih (fun Z hZ => hYs Z (by simp [hZ]))]
  unfold extNK extNI
  rw [List.length_map, hany]
  cases hlen : Nat.beq Ys.length (ExtTbl.getN k).arity
  · simp [toI_whole, wf_whole]
  · simp only [Bool.not_true, Bool.false_or]
    cases hnan : Ys.any (fun X => isNaN X.lo || isNaN X.hi)
    · simp only [Bool.cond_false, Bool.false_eq_true, ite_false]
      have hmap : (Ys.map toI).map ofI = Ys := by
        clear hany hlen
        induction Ys with
        | nil => rfl
        | cons Y rest ih =>
          simp only [List.any_cons, Bool.or_eq_false_iff] at hnan
          have hY := hYs Y (by simp)
          simp only [List.map_cons, ih (fun Z hZ => hYs Z (by simp [hZ])) hnan.2,
            List.cons.injEq, and_true]
          unfold ofI toI
          have h1 : (toF Y.lo).toBits.toNat = Y.lo := by
            rw [toBits_toF_of_not_nan hY.1 hnan.1.1]; exact Nat.mod_eq_of_lt hY.1
          have h2 : (toF Y.hi).toBits.toNat = Y.hi := by
            rw [toBits_toF_of_not_nan hY.2 hnan.1.2]; exact Nat.mod_eq_of_lt hY.2
          cases Y; simp_all
      rw [hmap]
      exact ⟨rfl, hs _⟩
    · simp only [Bool.cond_true, ite_true]
      exact ⟨toI_whole, wf_whole⟩

theorem evalKList_eq_map (env : List KI) : ∀ l : List IExpr, evalKList env l = l.map (evalK env)
  | [] => rfl
  | a :: as => congrArg (evalK env a :: ·) (evalKList_eq_map env as)

theorem evalIList_eq_map (env : List Interval64) : ∀ l : List IExpr, evalIList env l = l.map (evalI env)
  | [] => rfl
  | a :: as => congrArg (evalI env a :: ·) (evalIList_eq_map env as)

theorem evalK_toI {env : List KI} (h : ∀ X ∈ env, WF X) :
    ∀ e : IExpr, toI (evalK env e) = evalI (env.map toI) e ∧ WF (evalK env e) := by
  intro e
  induction e with
  | var i => simp only [evalK, evalI]; exact ⟨getD_toI env i, getD_wf h i⟩
  | rat q => simp only [evalK, evalI]; exact ofRat_toI q
  | add a b iha ihb =>
    simp only [evalK, evalI]; exact ⟨by rw [add_toI iha.2 ihb.2, iha.1, ihb.1],
      add_wf iha.2 ihb.2⟩
  | sub a b iha ihb =>
    simp only [evalK, evalI]; exact ⟨by rw [sub_toI iha.2 ihb.2, iha.1, ihb.1],
      sub_wf iha.2 ihb.2⟩
  | mul a b iha ihb =>
    simp only [evalK, evalI]; exact ⟨by rw [mul_toI iha.2 ihb.2, iha.1, ihb.1],
      mul_wf iha.2 ihb.2⟩
  | div a b iha ihb =>
    simp only [evalK, evalI]; exact ⟨by rw [mul_toI iha.2 (invTotal_wf ihb.2), invTotal_toI ihb.2, iha.1, ihb.1],
      mul_wf iha.2 (invTotal_wf ihb.2)⟩
  | neg a iha =>
    simp only [evalK, evalI]; exact ⟨by rw [neg_toI iha.2, iha.1], neg_wf iha.2⟩
  | inv a iha =>
    simp only [evalK, evalI]; exact ⟨by rw [invTotal_toI iha.2, iha.1], invTotal_wf iha.2⟩
  | sqrt a iha =>
    simp only [evalK, evalI]; exact ⟨by rw [(sqrtK_toI iha.2).1, iha.1], (sqrtK_toI iha.2).2⟩
  | abs a iha =>
    simp only [evalK, evalI]; exact ⟨by rw [abs_toI iha.2, iha.1], abs_wf iha.2⟩
  | pow a n iha =>
    simp only [evalK, evalI]; exact ⟨by rw [(pown_toI iha.2 n).1, iha.1], (pown_toI iha.2 n).2⟩
  | exp a iha =>
    simp only [evalK, evalI]; exact ⟨by rw [(exp_toI iha.2).1, iha.1], (exp_toI iha.2).2⟩
  | log a iha =>
    simp only [evalK, evalI]; exact ⟨by rw [(logK_toI iha.2).1, iha.1], (logK_toI iha.2).2⟩
  | sin a iha =>
    simp only [evalK, evalI]; exact ⟨by rw [(sin_toI iha.2).1, iha.1], (sin_toI iha.2).2⟩
  | cos a iha =>
    simp only [evalK, evalI]; exact ⟨by rw [(cos_toI iha.2).1, iha.1], (cos_toI iha.2).2⟩
  | pi => simp only [evalK, evalI]; exact pi_toI
  | atan a iha =>
    simp only [evalK, evalI]; exact ⟨by rw [(atan_toI iha.2).1, iha.1], (atan_toI iha.2).2⟩
  | atan2 a b iha ihb =>
    simp only [evalK, evalI]; exact ⟨by rw [(atan2K_toI iha.2 ihb.2).1, iha.1, ihb.1],
      (atan2K_toI iha.2 ihb.2).2⟩
  | sinh a iha =>
    simp only [evalK, evalI]; exact ⟨by rw [(sinh_toI iha.2).1, iha.1], (sinh_toI iha.2).2⟩
  | cosh a iha =>
    simp only [evalK, evalI]; exact ⟨by rw [(cosh_toI iha.2).1, iha.1], (cosh_toI iha.2).2⟩
  | tanh a iha =>
    simp only [evalK, evalI]; exact ⟨by rw [(tanh_toI iha.2).1, iha.1], (tanh_toI iha.2).2⟩
  | log2 a iha =>
    simp only [evalK, evalI]; exact ⟨by rw [(logBK_toI false iha.2).1, iha.1],
      (logBK_toI false iha.2).2⟩
  | log10 a iha =>
    simp only [evalK, evalI]; exact ⟨by rw [(logBK_toI true iha.2).1, iha.1],
      (logBK_toI true iha.2).2⟩
  | tan a iha =>
    simp only [evalK, evalI]; exact ⟨by rw [(tan_toI iha.2).1, iha.1], (tan_toI iha.2).2⟩
  | asin a iha =>
    simp only [evalK, evalI]; exact ⟨by rw [(asin_toI iha.2).1, iha.1], (asin_toI iha.2).2⟩
  | acos a iha =>
    simp only [evalK, evalI]; exact ⟨by rw [(acos_toI iha.2).1, iha.1], (acos_toI iha.2).2⟩
  | matan a iha =>
    simp only [evalK, evalI]; exact ⟨by rw [(matanKs_toI iha.2).1, iha.1], (matanKs_toI iha.2).2⟩
  | ext k _ a _ iha =>
    simp only [evalK, evalI]; exact ⟨by rw [(extK_toI k iha.2).1, iha.1], (extK_toI k iha.2).2⟩
  | extN k _ args _ hargs =>
    have hwf : ∀ Y ∈ args.map (evalK env), WF Y := by
      intro Y hY
      rcases List.mem_map.1 hY with ⟨a, ha, rfl⟩
      exact (hargs a ha).2
    have hmap : (args.map (evalK env)).map toI = args.map (evalI (env.map toI)) := by
      rw [List.map_map]
      exact List.map_congr_left fun a ha => (hargs a ha).1
    have hE := extNK_toI k hwf
    simp only [evalK, evalI, evalKList_eq_map, evalIList_eq_map]; exact ⟨by rw [hE.1, hmap], hE.2⟩

end

theorem boxes_wf (bs : List (Rat × Rat)) : ∀ X ∈ boxes bs, WF X := by
  induction bs with
  | nil => simp [boxes]
  | cons b t ih =>
    intro X hX
    simp only [boxes, List.mem_cons] at hX
    rcases hX with rfl | hX
    · exact (ofRatInterval_toI _ _).2
    · exact ih X hX

theorem set_wf {env : List KI} (h : ∀ X ∈ env, WF X) (i : Nat) {Y : KI} (hY : WF Y) :
    ∀ X ∈ env.set i Y, WF X := by
  intro X hX
  rcases List.mem_or_eq_of_mem_set hX with h1 | h1
  · exact h X h1
  · rw [h1]; exact hY

end Interval64.KF
