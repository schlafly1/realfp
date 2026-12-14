import RealFPGridXSound.ArgMod2
import RealFPGrid.DisjSound
import RealFPMathlib.LinEig
import RealFPGridX.Tab

/-! # Soundness of the pair tables and the tab-leaf scan (DRAFT, N=6 minimal build)

* `rowsOK_of_check`: an accepted `checkTabRows` (`native_decide` per module) gives `RowsOK`:
  every non-vacuous cell's job box satisfies `AnyHolds qs` (`checkV_sound` on the cell box).
  `rowsOK_trans` joins row ranges; `TabCert` = `RowsOK` over all rows.
* `hdr_bounds`: `TabAxis.ok` gives `hlo ≤ p/n ≤ hhi` (reals), `mem_cellI`: the real cell
  `[i·p/n, (i+1)·p/n]` lies in the job box `cellI`.
* `idxRange_sound`: `kmin ≤ ⌊u/h⌋ ≤ kmax` for `u ∈ U`; `axis_sound`: some cell of the axis's
  scan contains a representative `ang + K·p` of the axis value (`argMod2_mem`, wrap mod `n`).
* `tabLeafCore_sound`: the tab-leaf statement `TabHolds` (docs/N6-draft.md §3.4). -/

open Interval64 Interval64.Spec Interval64.KF RealFP.Grid Complex

namespace RealFP.Grid

set_option linter.concreteInstances false

/-! ### Small facts about doubles -/

theorem le_of_mem_lo_rat {I : Interval64} {x : ℝ} {q : ℚ} (hx : x ∈ I)
    (hq : bitsToRat? I.lo.toBits = some q) : (q : ℝ) ≤ x := by
  have h := (mem_toSet_iff_toE.1 hx).1.2
  rw [toE_of_bitsToRat? hq] at h; exact_mod_cast h

theorem ge_of_mem_hi_rat {I : Interval64} {x : ℝ} {q : ℚ} (hx : x ∈ I)
    (hq : bitsToRat? I.hi.toBits = some q) : x ≤ (q : ℝ) := by
  have h := (mem_toSet_iff_toE.1 hx).2.2
  rw [toE_of_bitsToRat? hq] at h; exact_mod_cast h

theorem mem_ptI {x : Float} {q : ℚ} (hq : bitsToRat? x.toBits = some q) : (q : ℝ) ∈ ptI x := by
  have hn := isNaN_false_of_bitsToRat? hq
  exact mem_toSet_of_toE hn hn (le_of_eq (toE_of_bitsToRat? hq)) (le_of_eq (toE_of_bitsToRat? hq).symm)

theorem finF_some {x : Float} (h : finF x = true) : ∃ q, bitsToRat? x.toBits = some q := by
  unfold finF at h; exact Option.isSome_iff_exists.1 h

/-- The real period `p = π·num/den`. -/
noncomputable def per (num den : Nat) : ℝ := Real.pi * num / den

theorem per_mem (num den : Nat) (hd : 0 < den) : per num den ∈ periodI num den := by
  unfold per periodI
  have h1 := RealFP.mem_toSet_mul RealFP.InvTrig.pi_mem_toSet (RealFP.mem_toSet_ofRat (num : ℚ))
  have h2 := RealFP.mem_toSet_div h1 (RealFP.mem_toSet_ofRat (den : ℚ))
    (by exact_mod_cast hd.ne')
  push_cast at h2; exact h2

/-! ### Header -/

/-- From `TabAxis.ok`: the rational values `ql, qh` of `hlo, hhi` satisfy
`0 < ql ≤ p/n ≤ qh`. -/
theorem hdr_bounds {num den : Nat} {ax : TabAxis} (hd : 0 < den) (h : ax.ok num den = true) :
    ∃ ql qh : ℚ, bitsToRat? (fb ax.hlo).toBits = some ql ∧ bitsToRat? (fb ax.hhi).toBits = some qh ∧
      0 < ax.n ∧ ax.hlo < 2 ^ 64 ∧ ax.hhi < 2 ^ 64 ∧ (0 : ℝ) < ql ∧
      (ql : ℝ) ≤ per num den / ax.n ∧ per num den / ax.n ≤ (qh : ℝ) := by
  simp only [TabAxis.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hn, hlo64⟩, hhi64⟩, hpos⟩, hfl⟩, hfh⟩, hle1⟩, hle2⟩ := h
  obtain ⟨ql, hql⟩ := finF_some hfl
  obtain ⟨qh, hqh⟩ := finF_some hfh
  have hP := per_mem num den hd
  have hnR : (0 : ℝ) < ax.n := by exact_mod_cast hn
  -- n · ql ≤ p
  have m1 := RealFP.mem_toSet_mul (RealFP.mem_toSet_ofRat (ax.n : ℚ)) (mem_ptI hql)
  have e1 := (mem_toSet_iff_toE.1 m1).2
  have e2 := (mem_toSet_iff_toE.1 hP).1
  have c1 := (float_le_iff_toE e1.1 e2.1).1 hle1
  have k1 : ((((ax.n : ℚ) : ℝ) * (ql : ℝ) : ℝ) : EReal) ≤ (per num den : EReal) :=
    le_trans e1.2 (le_trans c1 e2.2)
  have k1' : (ax.n : ℝ) * ql ≤ per num den := by exact_mod_cast k1
  -- p ≤ n · qh
  have m2 := RealFP.mem_toSet_mul (RealFP.mem_toSet_ofRat (ax.n : ℚ)) (mem_ptI hqh)
  have f1 := (mem_toSet_iff_toE.1 m2).1
  have f2 := (mem_toSet_iff_toE.1 hP).2
  have c2 := (float_le_iff_toE f2.1 f1.1).1 hle2
  have k2 : (per num den : EReal) ≤ ((((ax.n : ℚ) : ℝ) * (qh : ℝ) : ℝ) : EReal) :=
    le_trans f2.2 (le_trans c2 f1.2)
  have k2' : per num den ≤ (ax.n : ℝ) * qh := by exact_mod_cast k2
  have hq0 : (0 : ℝ) < ql := by
    have := (zero_lt_iff_toE (isNaN_false_of_bitsToRat? hql)).1 hpos
    rw [toE_of_bitsToRat? hql] at this; exact_mod_cast this
  refine ⟨ql, qh, hql, hqh, hn, hlo64, hhi64, hq0, ?_, ?_⟩
  · rw [le_div_iff₀ hnR]; linarith
  · rw [div_le_iff₀ hnR]; linarith

/-! ### Cells -/

theorem wf_pt {b : Nat} (h : b < 2 ^ 64) : WF ⟨b, b⟩ := ⟨h, h⟩

theorem toI_cellI_lo (ax : TabAxis) (i : Nat) (h : ax.hlo < 2 ^ 64) :
    (toI (cellI ax i)).lo = (ofRat ((i : ℕ) : ℚ) * ptI (fb ax.hlo)).lo := by
  have := mul_toI (ofRat_toI ((i : ℕ) : ℚ)).2 (wf_pt h)
  rw [(ofRat_toI _).1] at this
  show toF _ = _
  exact congrArg Interval64.lo this

theorem toI_cellI_hi (ax : TabAxis) (i : Nat) (h : ax.hhi < 2 ^ 64) :
    (toI (cellI ax i)).hi = (ofRat ((i + 1 : ℕ) : ℚ) * ptI (fb ax.hhi)).hi := by
  have := mul_toI (ofRat_toI ((i + 1 : ℕ) : ℚ)).2 (wf_pt h)
  rw [(ofRat_toI _).1] at this
  show toF _ = _
  exact congrArg Interval64.hi this

theorem wf_cellI (ax : TabAxis) (i : Nat) (h1 : ax.hlo < 2 ^ 64) (h2 : ax.hhi < 2 ^ 64) :
    WF (cellI ax i) :=
  ⟨(mul_wf (ofRat_toI _).2 (wf_pt h1)).1, (mul_wf (ofRat_toI _).2 (wf_pt h2)).2⟩

/-- The real cell `[i·h, (i+1)·h]` (`ql ≤ h ≤ qh`) lies in the job box. -/
theorem mem_cellI {ax : TabAxis} {ql qh : ℚ} {h a : ℝ} {i : Nat} (h1 : ax.hlo < 2 ^ 64)
    (h2 : ax.hhi < 2 ^ 64) (hql : bitsToRat? (fb ax.hlo).toBits = some ql)
    (hqh : bitsToRat? (fb ax.hhi).toBits = some qh) (_hq0 : (0 : ℝ) < ql) (hl : (ql : ℝ) ≤ h)
    (hh : h ≤ qh) (ha1 : (i : ℝ) * h ≤ a) (ha2 : a ≤ ((i : ℝ) + 1) * h) : a ∈ toI (cellI ax i) := by
  have m1 := RealFP.mem_toSet_mul (RealFP.mem_toSet_ofRat ((i : ℕ) : ℚ)) (mem_ptI hql)
  have m2 := RealFP.mem_toSet_mul (RealFP.mem_toSet_ofRat ((i + 1 : ℕ) : ℚ)) (mem_ptI hqh)
  have e1 := (mem_toSet_iff_toE.1 m1).1
  have e2 := (mem_toSet_iff_toE.1 m2).2
  rw [← toI_cellI_lo ax i h1] at e1
  rw [← toI_cellI_hi ax i h2] at e2
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  refine mem_toSet_of_toE e1.1 e2.1 (le_trans e1.2 ?_) (le_trans ?_ e2.2)
  · have : ((i : ℚ) : ℝ) * (ql : ℝ) ≤ a := by
      push_cast; nlinarith
    exact_mod_cast this
  · have : a ≤ (((i + 1 : ℕ) : ℚ) : ℝ) * (qh : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast this

/-! ### Rows of jobs -/

/-- Cell `(i, j)`'s job box satisfies the witness disjunction. -/
def CellOK (qs : List GAtom) (Th : TabHdr) (L : String) (i j : Nat) : Prop :=
  ∀ a b z : ℝ, a ∈ toI (cellI Th.ax0 i) → b ∈ toI (cellI Th.ax1 j) →
    z ∈ (⟨fb Th.zlo, tabEntry Th L i j⟩ : Interval64) → AnyHolds qs [a, b, z]

/-- Every non-vacuous cell of rows `i0 ≤ i < i1` is certified. -/
def RowsOK (qs : List GAtom) (Th : TabHdr) (L : String) (i0 i1 : Nat) : Prop :=
  ∀ i, i0 ≤ i → i < i1 → ∀ j < Th.ax1.n, fb Th.zlo < tabEntry Th L i j → CellOK qs Th L i j

/-- The whole table is certified. -/
def TabCert (qs : List GAtom) (Th : TabHdr) (L : String) : Prop := RowsOK qs Th L 0 Th.ax0.n

theorem rowsOK_refl (qs : List GAtom) (Th : TabHdr) (L : String) (i : Nat) : RowsOK qs Th L i i :=
  fun _ h1 h2 => absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)

theorem rowsOK_trans {qs : List GAtom} {Th : TabHdr} {L : String} {i0 i1 i2 : Nat}
    (h1 : RowsOK qs Th L i0 i1) (h2 : RowsOK qs Th L i1 i2) : RowsOK qs Th L i0 i2 := by
  intro i a b
  by_cases hi : i < i1
  · exact h1 i a hi
  · exact h2 i (Nat.le_of_not_lt hi) b

theorem cellOK_of_job {qs : List GAtom} {Th : TabHdr} {L : String} {i j : Nat} {hx : String}
    (hok : Th.ok = true) (h : checkGridV qs 3 0 hx none ((cellBox Th L i j).map toIC) 1 = true) :
    CellOK qs Th L i j := by
  intro a b z ha hb hz
  simp only [TabHdr.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, h0⟩, h1⟩, hz64⟩, _⟩ := hok
  simp only [TabAxis.ok, Bool.and_eq_true, decide_eq_true_eq] at h0 h1
  have hw : ∀ X ∈ cellBox Th L i j, WF X := by
    intro X hX
    simp only [cellBox, List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl
    · exact wf_cellI _ _ h0.1.1.1.1.1.1.2 h0.1.1.1.1.1.2
    · exact wf_cellI _ _ h1.1.1.1.1.1.1.2 h1.1.1.1.1.1.2
    · exact ⟨hz64, Nat.mod_lt _ (by decide)⟩
  rw [checkGridV_eq (sr := 1)] at h
  have hxs : List.Forall₂ (fun x X => x ∈ (toI X).toSet) [a, b, z] (cellBox Th L i j) :=
    List.Forall₂.cons ha (List.Forall₂.cons hb (List.Forall₂.cons hz List.Forall₂.nil))
  obtain ⟨k, at_, hk, -, hh⟩ := checkV_sound qs _ none _ [a, b, z] hw hxs h
  exact anyHolds_of_mem hk hh

theorem rowAux_sound {qs : List GAtom} (T : TapesFor qs 3) {Th : TabHdr} {L : String} {i : Nat}
    (hok : Th.ok = true) : ∀ (jobs : List String) (j0 : Nat), checkTabRowAux T Th L i j0 jobs = true →
      ∀ j, j0 ≤ j → j < Th.ax1.n → fb Th.zlo < tabEntry Th L i j → CellOK qs Th L i j := by
  intro jobs
  induction jobs with
  | nil =>
    intro j0 h j hj hjn _
    simp only [checkTabRowAux, beq_iff_eq] at h
    omega
  | cons hx t ih =>
    intro j0 h j hj hjn hz
    simp only [checkTabRowAux, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · simp only [hz, ↓reduceIte] at h
      exact cellOK_of_job hok h.1
    · exact ih (j0 + 1) h.2 j hlt hjn hz

/-- **Rows of jobs**: an accepted `checkTabRows` certifies rows `i0 .. i0 + |rows|`. -/
theorem rowsOK_of_check {qs : List GAtom} (T : TapesFor qs 3) {Th : TabHdr} {L : String}
    (hok : Th.ok = true) : ∀ (rows : List String) (i0 : Nat), checkTabRows T Th L i0 rows = true →
      RowsOK qs Th L i0 (i0 + rows.length) := by
  intro rows
  induction rows with
  | nil => intro i0 _; simpa using rowsOK_refl qs Th L i0
  | cons r t ih =>
    intro i0 h
    simp only [checkTabRows, Bool.and_eq_true] at h
    have h2 := ih (i0 + 1) h.2
    intro i hi1 hi2
    rcases Nat.eq_or_lt_of_le hi1 with rfl | hlt
    · intro j hj hz
      exact rowAux_sound T hok _ 0 h.1 j (Nat.zero_le _) hj hz
    · exact h2 i hlt (by simp only [List.length_cons] at hi2; omega)

/-! ### Index ranges -/

theorem rat_floor_eq (q : ℚ) : (q.floor : ℤ) = ⌊(q : ℝ)⌋ := by rw [Rat.floor_cast]; rfl

theorem idxLo_sound {ulo hlo hhi : Float} {ql qh : ℚ} {a : ℤ} {u h : ℝ}
    (hql : bitsToRat? hlo.toBits = some ql) (hqh : bitsToRat? hhi.toBits = some qh)
    (hq0 : (0 : ℝ) < ql) (hl : (ql : ℝ) ≤ h) (hh : h ≤ qh) (hI : idxLo ulo hlo hhi = some a)
    (hu : ∀ ul : ℚ, bitsToRat? ulo.toBits = some ul → (ul : ℝ) ≤ u) : a ≤ ⌊u / h⌋ := by
  unfold idxLo at hI
  cases hul : bitsToRat? ulo.toBits with
  | none => simp [hul] at hI
  | some ul =>
    simp only [hul] at hI
    have hh0 : (0 : ℝ) < h := lt_of_lt_of_le hq0 hl
    have hd : bitsToRat? (if 0 ≤ ul then hhi else hlo).toBits = some (if 0 ≤ ul then qh else ql) := by
      split <;> assumption
    have hdpos : (0 : ℝ) < ((if 0 ≤ ul then qh else ql : ℚ) : ℝ) := by
      split
      · exact lt_of_lt_of_le hh0 hh
      · exact hq0
    cases hq : bitsToRat? (ptI ulo / ptI (if 0 ≤ ul then hhi else hlo)).lo.toBits with
    | none => simp [hq] at hI
    | some q =>
      simp only [hq] at hI
      split_ifs at hI with hb
      simp only [Option.some.injEq] at hI
      subst hI
      have m := RealFP.mem_toSet_div (mem_ptI hul) (mem_ptI hd) hdpos.ne'
      have hq1 : (q : ℝ) ≤ (ul : ℝ) / ((if 0 ≤ ul then qh else ql : ℚ) : ℝ) := le_of_mem_lo_rat m hq
      have hu1 := hu ul hul
      have hq2 : (ul : ℝ) / ((if 0 ≤ ul then qh else ql : ℚ) : ℝ) ≤ u / h := by
        rw [div_le_div_iff₀ hdpos hh0]
        split
        · next hpos =>
          have : (0 : ℝ) ≤ ul := by exact_mod_cast hpos
          nlinarith
        · next hneg =>
          have : (ul : ℝ) < 0 := by exact_mod_cast not_le.1 hneg
          nlinarith
      rw [rat_floor_eq]
      exact Int.floor_mono (le_trans hq1 hq2)

theorem idxHi_sound {uhi hlo hhi : Float} {ql qh : ℚ} {b : ℤ} {u h : ℝ}
    (hql : bitsToRat? hlo.toBits = some ql) (hqh : bitsToRat? hhi.toBits = some qh)
    (hq0 : (0 : ℝ) < ql) (hl : (ql : ℝ) ≤ h) (hh : h ≤ qh) (hI : idxHi uhi hlo hhi = some b)
    (hu : ∀ uh : ℚ, bitsToRat? uhi.toBits = some uh → u ≤ (uh : ℝ)) : ⌊u / h⌋ ≤ b := by
  unfold idxHi at hI
  cases hul : bitsToRat? uhi.toBits with
  | none => simp [hul] at hI
  | some uh =>
    simp only [hul] at hI
    have hh0 : (0 : ℝ) < h := lt_of_lt_of_le hq0 hl
    have hd : bitsToRat? (if 0 ≤ uh then hlo else hhi).toBits = some (if 0 ≤ uh then ql else qh) := by
      split <;> assumption
    have hdpos : (0 : ℝ) < ((if 0 ≤ uh then ql else qh : ℚ) : ℝ) := by
      split
      · exact hq0
      · exact lt_of_lt_of_le hh0 hh
    cases hq : bitsToRat? (ptI uhi / ptI (if 0 ≤ uh then hlo else hhi)).hi.toBits with
    | none => simp [hq] at hI
    | some q =>
      simp only [hq] at hI
      split_ifs at hI with hb
      simp only [Option.some.injEq] at hI
      subst hI
      have m := RealFP.mem_toSet_div (mem_ptI hul) (mem_ptI hd) hdpos.ne'
      have hq1 : (uh : ℝ) / ((if 0 ≤ uh then ql else qh : ℚ) : ℝ) ≤ (q : ℝ) := ge_of_mem_hi_rat m hq
      have hu1 := hu uh hul
      have hq2 : u / h ≤ (uh : ℝ) / ((if 0 ≤ uh then ql else qh : ℚ) : ℝ) := by
        rw [div_le_div_iff₀ hh0 hdpos]
        split
        · next hpos =>
          have : (0 : ℝ) ≤ uh := by exact_mod_cast hpos
          nlinarith
        · next hneg =>
          have : (uh : ℝ) < 0 := by exact_mod_cast not_le.1 hneg
          nlinarith
      rw [rat_floor_eq]
      exact Int.floor_mono (le_trans hq2 hq1)

/-- **Index range**: `kmin ≤ ⌊u/h⌋ ≤ kmax`. -/
theorem idxRange_sound {ax : TabAxis} {U : Interval64} {ql qh : ℚ} {a b : ℤ} {u h : ℝ}
    (hql : bitsToRat? (fb ax.hlo).toBits = some ql) (hqh : bitsToRat? (fb ax.hhi).toBits = some qh)
    (hq0 : (0 : ℝ) < ql) (hl : (ql : ℝ) ≤ h) (hh : h ≤ qh) (hu : u ∈ U)
    (hI : idxRange ax U = some (a, b)) : a ≤ ⌊u / h⌋ ∧ ⌊u / h⌋ ≤ b := by
  unfold idxRange at hI
  cases h1 : idxLo U.lo (fb ax.hlo) (fb ax.hhi) with
  | none => simp [h1] at hI
  | some a' =>
    cases h2 : idxHi U.hi (fb ax.hlo) (fb ax.hhi) with
    | none => simp [h1, h2] at hI
    | some b' =>
      simp only [h1, h2] at hI
      split_ifs at hI
      simp only [Option.some.injEq, Prod.mk.injEq] at hI
      obtain ⟨rfl, rfl⟩ := hI
      exact ⟨idxLo_sound hql hqh hq0 hl hh h1 (fun _ e => le_of_mem_lo_rat hu e),
        idxHi_sound hql hqh hq0 hl hh h2 (fun _ e => ge_of_mem_hi_rat hu e)⟩

/-! ### Axes -/

theorem axisCells_lt {n i : Nat} {r : Option (Int × Int)} (hn : 0 < n) (h : i ∈ axisCells n r) :
    i < n := by
  cases r with
  | none => simpa [axisCells] using h
  | some p =>
    obtain ⟨a, b⟩ := p
    simp only [axisCells, List.mem_map, List.mem_range] at h
    obtain ⟨t, -, rfl⟩ := h
    have h1 := Int.emod_nonneg (a + (t : Int)) (b := (n : Int)) (by omega)
    have h2 := Int.emod_lt_of_pos (a + (t : Int)) (b := (n : Int)) (by omega)
    omega

/-- Choosing the cell of `u`: with `k = ⌊u/h⌋` in the range (or a whole axis), cell `k mod n` of
the scan contains `u − (k div n)·p`, `p = n·h`. -/
theorem cell_pick {ax : TabAxis} {ql qh : ℚ} {h u : ℝ} {r : Option (Int × Int)}
    (h1 : ax.hlo < 2 ^ 64) (h2 : ax.hhi < 2 ^ 64) (hn : 0 < ax.n)
    (hql : bitsToRat? (fb ax.hlo).toBits = some ql) (hqh : bitsToRat? (fb ax.hhi).toBits = some qh)
    (hq0 : (0 : ℝ) < ql) (hl : (ql : ℝ) ≤ h) (hh : h ≤ qh)
    (hr : ∀ a b, r = some (a, b) → a ≤ ⌊u / h⌋ ∧ ⌊u / h⌋ ≤ b) :
    ∃ i ∈ axisCells ax.n r, ∃ K : ℤ, u + K * (ax.n * h) ∈ toI (cellI ax i) := by
  have hh0 : (0 : ℝ) < h := lt_of_lt_of_le hq0 hl
  set k := ⌊u / h⌋ with hk
  have hk1 : (k : ℝ) * h ≤ u := by
    have := Int.floor_le (u / h); rw [le_div_iff₀ hh0] at this; exact this
  have hk2 : u < ((k : ℝ) + 1) * h := by
    have := Int.lt_floor_add_one (u / h); rw [div_lt_iff₀ hh0] at this; exact this
  have hnz : (ax.n : Int) ≠ 0 := by omega
  have e0 := Int.emod_nonneg k hnz
  have e1 := Int.emod_lt_of_pos k (b := (ax.n : Int)) (by omega)
  have e2 := Int.emod_add_ediv_mul k (ax.n : Int)
  refine ⟨(k % ax.n).toNat, ?_, -(k / ax.n), ?_⟩
  · cases r with
    | none => simp only [axisCells, List.mem_range]; omega
    | some p =>
      obtain ⟨a, b⟩ := p
      obtain ⟨ha, hb⟩ := hr a b rfl
      simp only [axisCells, List.mem_map, List.mem_range]
      exact ⟨(k - a).toNat, by omega, by rw [show a + ((k - a).toNat : Int) = k by omega]⟩
  · have hi : (((k % ax.n).toNat : ℕ) : ℝ) = ((k % (ax.n : Int) : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg e0]
    have e3 : ((k % (ax.n : Int) : ℤ) : ℝ) + ((k / (ax.n : Int) : ℤ) : ℝ) * (ax.n : ℝ) = (k : ℝ) := by
      exact_mod_cast e2
    apply mem_cellI h1 h2 hql hqh hq0 hl hh
    · rw [hi]; push_cast; nlinarith
    · rw [hi]; push_cast; nlinarith

/-- The real value of an axis: `s − arg (x + y i)` (`arg`) or `s` (`plain`). -/
noncomputable def angOf (g : Bool) (s y x : ℝ) : ℝ :=
  if g then s - Complex.arg ((x : ℂ) + (y : ℂ) * I) else s

theorem two_pi_eq {num den : Nat} (_hnum : 0 < num) (hd : 0 < den) (hdiv : (2 * den) % num = 0) :
    2 * Real.pi = ((2 * den / num : ℕ) : ℝ) * per num den := by
  have hm : (2 * den / num) * num = 2 * den := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdiv)
  have hm' : ((2 * den / num : ℕ) : ℝ) * num = 2 * den := by exact_mod_cast hm
  unfold per
  have hd' : (den : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [show ((2 * den / num : ℕ) : ℝ) * (Real.pi * num / den) =
    Real.pi * (((2 * den / num : ℕ) : ℝ) * num) / den by ring, hm']
  field_simp

/-- **Axis**: some cell of the axis's scan contains a representative `ang + K·p`. -/
theorem axis_sound {num den : Nat} {ax : TabAxis} (hd : 0 < den) (hnum : 0 < num)
    (hdiv : (2 * den) % num = 0) (hax : ax.ok num den = true) {S Y X : Interval64} {s y x : ℝ}
    (hs : s ∈ S) (hy : y ∈ Y) (hx : x ∈ X) (g : Bool) :
    ∃ i ∈ axisCells ax.n (axisU ax S Y X g), ∃ a : ℝ,
      (∃ K : ℤ, a = angOf g s y x + K * per num den) ∧ a ∈ toI (cellI ax i) := by
  obtain ⟨ql, qh, hql, hqh, hn, h1, h2, hq0, hl, hh⟩ := hdr_bounds hd hax
  have hnR : (ax.n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hp : (ax.n : ℝ) * (per num den / ax.n) = per num den := by field_simp
  have pick := fun (u : ℝ) (r : Option (Int × Int))
      (hr : ∀ a b, r = some (a, b) → a ≤ ⌊u / (per num den / ax.n)⌋ ∧ ⌊u / (per num den / ax.n)⌋ ≤ b) =>
    cell_pick (u := u) h1 h2 hn hql hqh hq0 hl hh hr
  cases g with
  | false =>
    obtain ⟨i, hi, K, hK⟩ := pick s _ (fun a b e => idxRange_sound hql hqh hq0 hl hh hs e)
    exact ⟨i, hi, _, ⟨K, by rw [hp]; simp [angOf]⟩, hK⟩
  | true =>
    simp only [axisU, ite_true]
    cases hA : argMod2 Y X with
    | none =>
      obtain ⟨i, hi, K, hK⟩ := pick (angOf true s y x) none (fun _ _ e => by simp at e)
      exact ⟨i, hi, _, ⟨K, by rw [hp]⟩, hK⟩
    | some A =>
      obtain ⟨kk, hkk⟩ := argMod2_mem hA hx hy
      have hu := RealFP.sub_mem_toSet hs hkk
      obtain ⟨i, hi, K, hK⟩ := pick _ _ (fun a b e => idxRange_sound hql hqh hq0 hl hh hu e)
      refine ⟨i, hi, _, ⟨K - kk * ((2 * den / num : ℕ) : ℤ), ?_⟩, hK⟩
      rw [hp]; unfold angOf; simp only [ite_true]
      have := two_pi_eq hnum hd hdiv
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      linear_combination (-(kk : ℝ)) * this

/-! ### The tab leaf -/

/-- `zlo` as a real. -/
noncomputable def zloR (Th : TabHdr) : ℝ := (fb Th.zlo).toReal

/-- The tab-leaf statement (docs/N6-draft.md §3.4, DRAFT 2): `w ≤ zlo` (caps), or representatives
`a, b` of the two axis values mod `p` with `AnyHolds qs [a, b, w]`. -/
def TabHolds (qs : List GAtom) (Th : TabHdr) (g0 g1 : Bool) (w s0 y0 x0 s1 y1 x1 : ℝ) : Prop :=
  w ≤ zloR Th ∨ ∃ a b : ℝ, (∃ K : ℤ, a = angOf g0 s0 y0 x0 + K * per Th.num Th.den) ∧
    (∃ K : ℤ, b = angOf g1 s1 y1 x1 + K * per Th.num Th.den) ∧ AnyHolds qs [a, b, w]

/-- **Tab leaf**: an accepted scan, a valid header and a certified table give `TabHolds` at every
point whose values lie in the enclosures. -/
theorem tabLeafCore_sound {qs : List GAtom} {Th : TabHdr} {L : String}
    {W S0 Y0 X0 S1 Y1 X1 : Interval64} {g0 g1 : Bool} {w s0 y0 x0 s1 y1 x1 : ℝ}
    (hok : Th.ok = true) (hc : TabCert qs Th L)
    (h : tabLeafCore Th L W S0 Y0 X0 S1 Y1 X1 g0 g1 = true)
    (hw : w ∈ W) (hs0 : s0 ∈ S0) (hy0 : y0 ∈ Y0) (hx0 : x0 ∈ X0)
    (hs1 : s1 ∈ S1) (hy1 : y1 ∈ Y1) (hx1 : x1 ∈ X1) :
    TabHolds qs Th g0 g1 w s0 y0 x0 s1 y1 x1 := by
  have hok' := hok
  simp only [TabHdr.ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok'
  obtain ⟨⟨⟨⟨⟨⟨hnum, hden⟩, hdiv⟩, h0⟩, h1⟩, _⟩, hzf⟩ := hok'
  obtain ⟨zq, hzq⟩ := finF_some hzf
  have hzR : zloR Th = zq := by simp [zloR, Float.toReal, hzq]
  have hzE : (fb Th.zlo).toE = ((zq : ℝ) : EReal) := toE_of_bitsToRat? hzq
  have hzN := isNaN_false_of_bitsToRat? hzq
  by_cases hwz : w ≤ zloR Th
  · exact Or.inl hwz
  right
  rw [hzR] at hwz
  have hwz' : (zq : ℝ) < w := not_le.1 hwz
  obtain ⟨i, hi, a, ha, hai⟩ := axis_sound hden hnum hdiv h0 hs0 hy0 hx0 g0
  obtain ⟨j, hj, b, hb, hbj⟩ := axis_sound hden hnum hdiv h1 hs1 hy1 hx1 g1
  unfold tabLeafCore tabScan at h
  have hcell := List.all_eq_true.1 (List.all_eq_true.1 h i hi) j hj
  simp only [tabCellOK, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq] at hcell
  obtain ⟨hLn, hcase⟩ := hcell
  have hW := (mem_toSet_iff_toE.1 hw).2
  rcases hcase with hle | ⟨hlt, hle⟩
  · exfalso
    have := (float_le_iff_toE hW.1 hzN).1 hle
    rw [hzE] at this
    have : (w : EReal) ≤ ((zq : ℝ) : EReal) := le_trans hW.2 this
    exact absurd (EReal.coe_le_coe_iff.1 this) (not_le.2 hwz')
  · have hn0 := (hdr_bounds hden h0).choose_spec.choose_spec.2.2.1
    have hn1 := (hdr_bounds hden h1).choose_spec.choose_spec.2.2.1
    have hcert := hc i (Nat.zero_le _) (axisCells_lt hn0 hi) j (axisCells_lt hn1 hj) hlt
    refine ⟨a, b, ha, hb, hcert a b w hai hbj ?_⟩
    refine mem_toSet_of_toE hzN hLn ?_ (le_trans hW.2 ((float_le_iff_toE hW.1 hLn).1 hle))
    rw [hzE]; exact_mod_cast hwz'.le

end RealFP.Grid
