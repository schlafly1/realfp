import RealFPGridXSound.Tab
import RealFPGridX.Refine

/-! # Soundness of the fine leaf (docs/grid-refinement.md)

* `tabLeafCoreF_sound`: the tab-leaf scan for any entry function `E` gives `TabHolds`, given
  `RealCert qs Th E`: every non-vacuous cell's **real** cell `[i·h0, (i+1)·h0] × [j·h1, (j+1)·h1]`
  (`h_e = p / n_e`, `p = π·num/den`) times `[zlo, E i j]` satisfies `AnyHolds qs`.
* `realCert_of_tabCert`: a certified table (`TabCert`) gives `RealCert` for its entries.
* `RefCert qs Th Rf`: the fine header is valid, the fine axes are `sub` times the coarse ones, and
  every refined fine cell is certified on its fine job box (`refRecsOK_of_check` from `checkRefRecs`).
* `realCert_fine`: `TabCert` and `RefCert` give `RealCert` for `fineBits` on the fine grid: a
  refined cell by its own certificate, an inherited cell `(I, J)` because its real cell lies in the
  real coarse cell `(I div sub, J div sub)` (`h_fine · sub = h_coarse`).
* `fineLeaf_sound`: the fine leaf gives the same statement as a tab leaf (`TabHolds` for the table's
  header, which only depends on `zlo, num, den`). -/

open Interval64 Interval64.Spec Interval64.KF RealFP.Grid Complex

namespace RealFP.Grid

set_option linter.concreteInstances false

/-! ### The binary search -/

theorem findAux_spec (Rf : XRef) (ci cj : Nat) :
    ∀ f lo hi k, Rf.findAux ci cj f lo hi = some k → Rf.recI k = ci ∧ Rf.recJ k = cj ∧ k < hi := by
  intro f
  induction f with
  | zero => intro lo hi k h; simp [XRef.findAux] at h
  | succ f ih =>
    intro lo hi k h
    simp only [XRef.findAux] at h
    split_ifs at h with h1 h2 h3
    · simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, beq_iff_eq] at h2
      exact ⟨h2.1, h2.2, by omega⟩
    · obtain ⟨a, b, c⟩ := ih _ _ k h
      exact ⟨a, b, c⟩
    · obtain ⟨a, b, c⟩ := ih _ _ k h
      exact ⟨a, b, by omega⟩

theorem find_spec {Rf : XRef} {ci cj k : Nat} (h : Rf.find ci cj = some k) :
    Rf.recI k = ci ∧ Rf.recJ k = cj ∧ k < Rf.n :=
  findAux_spec Rf ci cj 64 0 Rf.n k h

/-! ### Real cells -/

/-- Every non-vacuous cell of the entry function `E` on the grid of `Th`: its real cell (cell width
`p / n` per axis) times `[zlo, E i j]` satisfies the witness disjunction. -/
def RealCert (qs : List GAtom) (Th : TabHdr) (E : Nat → Nat → Nat) : Prop :=
  ∀ i < Th.ax0.n, ∀ j < Th.ax1.n, fb Th.zlo < fb (E i j) → ∀ a b z : ℝ,
    (i : ℝ) * (per Th.num Th.den / Th.ax0.n) ≤ a → a ≤ ((i : ℝ) + 1) * (per Th.num Th.den / Th.ax0.n) →
    (j : ℝ) * (per Th.num Th.den / Th.ax1.n) ≤ b → b ≤ ((j : ℝ) + 1) * (per Th.num Th.den / Th.ax1.n) →
    z ∈ (⟨fb Th.zlo, fb (E i j)⟩ : Interval64) → AnyHolds qs [a, b, z]

/-- `cell_pick` with the real cell instead of the job box. -/
theorem cell_pickR {n : Nat} {h u : ℝ} {r : Option (Int × Int)} (hn : 0 < n) (hh0 : (0 : ℝ) < h)
    (hr : ∀ a b, r = some (a, b) → a ≤ ⌊u / h⌋ ∧ ⌊u / h⌋ ≤ b) :
    ∃ i ∈ axisCells n r, ∃ K : ℤ,
      (i : ℝ) * h ≤ u + K * (n * h) ∧ u + K * (n * h) ≤ ((i : ℝ) + 1) * h := by
  set k := ⌊u / h⌋ with hk
  have hk1 : (k : ℝ) * h ≤ u := by
    have := Int.floor_le (u / h); rw [le_div_iff₀ hh0] at this; exact this
  have hk2 : u < ((k : ℝ) + 1) * h := by
    have := Int.lt_floor_add_one (u / h); rw [div_lt_iff₀ hh0] at this; exact this
  have hnz : (n : Int) ≠ 0 := by omega
  have e0 := Int.emod_nonneg k hnz
  have e1 := Int.emod_lt_of_pos k (b := (n : Int)) (by omega)
  have e2 := Int.emod_add_ediv_mul k (n : Int)
  refine ⟨(k % n).toNat, ?_, -(k / n), ?_⟩
  · cases r with
    | none => simp only [axisCells, List.mem_range]; omega
    | some p =>
      obtain ⟨a, b⟩ := p
      obtain ⟨ha, hb⟩ := hr a b rfl
      simp only [axisCells, List.mem_map, List.mem_range]
      exact ⟨(k - a).toNat, by omega, by rw [show a + ((k - a).toNat : Int) = k by omega]⟩
  · have hi : (((k % n).toNat : ℕ) : ℝ) = ((k % (n : Int) : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg e0]
    have e3 : ((k % (n : Int) : ℤ) : ℝ) + ((k / (n : Int) : ℤ) : ℝ) * (n : ℝ) = (k : ℝ) := by
      exact_mod_cast e2
    rw [hi]; push_cast
    constructor <;> nlinarith

/-- `axis_sound` with the real cell. -/
theorem axis_soundR {num den : Nat} {ax : TabAxis} (hd : 0 < den) (hnum : 0 < num)
    (hdiv : (2 * den) % num = 0) (hax : ax.ok num den = true) {S Y X : Interval64} {s y x : ℝ}
    (hs : s ∈ S) (hy : y ∈ Y) (hx : x ∈ X) (g : Bool) :
    ∃ i ∈ axisCells ax.n (axisU ax S Y X g), ∃ a : ℝ,
      (∃ K : ℤ, a = angOf g s y x + K * per num den) ∧
      (i : ℝ) * (per num den / ax.n) ≤ a ∧ a ≤ ((i : ℝ) + 1) * (per num den / ax.n) := by
  obtain ⟨ql, qh, hql, hqh, hn, h1, h2, hq0, hl, hh⟩ := hdr_bounds hd hax
  have hnR : (ax.n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hp : (ax.n : ℝ) * (per num den / ax.n) = per num den := by field_simp
  have hh0 : (0 : ℝ) < per num den / ax.n := lt_of_lt_of_le hq0 hl
  have pick := fun (u : ℝ) (r : Option (Int × Int))
      (hr : ∀ a b, r = some (a, b) → a ≤ ⌊u / (per num den / ax.n)⌋ ∧ ⌊u / (per num den / ax.n)⌋ ≤ b) =>
    cell_pickR (u := u) hn hh0 hr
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

/-- **Tab leaf for an entry function**: an accepted scan, a valid header and `RealCert` give
`TabHolds` at every point whose values lie in the enclosures. -/
theorem tabLeafCoreF_sound {qs : List GAtom} {Th : TabHdr} {E : Nat → Nat → Nat}
    {W S0 Y0 X0 S1 Y1 X1 : Interval64} {g0 g1 : Bool} {w s0 y0 x0 s1 y1 x1 : ℝ}
    (hok : Th.ok = true) (hc : RealCert qs Th E)
    (h : tabLeafCoreF Th E W S0 Y0 X0 S1 Y1 X1 g0 g1 = true)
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
  obtain ⟨i, hi, a, ha, hai⟩ := axis_soundR hden hnum hdiv h0 hs0 hy0 hx0 g0
  obtain ⟨j, hj, b, hb, hbj⟩ := axis_soundR hden hnum hdiv h1 hs1 hy1 hx1 g1
  unfold tabLeafCoreF tabScanF at h
  have hcell := List.all_eq_true.1 (List.all_eq_true.1 h i hi) j hj
  simp only [tabCellOKF, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq] at hcell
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
    have hcert := hc i (axisCells_lt hn0 hi) j (axisCells_lt hn1 hj) hlt
    refine ⟨a, b, ha, hb, hcert a b w hai.1 hai.2 hbj.1 hbj.2 ?_⟩
    refine mem_toSet_of_toE hzN hLn ?_ (le_trans hW.2 ((float_le_iff_toE hW.1 hLn).1 hle))
    rw [hzE]; exact_mod_cast hwz'.le

/-- A certified table's entries: `RealCert` (the real cell lies in the job box, `mem_cellI`). -/
theorem realCert_of_tabCert {qs : List GAtom} {Th : TabHdr} {L : String} (hok : Th.ok = true)
    (hc : TabCert qs Th L) : RealCert qs Th (entryBits Th L) := by
  have hok' := hok
  simp only [TabHdr.ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok'
  obtain ⟨⟨⟨⟨⟨⟨_, hden⟩, _⟩, h0⟩, h1⟩, _⟩, _⟩ := hok'
  obtain ⟨ql0, qh0, hql0, hqh0, -, a0, b0, hq00, hl0, hh0⟩ := hdr_bounds hden h0
  obtain ⟨ql1, qh1, hql1, hqh1, -, a1, b1, hq01, hl1, hh1⟩ := hdr_bounds hden h1
  intro i hi j hj hz a b z ha1 ha2 hb1 hb2 hzm
  exact hc i (Nat.zero_le _) hi j hj hz a b z (mem_cellI a0 b0 hql0 hqh0 hq00 hl0 hh0 ha1 ha2)
    (mem_cellI a1 b1 hql1 hqh1 hq01 hl1 hh1 hb1 hb2) hzm

/-! ### The refined cells -/

/-- Fine entry `(a, b)` of record `k`: its job box satisfies the witness disjunction. -/
def RefCellOK (qs : List GAtom) (Thf : TabHdr) (Rf : XRef) (k a b : Nat) : Prop :=
  ∀ x y z : ℝ, x ∈ toI (cellI Thf.ax0 (Rf.sub * Rf.recI k + a)) →
    y ∈ toI (cellI Thf.ax1 (Rf.sub * Rf.recJ k + b)) →
    z ∈ (⟨fb Thf.zlo, fb (Rf.entry k a b)⟩ : Interval64) → AnyHolds qs [x, y, z]

/-- Every non-vacuous fine entry of records `k0 ≤ k < k1` is certified. -/
def RefRecsOK (qs : List GAtom) (Thf : TabHdr) (Rf : XRef) (k0 k1 : Nat) : Prop :=
  ∀ k, k0 ≤ k → k < k1 → ∀ a < Rf.sub, ∀ b < Rf.sub, fb Thf.zlo < fb (Rf.entry k a b) →
    RefCellOK qs Thf Rf k a b

/-- **The refinement certificate**: valid fine header, fine axes `sub` times the coarse ones, every
record certified. -/
def RefCert (qs : List GAtom) (Th : TabHdr) (Rf : XRef) : Prop :=
  (fineHdr Th Rf).ok = true ∧ 0 < Rf.sub ∧ Rf.ax0.n = Rf.sub * Th.ax0.n ∧
    Rf.ax1.n = Rf.sub * Th.ax1.n ∧ RefRecsOK qs (fineHdr Th Rf) Rf 0 Rf.n

theorem refRecsOK_refl (qs : List GAtom) (Thf : TabHdr) (Rf : XRef) (k : Nat) : RefRecsOK qs Thf Rf k k :=
  fun _ h1 h2 => absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)

theorem refRecsOK_trans {qs : List GAtom} {Thf : TabHdr} {Rf : XRef} {k0 k1 k2 : Nat}
    (h1 : RefRecsOK qs Thf Rf k0 k1) (h2 : RefRecsOK qs Thf Rf k1 k2) : RefRecsOK qs Thf Rf k0 k2 := by
  intro k a b
  by_cases hk : k < k1
  · exact h1 k a hk
  · exact h2 k (Nat.le_of_not_lt hk) b

theorem refCell_of_job {qs : List GAtom} {Thf : TabHdr} {Rf : XRef} {k a b : Nat} {hx : String}
    (hok : Thf.ok = true) (h : checkGridV qs 3 0 hx none ((refBox Thf Rf k a b).map toIC) 1 = true) :
    RefCellOK qs Thf Rf k a b := by
  intro x y z hx' hy hz
  simp only [TabHdr.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, h0⟩, h1⟩, hz64⟩, _⟩ := hok
  simp only [TabAxis.ok, Bool.and_eq_true, decide_eq_true_eq] at h0 h1
  have hw : ∀ X ∈ refBox Thf Rf k a b, WF X := by
    intro X hX
    simp only [refBox, List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl
    · exact wf_cellI _ _ h0.1.1.1.1.1.1.2 h0.1.1.1.1.1.2
    · exact wf_cellI _ _ h1.1.1.1.1.1.1.2 h1.1.1.1.1.1.2
    · exact ⟨hz64, Nat.mod_lt _ (by decide)⟩
  rw [checkGridV_eq (sr := 1)] at h
  have hxs : List.Forall₂ (fun x X => x ∈ (toI X).toSet) [x, y, z] (refBox Thf Rf k a b) :=
    List.Forall₂.cons hx' (List.Forall₂.cons hy (List.Forall₂.cons hz List.Forall₂.nil))
  obtain ⟨k', at_, hk, -, hh⟩ := checkV_sound qs _ none _ [x, y, z] hw hxs h
  exact anyHolds_of_mem hk hh

theorem refRecAux_sound {qs : List GAtom} (T : TapesFor qs 3) {Thf : TabHdr} {Rf : XRef} {k : Nat}
    (hok : Thf.ok = true) : ∀ (jobs : List String) (t0 : Nat), checkRefRecAux T Thf Rf k t0 jobs = true →
      ∀ t, t0 ≤ t → t < Rf.sub * Rf.sub →
        fb Thf.zlo < fb (Rf.entry k (t / Rf.sub) (t % Rf.sub)) →
          RefCellOK qs Thf Rf k (t / Rf.sub) (t % Rf.sub) := by
  intro jobs
  induction jobs with
  | nil =>
    intro t0 h t ht htn _
    simp only [checkRefRecAux, beq_iff_eq] at h
    omega
  | cons hx rest ih =>
    intro t0 h t ht htn hz
    simp only [checkRefRecAux, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le ht with rfl | hlt
    · simp only [hz, ↓reduceIte] at h
      exact refCell_of_job hok h.1
    · exact ih (t0 + 1) h.2 t hlt htn hz

/-- **Records of jobs**: an accepted `checkRefRecs` certifies records `k0 .. k0 + |recs|`. -/
theorem refRecsOK_of_check {qs : List GAtom} (T : TapesFor qs 3) {Thf : TabHdr} {Rf : XRef}
    (hok : Thf.ok = true) : ∀ (recs : List String) (k0 : Nat), checkRefRecs T Thf Rf k0 recs = true →
      RefRecsOK qs Thf Rf k0 (k0 + recs.length) := by
  intro recs
  induction recs with
  | nil => intro k0 _; simpa using refRecsOK_refl qs Thf Rf k0
  | cons r t ih =>
    intro k0 h
    simp only [checkRefRecs, Bool.and_eq_true] at h
    have h2 := ih (k0 + 1) h.2
    intro k hk1 hk2
    rcases Nat.eq_or_lt_of_le hk1 with rfl | hlt
    · intro a ha b hb hz
      have hs : 0 < Rf.sub := by omega
      have hta : (a * Rf.sub + b) / Rf.sub = a := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt hb, Nat.zero_add]
      have htb : (a * Rf.sub + b) % Rf.sub = b := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
      have htn : a * Rf.sub + b < Rf.sub * Rf.sub := by nlinarith
      have := refRecAux_sound T hok _ 0 h.1 (a * Rf.sub + b) (Nat.zero_le _) htn (by rw [hta, htb]; exact hz)
      rw [hta, htb] at this
      exact this
    · exact h2 k hlt (by simp only [List.length_cons] at hk2; omega)

/-! ### The fine grid -/

/-- **Fine entries**: a certified table and a certified refinement give `RealCert` for `fineBits`
on the fine grid. -/
theorem realCert_fine {qs : List GAtom} {Th : TabHdr} {L : String} {Rf : XRef} (hok : Th.ok = true)
    (hc : TabCert qs Th L) (hr : RefCert qs Th Rf) : RealCert qs (fineHdr Th Rf) (fineBits Th L Rf) := by
  obtain ⟨hfok, hsub, hn0, hn1, hrec⟩ := hr
  have hco := realCert_of_tabCert hok hc
  have hfok' := hfok
  simp only [TabHdr.ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hfok'
  obtain ⟨⟨⟨⟨⟨⟨_, hden⟩, _⟩, f0⟩, f1⟩, _⟩, _⟩ := hfok'
  obtain ⟨ql0, qh0, hql0, hqh0, hfn0, a0, b0, hq00, hl0, hh0⟩ := hdr_bounds hden f0
  obtain ⟨ql1, qh1, hql1, hqh1, hfn1, a1, b1, hq01, hl1, hh1⟩ := hdr_bounds hden f1
  intro I hI J hJ hz x y z hx1 hx2 hy1 hy2 hzm
  simp only [fineBits] at hz hzm
  cases hf : Rf.find (I / Rf.sub) (J / Rf.sub) with
  | some k =>
    rw [hf] at hz hzm
    obtain ⟨hki, hkj, hkn⟩ := find_spec hf
    have hIe : Rf.sub * Rf.recI k + I % Rf.sub = I := by rw [hki]; exact Nat.div_add_mod I Rf.sub
    have hJe : Rf.sub * Rf.recJ k + J % Rf.sub = J := by rw [hkj]; exact Nat.div_add_mod J Rf.sub
    have := hrec k (Nat.zero_le _) hkn (I % Rf.sub) (Nat.mod_lt _ hsub) (J % Rf.sub) (Nat.mod_lt _ hsub) hz
    unfold RefCellOK at this
    rw [hIe, hJe] at this
    exact this x y z (mem_cellI a0 b0 hql0 hqh0 hq00 hl0 hh0 hx1 hx2)
      (mem_cellI a1 b1 hql1 hqh1 hq01 hl1 hh1 hy1 hy2) hzm
  | none =>
    rw [hf] at hz hzm
    have hI' : I < Rf.sub * Th.ax0.n := hn0 ▸ hI
    have hJ' : J < Rf.sub * Th.ax1.n := hn1 ▸ hJ
    have hci : I / Rf.sub < Th.ax0.n := by
      rw [Nat.div_lt_iff_lt_mul hsub]; rw [Nat.mul_comm] at hI'; exact hI'
    have hcj : J / Rf.sub < Th.ax1.n := by
      rw [Nat.div_lt_iff_lt_mul hsub]; rw [Nat.mul_comm] at hJ'; exact hJ'
    have hc0 : 0 < Th.ax0.n := lt_of_le_of_lt (Nat.zero_le _) hci
    have hc1 : 0 < Th.ax1.n := lt_of_le_of_lt (Nat.zero_le _) hcj
    have hp0 : (0 : ℝ) ≤ per Th.num Th.den := by unfold per; positivity
    -- the fine cell width times sub is the coarse one
    have key : ∀ (n nf : Nat) (K : Nat) (u : ℝ), 0 < n → nf = Rf.sub * n →
        (K : ℝ) * (per Th.num Th.den / nf) ≤ u → u ≤ ((K : ℝ) + 1) * (per Th.num Th.den / nf) →
        ((K / Rf.sub : ℕ) : ℝ) * (per Th.num Th.den / n) ≤ u ∧
          u ≤ (((K / Rf.sub : ℕ) : ℝ) + 1) * (per Th.num Th.den / n) := by
      intro n nf K u hn hnf hu1 hu2
      have hsR : (0 : ℝ) < Rf.sub := by exact_mod_cast hsub
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      have hw : per Th.num Th.den / n = (per Th.num Th.den / nf) * Rf.sub := by
        rw [hnf]; push_cast; field_simp
      have hf0 : (0 : ℝ) ≤ per Th.num Th.den / nf := by positivity
      have m1 : (K / Rf.sub) * Rf.sub ≤ K := Nat.div_mul_le_self K Rf.sub
      have m2 : K + 1 ≤ (K / Rf.sub + 1) * Rf.sub := by
        have := Nat.div_add_mod K Rf.sub
        have := Nat.mod_lt K hsub
        nlinarith
      have m1' : (((K / Rf.sub : ℕ) : ℝ)) * Rf.sub ≤ K := by exact_mod_cast m1
      have m2' : (K : ℝ) + 1 ≤ (((K / Rf.sub : ℕ) : ℝ) + 1) * Rf.sub := by exact_mod_cast m2
      rw [hw]
      constructor
      · calc ((K / Rf.sub : ℕ) : ℝ) * ((per Th.num Th.den / nf) * Rf.sub)
            = (((K / Rf.sub : ℕ) : ℝ) * Rf.sub) * (per Th.num Th.den / nf) := by ring
          _ ≤ (K : ℝ) * (per Th.num Th.den / nf) := mul_le_mul_of_nonneg_right m1' hf0
          _ ≤ u := hu1
      · calc u ≤ ((K : ℝ) + 1) * (per Th.num Th.den / nf) := hu2
          _ ≤ ((((K / Rf.sub : ℕ) : ℝ) + 1) * Rf.sub) * (per Th.num Th.den / nf) :=
            mul_le_mul_of_nonneg_right m2' hf0
          _ = (((K / Rf.sub : ℕ) : ℝ) + 1) * ((per Th.num Th.den / nf) * Rf.sub) := by ring
    obtain ⟨ka1, ka2⟩ := key Th.ax0.n Rf.ax0.n I x hc0 hn0 hx1 hx2
    obtain ⟨kb1, kb2⟩ := key Th.ax1.n Rf.ax1.n J y hc1 hn1 hy1 hy2
    exact hco (I / Rf.sub) hci (J / Rf.sub) hcj hz x y z ka1 ka2 kb1 kb2 hzm

/-- `TabHolds` depends on the header only through `zlo, num, den`. -/
theorem tabHolds_fineHdr {qs : List GAtom} {Th : TabHdr} (Rf : XRef) {g0 g1 : Bool}
    {w s0 y0 x0 s1 y1 x1 : ℝ} :
    TabHolds qs (fineHdr Th Rf) g0 g1 w s0 y0 x0 s1 y1 x1 ↔ TabHolds qs Th g0 g1 w s0 y0 x0 s1 y1 x1 :=
  Iff.rfl

/-- **Fine leaf**: an accepted fine scan, a certified table and a certified refinement give the tab
leaf's statement `TabHolds` for the table's header. -/
theorem fineLeaf_sound {qs : List GAtom} {Th : TabHdr} {L : String} {Rf : XRef}
    {W S0 Y0 X0 S1 Y1 X1 : Interval64} {g0 g1 : Bool} {w s0 y0 x0 s1 y1 x1 : ℝ}
    (hok : Th.ok = true) (hc : TabCert qs Th L) (hr : RefCert qs Th Rf)
    (h : tabLeafCoreF (fineHdr Th Rf) (fineBits Th L Rf) W S0 Y0 X0 S1 Y1 X1 g0 g1 = true)
    (hw : w ∈ W) (hs0 : s0 ∈ S0) (hy0 : y0 ∈ Y0) (hx0 : x0 ∈ X0)
    (hs1 : s1 ∈ S1) (hy1 : y1 ∈ Y1) (hx1 : x1 ∈ X1) :
    TabHolds qs Th g0 g1 w s0 y0 x0 s1 y1 x1 :=
  (tabHolds_fineHdr Rf).1
    (tabLeafCoreF_sound (Th := fineHdr Th Rf) hr.1 (realCert_fine hok hc hr) h hw hs0 hy0 hx0 hs1 hy1 hx1)

end RealFP.Grid
