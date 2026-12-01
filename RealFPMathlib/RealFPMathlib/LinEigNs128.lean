/-
Soundness of the double-double nonsymmetric / complex eigenvalue check (`nsCheck128`,
`Interval64/LinEigNs128.lean`). The argument is `nsCheck_sound` (the shared core `ns_core`) with
`linCheck128` / `mulXP128` in place of `linCheck` / `mulXP`.
-/
import RealFPMathlib.LinEigNs
import RealFPMathlib.LinEig128
import Interval64.LinEigNs128

open Interval64 Interval64.Mat Interval64.Lin Interval128
open Matrix Finset RealFP.Mat RealFP.I128 RealFP.Lin

noncomputable section

namespace RealFP.Lin

theorem rmatDD_ofFloats (r c : ℕ) (a : FloatArray) : rmatDD r c (DDRect.ofFloats r c a) = rmat r c a := by
  ext i j
  have hk : (i : ℕ) * c + j < r * c := idx_lt' i.isLt j.isLt
  simp only [rmatDD, rmat, DDRect.ofFloats, fget_ofFn hk, toReal_zero', add_zero]

theorem allFiniteDD_ofFloats {r c : ℕ} {a : FloatArray} {len : ℕ} (hlen : len ≤ r * c)
    (h : allFinite a len = true) : allFiniteDD (DDRect.ofFloats r c a) len = true := by
  simp only [allFinite, allFiniteDD, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.not_eq_true'] at h ⊢
  intro k hk
  have hk' := h k hk
  simp only [DDRect.ofFloats, fget_ofFn (show k < r * c by omega)]
  have h0n : (0 : Float).isNaN = false := isNaN_zero
  have h0i : (0 : Float).isInf = false := by decide
  simp_all

theorem nsB128_cols (A : IMat128) (Xr Xi : FloatArray) : (nsB128 A Xr Xi).cols = A.n := rfl

theorem mem_nsB128 {A : IMat128} {Xr Xi : FloatArray} {A' : Matrix (Fin A.n) (Fin A.n) ℝ}
    (hA : A.Mem A') (hr : allFinite Xr (A.n * A.n) = true) (hi : allFinite Xi (A.n * A.n) = true) :
    (nsB128 A Xr Xi).Mem (n := 2 * A.n)
      (bmat (n := A.n) A' (rmat A.n A.n Xr) (rmat A.n A.n Xi)) := by
  intro J l
  have hl : (l : ℕ) < A.n := l.isLt
  have hrDD := allFiniteDD_ofFloats (r := A.n) (c := A.n) le_rfl hr
  have hiDD := allFiniteDD_ofFloats (r := A.n) (c := A.n) le_rfl hi
  by_cases hJ : (J : ℕ) < A.n
  · have h1 : (nsB128 A Xr Xi).get J l = (mulXP128 A (DDRect.ofFloats A.n A.n Xr)).get J l := by
      simp only [nsB128]
      rw [get_ofFnRect128 (show (J : ℕ) < 2 * A.n by omega) hl]
      simp [hJ]
    rw [h1]
    have := mem_mulXP128 hA hrDD ⟨J, hJ⟩ l
    rw [rmatDD_ofFloats] at this
    have e : bmat (n := A.n) A' (rmat A.n A.n Xr) (rmat A.n A.n Xi) J l =
        (A' * rmat A.n A.n Xr) ⟨J, hJ⟩ l := dite_eq_left_of_eq_true (eq_true hJ)
    rw [e]
    exact this
  · have h1 : (nsB128 A Xr Xi).get J l =
        (mulXP128 A (DDRect.ofFloats A.n A.n Xi)).get (J - A.n) l := by
      simp only [nsB128]
      rw [get_ofFnRect128 (show (J : ℕ) < 2 * A.n by omega) hl]
      simp [hJ]
    rw [h1]
    have := mem_mulXP128 hA hiDD ⟨J - A.n, by omega⟩ l
    rw [rmatDD_ofFloats] at this
    have e : bmat (n := A.n) A' (rmat A.n A.n Xr) (rmat A.n A.n Xi) J l =
        (A' * rmat A.n A.n Xi) ⟨J - A.n, by omega⟩ l := dite_eq_right_of_eq_false (eq_false hJ)
    rw [e]
    exact this

theorem nsDisks128_get {A : IMat128} {c : NsCert128} {i : ℕ} (hi : i < A.n) :
    (nsDisks128 A c).getD i default = nsDisk A.n (nsOut128 A c) i := by
  simp [nsDisks128, Array.getD, hi]

theorem nsDisks128_size (A : IMat128) (c : NsCert128) : (nsDisks128 A c).size = A.n := by
  simp [nsDisks128]

/-- **Soundness of the double-double nonsymmetric eigenvalue check.** -/
theorem nsCheck128_sound {A : IMat128} {c : NsCert128} (h : nsCheck128 A c = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A')
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A'.map Complex.ofReal)) μ) :
    ∃ i : Fin A.n, dFinite ((nsDisks128 A c).getD i.val default) = true ∧
      NsDisk.Mem ((nsDisks128 A c).getD i.val default) μ := by
  rcases Nat.eq_zero_or_pos A.n with hn | hn
  · obtain ⟨v, -, hv0⟩ := hμ.exists_hasEigenvector
    exact absurd (funext fun i =>
      (Nat.not_lt_zero i.val (by rw [← hn]; exact i.isLt)).elim) hv0
  have ⟨hXr, hXi, hXe, hlin, hfin⟩ :
      allFinite c.Xr (A.n * A.n) = true ∧ allFinite c.Xi (A.n * A.n) = true ∧
      allFinite (embX A.n c.Xr c.Xi) ((2 * A.n) * (2 * A.n)) = true ∧
      linCheck128 (IMat128.ofDD (2 * A.n) (embDD A.n c.Xr c.Xi)) (nsB128 A c.Xr c.Xi)
        c.R c.Xt c.D = true ∧
      nsFinite A.n (nsOut128 A c) = true := by
    have h0 : (A.n == 0) = false := by
      apply Bool.eq_false_iff.2
      intro hb
      exact hn.ne' (beq_iff_eq.1 hb)
    simp only [nsCheck128] at h
    rw [h0, Bool.false_or] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    exact ⟨h1, h2, h3, h4, h5⟩
  have hXdd : allFiniteDD (embDD A.n c.Xr c.Xi) ((2 * A.n) * (2 * A.n)) = true :=
    allFiniteDD_ofFloats (r := 2 * A.n) (c := 2 * A.n) le_rfl hXe
  have hXm : (IMat128.ofDD (2 * A.n) (embDD A.n c.Xr c.Xi)).Mem
      (rmatDD (2 * A.n) (2 * A.n) (embDD A.n c.Xr c.Xi)) := mem_ofDD hXdd
  have hB := mem_nsB128 hA hXr hXi
  have hs := linCheck128_sound hlin hXm hB
  have hemb : rmatDD (2 * A.n) (2 * A.n) (embDD A.n c.Xr c.Xi) =
      rmat (2 * A.n) (2 * A.n) (embX A.n c.Xr c.Xi) := rmatDD_ofFloats _ _ _
  rw [hemb] at hs
  obtain ⟨i, hf, hz⟩ := ns_core (isEmb_rmat hXi hXe) hs.1 (fun J l => (hs.2 J l).1) hfin hμ
  refine ⟨i, ?_⟩
  rw [nsDisks128_get i.isLt]
  exact ⟨hf, hz⟩

theorem inDisks_of_nsCheck128 {A : IMat128} {c : NsCert128} (h : nsCheck128 A c = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A') {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A'.map Complex.ofReal)) μ) :
    InDisks (nsDisks128 A c) μ :=
  inDisks_of_sound (nsDisks128_size A c) (nsCheck128_sound h hA hμ)

theorem rhoLe128_sound {A : IMat128} {s : ℚ} (h : rhoLe128 A s = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A')
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A'.map Complex.ofReal)) μ) :
    ‖μ‖ ≤ (s : ℝ) := by
  simp only [rhoLe128, Bool.and_eq_true] at h
  exact modLeD_sound h.2 (inDisks_of_nsCheck128 h.1 hA hμ)

theorem reLe128_sound {A : IMat128} {s : ℚ} (h : reLe128 A s = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A')
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A'.map Complex.ofReal)) μ) :
    μ.re ≤ (s : ℝ) := by
  simp only [reLe128, Bool.and_eq_true] at h
  exact reLeD_sound h.2 (inDisks_of_nsCheck128 h.1 hA hμ)

theorem hurwitz128_sound {A : IMat128} (h : hurwitzCheck128 A = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A')
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A'.map Complex.ofReal)) μ) :
    μ.re < 0 := by
  simp only [hurwitzCheck128, Bool.and_eq_true] at h
  exact reNegD_sound h.2 (inDisks_of_nsCheck128 h.1 hA hμ)

theorem schur128_sound {A : IMat128} (h : schurCheck128 A = true)
    {A' : Matrix (Fin A.n) (Fin A.n) ℝ} (hA : A.Mem A')
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A'.map Complex.ofReal)) μ) :
    ‖μ‖ < 1 := by
  simp only [schurCheck128, Bool.and_eq_true] at h
  exact modLtOneD_sound h.2 (inDisks_of_nsCheck128 h.1 hA hμ)

end RealFP.Lin
