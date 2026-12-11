/-
Two-sided enclosures of the minimum / maximum of a function over a box, as Mathlib statements:

  `sInf (f '' S) ∈ Set.Icc lo hi`,  `sSup (f '' S) ∈ Set.Icc lo hi`.

The lower side of a minimum is a `∀ x ∈ S, lo ≤ f x` bound (from `realfp` / `interval`
branch and bound, or from an SOS certificate for a polynomial); the upper side is a point
`x ∈ S` with `f x ≤ hi` (an untrusted search proposes it, `realfp` checks it). The Python API
(`realfp.enclose_min` / `enclose_max`, CLI `realfp enclose`) writes the statement and the proof.

Boxes with `n ≥ 2` variables are written `Set.univ.pi ![Set.Icc a₀ b₀, …]` over `Fin n → ℝ`;
`mem_box_iff` and the curried bridges below turn them into the `∀ x ∈ Icc, ∀ y ∈ Icc, …` form
the tactics prove.
-/
import RealFPMathlib.OptTactic

namespace RealFP.NL

theorem sInf_image_mem_Icc_of {α : Type*} {f : α → ℝ} {S : Set α} {lo hi : ℝ}
    (hlo : ∀ x ∈ S, lo ≤ f x) (hhi : ∃ x ∈ S, f x ≤ hi) : sInf (f '' S) ∈ Set.Icc lo hi := by
  have ⟨x, hx, _⟩ := hhi
  exact ⟨RealFP.Opt.le_sInf_image_of ⟨x, hx⟩ hlo,
    RealFP.Opt.sInf_image_le_of ⟨lo, hlo⟩ hhi⟩

theorem sSup_image_mem_Icc_of {α : Type*} {f : α → ℝ} {S : Set α} {lo hi : ℝ}
    (hhi : ∀ x ∈ S, f x ≤ hi) (hlo : ∃ x ∈ S, lo ≤ f x) : sSup (f '' S) ∈ Set.Icc lo hi := by
  have ⟨x, hx, _⟩ := hlo
  exact ⟨RealFP.Opt.le_sSup_image_of ⟨hi, hhi⟩ hlo,
    RealFP.Opt.sSup_image_le_of ⟨x, hx⟩ hhi⟩

/-- The minimum over a nonempty compact set is attained, so the enclosure also gives a
minimiser with value in `[lo, hi]`. -/
theorem exists_isMinOn_of {α : Type*} [TopologicalSpace α] {f : α → ℝ} {S : Set α}
    {lo hi : ℝ} (hS : IsCompact S) (hf : ContinuousOn f S)
    (hlo : ∀ x ∈ S, lo ≤ f x) (hhi : ∃ x ∈ S, f x ≤ hi) :
    ∃ x ∈ S, IsMinOn f S x ∧ f x ∈ Set.Icc lo hi := by
  obtain ⟨y, hy, hfy⟩ := hhi
  obtain ⟨x, hx, hmin⟩ := hS.exists_isMinOn ⟨y, hy⟩ hf
  exact ⟨x, hx, hmin, hlo x hx, (hmin hy).trans hfy⟩

end RealFP.NL
