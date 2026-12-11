/-
Batch infeasibility (`docs/LP.md`, "Batches"): many LPs, one check, one theorem, one
`native_decide`.

* `batch4`: four LPs concatenated in `lpdata/batch4.lps`, their certificates concatenated in
  `lpdata/batch4.certs` (in the same order).
* `batch4iv`: the same LPs with every decimal widened by `1e-12` relative (interval data),
  checked with the same certificates.
* Chunks: two halves proved separately and combined with `forall_mem_append`.
-/
import RealFPMathlib.LP.BatchTactic

namespace RealFP.Examples.LPBatch

open RealFP.LP.F

def batch4 : Array RatLP := parseMany (include_str "lpdata/batch4.lps")

/-- The checker directly. -/
theorem batch4_check : checkInfAll batch4 (certsOf (include_str "lpdata/batch4.certs")) = true := by
  native_decide

theorem batch4_inf : ∀ D ∈ batch4, ¬ ∃ x, D.inBox x ∧ D.feasible x :=
  not_exists_of_checkInfAll batch4_check

/-- The tactic. -/
theorem batch4_tac : ∀ D ∈ batch4, ¬ ∃ x, D.inBox x ∧ D.feasible x := by
  realfp_lp (cert := "lpdata/batch4.certs")

/-- Indexed form. -/
example : ∀ i (hi : i < batch4.size), ¬ ∃ x, batch4[i].inBox x ∧ batch4[i].feasible x :=
  not_exists_of_checkInfAll_idx batch4_check

/-- Interval data, the same certificates. -/
def batch4iv : Array IntLP := IntLP.parseMany (include_str "lpdata/batch4_iv.lps")

theorem batch4iv_inf :
    ∀ D ∈ batch4iv, ∀ a b, D.Encl a b → ¬ ∃ x, D.inBox x ∧ D.feasibleWith a b x := by
  realfp_lp (cert := "lpdata/batch4.certs")

/-! ### Chunks

For a batch too large for one Lean process, prove each chunk (possibly in its own file) and
combine. Here the chunks are the two halves of `batch4`. -/

def chunk0 : Array RatLP := batch4.extract 0 2
def chunk1 : Array RatLP := batch4.extract 2 4
def certs : Array FloatArray := certsOf (include_str "lpdata/batch4.certs")

theorem chunk0_inf : ∀ D ∈ chunk0, ¬ ∃ x, D.inBox x ∧ D.feasible x :=
  not_exists_of_checkInfAll (ys := certs.extract 0 2) (by native_decide)

theorem chunk1_inf : ∀ D ∈ chunk1, ¬ ∃ x, D.inBox x ∧ D.feasible x :=
  not_exists_of_checkInfAll (ys := certs.extract 2 4) (by native_decide)

theorem chunks_inf : ∀ D ∈ chunk0 ++ chunk1, ¬ ∃ x, D.inBox x ∧ D.feasible x :=
  forall_mem_append chunk0_inf chunk1_inf

end RealFP.Examples.LPBatch
