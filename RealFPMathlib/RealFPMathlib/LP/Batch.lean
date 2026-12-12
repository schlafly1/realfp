/-
Soundness of the batch LP certificates (`RealFPLPBatch`, `docs/LP.md` "Batches"): one Boolean
check, closed by one `native_decide`, gives infeasibility of every LP of an array. Standard axioms
only.

Chunking: prove `∀ D ∈ c, …` for chunks `c₀, c₁, …` (in separate files if needed) and combine
them for `c₀ ++ c₁ ++ …` with `forall_mem_append`.
-/
import RealFPLPBatch
import RealFPMathlib.LP.Interval

namespace RealFP.LP.F

theorem getD_eq_getElem' {α : Type*} (A : Array α) (d : α) {i : ℕ} (hi : i < A.size) :
    A.getD i d = A[i] := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi]

/-- The `i`-th check of a passing batch passes. -/
theorem checkInf_of_checkInfAll {Ds : Array RatLP} {ys : Array FloatArray}
    (h : checkInfAll Ds ys = true) {i : ℕ} (hi : i < Ds.size) :
    checkInf Ds[i] (ys.getD i emptyF) = true := by
  simp only [checkInfAll, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have := h.2 i hi
  rwa [getD_eq_getElem' Ds default hi] at this

/-- **Batch infeasibility**, indexed form. -/
theorem not_exists_of_checkInfAll_idx {Ds : Array RatLP} {ys : Array FloatArray}
    (h : checkInfAll Ds ys = true) : ∀ i (hi : i < Ds.size), ¬ ∃ x, Ds[i].inBox x ∧ Ds[i].feasible x :=
  fun _ hi => not_exists_of_checkInf (checkInf_of_checkInfAll h hi)

/-- **Batch infeasibility**: no LP of `Ds` has a feasible point in its box. -/
theorem not_exists_of_checkInfAll {Ds : Array RatLP} {ys : Array FloatArray}
    (h : checkInfAll Ds ys = true) : ∀ D ∈ Ds, ¬ ∃ x, D.inBox x ∧ D.feasible x := by
  intro D hD
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 hD
  exact not_exists_of_checkInfAll_idx h i hi

namespace IntLP

theorem checkInf_of_checkInfAll {Ds : Array IntLP} {ys : Array FloatArray}
    (h : checkInfAll Ds ys = true) {i : ℕ} (hi : i < Ds.size) :
    Ds[i].checkInf (ys.getD i emptyF) = true := by
  simp only [checkInfAll, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have := h.2 i hi
  rwa [getD_eq_getElem' Ds default hi] at this

/-- **Batch interval infeasibility**: for every interval LP `D` of `Ds`, every real LP that
    `D` encloses is infeasible on the box. -/
theorem not_exists_of_checkInfAll {Ds : Array IntLP} {ys : Array FloatArray}
    (h : checkInfAll Ds ys = true) :
    ∀ D ∈ Ds, ∀ (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ), D.Encl a b → ¬ ∃ x, D.inBox x ∧ D.feasibleWith a b x := by
  intro D hD
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 hD
  exact not_exists_of_checkInf (checkInf_of_checkInfAll h hi)

end IntLP


/-! ### Streaming check (low memory)

`checkInfAllText s ys` parses and checks one block at a time (peak memory: one LP, not the whole
array); it is equal to `checkInfAll (parseMany s) ys`. -/

theorem getD_map_str {β : Type*} (bs : Array String) (f : String → β) (d : β) {i : ℕ}
    (hi : i < bs.size) : (bs.map f).getD i d = f (bs.getD i "") := by
  rw [getD_eq_getElem' (bs.map f) d (by simpa using hi), getD_eq_getElem' bs "" hi]
  simp

theorem checkInfAllText_eq (s : String) (ys : Array FloatArray) :
    checkInfAllText s ys = checkInfAll (parseMany s) ys := by
  unfold checkInfAllText checkInfAll parseMany
  generalize splitBlocks "realfp-lp-data 1" s = bs
  rw [Array.size_map]
  apply Bool.eq_iff_iff.2
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun i hi => by rw [getD_map_str bs _ default hi]; exact h2 i hi⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun i hi => by have := h2 i hi; rwa [getD_map_str bs _ default hi] at this⟩

/-- **Batch infeasibility**, streaming check on the data text. -/
theorem not_exists_of_checkInfAllText {s : String} {ys : Array FloatArray}
    (h : checkInfAllText s ys = true) : ∀ D ∈ parseMany s, ¬ ∃ x, D.inBox x ∧ D.feasible x :=
  not_exists_of_checkInfAll ((checkInfAllText_eq s ys) ▸ h)

namespace IntLP

theorem checkInfAllText_eq (s : String) (ys : Array FloatArray) :
    IntLP.checkInfAllText s ys = IntLP.checkInfAll (IntLP.parseMany s) ys := by
  unfold IntLP.checkInfAllText IntLP.checkInfAll IntLP.parseMany
  generalize splitBlocks "realfp-lp-data 1" s = bs
  rw [Array.size_map]
  apply Bool.eq_iff_iff.2
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun i hi => by rw [getD_map_str bs _ default hi]; exact h2 i hi⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun i hi => by have := h2 i hi; rwa [getD_map_str bs _ default hi] at this⟩

/-- **Batch interval infeasibility**, streaming check on the data text. -/
theorem not_exists_of_checkInfAllText {s : String} {ys : Array FloatArray}
    (h : checkInfAllText s ys = true) :
    ∀ D ∈ IntLP.parseMany s, ∀ (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ), D.Encl a b →
      ¬ ∃ x, D.inBox x ∧ D.feasibleWith a b x :=
  not_exists_of_checkInfAll ((checkInfAllText_eq s ys) ▸ h)

end IntLP

/-- Combine chunk theorems: a property of every element of `A` and of `B` holds on `A ++ B`. -/
theorem forall_mem_append {α : Type*} {P : α → Prop} {A B : Array α} (hA : ∀ D ∈ A, P D)
    (hB : ∀ D ∈ B, P D) : ∀ D ∈ A ++ B, P D := by
  intro D hD
  rcases Array.mem_append.1 hD with h | h
  · exact hA D h
  · exact hB D h

end RealFP.LP.F
