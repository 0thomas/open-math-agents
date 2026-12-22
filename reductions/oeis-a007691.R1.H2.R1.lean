import OMAReductions.R_oeis_a007691_R1

namespace OMA.R_oeis_a007691_R1_H2_R1

/-- Certified Mersenne prime witness at `k = 18` (`2^19 - 1 = 524287`). -/
def H1 : Prop :=
  ∃ k : ℕ, 18 ≤ k ∧ (k + 1).Prime ∧ (2 ^ (k + 1) - 1).Prime

/-- Existence of arbitrarily large Mersenne prime exponents above `18`. -/
def H2 : Prop :=
  ∀ B : ℕ, 18 ≤ B → ∃ k : ℕ, B < k ∧ (k + 1).Prime ∧ (2 ^ (k + 1) - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a007691_R1.H2 := by
  intro h1 h2
  apply Set.infinite_of_forall_exists_gt
  intro B
  by_cases hB : B < 18
  · obtain ⟨k, hk18, _, hM⟩ := h1
    exact ⟨k, hM, by omega⟩
  · obtain ⟨k, hBk, _, hM⟩ := h2 B (by omega)
    exact ⟨k, hM, hBk⟩

end OMA.R_oeis_a007691_R1_H2_R1
