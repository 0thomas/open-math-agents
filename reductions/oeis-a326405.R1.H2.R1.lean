import OMAReductions.R_oeis_a326405_R1

namespace OMA.R_oeis_a326405_R1_H2_R1

/-- Thresholds `N < 287`, witnessed by `n = 287` where `a(287) = 4`. -/
def H1 : Prop :=
  ∀ N : ℕ, N < 287 → ∃ n > N, 4 ≤ OMA.S_oeis_a326405.a n

/-- Remaining thresholds `287 ≤ N`. -/
def H2 : Prop :=
  ∀ N : ℕ, 287 ≤ N → ∃ n > N, 4 ≤ OMA.S_oeis_a326405.a n

theorem main : H1 → H2 → OMA.R_oeis_a326405_R1.H2 := by
  intro h1 h2 N
  by_cases hlt : N < 287
  · exact h1 N hlt
  · exact h2 N (by omega)

end OMA.R_oeis_a326405_R1_H2_R1
