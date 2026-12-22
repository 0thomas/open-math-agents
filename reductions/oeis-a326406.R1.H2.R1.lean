import OMAReductions.R_oeis_a326406_R1

namespace OMA.R_oeis_a326406_R1_H2_R1

/-- Thresholds `N < 441`, witnessed by `n = 441` where `a(441) = 4`. -/
def H1 : Prop :=
  ∀ N : ℕ, N < 441 → ∃ n > N, 4 ≤ OMA.S_oeis_a326406.a n

/-- Remaining thresholds `441 ≤ N`. -/
def H2 : Prop :=
  ∀ N : ℕ, 441 ≤ N → ∃ n > N, 4 ≤ OMA.S_oeis_a326406.a n

theorem main : H1 → H2 → OMA.R_oeis_a326406_R1.H2 := by
  intro h1 h2 N
  by_cases hlt : N < 441
  · exact h1 N hlt
  · exact h2 N (by omega)

end OMA.R_oeis_a326406_R1_H2_R1
