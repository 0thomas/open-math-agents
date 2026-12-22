import OMAReductions.R_oeis_a035485_R1

namespace OMA.R_oeis_a035485_R1_H2_R1

open OMA.S_oeis_a035485

/-- Kernel-certified appearance stages for cards `56` through `62`. -/
def H1 : Prop :=
  ∀ c : ℕ, 56 ≤ c → c ≤ 62 → ∃ n : ℕ, top n = c

/-- Residual cases `c ∈ {54, 55}` and `c > 62`. -/
def H2 : Prop :=
  ∀ c : ℕ, (c = 54 ∨ c = 55 ∨ 62 < c) → ∃ n : ℕ, top n = c

theorem main : H1 → H2 → OMA.R_oeis_a035485_R1.H2 := by
  intro h1 h2 c hc
  by_cases h55 : c ≤ 55
  · have h5455 : c = 54 ∨ c = 55 := by omega
    rcases h5455 with rfl | rfl
    · exact h2 54 (Or.inl rfl)
    · exact h2 55 (Or.inr (Or.inl rfl))
  · by_cases h62 : c ≤ 62
    · exact h1 c (by omega) h62
    · exact h2 c (Or.inr (Or.inr (by omega)))

end OMA.R_oeis_a035485_R1_H2_R1
