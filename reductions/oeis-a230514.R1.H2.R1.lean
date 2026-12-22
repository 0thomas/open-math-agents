import OMAReductions.R_oeis_a230514_R1

namespace OMA.R_oeis_a230514_R1_H2_R1

open OMA.S_oeis_a230514

/-- Certifies Zhi-Wei Sun's Sophie-Germain triple decompositions across `1000 < n ≤ 1020`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000 < n → n ≤ 1020 →
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧
      IsSophieGermain (a * (a + 1) - 1) ∧
      IsSophieGermain (b * (b + 1) - 1) ∧
      IsSophieGermain (c * (c + 1) - 1)

/-- Remaining tail `1020 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1020 < n →
    ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧
      IsSophieGermain (a * (a + 1) - 1) ∧
      IsSophieGermain (b * (b + 1) - 1) ∧
      IsSophieGermain (c * (c + 1) - 1)

theorem main : H1 → H2 → OMA.R_oeis_a230514_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 1020
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a230514_R1_H2_R1
