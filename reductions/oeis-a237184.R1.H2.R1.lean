import OMAReductions.R_oeis_a237184_R1

namespace OMA.R_oeis_a237184_R1_H2_R1

/-- Sun's totient-prime representations across `1023 < n ≤ 1040`. -/
def H1 : Prop :=
  ∀ n : ℕ, 23 < n → 1023 < n → n ≤ 1040 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = (1 + n % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime

/-- Remaining open tail `1040 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 23 < n → 1040 < n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = (1 + n % 2) * p + q ∧
      (Nat.totient (p + 1) - 1).Prime ∧ (Nat.totient (q - 1) + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a237184_R1.H2 := by
  intro h1 h2 n h23 h1023
  by_cases hle : n ≤ 1040
  · exact h1 n h23 h1023 hle
  · exact h2 n h23 (by omega)

end OMA.R_oeis_a237184_R1_H2_R1
