import OMAReductions.R_oeis_a219026_R1_H1_R1_H2_R1

namespace OMA.R_oeis_a219026_R1_H1_R1_H2_R1_H2_R1

/-- Certifies Zhi-Wei Sun's prime triples `(p, 2 * n - p, 2 * n + p - 2)` across all odd `1150 < n ≤ 1180`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1150 < n → n ≤ 1180 → 150 < n → Odd n →
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2)

/-- Remaining odd `1180 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1180 < n → 150 < n → Odd n →
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2)

theorem main : H1 → H2 → OMA.R_oeis_a219026_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n h1150 h150 ho
  by_cases hle : n ≤ 1180
  · exact h1 n h1150 hle h150 ho
  · exact h2 n (by omega) h150 ho

end OMA.R_oeis_a219026_R1_H1_R1_H2_R1_H2_R1
