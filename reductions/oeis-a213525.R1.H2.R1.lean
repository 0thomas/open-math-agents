import OMAReductions.R_oeis_a213525_R1

namespace OMA.R_oeis_a213525_R1_H2_R1

/-- Certifies shifted ternary square representations `56 * n + 75 = x^2 + y^2 + z^2` across `1274522 < n ≤ 1274537`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1274522 < n → n ≤ 1274537 →
    ∃ x y z : ℤ, (-5 ≤ x ∧ 14 ∣ x + 5) ∧ (-5 ≤ y ∧ 14 ∣ y + 5) ∧ (-5 ≤ z ∧ 14 ∣ z + 5) ∧
      56 * (n : ℤ) + 75 = x ^ 2 + y ^ 2 + z ^ 2

/-- Remaining tail `1274537 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1274537 < n →
    ∃ x y z : ℤ, (-5 ≤ x ∧ 14 ∣ x + 5) ∧ (-5 ≤ y ∧ 14 ∣ y + 5) ∧ (-5 ≤ z ∧ 14 ∣ z + 5) ∧
      56 * (n : ℤ) + 75 = x ^ 2 + y ^ 2 + z ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a213525_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 1274537
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a213525_R1_H2_R1
