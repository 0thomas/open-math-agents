import OMAReductions.R_oeis_a396570_R1

namespace OMA.R_oeis_a396570_R1_H2_R1

open OMA.S_oeis_a396570

/-- Distinct upper-twin-prime sum representations across `5000 < n ≤ 5180` (`n % 6 = 2`). -/
def H1 : Prop :=
  ∀ n : ℕ, 5000 < n → n ≤ 5180 → n % 6 = 2 →
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b

/-- Remaining open range `5180 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 5180 < n → n % 6 = 2 →
    ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b

theorem main : H1 → H2 → OMA.R_oeis_a396570_R1.H2 := by
  intro h1 h2 n hn hmod
  by_cases hle : n ≤ 5180
  · exact h1 n hn hle hmod
  · exact h2 n (by omega) hmod

end OMA.R_oeis_a396570_R1_H2_R1
