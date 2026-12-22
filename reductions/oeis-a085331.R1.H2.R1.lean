import OMAReductions.R_oeis_a085331_R1

namespace OMA.R_oeis_a085331_R1_H2_R1

/-- Eliminates every exponent `j > 1` with `j % 3 = 1` (`7 ∣ 10^j - 3` when `j % 6 = 1`, `13 ∣ 10^j - 3` when `j % 6 = 4`). -/
def H1 : Prop :=
  (∀ B : ℕ, ∃ j : ℕ, B < j ∧ j % 3 ≠ 1 ∧ (10 ^ j - 3).Prime) ↔
    {j : ℕ | (10 ^ j - 3).Prime}.Infinite

/-- Cofinal existence of prime `10 ^ j - 3` restricted to exponents `j % 3 ≠ 1`. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ j : ℕ, B < j ∧ j % 3 ≠ 1 ∧ (10 ^ j - 3).Prime

theorem main : H1 → H2 → OMA.R_oeis_a085331_R1.H2 := by
  intro h1 h2
  exact h1.mp h2

end OMA.R_oeis_a085331_R1_H2_R1
