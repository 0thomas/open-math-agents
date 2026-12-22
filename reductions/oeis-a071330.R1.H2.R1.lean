import OMAReductions.R_oeis_a071330_R1

namespace OMA.R_oeis_a071330_R1_H2_R1

open OMA.S_oeis_a071330

/-- Any prime pair `p + q = 2 * n` (`p ≤ q`) furnishes a valid unordered prime-power decomposition of `2 * n`. -/
def H1 : Prop :=
  ∀ n p q : ℕ, p.Prime → q.Prime → p ≤ q → p + q = 2 * n → 0 < count (2 * n)

/-- Plain Goldbach prime-pair formulation for `n > 3000` without `Finset.card` or `IsPrimePower`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3000 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = 2 * n

theorem main : H1 → H2 → OMA.R_oeis_a071330_R1.H2 := by
  intro h1 h2 n hn
  obtain ⟨p, q, hp, hq, hpq, hsum⟩ := h2 n hn
  exact h1 n p q hp hq hpq hsum

end OMA.R_oeis_a071330_R1_H2_R1
