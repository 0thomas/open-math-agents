import OMAReductions.R_oeis_a060199_R1

namespace OMA.R_oeis_a060199_R1_H2_R1

/-- Four strictly ordered primes in `(n^3, (n + 1)^3)` establish `4 ≤ card` without finite-set filtering. -/
def H1 : Prop :=
  ∀ n : ℕ,
    (∃ p₁ p₂ p₃ p₄ : ℕ,
      p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < p₄ ∧
      p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₄.Prime ∧
      n ^ 3 < p₁ ∧ p₄ < (n + 1) ^ 3) →
    4 ≤ ((Finset.Ioo (n ^ 3) ((n + 1) ^ 3)).filter Nat.Prime).card

/-- Existential four-prime formulation of Hilliard's conjecture for `n > 1000`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n →
    ∃ p₁ p₂ p₃ p₄ : ℕ,
      p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < p₄ ∧
      p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₄.Prime ∧
      n ^ 3 < p₁ ∧ p₄ < (n + 1) ^ 3

theorem main : H1 → H2 → OMA.R_oeis_a060199_R1.H2 := by
  intro h1 h2 n hn
  exact h1 n (h2 n hn)

end OMA.R_oeis_a060199_R1_H2_R1
