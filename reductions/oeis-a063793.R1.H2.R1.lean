import OMAReductions.R_oeis_a063793_R1

namespace OMA.R_oeis_a063793_R1_H2_R1

/-- Every even integer strictly greater than a prime `q` is composite, reducing interior gap verification to odd integers. -/
def H1 : Prop :=
  ∀ p q : ℕ, q.Prime →
    (∀ r : ℕ, q < r → r < q + p + 1 → r % 2 = 1 → ¬ r.Prime) →
    (∀ r : ℕ, q < r → r < q + p + 1 → ¬ r.Prime)

/-- Odd-interior gap formulation for primes `p > 100` (with redundant `p ≠ 2` removed). -/
def H2 : Prop :=
  ∀ p : ℕ, 100 < p → p.Prime →
    ∃ q : ℕ, q.Prime ∧ (q + p + 1).Prime ∧
      ∀ r : ℕ, q < r → r < q + p + 1 → r % 2 = 1 → ¬ r.Prime

theorem main : H1 → H2 → OMA.R_oeis_a063793_R1.H2 := by
  intro h1 h2 p hp100 hp _
  obtain ⟨q, hq, hqp, hodd⟩ := h2 p hp100 hp
  exact ⟨q, hq, hqp, h1 p q hq hodd⟩

end OMA.R_oeis_a063793_R1_H2_R1
