import OMAReductions.R_oeis_a005278_R1

namespace OMA.R_oeis_a005278_R1_H2_R1

/-- Elimination of the three small-prime shifts `p ∈ {3, 5, 7}` (`k - 2, k - 4, k - 6` prime)
    and verification of all remaining odd composite `10000 < k ≤ 10030`. -/
def H1 : Prop :=
  (∀ k : ℕ, 10000 < k → ((k - 2).Prime ∨ (k - 4).Prime ∨ (k - 6).Prime) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = k + 1) ∧
  (∀ k : ℕ, Odd k → ¬ k.Prime → 10000 < k → k ≤ 10030 →
    ¬ (k - 2).Prime → ¬ (k - 4).Prime → ¬ (k - 6).Prime →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = k + 1)

/-- Strengthened tail for odd composite `k > 10030` with `k - 2, k - 4, k - 6` all composite. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → ¬ k.Prime → 10030 < k →
    ¬ (k - 2).Prime → ¬ (k - 4).Prime → ¬ (k - 6).Prime →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = k + 1

theorem main : H1 → H2 → OMA.R_oeis_a005278_R1.H2 := by
  intro h1 h2 k hodd hnp hk
  by_cases h2p : (k - 2).Prime
  · exact h1.1 k hk (Or.inl h2p)
  by_cases h4p : (k - 4).Prime
  · exact h1.1 k hk (Or.inr (Or.inl h4p))
  by_cases h6p : (k - 6).Prime
  · exact h1.1 k hk (Or.inr (Or.inr h6p))
  by_cases hle : k ≤ 10030
  · exact h1.2 k hodd hnp hk hle h2p h4p h6p
  · exact h2 k hodd hnp (by omega) h2p h4p h6p

end OMA.R_oeis_a005278_R1_H2_R1
