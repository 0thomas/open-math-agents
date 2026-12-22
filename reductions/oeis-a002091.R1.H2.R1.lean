import OMAReductions.R_oeis_a002091_R1

namespace OMA.R_oeis_a002091_R1_H2_R1

/-- Eliminate the two shifted-prime families `p = 2` (`q = k - 4`) and `p = 3` (`q = k - 6`),
    and verify all remaining odd integers in `(300, 320]`. -/
def H1 : Prop :=
  (∀ k : ℕ, 300 < k → Odd k → ((k - 4).Prime ∨ (k - 6).Prime) →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ k = 2 * p + q) ∧
  (∀ k : ℕ, 300 < k → k ≤ 320 → Odd k → ¬ (k - 4).Prime → ¬ (k - 6).Prime →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ k = 2 * p + q)

/-- Strengthened tail for `k > 320` outside the `p = 2` and `p = 3` prime shifts. -/
def H2 : Prop :=
  ∀ k : ℕ, 320 < k → Odd k → ¬ (k - 4).Prime → ¬ (k - 6).Prime →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ k = 2 * p + q

theorem main : H1 → H2 → OMA.R_oeis_a002091_R1.H2 := by
  intro h1 h2 k hk300 hodd _
  by_cases h4 : (k - 4).Prime
  · exact h1.1 k hk300 hodd (Or.inl h4)
  by_cases h6 : (k - 6).Prime
  · exact h1.1 k hk300 hodd (Or.inr h6)
  by_cases hle : k ≤ 320
  · exact h1.2 k hk300 hle hodd h4 h6
  · exact h2 k (by omega) hodd h4 h6

end OMA.R_oeis_a002091_R1_H2_R1
