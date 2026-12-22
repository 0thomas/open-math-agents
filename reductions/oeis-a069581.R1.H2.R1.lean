import OMAReductions.R_oeis_a069581_R1

namespace OMA.R_oeis_a069581_R1_H2_R1

open OMA.S_oeis_a069581

/-- One-step termination for the infinite family `m ∣ n` (`m/n = 1/(n/m)` with `n/m` odd), plus `n = 3`. -/
def H1 : Prop :=
  (∀ m n : ℕ, Odd n → 1 < m → m < n → m ∣ n →
    Nat.iterate oddGreedyStep 1 ((m : ℚ) / (n : ℚ)) = 0) ∧
  Nat.iterate oddGreedyStep 2 ((2 : ℚ) / (3 : ℚ)) = 0

/-- Odd greedy termination for `n ≥ 5` with `¬ (m ∣ n)`. -/
def H2 : Prop :=
  ∀ m n : ℕ, Odd n → 5 ≤ n → 1 < m → m < n → ¬ (m ∣ n) →
    ∃ k : ℕ, Nat.iterate oddGreedyStep k ((m : ℚ) / (n : ℚ)) = 0

theorem main : H1 → H2 → OMA.R_oeis_a069581_R1.H2 := by
  intro h1 h2 m n hodd hm1 hmn
  by_cases hdvd : m ∣ n
  · exact ⟨1, h1.1 m n hodd hm1 hmn hdvd⟩
  · rcases hodd with ⟨t, rfl⟩
    by_cases hn5 : 5 ≤ 2 * t + 1
    · exact h2 m (2 * t + 1) ⟨t, rfl⟩ hn5 hm1 hmn hdvd
    · have ht1 : t = 1 := by omega
      subst ht1
      have hm2 : m = 2 := by omega
      subst hm2
      exact ⟨2, by simpa using h1.2⟩

end OMA.R_oeis_a069581_R1_H2_R1
