import OMAReductions.R_oeis_a066065_R1

namespace OMA.R_oeis_a066065_R1_H2_R1

open OMA.S_oeis_a066065

/-- Explicit prime-concatenation certificates for all primes `p` in `(31, 50]` (`37, 41, 43, 47`). -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 31 < p → p ≤ 50 → ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime

/-- Remaining open tail for primes `p > 50`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 50 < p → ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime

theorem main : H1 → H2 → OMA.R_oeis_a066065_R1.H2 := by
  intro h1 h2 p hp h31
  by_cases h50 : p ≤ 50
  · exact h1 p hp h31 h50
  · exact h2 p hp (by omega)

end OMA.R_oeis_a066065_R1_H2_R1
