import OMAReductions.R_oeis_a033932_R1

namespace OMA.R_oeis_a033932_R1_H2_R1

open OMA.S_oeis_a033932

/-- For every `n ≤ 9` with `1 < a(n)`, `a(n)` is strictly below `(n + 1)^2`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 9 → 1 < a n → ¬ (n + 1) ^ 2 ≤ a n

/-- Remaining tail of Murthy's conjecture for `n ≥ 10`. -/
def H2 : Prop :=
  ∀ n : ℕ, 10 ≤ n → 1 < a n → (n + 1) ^ 2 ≤ a n →
    (∀ q : ℕ, q.Prime → q ∣ a n → n < q) → (a n).Prime

theorem main : H1 → H2 → OMA.R_oeis_a033932_R1.H2 := by
  intro h1 h2 n hgt hsq hfac
  by_cases hn : n ≤ 9
  · exact absurd hsq (h1 n hn hgt)
  · exact h2 n (by omega) hgt hsq hfac

end OMA.R_oeis_a033932_R1_H2_R1
