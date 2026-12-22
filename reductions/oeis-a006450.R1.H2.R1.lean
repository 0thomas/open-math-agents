import OMAReductions.R_oeis_a006450_R1
import Mathlib

namespace OMA.R_oeis_a006450_R1_H2_R1

/-- Equivalence lifting an integer-power comparison `a^n < b^(n+1)` to the fractional real-power
    comparison `a^(1/(n+1)) < b^(1/n)` for positive integers `a, b, n`. -/
def H1 : Prop :=
  ∀ (a b n : ℕ), 1 ≤ a → 1 ≤ b → 1 ≤ n → a ^ n < b ^ (n + 1) →
    (a : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ)) < (b : ℝ) ^ (1 / (n : ℝ))

/-- Pure natural-number integer-power formulation of Sun's tail for `n ≥ 1000`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 ≤ n →
    (Nat.nth Nat.Prime (Nat.nth Nat.Prime ((n + 1) - 1) - 1)) ^ n <
      (Nat.nth Nat.Prime (Nat.nth Nat.Prime (n - 1) - 1)) ^ (n + 1)

theorem main : H1 → H2 → OMA.R_oeis_a006450_R1.H2 := by
  intro h1 h2 n hn
  have ha : 1 ≤ Nat.nth Nat.Prime (Nat.nth Nat.Prime ((n + 1) - 1) - 1) :=
    (Nat.prime_nth_prime _).one_le
  have hb : 1 ≤ Nat.nth Nat.Prime (Nat.nth Nat.Prime (n - 1) - 1) :=
    (Nat.prime_nth_prime _).one_le
  exact h1 _ _ n ha hb (by omega) (h2 n hn)

end OMA.R_oeis_a006450_R1_H2_R1
