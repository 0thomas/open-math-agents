import OMAReductions.R_oeis_a005843_R1

namespace OMA.R_oeis_a005843_R1_H2_R1

/-- For `n > 2`, existence of any Goldbach partition of `2n` yields extremal primes `g` and `s`
    with `a(n) = g + s`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n) →
    ∃ g s : ℕ, IsGreatest (OMA.S_oeis_a005843.goldbachPrimes n) g ∧
      IsLeast (OMA.S_oeis_a005843.oddGoldbachPrimes n) s ∧
      OMA.S_oeis_a005843.a n = g + s

/-- Goldbach's conjecture for even numbers `2n ≥ 6`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n

theorem main : H1 → H2 → OMA.R_oeis_a005843_R1.H2 := by
  intro h1 h2 n hn
  exact h1 n hn (h2 n hn)

end OMA.R_oeis_a005843_R1_H2_R1
