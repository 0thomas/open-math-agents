import OMAReductions.R_oeis_a059917_R1

namespace OMA.R_oeis_a059917_R1_H2_R1

open OMA.S_oeis_a059917

/-- Compositeness of `a(15)` (divisible by `65537`) and `a(19)` (divisible by `13631489`). -/
def H1 : Prop :=
  ¬ (a 15).Prime ∧ ¬ (a 19).Prime

/-- Open tail of Ordowski's conjecture for `n > 11` outside `{15, 19}`. -/
def H2 : Prop :=
  ∀ n : ℕ, 11 < n → n ≠ 15 → n ≠ 19 → ¬ (a n).Prime

theorem main : H1 → H2 → OMA.R_oeis_a059917_R1.H2 := by
  intro h1 h2 n hn
  by_cases h15 : n = 15
  · subst h15; exact h1.1
  by_cases h19 : n = 19
  · subst h19; exact h1.2
  exact h2 n hn h15 h19

end OMA.R_oeis_a059917_R1_H2_R1
