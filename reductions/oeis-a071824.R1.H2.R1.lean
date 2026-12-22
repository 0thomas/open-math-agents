import OMAReductions.R_oeis_a071824_R1

namespace OMA.R_oeis_a071824_R1_H2_R1

open OMA.S_oeis_a071824

/-- Exact squaring equivalence eliminating `ℝ` and `Real.sqrt` from the A071824 Chebyshev bias bounds. -/
def H1 : Prop :=
  ∀ n : ℕ,
    ((aSeq n : ℝ) - (n : ℝ) / 2 < -Real.sqrt (n : ℝ) ∧
     (bSeq n : ℝ) - (n : ℝ) / 2 > Real.sqrt (n : ℝ)) ↔
    (2 * aSeq n < n ∧ 4 * n < (n - 2 * aSeq n) ^ 2 ∧
     n < 2 * bSeq n ∧ 4 * n < (2 * bSeq n - n) ^ 2)

/-- Pure natural-number polynomial inequalities for `n > 10000`. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000 < n →
    2 * aSeq n < n ∧ 4 * n < (n - 2 * aSeq n) ^ 2 ∧
    n < 2 * bSeq n ∧ 4 * n < (2 * bSeq n - n) ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a071824_R1.H2 := by
  intro h1 h2 n hn
  exact (h1 n).mpr (h2 n hn)

end OMA.R_oeis_a071824_R1_H2_R1
