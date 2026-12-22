import OMAReductions.R_oeis_a036261_R1

namespace OMA.R_oeis_a036261_R1_H2_R1

open OMA.S_oeis_a036261

/-- Parity invariant of the Gilbreath array: every leading entry after row `0` is odd, so
    bounding it by `2` forces it to equal `1`. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd (gilbreath (n + 1) 0) ∧ (gilbreath (n + 1) 0 ≤ 2 → gilbreath (n + 1) 0 = 1)

/-- Upper bound `gilbreath (n + 1) 0 ≤ 2` on the tail `n ≥ 500`. -/
def H2 : Prop :=
  ∀ n : ℕ, 500 ≤ n → gilbreath (n + 1) 0 ≤ 2

theorem main : H1 → H2 → OMA.R_oeis_a036261_R1.H2 := by
  intro h1 h2 n hn
  exact (h1 n).2 (h2 n hn)

end OMA.R_oeis_a036261_R1_H2_R1
