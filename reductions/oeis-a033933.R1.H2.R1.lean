import OMAReductions.R_oeis_a033933_R1

namespace OMA.R_oeis_a033933_R1_H2_R1

/-- Certified upper bound `m < (n + 1)^2` on the least prime offset below `n!` for `3 ≤ n ≤ 9`. -/
def H1 : Prop :=
  ∀ n m : ℕ, 3 ≤ n → n ≤ 9 → IsLeast {k : ℕ | (n.factorial - k).Prime} m → m < (n + 1) ^ 2

/-- Tail for `n ≥ 10`. -/
def H2 : Prop :=
  ∀ n m : ℕ, 10 ≤ n → IsLeast {k : ℕ | (n.factorial - k).Prime} m → m < (n + 1) ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a033933_R1.H2 := by
  intro h1 h2 n m hn hm
  by_cases hle : n ≤ 9
  · exact h1 n m hn hle hm
  · exact h2 n m (by omega) hm

end OMA.R_oeis_a033933_R1_H2_R1
