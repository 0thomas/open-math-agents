import OMAReductions.R_oeis_a002981_R1

namespace OMA.R_oeis_a002981_R1_H2_R1

/-- Complete resolution of consecutive factorial-plus-one primality for `2 < n ≤ 12`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n ≤ 12 → ¬ (n + 1).Prime → ¬ (n + 2).Prime →
    (Nat.factorial n + 1).Prime → ¬ (Nat.factorial (n + 1) + 1).Prime

/-- Remaining open range `n > 12` with consecutive composite `n + 1` and `n + 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 12 < n → ¬ (n + 1).Prime → ¬ (n + 2).Prime →
    (Nat.factorial n + 1).Prime → ¬ (Nat.factorial (n + 1) + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a002981_R1.H2 := by
  intro h1 h2 n hn2 hnp1 hnp2 hfn
  by_cases hle : n ≤ 12
  · exact h1 n hn2 hle hnp1 hnp2 hfn
  · exact h2 n (by omega) hnp1 hnp2 hfn

end OMA.R_oeis_a002981_R1_H2_R1
