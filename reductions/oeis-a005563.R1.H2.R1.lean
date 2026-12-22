import OMAReductions.R_oeis_a005563_R1

namespace OMA.R_oeis_a005563_R1_H2_R1

/-- Exclusion of Brocard solutions across `8 ≤ k ≤ 15` together with parity (`Odd n`)
    of any hypothetical solution for `k ≥ 8`. -/
def H1 : Prop :=
  (∀ n k : ℕ, 8 ≤ k → k ≤ 15 → n ^ 2 ≠ k.factorial + 1) ∧
  (∀ n k : ℕ, 8 ≤ k → n ^ 2 = k.factorial + 1 → Odd n)

/-- Open Brocard-Ramanujan tail for `k ≥ 16` and odd `n`. -/
def H2 : Prop :=
  ∀ n k : ℕ, 16 ≤ k → Odd n → n ^ 2 ≠ k.factorial + 1

theorem main : H1 → H2 → OMA.R_oeis_a005563_R1.H2 := by
  intro h1 h2 n k hk heq
  by_cases hle : k ≤ 15
  · exact h1.1 n k hk hle heq
  · exact h2 n k (by omega) (h1.2 n k hk heq) heq

end OMA.R_oeis_a005563_R1_H2_R1
