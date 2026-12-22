import OMAReductions.R_oeis_a083396_R1

namespace OMA.R_oeis_a083396_R1_H2_R1

open OMA.S_oeis_a083396

/-- Explicit two-digit-prime brilliant constellations `{n, n + 2*k}` across `151 ≤ k ≤ 155`. -/
def H1 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 155 → ∃ n : ℕ, IsBrilliant n ∧ IsBrilliant (n + 2 * k)

/-- Open tail `155 < k` with redundant `1 ≤ k` hypothesis removed. -/
def H2 : Prop :=
  ∀ k : ℕ, 155 < k → ∃ n : ℕ, IsBrilliant n ∧ IsBrilliant (n + 2 * k)

theorem main : H1 → H2 → OMA.R_oeis_a083396_R1.H2 := by
  intro h1 h2 k hk _
  by_cases hle : k ≤ 155
  · exact h1 k hk hle
  · exact h2 k (by omega)

end OMA.R_oeis_a083396_R1_H2_R1
