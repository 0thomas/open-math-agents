import OMAReductions.R_oeis_a005097_R1

open OMA.S_oeis_a005097

namespace OMA.R_oeis_a005097_R1_H2_R1

/-- Explicit decomposition at the threshold `n = 97234` (`a = 191, b = 97043`) together with
    summand-lifting across the prime index window `179 < a ≤ 210`. -/
def H1 : Prop :=
  (∃ a b : ℕ, 179 < a ∧ a < b ∧ inA005097 a ∧ inA005097 b ∧ a + b = 97234) ∧
  (∀ n a : ℕ, 97235 ≤ n → 179 < a → a ≤ 210 → inA005097 a → (2 * (n - a) + 1).Prime →
    ∃ a' b' : ℕ, 179 < a' ∧ a' < b' ∧ inA005097 a' ∧ inA005097 b' ∧ a' + b' = n)

/-- Residual Goldbach-type case for `n ≥ 97235` with no working summand `a ≤ 210`. -/
def H2 : Prop :=
  ∀ n : ℕ, 97235 ≤ n → ¬ (n + 1).Prime →
    (∀ a : ℕ, a ≤ 210 → inA005097 a → ¬ (2 * (n - a) + 1).Prime) →
    ∃ a b : ℕ, 210 < a ∧ a < b ∧ inA005097 a ∧ inA005097 b ∧ a + b = n

theorem main : H1 → H2 → OMA.R_oeis_a005097_R1.H2 := by
  intro h1 h2 n hn hnp hno179
  rcases eq_or_lt_of_le hn with rfl | hgt
  · exact h1.1
  · by_cases hex : ∃ a : ℕ, 179 < a ∧ a ≤ 210 ∧ inA005097 a ∧ (2 * (n - a) + 1).Prime
    · obtain ⟨a, ha1, ha2, hA, hP⟩ := hex
      exact h1.2 n a (by omega) ha1 ha2 hA hP
    · obtain ⟨a, b, ha210, hab, hAa, hAb, hsum⟩ :=
        h2 n (by omega) hnp (fun a ha210 hA hP => by
          by_cases ha179 : a ≤ 179
          · exact hno179 a ha179 hA hP
          · exact hex ⟨a, by omega, ha210, hA, hP⟩)
      exact ⟨a, b, by omega, hab, hAa, hAb, hsum⟩

end OMA.R_oeis_a005097_R1_H2_R1
