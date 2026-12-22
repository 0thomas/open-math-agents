import OMAReductions.R_oeis_a055078_R1

namespace OMA.R_oeis_a055078_R1_H2_R1

/-- Certified Chowla representations for `301 ≤ n ≤ 315`. -/
def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 315 →
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧
      (l.map (fun p => (p ^ 2 - 1) / 24)).sum = n

/-- Open tail above `315`. -/
def H2 : Prop :=
  ∀ n : ℕ, 315 < n →
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧
      (l.map (fun p => (p ^ 2 - 1) / 24)).sum = n

theorem main : H1 → H2 → OMA.R_oeis_a055078_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 315
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a055078_R1_H2_R1
