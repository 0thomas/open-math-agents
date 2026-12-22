import OMAReductions.R_oeis_a015827_R1

namespace OMA.R_oeis_a015827_R1_H2_R1

/-- Explicit solution above `100000` (`p = 100003, q = 200009` on `2p + 3 = q`), discharging
    all thresholds `N ≤ 100000`. -/
def H1 : Prop :=
  ∀ N : ℕ, N ≤ 100000 →
    ∃ p q : ℕ, N < p ∧ N < q ∧ p.Prime ∧ q.Prime ∧
      (p + 9 = 8 * q ∨ p + 3 = 2 * q ∨ 2 * p + 3 = q)

/-- Remaining unboundedness of prime pairs on the three lines for `N > 100000`. -/
def H2 : Prop :=
  ∀ N : ℕ, 100000 < N →
    ∃ p q : ℕ, N < p ∧ N < q ∧ p.Prime ∧ q.Prime ∧
      (p + 9 = 8 * q ∨ p + 3 = 2 * q ∨ 2 * p + 3 = q)

theorem main : H1 → H2 → OMA.R_oeis_a015827_R1.H2 := by
  intro h1 h2 N
  by_cases hle : N ≤ 100000
  · exact h1 N hle
  · exact h2 N (by omega)

end OMA.R_oeis_a015827_R1_H2_R1
