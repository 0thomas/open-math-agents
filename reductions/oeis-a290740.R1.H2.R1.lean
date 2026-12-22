import OMAReductions.R_oeis_a290740_R1

namespace OMA.R_oeis_a290740_R1_H2_R1

open OMA.S_oeis_a290740

/-- Andrews's strict triangular-representation bound certified across `2 ≤ n ≤ 5`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 5 →
    let tri := fun i : ℕ => i * (i + 1) / 2
    let r := Finset.range (n + 1)
    let T := ((r ×ˢ (r ×ˢ r)).filter
      (fun p => tri p.1 + tri p.2.1 + tri p.2.2 = n)).card
    (T : ℚ) < 2 * A290735 n

/-- Remaining indices `6 ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n →
    let tri := fun i : ℕ => i * (i + 1) / 2
    let r := Finset.range (n + 1)
    let T := ((r ×ˢ (r ×ˢ r)).filter
      (fun p => tri p.1 + tri p.2.1 + tri p.2.2 = n)).card
    (T : ℚ) < 2 * A290735 n

theorem main : H1 → H2 → OMA.R_oeis_a290740_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 5
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a290740_R1_H2_R1
