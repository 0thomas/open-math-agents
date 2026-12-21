import OMAReductions.R_oeis_a166040_R1

namespace OMA.R_oeis_a166040_R1_H3_R1

open OMA.S_oeis_a166040

/-- At every odd square modulus `2n + 1 = (2k + 1)^2` (`n = 2k^2 + 2k`), every Jacobi symbol
    is nonnegative and starts at `1`, so `a(2k^2 + 2k) = 0`. -/
def H1 : Prop :=
  ∀ k : ℕ, a (2 * k ^ 2 + 2 * k) = 0

/-- Every positive even integer `m ≥ 2` is attained by `a`. -/
def H2 : Prop :=
  ∀ m : ℕ, Even m → 2 ≤ m → ∃ n, a n = m

theorem main : H1 → H2 → OMA.R_oeis_a166040_R1.H3 := by
  intro h1 h2 m hm
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · exact ⟨0, by simpa using h1 0⟩
  · rcases hm with ⟨k, rfl⟩
    exact h2 (k + k) ⟨k, rfl⟩ (by omega)

end OMA.R_oeis_a166040_R1_H3_R1
