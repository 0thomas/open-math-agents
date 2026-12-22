import OMAReductions.R_oeis_a063897_R1

namespace OMA.R_oeis_a063897_R1_H2_R1

open OMA.S_oeis_a063897

/-- Monotonicity of Fermat numbers `F j = 2^(2^j) + 1`, so `F n < k` implies `F j < k` for all `j ≤ n`. -/
def H1 : Prop :=
  ∀ j n : ℕ, j ≤ n → F j ≤ F n

/-- Simplified tail for `n > 4` requiring only the single top bound `F n < k`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 < n → ∃ k : ℕ, F n < k ∧ ∀ j ≤ n, (k - F j).Prime

theorem main : H1 → H2 → OMA.R_oeis_a063897_R1.H2 := by
  intro h1 h2 n hn
  obtain ⟨k, hFn, hpr⟩ := h2 n hn
  exact ⟨k, fun j hjn => ⟨lt_of_le_of_lt (h1 j n hjn) hFn, hpr j hjn⟩⟩

end OMA.R_oeis_a063897_R1_H2_R1
