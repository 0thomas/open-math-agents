import OMAReductions.R_oeis_a061712_R1

namespace OMA.R_oeis_a061712_R1_H2_R1

open OMA.S_oeis_a061712

/-- Exact binary Hamming-weight shift and upper-bound halving for odd candidates `2 * m + 1`. -/
def H1 : Prop :=
  ∀ m n : ℕ,
    hammingWeight (2 * m + 1) = hammingWeight m + 1 ∧
    (2 * m + 1 < 2 ^ (n + 3) ↔ m < 2 ^ (n + 2))

/-- Odd-prime prefix reduction for `n > 200`: some prefix `m < 2^(n+2)` of weight `n - 1` makes `2 * m + 1` prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 200 < n →
    ∃ m : ℕ, (2 * m + 1).Prime ∧ hammingWeight m = n - 1 ∧ m < 2 ^ (n + 2)

theorem main : H1 → H2 → OMA.R_oeis_a061712_R1.H2 := by
  intro h1 h2 n hn
  obtain ⟨m, hp, hwm, hlt⟩ := h2 n hn
  refine ⟨2 * m + 1, hp, ?_, (h1 m n).2.mpr hlt⟩
  rw [(h1 m n).1, hwm]
  omega

end OMA.R_oeis_a061712_R1_H2_R1
