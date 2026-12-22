import OMAReductions.R_oeis_a061712_R1_H2_R1
import Mathlib

open OMA.S_oeis_a061712

theorem OMA.solution : OMA.R_oeis_a061712_R1_H2_R1.H1 := by
  intro m n
  constructor
  · unfold hammingWeight
    by_cases hm : m = 0
    · subst hm
      decide
    · have hdig : Nat.digits 2 (2 * m + 1) = 1 :: Nat.digits 2 m := by
        rw [show 2 * m + 1 = 1 + 2 * m by omega]
        exact Nat.digits_add 2 (by decide) 1 m (by decide) (Or.inr hm)
      rw [hdig, List.count_cons_self]
  · have hpow : 2 ^ (n + 3) = 2 * 2 ^ (n + 2) := by ring
    omega
