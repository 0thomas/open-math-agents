import OMAStatements.S_mo_44152
import Mathlib

-- Termwise: split off i = m + 1, write the base 1 - q2/q as minus (q2 - q) times the inverse of q,
-- then field_simp and ring.
open OMA.S_mo_44152 in
theorem OMA.solution : type_of% @OMA.S_mo_44152.main := fun K _ _ q q' hq => ⟨by simp [derivCoeff], fun n hn => by
    rcases n with _|m
    · omega
    simp [derivCoeff, Nat.factorial_succ]
    field_simp
    ring, fun N => by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    rintro (_|m) hi
    · simp at hi
    rw [show 1 - q' * q⁻¹ = -(q' - q) * q⁻¹ by field_simp; ring, mul_pow, neg_pow]
    simp [derivCoeff, Nat.factorial_succ]
    field_simp [Nat.factorial_ne_zero]
    ring⟩
