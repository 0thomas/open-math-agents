import OMAReductions.R_Erdos342_erdos_342_parts_iii_R1_H2_R2

open Finset

theorem OMA.solution : OMA.R_Erdos342_erdos_342_parts_iii_R1_H2_R2.H1 := by
  intro s f N L hf
  have bound (r : ℕ) : L * r ≤ L * L + r * (r - 1) := by
    by_cases h : r ≤ L
    · exact (Nat.mul_le_mul_left L h).trans (Nat.le_add_right _ _)
    · rw [mul_comm L r]
      exact (Nat.mul_le_mul_left r (show L ≤ r - 1 by omega)).trans (Nat.le_add_left _ _)
  have count := card_eq_sum_card_fiberwise (s := s) (t := range N) (f := f)
    (fun p hp => mem_range.mpr (hf p hp))
  rw [count, mul_sum]
  simpa only [sum_add_distrib, sum_const, card_range, smul_eq_mul] using
    (sum_le_sum (s := range N) fun m _ => bound (s.filter fun p => f p = m).card)
