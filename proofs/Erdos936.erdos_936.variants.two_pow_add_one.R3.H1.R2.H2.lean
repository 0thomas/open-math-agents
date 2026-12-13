import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_add_one_R3_H1_R2

theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R3_H1_R2.H2 := by
  intro a b hab
  refine Nat.Coprime.mul_right (Nat.Coprime.mul_right ?_ ?_) ?_
  · rw [show a ^ 2 + a * b + b ^ 2 = b ^ 2 + a * (a + b) by ring,
      Nat.coprime_add_mul_left_left]
    exact hab.symm.pow_left 2
  · rw [show a ^ 2 + a * b + b ^ 2 = a ^ 2 + b * (a + b) by ring,
      Nat.coprime_add_mul_left_left]
    exact hab.pow_left 2
  · rw [show a ^ 2 + a * b + b ^ 2 = a ^ 2 + b * (a + b) by ring,
      Nat.coprime_add_mul_right_left]
    exact (Nat.coprime_self_add_right.mpr hab).pow_left 2
