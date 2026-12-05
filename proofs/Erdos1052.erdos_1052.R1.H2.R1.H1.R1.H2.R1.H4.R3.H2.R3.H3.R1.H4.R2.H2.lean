import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H4_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H3.R1.H4.R2.H2
/-! 2^a ≤ 2^a + 1 ≤ B gives a ≤ log₂ B (`Nat.le_log_of_pow_le`). -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H4_R2.H2 := by
  intro a B h
  exact Nat.le_log_of_pow_le (by norm_num) (by omega)
