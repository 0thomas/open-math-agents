import OMAReductions.R_oeis_a015827_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a015827_R1_H2_R1.H1 := by
  intro N hN
  refine ⟨100003, 200009, by omega, by omega, by norm_num, by norm_num, Or.inr (Or.inr (by norm_num))⟩
