import OMAReductions.R_oeis_a018890_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a018890_R1_H2_R1.H1 := by
  intro n c l hc1 hcle hlen hpos hsum
  refine ⟨c :: l, ?_, ?_, ?_⟩
  · simp; omega
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hc1
    · exact hpos x hmem
  · simp [hsum]
    omega
