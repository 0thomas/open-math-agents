import OMAReductions.R_oeis_a035485_R1_H2_R1
import Mathlib

open OMA.S_oeis_a035485

theorem OMA.solution : OMA.R_oeis_a035485_R1_H2_R1.H1 := by
  intro c hc1 hc2
  interval_cases c
  · exact ⟨101, by decide +kernel⟩
  · exact ⟨112, by decide +kernel⟩
  · exact ⟨246, by decide +kernel⟩
  · exact ⟨402, by decide +kernel⟩
  · exact ⟨119, by decide +kernel⟩
  · exact ⟨53, by decide +kernel⟩
  · exact ⟨139, by decide +kernel⟩
