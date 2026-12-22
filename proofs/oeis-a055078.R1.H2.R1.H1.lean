import OMAReductions.R_oeis_a055078_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a055078_R1_H2_R1.H1 := by
  intro n hn1 hn2
  interval_cases n
  · exact ⟨[5, 5, 17, 83], by decide, by decide, by decide⟩
  · exact ⟨[5, 5, 31, 79], by decide, by decide, by decide⟩
  · exact ⟨[5, 7, 31, 79], by decide, by decide, by decide⟩
  · exact ⟨[5, 5, 19, 83], by decide, by decide, by decide⟩
  · exact ⟨[5, 7, 19, 83], by decide, by decide, by decide⟩
  · exact ⟨[5, 5, 53, 67], by decide, by decide, by decide⟩
  · exact ⟨[5, 7, 53, 67], by decide, by decide, by decide⟩
  · exact ⟨[5, 11, 19, 83], by decide, by decide, by decide⟩
  · exact ⟨[7, 11, 19, 83], by decide, by decide, by decide⟩
  · exact ⟨[5, 11, 53, 67], by decide, by decide, by decide⟩
  · exact ⟨[5, 5, 23, 83], by decide, by decide, by decide⟩
  · exact ⟨[5, 5, 61, 61], by decide, by decide, by decide⟩
  · exact ⟨[5, 7, 61, 61], by decide, by decide, by decide⟩
  · exact ⟨[7, 7, 61, 61], by decide, by decide, by decide⟩
  · exact ⟨[5, 11, 23, 83], by decide, by decide, by decide⟩
