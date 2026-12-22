import OMAReductions.R_oeis_a219026_R1_H1_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a219026_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _ ho
  interval_cases n
  · exact ⟨89, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨71, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨151, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
