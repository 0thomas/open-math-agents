import OMAReductions.R_oeis_a005097_R1_H2_R1
import Mathlib

open OMA.S_oeis_a005097

theorem OMA.solution : OMA.R_oeis_a005097_R1_H2_R1.H1 := by
  constructor
  · refine ⟨191, 97043, by omega, by omega, ⟨by omega, ?_⟩, ⟨by omega, ?_⟩, by omega⟩
    · norm_num
    · norm_num
  · intro n a hn ha1 ha2 hA hP
    exact ⟨a, n - a, ha1, by omega, hA, ⟨by omega, hP⟩, by omega⟩
