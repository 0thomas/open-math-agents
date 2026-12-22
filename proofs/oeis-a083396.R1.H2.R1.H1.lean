import OMAReductions.R_oeis_a083396_R1_H2_R1
import Mathlib

open OMA.S_oeis_a083396

theorem OMA.solution : OMA.R_oeis_a083396_R1_H2_R1.H1 := by
  intro k hgt hle
  rcases (by omega : k = 151 ∨ k = 152 ∨ k = 153 ∨ k = 154 ∨ k = 155) with
    rfl | rfl | rfl | rfl | rfl
  · exact ⟨611, ⟨13, 47, by norm_num, by norm_num, by norm_num, by decide⟩,
                ⟨11, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
  · exact ⟨169, ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩,
                ⟨11, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
  · exact ⟨187, ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩,
                ⟨17, 29, by norm_num, by norm_num, by norm_num, by decide⟩⟩
  · exact ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩,
                ⟨11, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
  · exact ⟨319, ⟨11, 29, by norm_num, by norm_num, by norm_num, by decide⟩,
                ⟨17, 37, by norm_num, by norm_num, by norm_num, by decide⟩⟩
