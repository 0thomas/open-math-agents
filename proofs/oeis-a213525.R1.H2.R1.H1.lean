import OMAReductions.R_oeis_a213525_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a213525_R1_H2_R1.H1 := by
  intro n hlo hhi
  interval_cases n
  · exact ⟨-5, 653, 8423, ⟨by omega, 0, by omega⟩, ⟨by omega, 47, by omega⟩, ⟨by omega, 602, by omega⟩, by norm_num⟩
  · exact ⟨9, 653, 8423, ⟨by omega, 1, by omega⟩, ⟨by omega, 47, by omega⟩, ⟨by omega, 602, by omega⟩, by norm_num⟩
  · exact ⟨135, 639, 8423, ⟨by omega, 10, by omega⟩, ⟨by omega, 46, by omega⟩, ⟨by omega, 602, by omega⟩, by norm_num⟩
  · exact ⟨37, 5539, 6379, ⟨by omega, 3, by omega⟩, ⟨by omega, 396, by omega⟩, ⟨by omega, 456, by omega⟩, by norm_num⟩
  · exact ⟨37, 4223, 7317, ⟨by omega, 3, by omega⟩, ⟨by omega, 302, by omega⟩, ⟨by omega, 523, by omega⟩, by norm_num⟩
  · exact ⟨23, 5217, 6645, ⟨by omega, 2, by omega⟩, ⟨by omega, 373, by omega⟩, ⟨by omega, 475, by omega⟩, by norm_num⟩
  · exact ⟨135, 4293, 7275, ⟨by omega, 10, by omega⟩, ⟨by omega, 307, by omega⟩, ⟨by omega, 520, by omega⟩, by norm_num⟩
  · exact ⟨65, 1353, 8339, ⟨by omega, 5, by omega⟩, ⟨by omega, 97, by omega⟩, ⟨by omega, 596, by omega⟩, by norm_num⟩
  · exact ⟨79, 5889, 6057, ⟨by omega, 6, by omega⟩, ⟨by omega, 421, by omega⟩, ⟨by omega, 433, by omega⟩, by norm_num⟩
  · exact ⟨23, 653, 8423, ⟨by omega, 2, by omega⟩, ⟨by omega, 47, by omega⟩, ⟨by omega, 602, by omega⟩, by norm_num⟩
  · exact ⟨247, 4167, 7345, ⟨by omega, 18, by omega⟩, ⟨by omega, 298, by omega⟩, ⟨by omega, 525, by omega⟩, by norm_num⟩
  · exact ⟨107, 807, 8409, ⟨by omega, 8, by omega⟩, ⟨by omega, 58, by omega⟩, ⟨by omega, 601, by omega⟩, by norm_num⟩
  · exact ⟨37, 5875, 6071, ⟨by omega, 3, by omega⟩, ⟨by omega, 420, by omega⟩, ⟨by omega, 434, by omega⟩, by norm_num⟩
  · exact ⟨37, 1731, 8269, ⟨by omega, 3, by omega⟩, ⟨by omega, 124, by omega⟩, ⟨by omega, 591, by omega⟩, by norm_num⟩
  · exact ⟨51, 4839, 6925, ⟨by omega, 4, by omega⟩, ⟨by omega, 346, by omega⟩, ⟨by omega, 495, by omega⟩, by norm_num⟩
