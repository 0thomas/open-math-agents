import OMAReductions.R_oeis_a396570_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a396570_R1_H2_R1.H1 := by
  intro n hlo hhi hmod
  set q := n / 6
  have hq_lo : 834 ≤ q := by omega
  have hq_hi : q ≤ 863 := by omega
  have hn_eq : n = 6 * q + 2 := by omega
  rw [hn_eq]
  interval_cases q
  · exact ⟨73, 4933, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by decide, by norm_num⟩
  · exact ⟨43, 4969, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by decide, by norm_num⟩
  · exact ⟨7, 5011, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by decide, by norm_num⟩
  · exact ⟨13, 5011, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by decide, by norm_num⟩
  · exact ⟨7, 5023, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by decide, by norm_num⟩
  · exact ⟨13, 5023, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by decide, by norm_num⟩
  · exact ⟨19, 5023, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by decide, by norm_num⟩
  · exact ⟨829, 4219, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by decide, by norm_num⟩
  · exact ⟨31, 5023, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by decide, by norm_num⟩
  · exact ⟨271, 4789, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by decide, by norm_num⟩
  · exact ⟨43, 5023, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by decide, by norm_num⟩
  · exact ⟨61, 5011, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by decide, by norm_num⟩
  · exact ⟨109, 4969, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by decide, by norm_num⟩
  · exact ⟨61, 5023, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by decide, by norm_num⟩
  · exact ⟨571, 4519, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by decide, by norm_num⟩
  · exact ⟨73, 5023, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by decide, by norm_num⟩
  · exact ⟨313, 4789, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by decide, by norm_num⟩
  · exact ⟨7, 5101, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by decide, by norm_num⟩
  · exact ⟨13, 5101, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by decide, by norm_num⟩
  · exact ⟨19, 5101, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by decide, by norm_num⟩
  · exact ⟨103, 5023, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by decide, by norm_num⟩
  · exact ⟨31, 5101, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by decide, by norm_num⟩
  · exact ⟨349, 4789, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by decide, by norm_num⟩
  · exact ⟨43, 5101, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by decide, by norm_num⟩
  · exact ⟨139, 5011, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by decide, by norm_num⟩
  · exact ⟨433, 4723, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by decide, by norm_num⟩
  · exact ⟨61, 5101, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by decide, by norm_num⟩
  · exact ⟨199, 4969, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by decide, by norm_num⟩
  · exact ⟨73, 5101, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by decide, by norm_num⟩
  · exact ⟨661, 4519, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by decide, by norm_num⟩
