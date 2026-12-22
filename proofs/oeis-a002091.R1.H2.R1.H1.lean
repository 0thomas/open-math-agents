import OMAReductions.R_oeis_a002091_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a002091_R1_H2_R1.H1 := by
  constructor
  · intro k hk _ hshift
    rcases hshift with h4 | h6
    · exact ⟨2, k - 4, Nat.prime_two, h4, by omega⟩
    · exact ⟨3, k - 6, Nat.prime_three, h6, by omega⟩
  · intro k hk1 hk2 hodd h4 h6
    rcases hodd with ⟨m, rfl⟩
    have hm1 : 150 ≤ m := by omega
    have hm2 : m ≤ 159 := by omega
    interval_cases m
    · exact ⟨19, 263, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, 293, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨11, 283, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, 293, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, 283, by norm_num, by norm_num, by norm_num⟩
    · exfalso; apply h4; norm_num
    · exfalso; apply h6; norm_num
    · exfalso; apply h4; norm_num
    · exfalso; apply h4; norm_num
    · exfalso; apply h6; norm_num
