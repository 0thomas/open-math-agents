import OMAReductions.R_oeis_a005278_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a005278_R1_H2_R1.H1 := by
  constructor
  · intro k hk hshift
    rcases hshift with h2 | h4 | h6
    · exact ⟨3, k - 2, Nat.prime_three, h2, by omega, by omega⟩
    · exact ⟨5, k - 4, by norm_num, h4, by omega, by omega⟩
    · exact ⟨7, k - 6, by norm_num, h6, by omega, by omega⟩
  · intro k hodd hnp hk1 hk2 h2 h4 h6
    rcases hodd with ⟨m, rfl⟩
    have hm1 : 5000 ≤ m := by omega
    have hm2 : m ≤ 5014 := by omega
    interval_cases m
    · exact ⟨29, 9973, by norm_num, by norm_num, by omega, by omega⟩
    · exact ⟨31, 9973, by norm_num, by norm_num, by omega, by omega⟩
    · exact ⟨83, 9923, by norm_num, by norm_num, by omega, by omega⟩
    · exfalso; apply hnp; norm_num
    · exfalso; apply hnp; norm_num
    · exfalso; apply h2; norm_num
    · exfalso; apply h4; norm_num
    · exfalso; apply h6; norm_num
    · exact ⟨11, 10007, by norm_num, by norm_num, by omega, by omega⟩
    · exact ⟨11, 10009, by norm_num, by norm_num, by omega, by omega⟩
    · exact ⟨13, 10009, by norm_num, by norm_num, by omega, by omega⟩
    · exact ⟨17, 10007, by norm_num, by norm_num, by omega, by omega⟩
    · exact ⟨17, 10009, by norm_num, by norm_num, by omega, by omega⟩
    · exact ⟨19, 10009, by norm_num, by norm_num, by omega, by omega⟩
    · exact ⟨23, 10007, by norm_num, by norm_num, by omega, by omega⟩
