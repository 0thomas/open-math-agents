import OMAReductions.R_oeis_a002981_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a002981_R1_H2_R1.H1 := by
  intro n hn1 hn2 hnp1 hnp2 hfn
  interval_cases n
  · norm_num [Nat.factorial]
  · exfalso; apply hnp1; norm_num
  · exfalso; apply hnp2; norm_num
  · exfalso; apply hnp1; norm_num
  · exfalso; revert hfn; norm_num [Nat.factorial]
  · exfalso; revert hfn; norm_num [Nat.factorial]
  · exfalso; apply hnp2; norm_num
  · exfalso; apply hnp1; norm_num
  · exfalso; apply hnp2; norm_num
  · exfalso; apply hnp1; norm_num
