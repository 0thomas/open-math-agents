import OMAReductions.R_oeis_a033933_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a033933_R1_H2_R1.H1 := by
  intro n m hn1 hn2 hm
  interval_cases n
  · have h := hm.2 (show (Nat.factorial 3 - 1).Prime by norm_num [Nat.factorial]); omega
  · have h := hm.2 (show (Nat.factorial 4 - 1).Prime by norm_num [Nat.factorial]); omega
  · have h := hm.2 (show (Nat.factorial 5 - 7).Prime by norm_num [Nat.factorial]); omega
  · have h := hm.2 (show (Nat.factorial 6 - 1).Prime by norm_num [Nat.factorial]); omega
  · have h := hm.2 (show (Nat.factorial 7 - 1).Prime by norm_num [Nat.factorial]); omega
  · have h := hm.2 (show (Nat.factorial 8 - 31).Prime by norm_num [Nat.factorial]); omega
  · have h := hm.2 (show (Nat.factorial 9 - 13).Prime by norm_num [Nat.factorial]); omega
