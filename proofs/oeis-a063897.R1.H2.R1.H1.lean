import OMAReductions.R_oeis_a063897_R1_H2_R1
import Mathlib

open OMA.S_oeis_a063897

theorem OMA.solution : OMA.R_oeis_a063897_R1_H2_R1.H1 := by
  intro j n hjn
  unfold F
  have h1 : 2 ^ j ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hjn
  have h2 : 2 ^ 2 ^ j ≤ 2 ^ 2 ^ n := Nat.pow_le_pow_right (by decide) h1
  omega
