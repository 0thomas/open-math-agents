import OMAReductions.R_oeis_a067603_R1_H2_R1
import Mathlib

open OMA.S_oeis_a067603

theorem OMA.solution : OMA.R_oeis_a067603_R1_H2_R1.H1 := by
  intro n u _ heq
  have hp1 : nthPrime 1 = 2 := by
    unfold nthPrime
    exact Nat.nth_prime_zero_eq_two
  rw [hp1] at heq
  have hpar := congrArg (· % 2) heq
  rw [Nat.mul_assoc, Nat.mul_mod_right] at hpar
  norm_num at hpar
