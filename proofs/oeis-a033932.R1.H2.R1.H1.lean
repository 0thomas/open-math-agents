import OMAReductions.R_oeis_a033932_R1_H2_R1
import Mathlib

open OMA.S_oeis_a033932

private lemma a_le_of_prime (n m : ℕ) (hm1 : 1 ≤ m) (hp : (n.factorial + m).Prime) :
    a n ≤ m :=
  Nat.sInf_le ⟨hm1, hp⟩

theorem OMA.solution : OMA.R_oeis_a033932_R1_H2_R1.H1 := by
  intro n hn hgt
  interval_cases n
  · have h := a_le_of_prime 0 1 (by decide) (by norm_num [Nat.factorial])
    omega
  · have h := a_le_of_prime 1 1 (by decide) (by norm_num [Nat.factorial])
    omega
  · have h := a_le_of_prime 2 1 (by decide) (by norm_num [Nat.factorial])
    omega
  · have h := a_le_of_prime 3 1 (by decide) (by norm_num [Nat.factorial])
    omega
  · have h := a_le_of_prime 4 5 (by decide) (by norm_num [Nat.factorial])
    omega
  · have h := a_le_of_prime 5 7 (by decide) (by norm_num [Nat.factorial])
    omega
  · have h := a_le_of_prime 6 7 (by decide) (by norm_num [Nat.factorial])
    omega
  · have h := a_le_of_prime 7 11 (by decide) (by norm_num [Nat.factorial])
    omega
  · have h := a_le_of_prime 8 23 (by decide) (by norm_num [Nat.factorial])
    omega
  · have h := a_le_of_prime 9 17 (by decide) (by norm_num [Nat.factorial])
    omega
