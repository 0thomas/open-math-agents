import OMAReductions.R_oeis_a063793_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a063793_R1_H2_R1.H1 := by
  intro p q hq hodd r hqr hrp hrprime
  by_cases hmod : r % 2 = 1
  · exact hodd r hqr hrp hmod hrprime
  · have hdvd : 2 ∣ r := Nat.dvd_of_mod_eq_zero (by omega)
    have h2eq : 2 = r := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hrprime).mp hdvd
    have hq2 : 2 ≤ q := hq.two_le
    omega
