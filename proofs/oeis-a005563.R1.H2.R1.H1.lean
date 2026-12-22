import OMAReductions.R_oeis_a005563_R1_H2_R1
import Mathlib

private lemma ne_sq_of_sandwich {n m s : ℕ} (hlo : s ^ 2 < m) (hhi : m < (s + 1) ^ 2) :
    n ^ 2 ≠ m := by
  intro heq
  rcases le_or_gt n s with h | h
  · have : n ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left h 2
    omega
  · have hge : s + 1 ≤ n := by omega
    have : (s + 1) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hge 2
    omega

theorem OMA.solution : OMA.R_oeis_a005563_R1_H2_R1.H1 := by
  constructor
  · intro n k hk1 hk2
    interval_cases k
    · exact ne_sq_of_sandwich (s := 200) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
    · exact ne_sq_of_sandwich (s := 602) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
    · exact ne_sq_of_sandwich (s := 1904) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
    · exact ne_sq_of_sandwich (s := 6317) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
    · exact ne_sq_of_sandwich (s := 21886) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
    · exact ne_sq_of_sandwich (s := 78911) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
    · exact ne_sq_of_sandwich (s := 295259) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
    · exact ne_sq_of_sandwich (s := 1143535) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
  · intro n k hk heq
    have h2dvd : 2 ∣ k.factorial := Nat.dvd_factorial (by omega) (by omega)
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | hodd
    · rcases h2dvd with ⟨t, ht⟩
      have hsq : (m + m) ^ 2 = 4 * (m * m) := by ring
      rw [hsq, ht] at heq
      omega
    · exact hodd
