import OMAReductions.R_oeis_a085331_R1_H2_R1
import Mathlib

private lemma pow10_mod7 : ∀ m : ℕ, 10 ^ (6 * m + 1) % 7 = 3
  | 0 => by decide
  | m + 1 => by
    have ih := pow10_mod7 m
    have heq : 6 * (m + 1) + 1 = (6 * m + 1) + 6 := by omega
    rw [heq, pow_add, Nat.mul_mod, ih]
    decide

private lemma pow10_mod13 : ∀ m : ℕ, 10 ^ (6 * m + 4) % 13 = 3
  | 0 => by decide
  | m + 1 => by
    have ih := pow10_mod13 m
    have heq : 6 * (m + 1) + 4 = (6 * m + 4) + 6 := by omega
    rw [heq, pow_add, Nat.mul_mod, ih]
    decide

theorem OMA.solution : OMA.R_oeis_a085331_R1_H2_R1.H1 := by
  constructor
  · intro h
    apply Set.infinite_of_forall_exists_gt
    intro B
    obtain ⟨j, hjB, _, hp⟩ := h B
    exact ⟨j, hp, hjB⟩
  · intro hinf B
    obtain ⟨j, hp_mem, hjgt⟩ := hinf.exists_gt (max B 1)
    have hp : (10 ^ j - 3).Prime := hp_mem
    have hjB : B < j := lt_of_le_of_lt (le_max_left B 1) hjgt
    have hj2 : 2 ≤ j := by
      have : 1 < j := lt_of_le_of_lt (le_max_right B 1) hjgt
      omega
    have h100 : 100 ≤ 10 ^ j := by
      calc 100 = 10 ^ 2 := by norm_num
        _ ≤ 10 ^ j := Nat.pow_le_pow_right (by norm_num) hj2
    refine ⟨j, hjB, ?_, hp⟩
    intro hmod3
    rcases (by omega : j % 6 = 1 ∨ j % 6 = 4) with h6_1 | h6_4
    · have hj_eq : j = 6 * (j / 6) + 1 := by omega
      have hmod7 : (10 ^ j - 3) % 7 = 0 := by
        have hp7 : 10 ^ j % 7 = 3 := by rw [hj_eq]; exact pow10_mod7 (j / 6)
        omega
      have hdvd7 : 7 ∣ 10 ^ j - 3 := Nat.dvd_of_mod_eq_zero hmod7
      rcases hp.eq_one_or_self_of_dvd 7 hdvd7 with h1 | h7 <;> omega
    · have hj_eq : j = 6 * (j / 6) + 4 := by omega
      have hmod13 : (10 ^ j - 3) % 13 = 0 := by
        have hp13 : 10 ^ j % 13 = 3 := by rw [hj_eq]; exact pow10_mod13 (j / 6)
        omega
      have hdvd13 : 13 ∣ 10 ^ j - 3 := Nat.dvd_of_mod_eq_zero hmod13
      rcases hp.eq_one_or_self_of_dvd 13 hdvd13 with h1 | h13 <;> omega
