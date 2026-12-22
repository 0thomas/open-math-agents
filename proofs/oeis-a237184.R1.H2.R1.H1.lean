import OMAReductions.R_oeis_a237184_R1_H2_R1
import Mathlib

private lemma tot_mul_prime {a r : ℕ} (hcop : Nat.Coprime a r) (hr : r.Prime) :
    Nat.totient (a * r) = Nat.totient a * (r - 1) := by
  rw [Nat.totient_mul hcop, Nat.totient_prime hr]

private lemma hp_7 : (7 : ℕ).Prime ∧ (Nat.totient (7 + 1) - 1).Prime := by decide
private lemma hp_11 : (11 : ℕ).Prime ∧ (Nat.totient (11 + 1) - 1).Prime := by decide
private lemma hp_13 : (13 : ℕ).Prime ∧ (Nat.totient (13 + 1) - 1).Prime := by decide
private lemma hp_17 : (17 : ℕ).Prime ∧ (Nat.totient (17 + 1) - 1).Prime := by decide
private lemma hp_19 : (19 : ℕ).Prime ∧ (Nat.totient (19 + 1) - 1).Prime := by decide
private lemma hp_23 : (23 : ℕ).Prime ∧ (Nat.totient (23 + 1) - 1).Prime := by decide
private lemma hp_41 : (41 : ℕ).Prime ∧ (Nat.totient (41 + 1) - 1).Prime := by decide
private lemma hp_89 : (89 : ℕ).Prime ∧ (Nat.totient (89 + 1) - 1).Prime := by decide

private lemma hp_163 : (163 : ℕ).Prime ∧ (Nat.totient (163 + 1) - 1).Prime := by
  refine ⟨by norm_num, ?_⟩
  rw [show 163 + 1 = 4 * 41 by rfl, tot_mul_prime (by decide) (by norm_num)]
  have h4 : Nat.totient 4 = 2 := by decide
  rw [h4]; norm_num

private lemma hp_181 : (181 : ℕ).Prime ∧ (Nat.totient (181 + 1) - 1).Prime := by
  refine ⟨by norm_num, ?_⟩
  rw [show 181 + 1 = 14 * 13 by rfl, tot_mul_prime (by decide) (by norm_num)]
  have h14 : Nat.totient 14 = 6 := by decide
  rw [h14]; norm_num

private lemma hq_677 : (677 : ℕ).Prime ∧ (Nat.totient (677 - 1) + 1).Prime := by
  refine ⟨by norm_num, ?_⟩
  rw [show 677 - 1 = 4 * 13 ^ 2 by rfl, Nat.totient_mul (by decide),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 13) (by decide : 0 < 2)]
  have h4 : Nat.totient 4 = 2 := by decide
  rw [h4]; norm_num

private lemma hq_701 : (701 : ℕ).Prime ∧ (Nat.totient (701 - 1) + 1).Prime := by
  refine ⟨by norm_num, ?_⟩
  rw [show 701 - 1 = 100 * 7 by rfl, tot_mul_prime (by decide) (by norm_num),
    show (100 : ℕ) = 4 * 5 ^ 2 by rfl, Nat.totient_mul (by decide),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 5) (by decide : 0 < 2)]
  have h4 : Nat.totient 4 = 2 := by decide
  rw [h4]; norm_num

private lemma hq_853 : (853 : ℕ).Prime ∧ (Nat.totient (853 - 1) + 1).Prime := by
  refine ⟨by norm_num, ?_⟩
  rw [show 853 - 1 = 12 * 71 by rfl, tot_mul_prime (by decide) (by norm_num)]
  have h12 : Nat.totient 12 = 4 := by decide
  rw [h12]; norm_num

private lemma hq_983 : (983 : ℕ).Prime ∧ (Nat.totient (983 - 1) + 1).Prime := by
  refine ⟨by norm_num, ?_⟩
  rw [show 983 - 1 = 2 * 491 by rfl, tot_mul_prime (by decide) (by norm_num)]
  have h2 : Nat.totient 2 = 1 := by decide
  rw [h2]; norm_num

private lemma hq_991 : (991 : ℕ).Prime ∧ (Nat.totient (991 - 1) + 1).Prime := by
  refine ⟨by norm_num, ?_⟩
  rw [show 991 - 1 = 90 * 11 by rfl, tot_mul_prime (by decide) (by norm_num),
    show (90 : ℕ) = 18 * 5 by rfl, tot_mul_prime (by decide) (by norm_num)]
  have h18 : Nat.totient 18 = 6 := by decide
  rw [h18]; norm_num

private lemma hq_1019 : (1019 : ℕ).Prime ∧ (Nat.totient (1019 - 1) + 1).Prime := by
  refine ⟨by norm_num, ?_⟩
  rw [show 1019 - 1 = 2 * 509 by rfl, tot_mul_prime (by decide) (by norm_num)]
  have h2 : Nat.totient 2 = 1 := by decide
  rw [h2]; norm_num

private lemma hq_1021 : (1021 : ℕ).Prime ∧ (Nat.totient (1021 - 1) + 1).Prime := by
  refine ⟨by norm_num, ?_⟩
  rw [show 1021 - 1 = 60 * 17 by rfl, tot_mul_prime (by decide) (by norm_num),
    show (60 : ℕ) = 12 * 5 by rfl, tot_mul_prime (by decide) (by norm_num)]
  have h12 : Nat.totient 12 = 4 := by decide
  rw [h12]; norm_num

private lemma hq_1031 : (1031 : ℕ).Prime ∧ (Nat.totient (1031 - 1) + 1).Prime := by
  refine ⟨by norm_num, ?_⟩
  rw [show 1031 - 1 = 10 * 103 by rfl, tot_mul_prime (by decide) (by norm_num)]
  have h10 : Nat.totient 10 = 4 := by decide
  rw [h10]; norm_num

private lemma hq_1033 : (1033 : ℕ).Prime ∧ (Nat.totient (1033 - 1) + 1).Prime := by
  refine ⟨by norm_num, ?_⟩
  rw [show 1033 - 1 = 24 * 43 by rfl, tot_mul_prime (by decide) (by norm_num)]
  have h24 : Nat.totient 24 = 8 := by decide
  rw [h24]; norm_num

theorem OMA.solution : OMA.R_oeis_a237184_R1_H2_R1.H1 := by
  intro n _ hlo hhi
  interval_cases n
  · exact ⟨41, 983, hp_41.1, hq_983.1, by decide, hp_41.2, hq_983.2⟩
  · exact ⟨17, 991, hp_17.1, hq_991.1, by decide, hp_17.2, hq_991.2⟩
  · exact ⟨7, 1019, hp_7.1, hq_1019.1, by decide, hp_7.2, hq_1019.2⟩
  · exact ⟨163, 701, hp_163.1, hq_701.1, by decide, hp_163.2, hq_701.2⟩
  · exact ⟨7, 1021, hp_7.1, hq_1021.1, by decide, hp_7.2, hq_1021.2⟩
  · exact ⟨19, 991, hp_19.1, hq_991.1, by decide, hp_19.2, hq_991.2⟩
  · exact ⟨11, 1019, hp_11.1, hq_1019.1, by decide, hp_11.2, hq_1019.2⟩
  · exact ⟨89, 853, hp_89.1, hq_853.1, by decide, hp_89.2, hq_853.2⟩
  · exact ⟨11, 1021, hp_11.1, hq_1021.1, by decide, hp_11.2, hq_1021.2⟩
  · exact ⟨7, 1019, hp_7.1, hq_1019.1, by decide, hp_7.2, hq_1019.2⟩
  · exact ⟨13, 1021, hp_13.1, hq_1021.1, by decide, hp_13.2, hq_1021.2⟩
  · exact ⟨7, 1021, hp_7.1, hq_1021.1, by decide, hp_7.2, hq_1021.2⟩
  · exact ⟨17, 1019, hp_17.1, hq_1019.1, by decide, hp_17.2, hq_1019.2⟩
  · exact ⟨23, 991, hp_23.1, hq_991.1, by decide, hp_23.2, hq_991.2⟩
  · exact ⟨7, 1031, hp_7.1, hq_1031.1, by decide, hp_7.2, hq_1031.2⟩
  · exact ⟨181, 677, hp_181.1, hq_677.1, by decide, hp_181.2, hq_677.2⟩
  · exact ⟨7, 1033, hp_7.1, hq_1033.1, by decide, hp_7.2, hq_1033.2⟩
