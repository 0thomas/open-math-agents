import OMAReductions.R_oeis_a059917_R1_H2_R1
import Mathlib

open OMA.S_oeis_a059917

private lemma odd_dvd_half_of_zmod_zero {n p : ℕ} (hp_odd : ¬ 2 ∣ p)
    (hz : ((3 : ZMod p) ^ (2 ^ n) + 1) = 0) : p ∣ a n := by
  have hdvd_num : p ∣ 3 ^ 2 ^ n + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    simpa using hz
  have h2_dvd : 2 ∣ 3 ^ 2 ^ n + 1 := by
    have hodd3 : Odd (3 ^ 2 ^ n) := Odd.pow ⟨1, by norm_num⟩
    rcases hodd3 with ⟨k, hk⟩
    exact ⟨k + 1, by omega⟩
  have hcop : Nat.Coprime p 2 :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hp_odd |>.symm
  unfold a
  obtain ⟨m, hm⟩ := h2_dvd
  have heq : (3 ^ 2 ^ n + 1) / 2 = m := by
    rw [hm, Nat.mul_div_right _ (by decide : 0 < 2)]
  rw [heq]
  rw [hm, Nat.mul_comm] at hdvd_num
  exact hcop.dvd_of_dvd_mul_right hdvd_num

private lemma not_prime_of_proper_dvd {n p : ℕ} (hp1 : 1 < p) (hlt : p < a n)
    (hdvd : p ∣ a n) : ¬ (a n).Prime := by
  intro hpr
  rcases (hpr.dvd_iff_eq hp1.ne').mp hdvd with rfl | _
  omega

private lemma iter_sq : ∀ (k : ℕ) {R : Type*} [CommSemiring R] (x : R),
    Nat.iterate (fun y : R => y * y) k x = x ^ (2 ^ k)
  | 0, _, _, x => by simp
  | k + 1, _, _, x => by
      rw [Function.iterate_succ_apply', iter_sq k x, ← pow_two, ← pow_mul, pow_succ]

theorem OMA.solution : OMA.R_oeis_a059917_R1_H2_R1.H1 := by
  have ha_big : ∀ n : ℕ, 15 ≤ n → 3 ^ 20 < a n := by
    intro n hn
    unfold a
    have h2n : 20 ≤ 2 ^ n := le_trans (by decide : 20 ≤ 2 ^ 15)
      (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
    have h3 : 3 ^ 20 * 3 ≤ 3 ^ 2 ^ n := by
      calc
        3 ^ 20 * 3 = 3 ^ 21 := rfl
        _ ≤ 3 ^ (2 ^ 15) := Nat.pow_le_pow_right (by decide) (by decide)
        _ ≤ 3 ^ (2 ^ n) := Nat.pow_le_pow_right (by decide)
            (Nat.pow_le_pow_right (by decide) hn)
    omega
  constructor
  · have hz15 : ((3 : ZMod 65537) ^ (2 ^ 15) + 1) = 0 := by
      rw [← iter_sq 15 (3 : ZMod 65537)]
      decide
    exact not_prime_of_proper_dvd (p := 65537) (by decide)
      (lt_trans (by decide : 65537 < 3 ^ 20) (ha_big 15 le_rfl))
      (odd_dvd_half_of_zmod_zero (by decide) hz15)
  · have hz19 : ((3 : ZMod 13631489) ^ (2 ^ 19) + 1) = 0 := by
      rw [← iter_sq 19 (3 : ZMod 13631489)]
      decide
    exact not_prime_of_proper_dvd (p := 13631489) (by decide)
      (lt_trans (by decide : 13631489 < 3 ^ 20) (ha_big 19 (by decide)))
      (odd_dvd_half_of_zmod_zero (by decide) hz19)
