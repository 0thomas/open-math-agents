import OMAReductions.R_oeis_a071824_R1_H2_R1
import Mathlib

open OMA.S_oeis_a071824

private lemma half_sub_lt_neg_sqrt_iff (A n : ℕ) :
    (A : ℝ) - (n : ℝ) / 2 < -Real.sqrt (n : ℝ) ↔ 2 * A < n ∧ 4 * n < (n - 2 * A) ^ 2 := by
  have hsq_nonneg : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg (n : ℝ)
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  constructor
  · intro h
    have hposR : 2 * Real.sqrt (n : ℝ) < (n : ℝ) - 2 * (A : ℝ) := by linarith
    have hltN : 2 * A < n := by
      have : (2 * (A : ℝ)) < (n : ℝ) := by linarith
      exact_mod_cast this
    refine ⟨hltN, ?_⟩
    have hcast : ((n - 2 * A : ℕ) : ℝ) = (n : ℝ) - 2 * (A : ℝ) := by
      rw [Nat.cast_sub hltN.le, Nat.cast_mul, Nat.cast_ofNat]
    have hsqlt : (2 * Real.sqrt (n : ℝ)) ^ 2 < ((n - 2 * A : ℕ) : ℝ) ^ 2 := by
      rw [hcast]
      nlinarith
    have h4n : (4 * (n : ℝ)) < ((n - 2 * A : ℕ) : ℝ) ^ 2 := by nlinarith
    exact_mod_cast h4n
  · rintro ⟨hltN, h4n⟩
    have hcast : ((n - 2 * A : ℕ) : ℝ) = (n : ℝ) - 2 * (A : ℝ) := by
      rw [Nat.cast_sub hltN.le, Nat.cast_mul, Nat.cast_ofNat]
    have h4nR : (2 * Real.sqrt (n : ℝ)) ^ 2 < ((n : ℝ) - 2 * (A : ℝ)) ^ 2 := by
      have h1 : (4 * (n : ℝ)) < (((n - 2 * A) ^ 2 : ℕ) : ℝ) := by exact_mod_cast h4n
      rw [Nat.cast_pow, hcast] at h1
      nlinarith
    have hdiff_pos : 0 < (n : ℝ) - 2 * (A : ℝ) := by
      have : (2 * (A : ℝ)) < (n : ℝ) := by exact_mod_cast hltN
      linarith
    have hlt2 : 2 * Real.sqrt (n : ℝ) < (n : ℝ) - 2 * (A : ℝ) := by nlinarith
    linarith

private lemma sub_half_gt_sqrt_iff (B n : ℕ) :
    (B : ℝ) - (n : ℝ) / 2 > Real.sqrt (n : ℝ) ↔ n < 2 * B ∧ 4 * n < (2 * B - n) ^ 2 := by
  have hsq_nonneg : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg (n : ℝ)
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  constructor
  · intro h
    have hposR : 2 * Real.sqrt (n : ℝ) < 2 * (B : ℝ) - (n : ℝ) := by linarith
    have hltN : n < 2 * B := by
      have : (n : ℝ) < 2 * (B : ℝ) := by linarith
      exact_mod_cast this
    refine ⟨hltN, ?_⟩
    have hcast : ((2 * B - n : ℕ) : ℝ) = 2 * (B : ℝ) - (n : ℝ) := by
      rw [Nat.cast_sub hltN.le, Nat.cast_mul, Nat.cast_ofNat]
    have h4n : (4 * (n : ℝ)) < ((2 * B - n : ℕ) : ℝ) ^ 2 := by
      rw [hcast]
      nlinarith
    exact_mod_cast h4n
  · rintro ⟨hltN, h4n⟩
    have hcast : ((2 * B - n : ℕ) : ℝ) = 2 * (B : ℝ) - (n : ℝ) := by
      rw [Nat.cast_sub hltN.le, Nat.cast_mul, Nat.cast_ofNat]
    have h4nR : (2 * Real.sqrt (n : ℝ)) ^ 2 < (2 * (B : ℝ) - (n : ℝ)) ^ 2 := by
      have h1 : (4 * (n : ℝ)) < (((2 * B - n) ^ 2 : ℕ) : ℝ) := by exact_mod_cast h4n
      rw [Nat.cast_pow, hcast] at h1
      nlinarith
    have hdiff_pos : 0 < 2 * (B : ℝ) - (n : ℝ) := by
      have : (n : ℝ) < 2 * (B : ℝ) := by exact_mod_cast hltN
      linarith
    have hlt2 : 2 * Real.sqrt (n : ℝ) < 2 * (B : ℝ) - (n : ℝ) := by nlinarith
    linarith

theorem OMA.solution : OMA.R_oeis_a071824_R1_H2_R1.H1 := by
  intro n
  rw [half_sub_lt_neg_sqrt_iff, sub_half_gt_sqrt_iff]
  tauto
