import OMAReductions.R_oeis_a006450_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a006450_R1_H2_R1.H1 := by
  intro a b n ha hb hn hlt
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1R : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n + 1 by omega)
  have hexp : (0 : ℝ) < (n : ℝ) * ((n + 1 : ℕ) : ℝ) := mul_pos hnR hn1R
  have hltR : ((a : ℝ) ^ n) < ((b : ℝ) ^ (n + 1)) := by exact_mod_cast hlt
  by_contra! hge
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hbR.le _) hge hexp.le
  rw [← Real.rpow_mul hbR.le, ← Real.rpow_mul haR.le] at hpow
  have he1 : (1 / (n : ℝ)) * ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) = ((n + 1 : ℕ) : ℝ) := by
    field_simp [hnR.ne']
  have he2 : (1 / ((n + 1 : ℕ) : ℝ)) * ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) = (n : ℝ) := by
    field_simp [hn1R.ne']
  rw [he1, he2, Real.rpow_natCast, Real.rpow_natCast] at hpow
  linarith
