import OMAReductions.R_Erdos1087_erdos_1087_R2_H2_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1087_erdos_1087_R2_H2_R2_H2_R1.H1 := by
  intro δ hδ
  refine ⟨1 + δ⁻¹, by positivity, fun n => ?_⟩
  by_cases hn : n = 0
  · simp [hn, Real.zero_rpow hδ.ne']
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  calc
    _ = (harmonic n : ℝ) := by simp [harmonic]
    _ ≤ 1 + Real.log n := harmonic_le_one_add_log n
    _ ≤ (n : ℝ) ^ δ + (n : ℝ) ^ δ / δ :=
      add_le_add (Real.one_le_rpow hn1 hδ.le) (Real.log_le_rpow_div n.cast_nonneg hδ)
    _ = _ := by rw [div_eq_mul_inv, add_mul, one_mul, mul_comm δ⁻¹]
