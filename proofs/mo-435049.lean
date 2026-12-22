import OMAStatements.S_mo_435049

-- Plug L = 2(n-1)v/p, write v = (v^(1/e))^e with e = (n-1)/(n-2), monotonicity of rpow, then nlinarith.
theorem OMA.solution : type_of% @OMA.S_mo_435049.main := by
  intro n c v p hn hc hv hp h
  have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (0:ℝ) < n - 1 := by linarith
  have h2 : (0:ℝ) < n - 2 := by linarith
  have := h (2 * (n - 1) * v / p) (by positivity)
  rw [show 2 * v + 2 * (n - 1) * v / p * p = 2 * n * v by field_simp; ring, Real.mul_rpow (by positivity) hv.le, div_mul_eq_mul_div, div_le_iff₀ hp] at this
  rw [← Real.mul_rpow (by positivity) hp.le, ← Real.rpow_inv_rpow hv.le (by positivity : ((n:ℝ)-1)/(n-2) ≠ 0)]
  refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
  have hs : v ^ (((n:ℝ)-1)/(n-2))⁻¹ * v ^ ((n:ℝ)/(n-1)) = v * v := by
    rw [← Real.rpow_add hv, ← sq, ← Real.rpow_two]; congr 1; field_simp; ring
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [Real.rpow_pos_of_pos hv ((n:ℝ)/(n-1))]

