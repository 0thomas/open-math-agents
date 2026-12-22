import OMAStatements.S_oeis_a369435
open PowerSeries OMA.S_oeis_a369435

-- With E the inverse of 1+n-n*exp, both sides equal (n+1) * n! * [t^n] (1+(exp-1)*E).
theorem OMA.solution : type_of% @OMA.S_oeis_a369435.main := by
  intro n
  have h := PowerSeries.mul_inv_cancel (1 + (n:ℚ⟦X⟧) - (n:ℚ⟦X⟧) * exp ℚ) (by simp)
  unfold A a
  generalize (_ : ℚ⟦X⟧)⁻¹ = E at *
  have u := (HahnSeries.ofPowerSeries_injective (Γ := ℤ)).ne (fun h => by simpa [coeff_one] using congr(coeff 1 $h) : exp ℚ ≠ 1)
  have k := congr(HahnSeries.ofPowerSeries ℤ ℚ $h)
  trans (n+1)*(n.factorial*coeff n (1+(exp ℚ-1)*E))
  · rw [show exp ℚ * E = C (n+1:ℚ) * (1+(exp ℚ-1)*E) - C (n:ℚ) by simp; linear_combination h, map_sub, coeff_C_mul, coeff_C]
    split_ifs with h <;> simp [h]
    ring
  · rw [← LaurentSeries.coeff_coe_powerSeries]
    congr
    simp at u k ⊢
    grind
