import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1

-- Credit: @TurtlesMaster1
theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro n hn _ _ _ _ _ _ hbig
  exfalso
  have hpow : 10 ^ 3 ≤ 10 ^ 2600000000 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1000 : 301 < 10 ^ 3 := by norm_num
  by_cases hn0 : n = 0
  · subst hn0
    simp only [Nat.primeFactors_zero, Finset.card_empty] at hbig
    omega
  · have hsub : n.primeFactors ⊆ Finset.range (n + 1) := fun p hp =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.dvd_of_mem_primeFactors hp)))
    have hcard : n.primeFactors.card ≤ n + 1 := by
      simpa [Finset.card_range] using Finset.card_le_card hsub
    omega
