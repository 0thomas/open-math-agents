import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1

-- Credit: @TurtlesMaster1
theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro n hn _ _ _ _ _ _ hbig
  exfalso
  have hpow : 10 ^ 3 ≤ 10 ^ 2600000000 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have h1000 : 301 < 10 ^ 3 := by norm_num
  by_cases hn0 : n = 0
  · subst hn0
    simp only [Nat.primeFactors_zero, Finset.card_empty] at hbig
    exact Nat.not_le_of_lt (lt_of_lt_of_le (by norm_num : 0 < 10 ^ 3) hpow) hbig
  · have hsub : n.primeFactors ⊆ Finset.range (n + 1) := fun p hp =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.dvd_of_mem_primeFactors hp)))
    have hcard : n.primeFactors.card ≤ 301 :=
      le_trans (by simpa [Finset.card_range] using Finset.card_le_card hsub) (Nat.add_le_add_right hn 1)
    exact Nat.not_le_of_lt (lt_of_le_of_lt hcard (lt_of_lt_of_le h1000 hpow)) hbig
