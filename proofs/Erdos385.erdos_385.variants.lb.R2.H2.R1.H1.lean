import OMAReductions.R_Erdos385_erdos_385_variants_lb_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos385_erdos_385_variants_lb_R2_H2_R1.H1 := by
  intro p q n hp hq hpq hn
  have hprod : 1 < p * q := one_lt_mul_of_lt_of_le hp.one_lt hq.one_lt.le
  have hc : (p * q).Composite :=
    ⟨by omega, Nat.not_prime_mul hp.ne_one hq.ne_one⟩
  have hmin : p ≤ (p * q).minFac := by
    refine (Nat.le_minFac.mpr ?_).resolve_left hprod.ne'
    intro r hr hd
    rcases hr.dvd_mul.mp hd with h | h
    · exact ((Nat.prime_dvd_prime_iff_eq hr hp).mp h).symm.le
    · exact hpq.trans ((Nat.prime_dvd_prime_iff_eq hr hq).mp h).symm.le
  unfold Erdos385.F
  refine (Nat.add_le_add_left hmin (p * q)).trans (le_csSup ?_ ⟨p * q, hn, hc, rfl⟩)
  refine ⟨n + n, ?_⟩
  rintro _ ⟨m, hm, hmc, rfl⟩
  exact Nat.add_le_add hm.le ((Nat.minFac_le (by have := hmc.1; omega)).trans hm.le)
