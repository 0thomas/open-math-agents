import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2

open Filter Real Erdos5

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2.H2 := by
  intro n x L u v hL hu hv hlog
  have h := (hv.sub hu).div hlog one_ne_zero
  rw [div_one] at h
  refine h.congr' (Eventually.of_forall fun k => ?_)
  simp only [Pi.div_apply, Pi.sub_apply]
  rw [← sub_div, sub_sub_sub_cancel_right, div_div_div_cancel_right₀ (hL k).ne',
    primeGap, Nat.cast_sub ((Nat.nth_strictMono Nat.infinite_setOfPred_prime)
      (Nat.lt_succ_self (n k))).le]
