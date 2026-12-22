import OMAStatements.S_mo_498811
open MeasureTheory Set OMA.S_mo_498811 intervalIntegral Real

-- Continuity, the range bound, the integral and the sampled values; one norm_num assembles all the clauses.
theorem OMA.solution : type_of% @OMA.S_mo_498811.main := by
  intro N hN
  have hc : Continuous (wave N) := by fun_prop [wave]
  have hr t : wave N t ∈ Ico 0 1 := by grind [wave, neg_one_le_cos, cos_le_one]
  have hi : ∫ t in (0 : ℝ)..1, wave N t = 1 / 2 := by
    have := sin_nat_mul_pi (2*N)
    unfold wave
    rw [integral_add (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp_all [hN.ne', mul_left_comm, mul_comm]
  have ht : timeRule N = 3 / 4 := by
    norm_num [timeRule, wave, mul_div_left_comm, hN.ne', ← mul_add]
  norm_num [hc, hr, hi, ht, valueRule, occupation, hc.measurable, preimage, integral_map hc.aemeasurable (by fun_prop : AEStronglyMeasurable (fun x => x) _), ← integral_of_le]
