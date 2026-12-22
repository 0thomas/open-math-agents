import OMAStatements.S_mo_253675
-- S is a countable dense subset of [0,1]: every tube around S contains [0,1], so its volume is at least 1.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253675.main) := fun h => by
  let k := @isCompact_Icc ℝ _ _ _ 0 1
  let ⟨S, a, b, c⟩ := k.isSeparable.exists_countable_dense_subset
  let ⟨C, d, e, f, g⟩ := h S (k.isBounded.subset a) b.dimH_zero
  have i : 0 < e/(C*e+2) := by positivity
  have := (MeasureTheory.measure_mono fun y j => Metric.mem_closure_iff.1 (c j) _ i).trans (g _ i (div_lt_self f (by nlinarith)))
  simp [field] at this
  linarith
