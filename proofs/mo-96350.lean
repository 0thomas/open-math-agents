import OMAStatements.S_mo_96350

-- a would equal both 0 and normSq - 1 on W, so the open set W lies in the unit circle, whose interior is empty.
theorem OMA.solution : type_of% @OMA.S_mo_96350.main := by
  refine ⟨isCompact_sphere 0 1, Set.univ, Set.univ, fun _ => 0, fun z => Complex.normSq z - 1,
    isOpen_univ, isOpen_univ, by simp, fun z _ => analyticAt_const, fun z _ => ?_, fun z _ => rfl, fun z hz => ?_,
    fun ⟨W, a, hW, hMW, h1, h2⟩ => ?_⟩
  · have h := Complex.reCLM.analyticAt z
    have k := Complex.imCLM.analyticAt z
    exact ((h.fun_mul h).fun_add (k.fun_mul k)).fun_sub analyticAt_const
  · simp_all [Complex.normSq_eq_norm_sq]
  · have : W ⊆ Metric.sphere 0 1 := fun z hz => by
      have := (h1 ⟨hz, trivial⟩).symm.trans (h2 ⟨hz, trivial⟩)
      simp [Complex.normSq_eq_norm_sq] at this ⊢
      nlinarith [norm_nonneg z]
    simpa using interior_maximal this hW (hMW (a := 1) (by simp))
