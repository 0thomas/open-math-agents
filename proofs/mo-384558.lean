import OMAStatements.S_mo_384558

theorem OMA.solution : type_of% @OMA.S_mo_384558.main := by
  intro K S _ _ _ e
  have hS : Infinite S := by
    let f : Option S → K := fun t => t.elim 0 fun s => (e s : K)
    have hf : Function.Surjective f := by
      intro y
      by_cases hy : y = 0
      · exact ⟨none,hy.symm⟩
      · exact ⟨some (e.symm (Units.mk0 y hy)), by simp [f]⟩
    exact ⟨fun h => (inferInstance : Infinite K).not_finite (Finite.of_surjective f hf)⟩
  refine ⟨hS,?_⟩
  intro n hn s
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq ((e s : Kˣ) : K) (Nat.pos_of_ne_zero hn)
  have h : z ≠ 0 := fun h => (e s).ne_zero (by rw [← hz,h,zero_pow hn])
  refine ⟨e.symm (Units.mk0 z h),?_⟩
  rw [e.apply_symm_apply]
  exact Units.ext hz
