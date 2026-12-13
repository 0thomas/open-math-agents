import OMAReductions.R_Erdos1152_erdos_1152_R1_H2_R1_H2_R1

open scoped BoundedContinuousFunction

theorem OMA.solution : OMA.R_Erdos1152_erdos_1152_R1_H2_R1_H2_R1.H1 := by
  intro g r hr A a ha
  let f : (↥(A : Set ℝ)) →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => a x - g x, continuous_of_discreteTopology⟩
  have hf : ‖f‖ < r := by
    apply (BoundedContinuousFunction.norm_lt_iff_of_compact hr).mpr
    intro x
    rw [Real.norm_eq_abs]
    exact ha x x.property
  obtain ⟨u, hu, he⟩ := f.exists_norm_eq_domRestrict_eq_of_closed A.finite_toSet.isClosed
  refine ⟨u + g, ?_, ?_⟩
  · rwa [dist_eq_norm, add_sub_cancel_right, hu]
  · intro x hx
    have hx' : u x = a x - g x :=
      DFunLike.congr_fun he ⟨x, hx⟩
    change u x + g x = a x
    rw [hx', sub_add_cancel]
