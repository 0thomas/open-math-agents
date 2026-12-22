import OMAStatements.S_mse_4250823
-- The complex with ℚ in every degree and zero differential has homology ℚ everywhere, so no Euler term vanishes.

open CategoryTheory OMA.S_mse_4250823

theorem OMA.solution : type_of% @OMA.S_mse_4250823.main := by
  refine ⟨fun X ⟨a, b, h⟩ => summable_of_ne_finset_zero (s := .Icc a b) fun i j => ?_, ?_⟩
  · have := ModuleCat.isZero_iff_subsingleton.1 (h i (by simpa using j))
    simp [eulerTerm, Module.finrank_zero_of_subsingleton]
  have e i := (DerivedCategory.homologyFunctorFactors _ i).app { X _ := ModuleCat.of ℚ ℚ, d _ _ := 0 } ≪≫
    (ShortComplex.LeftHomologyData.ofZeros _ rfl rfl).homologyIso
  exact ⟨_, fun i => ⟨e i⟩, fun h => Set.infinite_univ (h.hasFiniteSupport_of_discreteTopology.subset fun i _ => by
    simp [eulerTerm]
    erw [(e i).toLinearEquiv.finrank_eq, Module.finrank_self]
    simp)⟩
