import OMAStatements.S_arxiv_2603_02868

open OMA.S_arxiv_2603_02868

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_02868.main := by
  intro H J h
  have pointwise (x : UnitAddTorus (Fin 3)) :
      (∑ j : Fin 3, ∑ k : Fin 3,
        (H x j k * J x j k - H x j k * J x k j)) = 0 := by
    simp only [Finset.sum_sub_distrib]
    apply sub_eq_zero.mpr
    calc
      (∑ j : Fin 3, ∑ k : Fin 3, H x j k * J x j k) =
          ∑ j : Fin 3, ∑ k : Fin 3, H x k j * J x k j := Finset.sum_comm
      _ = ∑ j : Fin 3, ∑ k : Fin 3, H x j k * J x k j := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        rw [h x k j]
  simp only [pointwise, MeasureTheory.integral_zero]
