import OMAReductions.R_Erdos588_erdos_588_R1_H1_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos588_erdos_588_R1_H1_R2_H2_R1.H2 := by
  classical
  intro α I _ _ D P cover
  let C := fun i : I => D.filter (P i)
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => (C j).card) Finset.univ_nonempty
  refine ⟨i, ?_⟩
  calc
    D.card ≤ (Finset.univ.biUnion C).card := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨j, hj⟩ := cover x hx
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hx, hj⟩⟩
    _ ≤ ∑ j, (C j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j : I, (C i).card := Finset.sum_le_sum hi
    _ = Fintype.card I * (D.filter (P i)).card := by simp [C]
