import OMAReductions.R_Erdos544_erdos_544_parts_ii_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos544_erdos_544_parts_ii_R1_H2_R2.H1 := by
  classical
  intro n d k ramsey G ht D hd
  have hsize : n ≤ Dᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨T, hT, hc⟩ := Finset.exists_subset_card_eq hsize
  let f := T.orderEmbOfFin hc
  obtain ⟨A, ha, hi⟩ := ramsey (G.comap f) (fun u v w => ht (f u) (f v) (f w))
  refine ⟨A.map f.toEmbedding, by rw [Finset.card_map, ha], ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_compl.mp (hT (T.orderEmbOfFin_mem hc i))
  · intro x hx y hy
    obtain ⟨i, hiA, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, hjA, rfl⟩ := Finset.mem_map.mp hy
    exact hi i hiA j hjA
