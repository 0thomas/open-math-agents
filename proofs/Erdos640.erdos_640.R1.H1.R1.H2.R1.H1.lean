import OMAReductions.R_Erdos640_erdos_640_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos640_erdos_640_R1_H1_R1_H2_R1.H1 := by
  classical
  intro V fin U P hne
  let families : Set (Set (Set V)) :=
    {B | (∀ S ∈ B, S ⊆ U ∧ P S) ∧ B.Pairwise Disjoint}
  have start : families.Nonempty := ⟨∅, by simp [families]⟩
  obtain ⟨B, ⟨good, disj⟩, maximal⟩ := families.toFinite.exists_maximal start
  refine ⟨B, good, disj, ?_⟩
  intro S hS hp
  have extend : insert S B ∈ families := by
    constructor
    · intro T hT
      rcases Set.mem_insert_iff.mp hT with rfl | hT
      · exact ⟨hS.trans Set.diff_subset, hp⟩
      · exact good T hT
    · refine Set.pairwise_insert.mpr ⟨disj, ?_⟩
      intro T hT _
      have d : Disjoint S T := Set.disjoint_left.mpr fun x hx ht =>
        (hS hx).2 (Set.mem_sUnion.mpr ⟨T, hT, ht⟩)
      exact ⟨d, d.symm⟩
  have sub : insert S B ⊆ B := maximal extend (Set.subset_insert S B)
  obtain ⟨x, hx⟩ := hne S hp
  exact (hS hx).2 (Set.mem_sUnion.mpr ⟨S, sub (Set.mem_insert S B), hx⟩)
