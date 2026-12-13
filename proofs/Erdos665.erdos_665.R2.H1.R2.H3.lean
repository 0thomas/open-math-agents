import OMAReductions.R_Erdos665_erdos_665_R2_H1_R2

open Finset

theorem OMA.solution : OMA.R_Erdos665_erdos_665_R2_H1_R2.H3 := by
  classical
  intro P L _ F K
  choose E sub size using fun l : L =>
    exists_subset_card_eq (Nat.sub_le (F l).card K)
  refine ⟨univ.biUnion E, ?_, fun l => ?_⟩
  · exact (card_biUnion_le).trans (le_of_eq (sum_congr rfl fun l _ => size l))
  · have incl : F l \ univ.biUnion E ⊆ F l \ E l := by
      intro x hx
      obtain ⟨hF, hD⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨hF, fun h => hD (mem_biUnion.mpr ⟨l, mem_univ l, h⟩)⟩
    refine (card_le_card incl).trans ?_
    rw [card_sdiff_of_subset (sub l), size l]
    omega
