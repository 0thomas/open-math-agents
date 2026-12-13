import OMAReductions.R_Erdos104_erdos_104_R2_H3_R2_H2_R1

open scoped EuclideanGeometry Classical
open Finset

theorem OMA.solution : OMA.R_Erdos104_erdos_104_R2_H3_R2_H2_R1.H1 := by
  intro P C T triples cap
  suffices aux : ∀ S ⊆ C, ∃ D ⊆ S, S.card ≤ 4 * D.card ∧
      ∀ c ∈ D, ∀ d ∈ D, c ≠ d → (T c ∩ T d).card ≤ 1 from
    aux C (Subset.refl _)
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro sub
    obtain rfl | ⟨c, hc⟩ := S.eq_empty_or_nonempty
    · exact ⟨∅, by simp⟩
    obtain ⟨inside, three⟩ := triples c (sub hc)
    let pairs := powersetCard 2 (T c)
    let others := fun p : Finset ℝ² => (S.filter fun d => p ⊆ T d).erase c
    have small : ∀ p ∈ pairs, (others p).card ≤ 1 := by
      intro p hp
      obtain ⟨hpc, two⟩ := mem_powersetCard.mp hp
      obtain ⟨x, y, ne, rfl⟩ := card_eq_two.mp two
      have hx := hpc (show x ∈ ({x,y} : Finset ℝ²) by simp)
      have hy := hpc (show y ∈ ({x,y} : Finset ℝ²) by simp)
      have bound : (S.filter fun d => ({x,y} : Finset ℝ²) ⊆ T d).card ≤ 2 := by
        refine le_trans (card_le_card ?_) (cap x (inside hx) y (inside hy) ne)
        intro d hd
        obtain ⟨hs, h⟩ := mem_filter.mp hd
        exact mem_filter.mpr ⟨sub hs, h (by simp), h (by simp)⟩
      unfold others
      rw [card_erase_of_mem (mem_filter.mpr ⟨hc, hpc⟩)]
      omega
    let B := insert c (pairs.biUnion others)
    have cost : B.card ≤ 4 := by
      have h := card_biUnion_le_card_mul pairs others 1 small
      have k : pairs.card = 3 := by
        unfold pairs
        rw [card_powersetCard, three]
        decide
      exact (card_insert_le _ _).trans (by omega)
    have bc : c ∈ B := mem_insert_self _ _
    have bs : B ⊆ S := by
      intro d hd
      obtain rfl | h := mem_insert.mp hd
      · exact hc
      obtain ⟨p, _, hp⟩ := mem_biUnion.mp h
      exact (mem_filter.mp (mem_erase.mp hp).2).1
    have strict : S \ B ⊂ S :=
      ⟨sdiff_subset, fun h => (mem_sdiff.mp (h hc)).2 bc⟩
    obtain ⟨D, ds, size, lin⟩ := ih _ strict (strict.1.trans sub)
    have fresh : c ∉ D := fun h => (mem_sdiff.mp (ds h)).2 bc
    have good : ∀ d ∈ D, (T c ∩ T d).card ≤ 1 := by
      intro d hd
      by_contra! big
      obtain ⟨p, hp, two⟩ := exists_subset_card_eq (show 2 ≤ (T c ∩ T d).card from big)
      obtain ⟨hs, out⟩ := mem_sdiff.mp (ds hd)
      apply out
      refine mem_insert_of_mem (mem_biUnion.mpr ⟨p, mem_powersetCard.mpr
        ⟨hp.trans inter_subset_left, two⟩, ?_⟩)
      exact mem_erase.mpr ⟨fun e => fresh (e ▸ hd),
        mem_filter.mpr ⟨hs, hp.trans inter_subset_right⟩⟩
    refine ⟨insert c D, insert_subset hc (ds.trans strict.1), ?_, ?_⟩
    · rw [card_insert_of_notMem fresh]
      have := card_sdiff_add_card_eq_card bs
      omega
    · intro a ha b hb ne
      rcases mem_insert.mp ha with rfl | haD <;> rcases mem_insert.mp hb with rfl | hbD
      · exact (ne rfl).elim
      · exact good _ hbD
      · rw [inter_comm]
        exact good _ haD
      · exact lin _ haD _ hbD ne
