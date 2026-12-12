import OMAReductions.R_Erdos19_erdos_19_variants_large_n_R1

namespace OMA.R_Erdos19_erdos_19_variants_large_n_R1_H2_R2

open Finset Filter

-- The normalized incidence vectors 1_A / |A|, translated by the uniform
-- distribution, have strictly negative mutual inner products in dimension n-1.
def H1 : Prop :=
  ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    (∀ A ∈ L, n < A.card * A.card) →
    (∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1) → L.card ≤ n

-- Only color the small blocks. Control how many large blocks can
-- simultaneously see every color in a given nonempty palette.
def H2 : Prop :=
  ∀ᶠ n in atTop, ∀ K : Finset (Finset (Fin n)),
    let L := K.filter fun A => n < A.card * A.card
    (∀ A ∈ K, 2 ≤ A.card) → (L).Nonempty →
    (∀ i j : Fin n, i ≠ j → ∃! A, A ∈ K ∧ i ∈ A ∧ j ∈ A) →
    ∃ c : ↥(K \ L) → Fin n,
      (∀ A B : ↥(K \ L), A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) ∧
      ∀ T : Finset (Fin n), T.Nonempty → ∀ S : Finset ↥(L),
        (∀ A ∈ S, ∀ i ∈ T, ∃ B : ↥(K \ L), c B = i ∧ (A.val ∩ B.val).Nonempty) → S.card + T.card ≤ n

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_variants_large_n_R1.H2 := by
  classical
  intro bound small
  filter_upwards [small] with n hn K hs hb hp
  let L := K.filter fun A => n < A.card * A.card
  obtain ⟨A, ha, hsize⟩ := hb
  obtain ⟨c, hc, hexp⟩ := hn K hs ⟨A, mem_filter.mpr ⟨ha, hsize⟩⟩ hp
  have hL : (L).card ≤ n := by
    apply bound n _ (fun B hB => (mem_filter.mp hB).2)
    intro B hB C hC hne
    apply card_le_one.mpr
    intro i hi j hj
    by_contra hij
    obtain ⟨_, _, hu⟩ := hp i j hij
    exact hne ((hu B ⟨(mem_filter.mp hB).1, (mem_inter.mp hi).1,
      (mem_inter.mp hj).1⟩).trans (hu C ⟨(mem_filter.mp hC).1,
      (mem_inter.mp hi).2, (mem_inter.mp hj).2⟩).symm)
  let t (B : ↥(L)) := univ.filter fun i => ¬ ∃ C : ↥(K \ L), c C = i ∧ (B.val ∩ C.val).Nonempty
  have hall : ∀ S : Finset ↥(L), S.card ≤ (S.biUnion t).card := by
    intro S
    let T := (S.biUnion t)ᶜ
    have ht : T.card + (S.biUnion t).card = n := by
      simp [T, card_compl_add_card]
    by_cases h : T.Nonempty
    · have hst := hexp T h S (by
        intro B hB i hi
        by_contra hnot
        exact mem_compl.mp hi (mem_biUnion.mpr
          ⟨B, hB, mem_filter.mpr ⟨mem_univ _, hnot⟩⟩))
      omega
    · have hz := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)
      have hsn : S.card ≤ (L).card := by
        simpa using card_le_univ S
      omega
  obtain ⟨f, hf, ht⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  have cross (B : ↥(L)) (C : ↥(K \ L))
      (h : (B.val ∩ C.val).Nonempty) : f B ≠ c C :=
    fun he => (mem_filter.mp (ht B)).2 ⟨C, he.symm, h⟩
  refine ⟨fun B => if h : B.val ∈ L then f ⟨B.val, h⟩
    else c ⟨B.val, mem_sdiff.mpr ⟨B.property, h⟩⟩, ?_⟩
  intro B C hne h
  dsimp only
  split_ifs with hB hC hC
  · exact fun e => hne (Subtype.ext (congrArg (fun D : ↥L => D.val) (hf e)))
  · exact cross _ _ h
  · exact (cross _ _ (by rw [inter_comm]; exact h)).symm
  · exact hc _ _ (fun e => hne (Subtype.ext (congrArg (fun D : ↥(K \ L) => D.val) e))) h

end OMA.R_Erdos19_erdos_19_variants_large_n_R1_H2_R2
