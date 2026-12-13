import OMAReductions.R_Erdos544_erdos_544_parts_i_R2_H1_R2

open SimpleGraph Finset

theorem OMA.solution : OMA.R_Erdos544_erdos_544_parts_i_R2_H1_R2.H2 := by
  classical
  intro n t P B budget
  let G : SimpleGraph ↥P :=
    { Adj := fun a b => a ≠ b ∧ ∀ x, a.val ∈ B x → b.val ∉ B x
      symm := by
        constructor
        intro a b h
        exact ⟨h.1.symm, fun x hb ha => h.2 x ha hb⟩
      loopless := ⟨fun a h => h.1 rfl⟩ }
  suffices h : ¬ G.CliqueFree (t + 1) by
    unfold CliqueFree at h
    push Not at h
    obtain ⟨s, hs⟩ := h
    refine ⟨s.image Subtype.val, ?_, ?_, ?_⟩
    · intro a ha
      obtain ⟨v, _, rfl⟩ := mem_image.mp ha
      exact v.property
    · rw [card_image_of_injective _ Subtype.val_injective, hs.card_eq]
      omega
    · intro x a ha b hb ax bx
      obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hb
      by_contra ne
      exact (hs.isClique hu hv (fun e => ne (congrArg Subtype.val e))).2 x ax bx
  intro cf
  have ht : 0 < t := by
    by_contra! h
    have hz : t = 0 := by omega
    rw [hz, cliqueFree_one, ← Fintype.card_eq_zero_iff, Fintype.card_coe] at cf
    simp [cf] at budget
  have upper : 2 * t * G.edgeFinset.card ≤ (t - 1) * P.card ^ 2 := by
    have le := cf.card_edgeFinset_le
    dsimp only at le
    rw [Fintype.card_coe, ← card_edgeFinset_turanGraph] at le
    exact (Nat.mul_le_mul_left _ le).trans mul_card_edgeFinset_turanGraph_le
  let E := (univ : Finset (↥P × ↥P)).filter fun p => G.Adj p.1 p.2
  let f : ↥P × ↥P → Fin n × Fin n := fun p => (p.1.val, p.2.val)
  have cover : P.offDiag ⊆ E.image f ∪ univ.biUnion (fun x => (B x).offDiag) := by
    rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb,ne⟩ := mem_offDiag.mp hab
    by_cases h : ∃ x, a ∈ B x ∧ b ∈ B x
    · obtain ⟨x,ax,bx⟩ := h
      exact mem_union_right _ (mem_biUnion.mpr ⟨x, mem_univ _, mem_offDiag.mpr ⟨ax,bx,ne⟩⟩)
    · refine mem_union_left _ (mem_image.mpr ⟨(⟨a,ha⟩,⟨b,hb⟩), mem_filter.mpr
        ⟨mem_univ _, ?_⟩, rfl⟩)
      exact ⟨fun e => ne (congrArg Subtype.val e), fun x ax bx => h ⟨x,ax,bx⟩⟩
  have bound := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_biUnion_le))
  have he : E.card = 2 * G.edgeFinset.card := G.two_mul_card_edgeFinset.symm
  simp only [he, offDiag_card, ← Nat.mul_sub_one] at bound
  have lower : P.card ^ 2 ≤ 2 * G.edgeFinset.card +
      (P.card + ∑ x, (B x).card * ((B x).card - 1)) := by
    rw [sq]
    simp only [Nat.mul_sub_one] at bound ⊢
    omega
  have total := Nat.mul_le_mul_left t lower
  rw [mul_add, ← mul_assoc, mul_comm t 2] at total
  rw [Nat.sub_one_mul] at upper
  have := Nat.mul_le_mul_right (P.card ^ 2) ht
  omega
