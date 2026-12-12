import OMAReductions.R_Erdos159_erdos_159_R4_H1_R1

open SimpleGraph

theorem OMA.solution : OMA.R_Erdos159_erdos_159_R4_H1_R1.H1 := by
  classical
  intro m n hm _hn G hG
  by_contra bad
  -- Each selection costs at most m in the scaled size of the remainder.
  have greedy (t : ℕ) (ht : t ≤ n) :
      ∃ (I : Finset (Fin m)) (S : Set (Fin m)), Gᶜ.IsNClique t I ∧
        (∀ x ∈ S, ∀ y ∈ I, Gᶜ.Adj x y) ∧ n * m ≤ t * m + n * S.ncard := by
    induction t with
    | zero =>
      refine ⟨∅, Set.univ, ⟨by simp [IsClique], rfl⟩, by simp, by simp⟩
    | succ t ih =>
      obtain ⟨I, S, hI, hS, hsize⟩ := ih (by omega)
      have hpos : 0 < S.ncard := by
        have hlt := Nat.mul_lt_mul_of_pos_right (show t < n by omega) hm
        by_contra! hz
        rw [show S.ncard = 0 by omega, Nat.mul_zero] at hsize
        omega
      let e : Fin S.ncard ≃ S := (Fintype.equivFinOfCardEq S.fintypeCard_eq_ncard).symm
      let f : Fin S.ncard ↪ Fin m := e.toEmbedding.trans (Function.Embedding.subtype _)
      let F := G.comap f
      have emb : F ↪g G := SimpleGraph.Embedding.comap f G
      have small : ¬ ∀ v : Fin S.ncard,
          m ≤ n * ({w | w = v ∨ F.Adj v w} : Set (Fin S.ncard)).ncard := by
        intro hall
        exact bad ⟨_, F, hpos, emb.isContained,
          fun h => hG (h.trans (SimpleGraph.Embedding.complEquiv emb).isContained), hall⟩
      obtain ⟨v, hv⟩ := not_forall.mp small
      let D : Set (Fin S.ncard) := {w | w = v ∨ F.Adj v w}
      have cost : n * D.ncard < m := Nat.lt_of_not_ge hv
      have ha : ∀ y ∈ I, Gᶜ.Adj (f v) y := hS _ (e v).property
      have fresh : f v ∉ I := fun h => (ha _ h).ne rfl
      refine ⟨insert (f v) I, S \ (f '' D), ⟨?_, ?_⟩, ?_, ?_⟩
      · rw [Finset.coe_insert]
        exact hI.isClique.insert fun y hy _ => ha y hy
      · rw [Finset.card_insert_of_notMem fresh, hI.card_eq]
      · intro x hx y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · obtain ⟨w, hw⟩ := e.surjective ⟨x, hx.1⟩
          have he : f w = x := congrArg Subtype.val hw
          have out : w ∉ D := fun h => hx.2 ⟨w, h, he⟩
          rw [← he, compl_adj]
          exact ⟨fun h => out (.inl (f.injective h)), fun h => out (.inr h.symm)⟩
        · exact hS x hx.1 y hy
      · have bound := Nat.mul_le_mul_left n (Set.ncard_le_ncard_sdiff_add_ncard S (f '' D))
        rw [Nat.mul_add] at bound
        have loss := Nat.mul_le_mul_left n (show (f '' D).ncard ≤ D.ncard from Set.ncard_image_le)
        rw [Nat.succ_mul]
        omega
  obtain ⟨I, _, hI, _⟩ := greedy n le_rfl
  exact hG ((not_cliqueFree_iff_top_isContained n).mp fun h => h I hI)
