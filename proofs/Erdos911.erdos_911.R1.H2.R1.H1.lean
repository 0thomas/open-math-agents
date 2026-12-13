import OMAReductions.R_Erdos911_erdos_911_R1_H2_R1

open SimpleGraph
open scoped Classical

private theorem ramseyBound (a b : ℕ) :
    ∃ N : ℕ, ∀ (t : ℕ) (R : SimpleGraph (Fin t)) (s : Finset (Fin t)), N ≤ s.card →
      (∃ u ⊆ s, R.IsNClique a u) ∨ (∃ u ⊆ s, Rᶜ.IsNClique b u) := by
  induction a generalizing b with
  | zero =>
    exact ⟨0, fun _ _ _ _ => Or.inl ⟨∅, Finset.empty_subset _, isNClique_empty.mpr rfl⟩⟩
  | succ a ha =>
    induction b with
    | zero =>
      exact ⟨0, fun _ _ _ _ => Or.inr ⟨∅, Finset.empty_subset _, isNClique_empty.mpr rfl⟩⟩
    | succ b hb =>
      obtain ⟨m, hm⟩ := ha (b + 1)
      obtain ⟨n, hn⟩ := hb
      refine ⟨m + n + 1, ?_⟩
      intro t R s hs
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
      let d := s.erase x
      have hd : d.card = s.card - 1 := Finset.card_erase_of_mem hx
      have sub : d ⊆ s := Finset.erase_subset _ _
      by_cases h : m ≤ (d.filter (R.Adj x)).card
      · rcases hm t R _ h with ⟨u, hu, hc⟩ | ⟨u, hu, hc⟩
        · exact Or.inl ⟨insert x u, Finset.insert_subset hx
            ((hu.trans (Finset.filter_subset _ _)).trans sub),
            hc.insert fun y hy => (Finset.mem_filter.mp (hu hy)).2⟩
        · exact Or.inr ⟨u, (hu.trans (Finset.filter_subset _ _)).trans sub, hc⟩
      · have h' : n ≤ (d.filter fun y => ¬ R.Adj x y).card := by
          have := d.card_filter_add_card_filter_not (R.Adj x)
          omega
        rcases hn t R _ h' with ⟨u, hu, hc⟩ | ⟨u, hu, hc⟩
        · exact Or.inl ⟨u, (hu.trans (Finset.filter_subset _ _)).trans sub, hc⟩
        · refine Or.inr ⟨insert x u, Finset.insert_subset hx
            ((hu.trans (Finset.filter_subset _ _)).trans sub), hc.insert ?_⟩
          intro y hy
          obtain ⟨hy', hxy⟩ := Finset.mem_filter.mp (hu hy)
          exact (R.compl_adj x y).mpr ⟨(Finset.mem_erase.mp hy').1.symm, hxy⟩

theorem OMA.solution : OMA.R_Erdos911_erdos_911_R1_H2_R1.H1 := by
  intro n G
  obtain ⟨t, ht⟩ := ramseyBound n n
  refine ⟨t, ⊤, ?_⟩
  intro R _
  have hg : G.IsContained (completeGraph (Fin n)) :=
    isContained_top_iff.mpr ⟨Function.Embedding.refl _⟩
  rw [sdiff_eq, top_inf_eq]
  rcases ht t R Finset.univ (by simp) with ⟨u, _, hu⟩ | ⟨u, _, hu⟩
  · exact Or.inl (hg.trans ((not_cliqueFree_iff_top_isContained _).mp hu.not_cliqueFree))
  · exact Or.inr (hg.trans ((not_cliqueFree_iff_top_isContained _).mp hu.not_cliqueFree))
