import OMAReductions.R_Erdos402_erdos_402_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R2_H2_R2.H1 := by
  classical
  intro A n p c L hcard hp colors label
  let marked (a : ℕ) := ∃ u : ℕ, 0 < u ∧ u + p < n ∧ L a u
  -- Shift chosen labels above the colour range.
  let f (a : ℕ) := if h : marked a then h.choose + p else c a
  have maps (a : ℕ) (ha : a ∈ A) : f a ∈ Finset.Ico 1 n := by
    have hc := colors a ha
    rw [Finset.mem_Ico]
    dsimp [f]
    split
    · next h =>
        obtain ⟨hu, hn, _⟩ := h.choose_spec
        omega
    · omega
  have small : (Finset.Ico 1 n).card < A.card := by
    rw [Nat.card_Ico, hcard]
    omega
  obtain ⟨a, ha, b, hb, ne, eq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to small maps
  refine ⟨a, ha, b, hb, ne, ?_⟩
  have ca := colors a ha
  have cb := colors b hb
  dsimp [f] at eq
  split at eq <;> split at eq
  · next ma mb =>
      obtain ⟨hu, hn, la⟩ := ma.choose_spec
      have same : ma.choose = mb.choose := Nat.add_right_cancel eq
      exact ⟨_, hu, hn, la, same.symm ▸ mb.choose_spec.2.2⟩
  · omega
  · omega
  · next ma mb =>
      rcases lt_or_gt_of_ne ne with ab | ba
      · exact (ma (label a ha b hb ab eq)).elim
      · exact (mb (label b hb a ha ba eq.symm)).elim
