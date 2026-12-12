import OMAReductions.R_Erdos1178_erdos_1178_R2_H2_R1

open Filter Hypergraph

theorem OMA.solution : OMA.R_Erdos1178_erdos_1178_R2_H2_R1.H2 := by
  classical
  intro r k hr hk
  refine ⟨((r.choose 2 * k : ℕ) : ℝ), ?_, ?_⟩
  · have hp := Nat.choose_pos (show 2 ≤ r by omega)
    positivity
  filter_upwards [eventually_ge_atTop ((r - 2) * k + 3)] with n hn
  intro F hu hf
  let star := fun p : Finset (Fin n) => F.filter fun e => p ⊆ e
  have small (p : Finset (Fin n)) (hp : p.card = 2) : (star p).card ≤ k := by
    by_contra! h
    obtain ⟨A, ha, hc⟩ := Finset.exists_subset_card_eq h.le
    let S := p ∪ A.biUnion (fun e => e \ p)
    have hs : S.card ≤ (r - 2) * k + 3 := by
      apply (Finset.card_union_le _ _).trans
      have hb := Finset.card_biUnion_le_card_mul A (fun e => e \ p) (r - 2)
        (by
          intro e he
          obtain ⟨heF, hpe⟩ := Finset.mem_filter.mp (ha he)
          rw [Finset.card_sdiff_of_subset hpe, hu e heF, hp])
      rw [hc, mul_comm k] at hb
      omega
    obtain ⟨T, hst, _, ht⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ S) hs (by simpa using hn)
    apply hf
    refine ⟨T, ht, hc.ge.trans ?_⟩
    apply Finset.card_le_card
    intro e he
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (ha he)).1, ?_⟩
    intro x hx
    apply hst
    by_cases hxp : x ∈ p
    · exact Finset.mem_union_left _ hxp
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨e, he, Finset.mem_sdiff.mpr ⟨hx, hxp⟩⟩)
  let C := F.powerset.filter Finset.IsLinearHypergraph
  have ne : C.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    simp [Finset.IsLinearHypergraph]
  obtain ⟨L, hl, hm⟩ := Finset.exists_max_image C Finset.card ne
  obtain ⟨hl, lin⟩ := Finset.mem_filter.mp hl
  have sub := Finset.mem_powerset.mp hl
  refine ⟨L, sub, lin, ?_⟩
  let block := fun e : Finset (Fin n) => (e.powersetCard 2).biUnion star
  have cover : F ⊆ L.biUnion block := by
    intro e he
    have hex : ∃ f ∈ L, 2 ≤ (e ∩ f).card := by
      by_contra! h
      have out : e ∉ L := by
        intro hem
        have hh := h e hem
        rw [Finset.inter_self, hu e he] at hh
        omega
      have hi : (insert e L).IsLinearHypergraph := by
        intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | haL <;>
          rcases Finset.mem_insert.mp hb with rfl | hb
        · exact (hab rfl).elim
        · exact Nat.le_of_lt_succ (h _ hb)
        · rw [Finset.inter_comm]
          exact Nat.le_of_lt_succ (h _ haL)
        · exact lin haL hb hab
      have bad := hm (insert e L) (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset he sub), hi⟩)
      rw [Finset.card_insert_of_notMem out] at bad
      omega
    obtain ⟨f, hfl, hsize⟩ := hex
    obtain ⟨p, hp, hc⟩ := Finset.exists_subset_card_eq hsize
    exact Finset.mem_biUnion.mpr ⟨f, hfl, Finset.mem_biUnion.mpr
      ⟨p, Finset.mem_powersetCard.mpr ⟨hp.trans Finset.inter_subset_right, hc⟩,
        Finset.mem_filter.mpr ⟨he, hp.trans Finset.inter_subset_left⟩⟩⟩
  have bound : F.card ≤ L.card * (r.choose 2 * k) := by
    apply (Finset.card_le_card cover).trans
    apply Finset.card_biUnion_le_card_mul
    intro e he
    have h := Finset.card_biUnion_le_card_mul (e.powersetCard 2) star k
      (fun p hp => small p (Finset.mem_powersetCard.mp hp).2)
    rw [Finset.card_powersetCard, hu e (sub he)] at h
    exact h
  rw [mul_comm]
  exact_mod_cast bound
