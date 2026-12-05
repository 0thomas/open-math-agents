import OMAStatements.S_mo_207083
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_207083.main := by
  classical
  intro n X Y P hXinf hXconv hYconv hXY hP hPd hPY
  obtain ⟨Good, hGood⟩ : ∃ Good : Finset (Set (Fin 2 → ℝ)) → Prop, ∀ Q, Good Q ↔
      ((∀ s ∈ Q, s.Nonempty ∧ Convex ℝ s ∧ ∃ i, s ⊆ P i) ∧
        (Q : Set (Set (Fin 2 → ℝ))).PairwiseDisjoint id ∧
        ⋃₀ (Q : Set (Set (Fin 2 → ℝ))) = X) := ⟨_, fun _ => Iff.rfl⟩
  have hstep : ∀ Q, Good Q → ∃ Q', Good Q' ∧ Q'.card = Q.card + 1 := by
    intro Q hQ
    rw [hGood] at hQ
    obtain ⟨hmem, hpd, hun⟩ := hQ
    obtain ⟨C, hCQ, hCinf⟩ : ∃ C ∈ Q, C.Infinite := by
      by_contra hcon
      simp only [not_exists, not_and, Set.not_infinite] at hcon
      apply hXinf
      rw [← hun]
      exact Set.Finite.sUnion Q.finite_toSet (fun t ht => hcon t ht)
    obtain ⟨p0, hp0, q0, hq0, hpq⟩ := hCinf.nontrivial
    obtain ⟨i, hi⟩ : ∃ i, p0 i ≠ q0 i := by
      by_contra hcon
      simp only [not_exists, not_not] at hcon
      exact hpq (funext hcon)
    obtain ⟨p, q, hp, hq, hlt⟩ : ∃ p q, p ∈ C ∧ q ∈ C ∧ p i < q i := by
      rcases lt_or_gt_of_ne hi with h | h
      · exact ⟨p0, q0, hp0, hq0, h⟩
      · exact ⟨q0, p0, hq0, hp0, h⟩
    obtain ⟨C1, hC1def⟩ : ∃ C1 : Set (Fin 2 → ℝ), C1 = C ∩ {x | x i ≤ p i} := ⟨_, rfl⟩
    obtain ⟨C2, hC2def⟩ : ∃ C2 : Set (Fin 2 → ℝ), C2 = C ∩ {x | p i < x i} := ⟨_, rfl⟩
    have hC1C : C1 ⊆ C := by rw [hC1def]; exact Set.inter_subset_left
    have hC2C : C2 ⊆ C := by rw [hC2def]; exact Set.inter_subset_left
    have hp1 : p ∈ C1 := by rw [hC1def]; exact ⟨hp, le_refl (p i)⟩
    have hq2 : q ∈ C2 := by rw [hC2def]; exact ⟨hq, hlt⟩
    have hCconv : Convex ℝ C := (hmem C hCQ).2.1
    have hlin : IsLinearMap ℝ (fun x : Fin 2 → ℝ => x i) := (LinearMap.proj i).isLinear
    have hC1conv : Convex ℝ C1 := by
      rw [hC1def]; exact hCconv.inter (convex_halfSpace_le hlin _)
    have hC2conv : Convex ℝ C2 := by
      rw [hC2def]; exact hCconv.inter (convex_halfSpace_gt hlin _)
    have hC12 : Disjoint C1 C2 := by
      rw [hC1def, hC2def]
      refine Set.disjoint_left.2 (fun x hx1 hx2 => ?_)
      have e1 : x i ≤ p i := hx1.2
      have e2 : p i < x i := hx2.2
      exact absurd e1 (not_le.2 e2)
    have hCdisj : ∀ D ∈ Q, D ≠ C → Disjoint C D := fun D hD hne =>
      hpd (Finset.mem_coe.2 hCQ) (Finset.mem_coe.2 hD) (Ne.symm hne)
    have h2 : C2 ∉ Q.erase C := by
      intro h
      have hD := Finset.mem_erase.1 h
      exact Set.disjoint_left.1 (hCdisj C2 hD.2 hD.1) hq hq2
    have h1 : C1 ∉ insert C2 (Q.erase C) := by
      intro h
      rcases Finset.mem_insert.1 h with h | h
      · have hp2 : p ∈ C2 := h ▸ hp1
        rw [hC2def] at hp2
        have e3 : p i < p i := hp2.2
        exact lt_irrefl _ e3
      · have hD := Finset.mem_erase.1 h
        exact Set.disjoint_left.1 (hCdisj C1 hD.2 hD.1) hp hp1
    refine ⟨insert C1 (insert C2 (Q.erase C)), ?_, ?_⟩
    · rw [hGood]
      refine ⟨?_, ?_, ?_⟩
      · intro s hs
        rcases Finset.mem_insert.1 hs with h | hs
        · obtain ⟨j, hj⟩ := (hmem C hCQ).2.2
          rw [h]
          exact ⟨⟨p, hp1⟩, hC1conv, j, hC1C.trans hj⟩
        · rcases Finset.mem_insert.1 hs with h | hs
          · obtain ⟨j, hj⟩ := (hmem C hCQ).2.2
            rw [h]
            exact ⟨⟨q, hq2⟩, hC2conv, j, hC2C.trans hj⟩
          · exact hmem s (Finset.mem_of_mem_erase hs)
      · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert, Finset.coe_insert,
          Set.pairwiseDisjoint_insert, Finset.coe_erase]
        refine ⟨⟨hpd.subset Set.sdiff_subset, ?_⟩, ?_⟩
        · intro D hD hne
          exact (hCdisj D (Finset.mem_coe.1 hD.1) hD.2).mono_left hC2C
        · intro D hD hne
          rcases hD with h | hD
          · rw [h]; exact hC12
          · exact (hCdisj D (Finset.mem_coe.1 hD.1) hD.2).mono_left hC1C
      · rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_erase, Set.sUnion_insert,
          Set.sUnion_insert]
        ext x
        constructor
        · rintro (hx | hx | ⟨D, hD, hxD⟩)
          · rw [← hun]; exact ⟨C, Finset.mem_coe.2 hCQ, hC1C hx⟩
          · rw [← hun]; exact ⟨C, Finset.mem_coe.2 hCQ, hC2C hx⟩
          · rw [← hun]; exact ⟨D, hD.1, hxD⟩
        · intro hx
          rw [← hun] at hx
          obtain ⟨D, hD, hxD⟩ := hx
          by_cases hDC : D = C
          · rw [hDC] at hxD
            rcases le_or_gt (x i) (p i) with h | h
            · left; rw [hC1def]; exact ⟨hxD, h⟩
            · right; left; rw [hC2def]; exact ⟨hxD, h⟩
          · right; right; exact ⟨D, ⟨hD, hDC⟩, hxD⟩
    · rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
        Finset.card_erase_of_mem hCQ]
      have := Finset.card_pos.2 ⟨C, hCQ⟩
      omega
  have hbase : ∃ Q0, Good Q0 ∧ Q0.card ≤ n := by
    refine ⟨(Finset.univ.filter (fun i => (X ∩ P i).Nonempty)).image (fun i => X ∩ P i), ?_, ?_⟩
    · rw [hGood]
      refine ⟨?_, ?_, ?_⟩
      · intro s hs
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hs
        exact ⟨(Finset.mem_filter.1 hi).2, hXconv.inter (hP i).2, i, Set.inter_subset_right⟩
      · intro s hs t ht hst
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hs)
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ht)
        have hij : i ≠ j := fun h => hst (by rw [h])
        exact (hPd hij).mono Set.inter_subset_right Set.inter_subset_right
      · ext x
        constructor
        · rintro ⟨s, hs, hxs⟩
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hs)
          exact hxs.1
        · intro hx
          have hxY : x ∈ ⋃ i, P i := by rw [hPY]; exact hXY hx
          obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hxY
          exact ⟨X ∩ P i, Finset.mem_coe.2 (Finset.mem_image.2
            ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨x, hx, hi⟩⟩, rfl⟩), hx, hi⟩
    · calc _ ≤ (Finset.univ.filter (fun i => (X ∩ P i).Nonempty)).card := Finset.card_image_le
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
        _ = n := by simp
  obtain ⟨Q0, hQ0, hQ0n⟩ := hbase
  have hiter : ∀ d, ∃ Q, Good Q ∧ Q.card = Q0.card + d := by
    intro d
    induction d with
    | zero => exact ⟨Q0, hQ0, rfl⟩
    | succ d ih =>
      obtain ⟨Q, hQ, hc⟩ := ih
      obtain ⟨Q', hQ', hc'⟩ := hstep Q hQ
      exact ⟨Q', hQ', by omega⟩
  obtain ⟨Q, hQ, hc⟩ := hiter (n - Q0.card)
  rw [hGood] at hQ
  exact ⟨Q, by omega, hQ.1, hQ.2.1, hQ.2.2⟩
