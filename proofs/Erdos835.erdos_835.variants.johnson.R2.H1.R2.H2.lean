import OMAReductions.R_Erdos835_erdos_835_variants_johnson_R2_H1_R2

open Finset

theorem OMA.solution : OMA.R_Erdos835_erdos_835_variants_johnson_R2_H1_R2.H2 := by
  classical
  intro n V
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    intro hodd R hsym hirr huniq
    obtain ⟨k, hk⟩ := hodd
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < #V by omega)
    by_cases h : ∃ y ∈ V, R x y
    · obtain ⟨y, hy, hxy⟩ := h
      have hyx : y ≠ x := by
        rintro rfl
        exact hirr _ hx hxy
      let W := (V.erase x).erase y
      have sub : W ⊆ V := fun _ hz => mem_of_mem_erase (mem_of_mem_erase hz)
      have hw : #W + 2 = #V := by
        unfold W
        have h1 := card_erase_add_one (show y ∈ V.erase x from mem_erase.mpr ⟨hyx, hy⟩)
        have h2 := card_erase_add_one hx
        omega
      have small : W ⊂ V := ⟨sub, fun hs => by
        have := card_le_card hs
        omega⟩
      obtain ⟨z, hz, hfree⟩ := ih W small ⟨k - 1, by omega⟩ R
        (fun a ha b hb => hsym a (sub ha) b (sub hb))
        (fun a ha => hirr a (sub ha))
        (fun a ha b hb c hc => huniq a (sub ha) b (sub hb) c (sub hc))
      refine ⟨z, sub hz, ?_⟩
      intro t ht hzt
      have htz := hsym z (sub hz) t ht hzt
      apply hfree t _ hzt
      simp only [W, mem_erase] at hz ⊢
      refine ⟨?_, ?_, ht⟩
      · rintro rfl
        exact hz.2.1 (huniq _ ht z hz.2.2 x hx htz (hsym x hx _ ht hxy))
      · rintro rfl
        exact hz.1 (huniq _ ht z hz.2.2 y hy htz hxy)
    · exact ⟨x, hx, fun y hy hxy => h ⟨y, hy, hxy⟩⟩
