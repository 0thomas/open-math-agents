import OMAReductions.R_Erdos588_erdos_588_R1_H1_R3

open Finset

private lemma thin (X : Type) (D : ℕ) (T : Finset X) (E : Finset (X × X × X)) :
    ∃ U ⊆ T, D * T.card ≤ D * (D + 1) * U.card + E.card ∧
      ∀ p ∈ U, ∀ q ∈ U, ∀ r : X, (p,q,r) ∈ E → p = q := by
  classical
  induction T using Finset.strongInductionOn generalizing E with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with h | ⟨x,hx⟩
    · subst T
      exact ⟨∅, Subset.rfl, by simp⟩
    let F := E.filter fun t => t.1 = x ∨ t.2.1 = x
    have hF : F ⊆ E := filter_subset _ _
    by_cases h : D ≤ F.card
    · obtain ⟨U,hu,hs,hfree⟩ := ih _ (erase_ssubset hx) (E \ F)
      refine ⟨U,hu.trans (erase_subset _ _),?_,?_⟩
      · have ht : D * T.card = D * (T.erase x).card + D := by
          rw [← Nat.mul_succ, Nat.succ_eq_add_one, card_erase_add_one hx]
        have := card_sdiff_add_card_eq_card hF
        omega
      · intro p hp q hq r he
        apply hfree p hp q hq r
        exact mem_sdiff.mpr ⟨he,fun hf => (mem_filter.mp hf).2.elim
          (mem_erase.mp (hu hp)).1 (mem_erase.mp (hu hq)).1⟩
    let B := insert x (F.image fun t => if t.1 = x then t.2.1 else t.1)
    have xb : x ∈ B := mem_insert_self _ _
    have sub : T \ B ⊂ T :=
      ⟨sdiff_subset, fun e => (mem_sdiff.mp (e hx)).2 xb⟩
    obtain ⟨U,hu,hs,hfree⟩ := ih _ sub E
    have out : ∀ y ∈ U, y ∉ B := fun y hy => (mem_sdiff.mp (hu hy)).2
    refine ⟨insert x U,insert_subset hx (hu.trans sdiff_subset),?_,?_⟩
    · have hb : B.card ≤ D + 1 :=
        (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans (le_of_not_ge h)) _)
      have ht : T.card ≤ (T \ B).card + (D + 1) := by
        exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_left hb _)
      rw [card_insert_of_notMem (fun e => out x e xb), Nat.mul_succ]
      have hm := Nat.mul_le_mul_left D ht
      rw [Nat.mul_add] at hm
      omega
    · intro p hp q hq r he
      have incident (e : p = x ∨ q = x) : (if p = x then q else p) ∈ B :=
        mem_insert_of_mem (mem_image.mpr ⟨(p,q,r),mem_filter.mpr ⟨he,e⟩,rfl⟩)
      rcases mem_insert.mp hp with ep | up
      · rcases mem_insert.mp hq with eq | uq
        · exact ep.trans eq.symm
        · exact False.elim (out q uq (by simpa [ep] using incident (.inl ep)))
      rcases mem_insert.mp hq with eq | uq
      · have ne : p ≠ x := fun e => out p up (e.symm ▸ xb)
        exact False.elim (out p up (by simpa [ne] using incident (.inr eq)))
      exact hfree p up q uq r he

theorem OMA.solution : OMA.R_Erdos588_erdos_588_R1_H1_R3.H2 := by
  intro C
  let M := (C + 1) * (C + 1 + 1)
  refine ⟨(M : ℝ)⁻¹, by unfold M; positivity, ?_⟩
  intro X T E he
  obtain ⟨U,hu,hs,hfree⟩ := thin X (C+1) T E
  refine ⟨U,hu,?_,fun p hp q hq r _ => hfree p hp q hq r⟩
  rw [inv_mul_le_iff₀ (by unfold M; positivity : (0 : ℝ) < M)]
  have h : T.card ≤ M * U.card := by
    change (C+1) * T.card ≤ M * U.card + E.card at hs
    rw [Nat.succ_mul] at hs
    omega
  exact_mod_cast h
