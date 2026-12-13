import OMAReductions.R_Erdos1182_erdos_1182_variants_brandt_expects_R1_H1_R1

namespace OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R1_H1_R1_H2_R1
open SimpleGraph Filter

/-- Small cores fit into a single independent neighborhood. -/
def H1 : Prop := ∀ (m : ℕ) (C : SimpleGraph (Fin m)), C.CliqueFree 3 →
  ∀ (W : Type) [Fintype W] (J : SimpleGraph W) (v : Fin m),
    Fintype.card W ≤ (C.neighborSet v).ncard → J.IsContained Cᶜ

/-- Only cores larger than every red neighborhood need to be considered.
Each vertex deletion already embeds, and even the minimum degree is large
enough to potentially block every unused position. -/
def H2 : Prop := ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), G.Connected →
  G.edgeSet.ncard ≤ 2*n+1 → ∀ C : SimpleGraph (Fin (2*n-1)), C.CliqueFree 3 →
  ¬ Nonempty (C →g cycleGraph 5) →
  (∀ D : ℕ, (∀ v, (C.neighborSet v).ncard ≤ D) → n < (D+2)^2) →
  ∀ (W : Type) [Fintype W] (J : SimpleGraph W), J.IsContained G →
  Fintype.card W ≤ n → (∀ v, (C.neighborSet v).ncard < Fintype.card W) →
  (∀ x : W, (J.induce {u | u ≠ x}).IsContained Cᶜ) →
  (∀ (x : W) (D : ℕ), (∀ v, (C.neighborSet v).ncard ≤ D) →
    2*n ≤ Fintype.card W + (J.neighborSet x).ncard * D) → J.IsContained Cᶜ

lemma small_core : H1 := by
  classical
  intro m C hc W _ J v hv
  let e := Fintype.equivFin W
  apply IsContained.trans _ (OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R1_H1_R1.embed_large_neighborhood
    (⊤ : SimpleGraph (Fin (Fintype.card W))) C hc v hv)
  refine isContained_iff_exists_le_comap.mpr ⟨e.toEmbedding, ?_⟩
  intro x y h
  exact e.injective.ne (J.ne_of_adj h)

theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R1_H1_R1.H2 := by
  classical
  intro small core
  filter_upwards [core] with n hard
  intro A conn edges C hc cycle _ hd
  have embeds : ∀ l (W : Type) [Fintype W] (G : SimpleGraph W),
      Fintype.card W = l → l ≤ n → G.IsContained A → G.IsContained Cᶜ := by
    intro l
    induction l using Nat.strong_induction_on with
    | _ l ih =>
      intro W _ G hcard hl sub
      by_cases large : ∃ v, Fintype.card W ≤ (C.neighborSet v).ncard
      · obtain ⟨v, hv⟩ := large
        exact small _ C hc W G v hv
      push Not at large
      have del (x : W) : (G.induce {u | u ≠ x}).IsContained Cᶜ := by
        let S : Set W := {u | u ≠ x}
        have lt : Fintype.card S < l := by
          rw [← hcard]
          exact Fintype.card_lt_of_injective_of_notMem (fun u : S => (u : W))
            Subtype.val_injective (b := x) (by rintro ⟨u, hu⟩; exact (show (u : W) ≠ x from u.property) hu)
        apply ih _ lt S (G.induce S) rfl (by omega)
        apply IsContained.trans _ sub
        exact isContained_iff_exists_le_comap.mpr ⟨⟨Subtype.val, Subtype.val_injective⟩, le_rfl⟩
      by_cases bound : ∀ (x : W) (D : ℕ), (∀ v, (C.neighborSet v).ncard ≤ D) →
          2*n ≤ Fintype.card W + (G.neighborSet x).ncard * D
      · exact hard A conn edges C hc cycle hd W G sub (by omega) large del bound
      push Not at bound
      obtain ⟨x, D, hsmall, hroom⟩ := bound
      replace hsmall (v : Fin (2*n-1)) : (C.neighborFinset v).card ≤ D := by
        simpa [← Set.ncard_coe_finset] using hsmall v
      have hr : l + G.degree x * D < 2*n := by
        rw [← hcard, ← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset]
        simpa using hroom
      let U : Finset W := Finset.univ.erase x
      have hU : Fintype.card ↥U = l - 1 := by
        rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hcard]
      have step : (G.induce (↑U : Set W)).IsContained Cᶜ := by
        rw [show (↑U : Set W) = {u | u ≠ x} by ext; simp [U]]
        exact del x
      obtain ⟨f, hf⟩ := isContained_iff_exists_le_comap.mp step
      -- Adapt the one-vertex extension from the parent reduction.
      let near : Finset U := Finset.univ.filter (fun u : U => G.Adj x u)
      have hnear : near.card ≤ G.degree x := by
        rw [← card_neighborFinset_eq_degree]
        let incl : U ↪ W := ⟨Subtype.val, Subtype.val_injective⟩
        rw [← Finset.card_map incl]
        apply Finset.card_le_card
        intro u hu
        obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hu
        exact (mem_neighborFinset G x _).mpr (Finset.mem_filter.mp hw).2
      let used : Finset (Fin (2*n-1)) := (Finset.univ : Finset U).map f
      let blocked := near.biUnion (fun u => C.neighborFinset (f u))
      have hused : used.card = l - 1 := by
        exact (Finset.card_map _).trans (Finset.card_univ.trans hU)
      have hb : blocked.card ≤ G.degree x * D :=
        (Finset.card_biUnion_le_card_mul _ _ _ (fun u _ => hsmall (f u))).trans
          (Nat.mul_le_mul_right _ hnear)
      have hunion : (used ∪ blocked).card < (Finset.univ : Finset (Fin (2*n-1))).card := by
        have hlpos : 0 < l := hcard ▸ Fintype.card_pos_iff.mpr ⟨x⟩
        have ht := Finset.card_union_le used blocked
        rw [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hunion
      have hvne (u : U) : v ≠ f u := fun h => hv (Finset.mem_union_left _ (by
        rw [h]
        exact Finset.mem_map_of_mem f (Finset.mem_univ u)))
      have hvadj (u : U) (hu : G.Adj x u) : Cᶜ.Adj v (f u) := by
        rw [compl_adj]
        refine ⟨hvne u, fun had => hv (Finset.mem_union_right _ ?_)⟩
        exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩,
          (mem_neighborFinset C (f u) v).mpr had.symm⟩
      have hmem (u : W) (hu : u ≠ x) : u ∈ U := Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩
      let g (u : W) : Fin (2*n-1) := if hu : u ≠ x then f ⟨u, hmem u hu⟩ else v
      have hgx : g x = v := dif_neg (not_not.mpr rfl)
      have hg (u : W) (hu : u ≠ x) : g u = f ⟨u, hmem u hu⟩ := dif_pos hu
      refine isContained_iff_exists_le_comap.mpr ⟨⟨g, ?_⟩, ?_⟩
      · intro u w huw
        by_cases hu : u = x
        · subst u
          by_contra hw
          have hwx : w ≠ x := fun he => hw he.symm
          exact hvne ⟨w, hmem w hwx⟩ (hgx.symm.trans (huw.trans (hg w hwx)))
        · by_cases hw : w = x
          · subst w
            exact (hvne ⟨u, hmem u hu⟩ (hgx.symm.trans (huw.symm.trans (hg u hu)))).elim
          · rw [hg u hu, hg w hw] at huw
            exact congrArg Subtype.val (f.injective huw)
      · intro u w huw
        change Cᶜ.Adj (g u) (g w)
        by_cases hu : u = x
        · subst u
          have hw := (G.ne_of_adj huw).symm
          rw [hgx, hg w hw]
          exact hvadj ⟨w, hmem w hw⟩ huw
        · by_cases hw : w = x
          · subst w
            rw [hg u hu, hgx]
            exact (hvadj ⟨u, hmem u hu⟩ huw.symm).symm
          · rw [hg u hu, hg w hw]
            exact hf (show (G.induce (↑U : Set W)).Adj ⟨u, hmem u hu⟩ ⟨w, hmem w hw⟩ from huw)
  exact embeds n (Fin n) A (Fintype.card_fin n) le_rfl IsContained.rfl

end OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R1_H1_R1_H2_R1
