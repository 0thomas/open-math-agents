import OMAReductions.R_Erdos19_erdos_19_variants_large_n_R1

namespace OMA.R_Erdos19_erdos_19_variants_large_n_R1_H1_R3

open Finset Filter

-- A sparse neighbourhood omits a colour under any assignment.
def H1 : Prop :=
  ∀ (n : ℕ) (S : Finset (Finset (Fin n))) (A : Finset (Fin n)),
    (((S.erase A).filter fun X => (A ∩ X).Nonempty)).card < n → ∀ c : Finset (Fin n) → Fin n,
      ∃ t : Fin n, ∀ B ∈ ((S.erase A).filter fun X => (A ∩ X).Nonempty), c B ≠ t

theorem sparse : H1 := by
  intro n S A h c
  obtain ⟨t, ht⟩ := exists_mem_notMem_of_card_lt_card
    (show ((((S.erase A).filter fun X => (A ∩ X).Nonempty)).image c).card < (univ : Finset (Fin n)).card by
      simpa using (show ((((S.erase A).filter fun X => (A ∩ X).Nonempty)).image c).card < n from card_image_le.trans_lt h))
  exact ⟨t, fun B hB he => ht.2 (mem_image.mpr ⟨B, hB, he⟩)⟩

-- In a dense deletion-colourable core, find one deletion and a colour
-- whose blockers each have an individually available replacement.
def H2 : Prop :=
  ∀ᶠ n in atTop, ∀ K : Finset (Finset (Fin n)),
    (∀ A ∈ K, 2 ≤ A.card ∧ A.card * A.card ≤ n) →
    (∀ i j : Fin n, i ≠ j → ∃! A, A ∈ K ∧ i ∈ A ∧ j ∈ A) →
    ∀ S ⊆ K, S.Nonempty → (∀ A ∈ S, n ≤ (((S.erase A).filter fun X => (A ∩ X).Nonempty)).card) →
    (∀ A ∈ S, ∃ c : Finset (Fin n) → Fin n, (∀ X ∈ (S.erase A), ∀ Y ∈ (S.erase A), X ≠ Y → (X ∩ Y).Nonempty → c X ≠ c Y)) →
    ∃ A ∈ S, ∃ c : Finset (Fin n) → Fin n, (∀ X ∈ (S.erase A), ∀ Y ∈ (S.erase A), X ≠ Y → (X ∩ Y).Nonempty → c X ≠ c Y) ∧ ∃ t : Fin n,
      ∀ B ∈ ((S.erase A).filter fun X => (A ∩ X).Nonempty), c B = t → ∃ u : Fin n, u ≠ t ∧
        ∀ D ∈ (((S.erase A).erase B).filter fun X => (B ∩ X).Nonempty), c D ≠ u

theorem extend {n : ℕ} {S : Finset (Finset (Fin n))} {A : Finset (Fin n)}
    {c : Finset (Fin n) → Fin n} (hc : (∀ X ∈ (S.erase A), ∀ Y ∈ (S.erase A), X ≠ Y → (X ∩ Y).Nonempty → c X ≠ c Y)) (t : Fin n)
    (h : ∀ B ∈ ((S.erase A).filter fun X => (A ∩ X).Nonempty), c B = t → ∃ u : Fin n, u ≠ t ∧
        ∀ D ∈ (((S.erase A).erase B).filter fun X => (B ∩ X).Nonempty), c D ≠ u) :
    ∃ d : Finset (Fin n) → Fin n, (∀ X ∈ S, ∀ Y ∈ S, X ≠ Y → (X ∩ Y).Nonempty → d X ≠ d Y) := by
  classical
  let P (B : Finset (Fin n)) := B ∈ ((S.erase A).filter fun X => (A ∩ X).Nonempty) ∧ c B = t
  have aux (B : Finset (Fin n)) : ∃ u : Fin n,
      (P B → u ≠ t ∧ ∀ D ∈ (((S.erase A).erase B).filter fun X => (B ∩ X).Nonempty), c D ≠ u) ∧ (¬ P B → u = c B) := by
    by_cases p : P B
    · obtain ⟨u, hu⟩ := h B p.1 p.2
      exact ⟨u, fun _ => hu, fun q => (q p).elim⟩
    · exact ⟨c B, fun q => (p q).elim, fun _ => rfl⟩
  choose f hf using aux
  have avoid (B : Finset (Fin n)) (hb : B ∈ ((S.erase A).filter fun X => (A ∩ X).Nonempty)) : f B ≠ t := by
    by_cases p : P B
    · exact ((hf B).1 p).1
    · rw [(hf B).2 p]
      exact fun e => p ⟨hb, e⟩
  refine ⟨fun B => if B = A then t else f B, ?_⟩
  intro B hb D hd ne meet
  change (if B = A then t else f B) ≠ (if D = A then t else f D)
  by_cases b : B = A
  · subst B
    rw [if_pos rfl, if_neg ne.symm]
    exact (avoid D (mem_filter.mpr ⟨mem_erase.mpr ⟨ne.symm, hd⟩, meet⟩)).symm
  by_cases d : D = A
  · subst D
    rw [if_neg b, if_pos rfl]
    exact avoid B (mem_filter.mpr ⟨mem_erase.mpr ⟨b, hb⟩, inter_comm B A ▸ meet⟩)
  rw [if_neg b, if_neg d]
  have B' := mem_erase.mpr ⟨b, hb⟩
  have D' := mem_erase.mpr ⟨d, hd⟩
  have diff := hc B B' D D' ne meet
  by_cases p : P B
  · have q : ¬ P D := fun q => diff (p.2.trans q.2.symm)
    rw [(hf D).2 q]
    exact (((hf B).1 p).2 D (mem_filter.mpr ⟨mem_erase.mpr ⟨ne.symm, D'⟩, meet⟩)).symm
  rw [(hf B).2 p]
  by_cases q : P D
  · exact ((hf D).1 q).2 B (mem_filter.mpr ⟨mem_erase.mpr ⟨ne, B'⟩, inter_comm B D ▸ meet⟩)
  rw [(hf D).2 q]
  exact diff

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_variants_large_n_R1.H1 := by
  intro h1 h2
  filter_upwards [h2, eventually_ge_atTop 1] with n hn hnpos K hs hp
  have allS (S : Finset (Finset (Fin n))) (sub : S ⊆ K) : ∃ c : Finset (Fin n) → Fin n, (∀ X ∈ S, ∀ Y ∈ S, X ≠ Y → (X ∩ Y).Nonempty → c X ≠ c Y) := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases he : S.Nonempty
      · have del (A : Finset (Fin n)) (ha : A ∈ S) : ∃ c : Finset (Fin n) → Fin n, (∀ X ∈ (S.erase A), ∀ Y ∈ (S.erase A), X ≠ Y → (X ∩ Y).Nonempty → c X ≠ c Y) :=
          ih _ (erase_ssubset ha) ((erase_subset _ _).trans sub)
        by_cases dense : ∀ A ∈ S, n ≤ (((S.erase A).filter fun X => (A ∩ X).Nonempty)).card
        · obtain ⟨A, _, c, hc, t, ht⟩ := hn K hs hp S sub he dense del
          exact extend hc t ht
        push_neg at dense
        obtain ⟨A, ha, hlt⟩ := dense
        obtain ⟨c, hc⟩ := del A ha
        obtain ⟨t, ht⟩ := h1 n S A hlt c
        exact extend hc t (fun B hb e => (ht B hb e).elim)
      · exact ⟨fun _ => ⟨0, hnpos⟩, fun A ha => (he ⟨A, ha⟩).elim⟩
  obtain ⟨c, hc⟩ := allS K (Subset.refl _)
  exact ⟨fun A => c A.val, fun A B ne =>
    hc A.val A.property B.val B.property (fun e => ne (Subtype.ext e))⟩

end OMA.R_Erdos19_erdos_19_variants_large_n_R1_H1_R3
