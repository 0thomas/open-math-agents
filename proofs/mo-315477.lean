import OMAStatements.S_mo_315477
import Mathlib

open OMA.S_mo_315477

theorem OMA.aux_inj {α : Type*} [DecidableEq α] (c a : α) (t1 t2 : Finset α)
    (h1c : c ∉ t1) (h1a : a ∉ t1) (h2c : c ∉ t2) (h2a : a ∉ t2)
    (h : insert c (insert a t1) = insert c (insert a t2)) : t1 = t2 := by
  ext x
  have hx := Finset.ext_iff.1 h x
  simp only [Finset.mem_insert] at hx
  constructor
  · intro hx1
    rcases hx.1 (Or.inr (Or.inr hx1)) with h' | h' | h'
    · exact absurd (h' ▸ hx1) h1c
    · exact absurd (h' ▸ hx1) h1a
    · exact h'
  · intro hx2
    rcases hx.2 (Or.inr (Or.inr hx2)) with h' | h' | h'
    · exact absurd (h' ▸ hx2) h2c
    · exact absurd (h' ▸ hx2) h2a
    · exact h'

theorem OMA.aux_filter {α : Type*} [DecidableEq α] (c a b : α) (t : Finset α)
    (hcb : c ≠ b) (hbt : b ∉ t) (P : α → Prop) [DecidablePred P]
    (hP : ∀ y, P y ↔ y = a ∨ y = b) : (insert c (insert a t)).filter P = {a} := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hP]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact h2
    · subst h2
      rcases h1 with h | h | h
      · exact absurd h.symm hcb
      · exact h
      · exact absurd h hbt
  · intro h
    exact ⟨Or.inr (Or.inl h), Or.inl h⟩

theorem OMA.aux_count {α : Type*} [DecidableEq α] [Fintype α] (c a b : α)
    (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b) (k : ℕ) :
    ∃ B : Finset (Finset α), B.card = (Fintype.card α - 3).choose k ∧
      (∀ s ∈ B, s.card = k + 2) ∧
      ∀ s ∈ B, ∃ t : Finset α, b ∉ t ∧ c ∉ t ∧ a ∉ t ∧ s = insert c (insert a t) := by
  have hnot : ∀ t ∈ Finset.powersetCard k (({c, a, b} : Finset α)ᶜ),
      c ∉ t ∧ a ∉ t ∧ b ∉ t := by
    intro t ht
    have hsub := (Finset.mem_powersetCard.1 ht).1
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    · have h2 := hsub h
      simp at h2
  refine ⟨(Finset.powersetCard k (({c, a, b} : Finset α)ᶜ)).image
    (fun t => insert c (insert a t)), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, Finset.card_powersetCard, Finset.card_compl]
    · have h3 : ({c, a, b} : Finset α).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hca, hcb]),
          Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]
      rw [h3]
    · intro t1 ht1 t2 ht2 h
      exact OMA.aux_inj c a t1 t2 (hnot t1 ht1).1 (hnot t1 ht1).2.1 (hnot t2 ht2).1
        (hnot t2 ht2).2.1 h
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
    have h1 := hnot t ht
    rw [Finset.card_insert_of_notMem (by simp [hca, h1.1]),
      Finset.card_insert_of_notMem h1.2.1, (Finset.mem_powersetCard.1 ht).2]
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
    have h1 := hnot t ht
    exact ⟨t, h1.2.2, h1.1, h1.2.1, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_315477.main := by
  classical
  intro m n k
  obtain ⟨c, hc⟩ : ∃ c : Grid m n, c = (0, 0) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : Grid m n, a = (0, 1) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Grid m n, b = (1, 0) := ⟨_, rfl⟩
  have hca : c ≠ a := by rw [hc, ha]; simp [Prod.ext_iff]
  have hcb : c ≠ b := by rw [hc, hb]; simp [Prod.ext_iff]
  have hab : a ≠ b := by rw [ha, hb]; simp [Prod.ext_iff]
  have hadj : ∀ y, Adjacent c y ↔ y = a ∨ y = b := by
    rintro ⟨y1, y2⟩
    rw [hc, ha, hb]
    simp only [OMA.S_mo_315477.Adjacent, Prod.ext_iff, Fin.ext_iff, Fin.val_zero, Fin.val_one]
    omega
  have hadj' : ∀ y, Adjacent c y ↔ y = b ∨ y = a := fun y => (hadj y).trans or_comm
  obtain ⟨B1, hB1c, hB1k, hB1⟩ := OMA.aux_count c a b hca hcb hab k
  obtain ⟨B2, hB2c, hB2k, hB2⟩ := OMA.aux_count c b a hcb hca hab.symm k
  have hcard : Fintype.card (Grid m n) = (m + 2) * (n + 2) := by simp
  rw [hcard] at hB1c hB2c
  have hE1 : ∀ s ∈ evenSubsets m n (k + 2), s ∉ B1 := by
    intro s hs hsB
    obtain ⟨t, hbt, hct, hat, rfl⟩ := hB1 s hsB
    simp only [OMA.S_mo_315477.evenSubsets, Finset.mem_filter] at hs
    have h1 := hs.2 c (Finset.mem_insert_self _ _)
    rw [OMA.aux_filter c a b t hcb hbt (Adjacent c) hadj] at h1
    simp at h1
  have hE2 : ∀ s ∈ evenSubsets m n (k + 2), s ∉ B2 := by
    intro s hs hsB
    obtain ⟨t, hat, hct, hbt, rfl⟩ := hB2 s hsB
    simp only [OMA.S_mo_315477.evenSubsets, Finset.mem_filter] at hs
    have h1 := hs.2 c (Finset.mem_insert_self _ _)
    rw [OMA.aux_filter c b a t hca hat (Adjacent c) hadj'] at h1
    simp at h1
  have h12 : Disjoint B1 B2 := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    obtain ⟨t, hbt, hct, hat, rfl⟩ := hB1 s hs1
    obtain ⟨t', -, -, -, h⟩ := hB2 _ hs2
    have hb' : b ∈ insert c (insert a t) := by rw [h]; simp
    simp only [Finset.mem_insert] at hb'
    rcases hb' with h' | h' | h'
    · exact hcb h'.symm
    · exact hab h'.symm
    · exact hbt h'
  have hE12 : Disjoint (evenSubsets m n (k + 2)) (B1 ∪ B2) := by
    rw [Finset.disjoint_left]
    intro s hs hsB
    rcases Finset.mem_union.1 hsB with h | h
    · exact hE1 s hs h
    · exact hE2 s hs h
  have hsubP : evenSubsets m n (k + 2) ∪ (B1 ∪ B2) ⊆
      Finset.powersetCard (k + 2) (Finset.univ : Finset (Grid m n)) := by
    intro s hs
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rcases Finset.mem_union.1 hs with h | h
    · simp only [OMA.S_mo_315477.evenSubsets, Finset.mem_filter, Finset.mem_powersetCard] at h
      exact h.1.2
    · rcases Finset.mem_union.1 h with h | h
      · exact hB1k s h
      · exact hB2k s h
  have hfin := Finset.card_le_card hsubP
  rw [Finset.card_union_of_disjoint hE12, Finset.card_union_of_disjoint h12,
    Finset.card_powersetCard, Finset.card_univ, hcard, hB1c, hB2c] at hfin
  omega
