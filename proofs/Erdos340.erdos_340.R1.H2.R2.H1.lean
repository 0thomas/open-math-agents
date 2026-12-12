import OMAReductions.R_Erdos340_erdos_340_R1_H2_R2

/-! Prefix counts and gaps of the greedy Sidon sequence. -/
open Finset

private abbrev S (i : ℕ) := (greedySidon.aux i).1.val

private lemma stepSet (i : ℕ) :
    S (i+1) = S i ∪ {greedySidon (i+1)} := by
  simp [S, greedySidon, greedySidon.aux]

private lemma invS (i : ℕ) :
    greedySidon i ∈ S i ∧ (∀ a ∈ S i, a ≤ greedySidon i) ∧ (S i).card ≤ i+1 := by
  induction i with
  | zero => simp [S, greedySidon, greedySidon.aux]
  | succ i ih =>
    have ne : (S i).Nonempty := ⟨_, ih.1⟩
    have h : (S i).max' ne + 1 ≤ greedySidon (i+1) := by
      unfold greedySidon
      rw [greedySidon.aux]
      simp only; rw [dif_pos ne]
      exact (greedySidon.go (S i) (greedySidon.aux i).1.property _).property.1
    rw [stepSet]
    refine ⟨by simp, ?_, ?_⟩
    · intro a ha
      simp only [mem_union, mem_singleton] at ha
      rcases ha with ha | rfl
      · exact (le_max' _ _ ha).trans (Nat.le_of_succ_le h)
      · exact le_rfl
    · exact (card_union_le _ _).trans (by rw [card_singleton]; exact Nat.add_le_add_right ih.2.2 _)

private lemma incS (i : ℕ) : greedySidon i < greedySidon (i+1) := by
  have ne : (S i).Nonempty := ⟨_, (invS i).1⟩
  have h : (S i).max' ne + 1 ≤ greedySidon (i+1) := by
    unfold greedySidon
    rw [greedySidon.aux]
    simp only; rw [dif_pos ne]
    exact (greedySidon.go (S i) (greedySidon.aux i).1.property _).property.1
  exact lt_of_le_of_lt (le_max' _ _ (invS i).1) h

private lemma skipped (i x : ℕ) (hx : greedySidon i < x) (hy : x < greedySidon (i+1)) :
    x ∈ ((S i) ×ˢ (S i) ×ˢ (S i)).image (fun p => p.1 + p.2.1 - p.2.2) := by
  have ub : ∀ a ∈ S i, a < x := fun a ha => lt_of_le_of_lt ((invS i).2.1 a ha) hx
  have ne : (S i).Nonempty := ⟨_, (invS i).1⟩
  have hs : IsSidon (S i : Set ℕ) := (greedySidon.aux i).1.property
  by_contra h
  have good : IsSidon (↑(S i ∪ {x}) : Set ℕ) := by
    rw [coe_union, coe_singleton, Set.IsSidon.insert hs]
    right
    intro a ha b hb
    refine ⟨by have := ub a ha; have := ub b hb; omega, ?_⟩
    intro c hc e
    exact h (mem_image.mpr ⟨(b,c,a), mem_product.mpr ⟨hb, mem_product.mpr ⟨hc,ha⟩⟩, by
      change b + c - a = x
      omega⟩)
  apply hy.not_ge
  unfold greedySidon
  rw [greedySidon.aux]
  simp only
  rw [dif_pos ne, greedySidon.go, dif_pos ne]
  exact Nat.find_min' _ ⟨ub _ (max'_mem _ ne), fun hm => (ub x hm).false, good⟩

theorem OMA.solution : OMA.R_Erdos340_erdos_340_R1_H2_R2.H1 := by
  constructor
  · intro n hn
    let A := Set.range greedySidon ∩ Set.Icc 1 n
    have fin : A.Finite := (Set.finite_Icc 1 n).subset Set.inter_subset_right
    have mono : StrictMono greedySidon := strictMono_nat_of_lt_succ incS
    have hz : greedySidon 0 = 1 := rfl
    have bound (m : ℕ) (hm : greedySidon m ≤ n) : m+1 ≤ A.ncard := by
      have sub : (↑((range (m+1)).image greedySidon) : Set ℕ) ⊆ A := by
        intro x hx
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
        exact ⟨⟨j,rfl⟩, hz ▸ mono.monotone (Nat.zero_le j),
          (mono.monotone (Nat.le_of_lt_succ (mem_range.mp hj))).trans hm⟩
      simpa only [Set.ncard_coe_finset, card_image_of_injective _ mono.injective, card_range] using Set.ncard_le_ncard sub fin
    refine ⟨bound 0 (hz.le.trans hn), ?_⟩
    have ht (m : ℕ) : (∑ i ∈ range m, (greedySidon (i+1) - greedySidon i)) + 1 =
        greedySidon m := by
      induction m with
      | zero => simp [hz]
      | succ m ih => rw [sum_range_succ]; have := incS m; omega
    have he : n < greedySidon A.ncard := lt_of_not_ge fun h =>
      Nat.not_succ_le_self _ (bound _ h)
    rw [← ht] at he
    exact Nat.le_of_lt_succ he
  · intro k hk i hi
    have sub : Ioo (greedySidon i) (greedySidon (i+1)) ⊆
        ((S i) ×ˢ (S i) ×ˢ (S i)).image (fun p => p.1 + p.2.1 - p.2.2) :=
      fun x hx => skipped i x (mem_Ioo.mp hx).1 (mem_Ioo.mp hx).2
    have h := (card_le_card sub).trans card_image_le
    rw [Nat.card_Ioo, card_product, card_product, ← mul_assoc, ← pow_two, ← pow_succ] at h
    have hb := h.trans (Nat.pow_le_pow_left ((invS i).2.2.trans (mem_range.mp hi)) 3)
    have hp : 0 < k^3 := by positivity
    omega
