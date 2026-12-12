import OMAReductions.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R2_H2_R1

/-! The finite sieve for Erdős 359 leaves exactly the greedy sequence terms
up to the cutoff once it has removed all sums of at least two terms. -/

open Finset

/-- Greedy minimality fills the gaps between successive terms with earlier sums. -/
private theorem greedy_cover {A : ℕ → ℕ} (hA : Erdos359.IsGoodFor A 1)
    (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk : m ≤ A k) :
    ∃ a b : ℕ, a ≤ b ∧ b ≤ k ∧ (∑ t ∈ Icc a b, A t) = m := by
  induction k with
  | zero =>
    have he : A 0 = m := le_antisymm (hA.1 ▸ hm) hk
    exact ⟨0, 0, le_rfl, le_rfl, by simp [he]⟩
  | succ k ih =>
    rcases hk.eq_or_lt with he | hlt
    · exact ⟨k+1, k+1, le_rfl, le_rfl, by simp [he]⟩
    by_cases h : m ≤ A k
    · obtain ⟨a, b, hab, hb, he⟩ := ih h
      exact ⟨a, b, hab, Nat.le_succ_of_le hb, he⟩
    by_contra hn
    refine (not_le_of_gt hlt) ((hA.2.2 k).2 ⟨lt_of_not_ge h, ?_⟩)
    intro a b hsub he
    rcases le_or_gt a b with hab | hab
    · have hb := mem_Iic.mp (hsub (mem_Icc.mpr ⟨hab, le_rfl⟩))
      exact hn ⟨a, b, hab, Nat.le_succ_of_le hb, he.symm⟩
    · rw [Icc_eq_empty_of_lt hab, sum_empty] at he
      omega

/-- A proper sum exceeds its last term, so any equal term would violate
the exclusion of earlier sums in the greedy rule. -/
private theorem greedy_excludes {A : ℕ → ℕ} (hA : Erdos359.IsGoodFor A 1)
    (i a b : ℕ) (hab : a < b) : A i ≠ ∑ t ∈ Icc a b, A t := by
  intro he
  have ha : 0 < A a := by
    have h := hA.2.1.monotone (Nat.zero_le a)
    rw [hA.1] at h
    exact h
  have hbi : b < i := by
    apply hA.2.1.lt_iff_lt.mp
    rw [he]
    exact single_lt_sum hab.ne (mem_Icc.mpr ⟨hab.le, le_rfl⟩)
      (mem_Icc.mpr ⟨le_rfl, hab.le⟩) ha (fun _ _ _ => Nat.zero_le _)
  cases i with
  | zero => omega
  | succ k =>
    apply (hA.2.2 k).1.2 a b _ he
    intro t ht
    exact mem_Iic.mpr ((mem_Icc.mp ht).2.trans (Nat.le_of_lt_succ hbi))

theorem OMA.solution :
    OMA.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R2_H2_R1.H1 := by
  intro A hA N hN
  let blocks := ((range (N + 1) ×ˢ range (N + 1)).filter fun p =>
    p.1 < p.2 ∧ ∑ t ∈ Icc p.1 p.2, A t ≤ N)
  let survivors (j : ℕ) := Icc 1 N \ ((blocks.filter fun p => p.2 ≤ p.1 + j).image
    fun p => ∑ t ∈ Icc p.1 p.2, A t)
  let indices := (range (N + 1)).filter fun i => A i ≤ N
  change ((survivors 0).card : ℝ) = N ∧ (∀ j, 0 < ((survivors j).card : ℝ)) ∧
    ((survivors N).card : ℝ) = (indices.card : ℝ)
  have survives (j i : ℕ) (hi : A i ≤ N) : A i ∈ survivors j := by
    have hlo : 1 ≤ A i := hA.1 ▸ hA.2.1.monotone (Nat.zero_le i)
    refine mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hlo, hi⟩, ?_⟩
    intro h
    obtain ⟨p, hp, he⟩ := mem_image.mp h
    exact greedy_excludes hA i p.1 p.2 (mem_filter.mp (mem_filter.mp hp).1).2.1 he.symm
  refine ⟨?_, ?_, ?_⟩
  · have hzero : survivors 0 = Icc 1 N := by
      ext m
      refine ⟨fun h => (mem_sdiff.mp h).1, fun h => mem_sdiff.mpr ⟨h, ?_⟩⟩
      intro hmem
      obtain ⟨p, hp, _⟩ := mem_image.mp hmem
      obtain ⟨hb, hle⟩ := mem_filter.mp hp
      exact (not_le_of_gt (mem_filter.mp hb).2.1) hle
    simp [hzero, Nat.card_Icc]
  · intro j
    exact_mod_cast card_pos.mpr (show (survivors j).Nonempty from
      ⟨A 0, survives j 0 (by rw [hA.1]; exact hN)⟩)
  · have hend : survivors N = indices.image A := by
      ext m
      constructor
      · intro h
        obtain ⟨hm, hnot⟩ := mem_sdiff.mp h
        obtain ⟨hpos, hle⟩ := mem_Icc.mp hm
        obtain ⟨a, b, hab, hb, he⟩ := greedy_cover hA m hpos N
          (hle.trans (hA.2.1.id_le N))
        rcases hab.eq_or_lt with rfl | hlt
        · simp only [Icc_self, sum_singleton] at he
          exact mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hb),
            he.trans_le hle⟩, he⟩
        · exfalso
          apply hnot
          refine mem_image.mpr ⟨(a,b), mem_filter.mpr ⟨mem_filter.mpr
            ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hab.trans hb)),
              mem_range.mpr (Nat.lt_succ_of_le hb)⟩, hlt, he.trans_le hle⟩, ?_⟩, he⟩
          exact hb.trans (Nat.le_add_left N a)
      · intro h
        obtain ⟨i, hi, rfl⟩ := mem_image.mp h
        exact survives N i (mem_filter.mp hi).2
    rw [hend, card_image_of_injective _ hA.2.1.injective]
