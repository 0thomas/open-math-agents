import OMAReductions.R_Erdos32_erdos_32_R2_H2_R1

namespace OMA.R_Erdos32_erdos_32_R2_H2_R1_H2_R1

open scoped Classical

/-- Independent finite covering problems. Only total size matters at each scale.
The shifts may include zero and need not agree between scales. -/
def H1 : Prop :=
  ∃ c : ℕ → ℕ,
    (∀ M : ℕ, 1 ≤ M → ∃ T : ℕ, ∀ t : ℕ, T ≤ t → M * c t ≤ (2 ^ t) ^ 2) ∧
    ∀ t : ℕ, ∃ A : Finset ℕ, A.card ≤ c t ∧
      ∀ m : ℕ, 2 ≤ m → m < 2 ^ (2 ^ (t + 1) + 1) →
        ∃ p : ℕ, p.Prime ∧ ∃ a ∈ A, m = p + a

/-- Geometric summation preserves a vanishing relative budget.
One can split at the threshold for 4*M and absorb the fixed initial sum. -/
def H2 : Prop :=
  ∀ c : ℕ → ℕ,
    (∀ M : ℕ, 1 ≤ M → ∃ T : ℕ, ∀ t : ℕ, T ≤ t → M * c t ≤ (2 ^ t) ^ 2) →
    ∀ M : ℕ, 1 ≤ M → ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      M * (∑ i ∈ Finset.range (t + 1), c i) ≤ (2 ^ t) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos32_erdos_32_R2_H2_R1.H2 := by
  rintro ⟨c, hc, hA⟩ hsum
  choose A hcard hcov using hA
  let d (t : ℕ) : ℕ := 2 ^ (2 ^ t)
  let C (t : ℕ) := (A t).image (fun a => d t + a)
  let U (k : ℕ) := (Finset.range (Nat.log 2 k + 1)).biUnion C
  let B (j : ℕ) := (U j).filter (fun a => 2 ^ j ≤ a ∧ a < 2 ^ (j + 1))
  have bounds (j a : ℕ) (ha : a ∈ B j) : 2 ^ j ≤ a ∧ a < 2 ^ (j + 1) :=
    (Finset.mem_filter.mp ha).2
  refine ⟨B, bounds, ⟨2, ?_⟩, ?_⟩
  · intro k hk n hn hn' _
    -- Translate the finite cover to start at d t + 2.
    let t := Nat.log 2 (k - 1)
    have hlo : 2 ^ t ≤ k - 1 := Nat.pow_log_le_self 2 (by omega)
    have hhi : k - 1 < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by decide) _
    have hd : 2 ≤ d t := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 1 ≤ 2 ^ t from Nat.two_pow_pos t)
    have hn2 : d t * 2 ≤ n := by
      unfold d
      rw [← pow_succ]
      exact le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hn
    have hu : n < 2 ^ (2 ^ (t + 1) + 1) :=
      lt_of_lt_of_le hn' (Nat.pow_le_pow_right (by decide) (by omega))
    obtain ⟨p, hp, a, ha, he⟩ := hcov t (n - d t) (by omega) (by omega)
    let b := d t + a
    have hb : n = p + b := by unfold b; omega
    let j := Nat.log 2 b
    have hj : j ≤ k := by
      have : b < 2 ^ (k + 1) := by omega
      exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by unfold b; omega) this)
    have ht : 2 ^ t ≤ j := Nat.le_log_of_pow_le (by decide) (Nat.le_add_right (d t) a)
    refine ⟨p, hp, j, hj, b, Finset.mem_filter.mpr ⟨?_, ?_⟩, hb⟩
    · exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) ht)),
        Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩
    · exact ⟨Nat.pow_log_le_self 2 (by unfold b; omega),
        Nat.lt_pow_succ_log_self (by decide) b⟩
  · intro M hM
    obtain ⟨T, hT⟩ := hsum c hc M hM
    refine ⟨2 ^ T, fun k hk => ?_⟩
    have disj : Set.PairwiseDisjoint (↑(Finset.range (k + 1)) : Set ℕ) B := by
      intro i _ j _ hij
      apply Finset.disjoint_left.mpr
      intro a hi hj
      have uniq (l : ℕ) (hl : a ∈ B l) : Nat.log 2 a = l := by
        obtain ⟨hl1, hl2⟩ := bounds l a hl
        exact le_antisymm (Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow
          (ne_of_gt (lt_of_lt_of_le (Nat.two_pow_pos l) hl1)) hl2))
          (Nat.le_log_of_pow_le (by decide) hl1)
      exact hij ((uniq i hi).symm.trans (uniq j hj))
    have sub : (Finset.range (k + 1)).biUnion B ⊆ U k := by
      intro a ha
      obtain ⟨j, hj, hja⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨t, ht, hat⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hja).1
      have hjk := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr
        (lt_of_lt_of_le (Finset.mem_range.mp ht) (Nat.succ_le_succ
          (Nat.log_mono_right hjk))), hat⟩
    rw [← Finset.card_biUnion disj]
    have size : (U k).card ≤ ∑ i ∈ Finset.range (Nat.log 2 k + 1), c i :=
      le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun i _ =>
        le_trans Finset.card_image_le (hcard i))
    exact le_trans (Nat.mul_le_mul_left M ((Finset.card_le_card sub).trans size))
      ((hT _ (Nat.le_log_of_pow_le (by decide) hk)).trans
        (Nat.pow_le_pow_left (Nat.pow_log_le_self 2
          (ne_of_gt (lt_of_lt_of_le (Nat.two_pow_pos T) hk))) 2))

end OMA.R_Erdos32_erdos_32_R2_H2_R1_H2_R1
