import OMAReductions.R_Erdos872_erdos_872_parts_i_R2_H2_R1

open Erdos872

theorem OMA.solution : OMA.R_Erdos872_erdos_872_parts_i_R2_H2_R1.H2 := by
  intro n c A hA
  let pairs := (Finset.range c).product A
  refine le_trans (b := (pairs.image (fun p => p.2 * p.1)).card)
    (Finset.card_le_card ?_) (Finset.card_image_le.trans (by simp [pairs]))
  intro y hy
  obtain ⟨hyn, hhalf, havoid⟩ := Finset.mem_filter.mp hy
  have bounds := Finset.mem_Icc.mp hyn
  have cover : ∃ a ∈ A, a ∣ y := by
    by_contra h
    have hi : IsPrimitive n (insert y A) := by
      refine ⟨Finset.insert_subset hyn hA.1.1, ?_⟩
      intro a ha b hb hab hd
      rcases Finset.mem_insert.mp ha with rfl | haA
      · have hb' := (Finset.mem_insert.mp hb).resolve_left (Ne.symm hab)
        have upper := Finset.mem_Icc.mp (hA.1.1 hb')
        obtain ⟨k, rfl⟩ := hd
        have hk : 2 ≤ k := by
          by_contra! hk
          interval_cases k <;> simp_all
        have := Nat.mul_le_mul_left a hk
        omega
      · rcases Finset.mem_insert.mp hb with rfl | hb
        · exact h ⟨a, haA, hd⟩
        · exact hA.1.2 a haA b hb hab hd
    exact h ⟨y, hA.2 hi (Finset.subset_insert y A) (Finset.mem_insert_self _ _), dvd_refl _⟩
  obtain ⟨a, ha, hd⟩ := cover
  have large : ¬ c * a ≤ n := fun hc => havoid a ha hc hd
  obtain ⟨k, rfl⟩ := hd
  have hk : k < c := by
    by_contra! h
    exact large ((Nat.mul_le_mul_right a h).trans (by rw [Nat.mul_comm]; exact bounds.2))
  exact Finset.mem_image.mpr ⟨(k, a), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk, ha⟩, rfl⟩
