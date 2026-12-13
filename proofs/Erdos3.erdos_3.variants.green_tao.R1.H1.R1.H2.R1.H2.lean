import OMAReductions.R_Erdos3_erdos_3_variants_green_tao_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos3_erdos_3_variants_green_tao_R1_H1_R1_H2_R1.H2 := by
  intro p hp A hA
  let B := A.image ZMod.val
  have bound : B ⊆ Finset.range p := by
    intro n hn
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_range.mpr x.val_lt
  have lift (n : ℕ) (hn : n ∈ B) : (n : ZMod p) ∈ A := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
    rwa [ZMod.natCast_zmod_val]
  refine ⟨B, bound, Finset.card_image_of_injective _ (ZMod.val_injective p), ?_⟩
  intro a d hd ha h1 h2 h3
  have hdp : d < p := (Nat.le_add_left d a).trans_lt (Finset.mem_range.mp (bound h1))
  have hne : (d : ZMod p) ≠ 0 := by
    intro hz
    have hv := ZMod.val_natCast_of_lt hdp
    rw [hz, ZMod.val_zero] at hv
    exact hd.ne hv
  apply hA a d hne (lift a ha)
  · simpa only [Nat.cast_add] using lift _ h1
  · simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using lift _ h2
  · simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using lift _ h3
