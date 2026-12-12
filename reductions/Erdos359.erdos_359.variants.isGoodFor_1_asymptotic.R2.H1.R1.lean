import OMAReductions.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R2

/-! Compare affordable blocks to a capped divisor sum by shifting their endpoints. -/

namespace OMA.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R2_H1_R1

open Filter Asymptotics Finset

/-- At endpoint j the permissible lengths run from 2 through
min (j+1) (N / A j), using the last term for the entire block. -/
def H1 : Prop :=
  ∀ (A : ℕ → ℕ) (N : ℕ), (∀ i, 0 < A i) →
    ((range (N+1) ×ˢ range (N+1)).filter fun p =>
      p.1 < p.2 ∧ (p.2+1-p.1) * A p.2 ≤ N).card =
      ∑ j ∈ range (N+1), (min (j+1) (N / A j) - 1)

/-- The longest affordable span is small on the square-root scale. -/
def H2 : Prop :=
  ∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 →
    ∃ M : ℕ → ℕ,
      (∀ᶠ k in atTop, ∀ i j : ℕ, (∑ t ∈ Icc i j, A t) ≤ A k → j-i ≤ M k) ∧
      (fun k => ((2 * M k : ℕ) : ℝ)^2) =o[atTop]
        (fun k : ℕ => Real.log k * (k+1 : ℝ) * Real.log 2)

/-- A truncated reciprocal moment involving only individual terms. -/
def H3 : Prop :=
  ∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 →
    (fun k => ((∑ j ∈ range (A k+1), (min (j+1) (A k / A j) - 1) : ℕ) : ℝ))
      ~[atTop] (fun k : ℕ => Real.log k * (k+1 : ℝ) * Real.log 2)

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R2.H1 := by
  intro hf hs hr A ha
  obtain ⟨M, hm, ho⟩ := hs A ha
  let B (N : ℕ) := (range (N+1) ×ˢ range (N+1)).filter fun p =>
    p.1 < p.2 ∧ (∑ t ∈ Icc p.1 p.2, A t) ≤ N
  let D (N : ℕ) := (range (N+1) ×ˢ range (N+1)).filter fun p =>
    p.1 < p.2 ∧ (p.2+1-p.1) * A p.2 ≤ N
  let L (k : ℕ) := Real.log k * (k+1 : ℝ) * Real.log 2
  have pos (i : ℕ) : 0 < A i := by
    have h := ha.2.1.monotone (Nat.zero_le i)
    rw [ha.1] at h
    omega
  have hd : (fun k => ((D (A k)).card : ℝ)) ~[atTop] L := by
    apply (hr A ha).congr_left
    filter_upwards with k
    exact congrArg Nat.cast (hf A (A k) pos).symm
  have err : (fun k => ((B (A k)).card : ℝ) - (D (A k)).card) =o[atTop] L := by
    refine IsBigO.trans_isLittleO (IsBigO.of_bound' ?_) ho
    filter_upwards [hm] with k hk
    let N := A k
    have lower : (D N).card ≤ (B N).card := by
      apply card_le_card
      rintro ⟨i,j⟩ h
      obtain ⟨hmem, hij, hle⟩ := mem_filter.mp h
      refine mem_filter.mpr ⟨hmem, hij, le_trans ?_ hle⟩
      calc
        ∑ t ∈ Icc i j, A t ≤ ∑ _t ∈ Icc i j, A j :=
          sum_le_sum fun t ht => ha.2.1.monotone (mem_Icc.mp ht).2
        _ = _ := by simp [Nat.card_Icc]
    let S := (B N).filter fun p => p.2-p.1 ≤ p.1
    -- Shift each block left by its span, preserving length.
    have good : S.card ≤ (D N).card := by
      apply card_le_card_of_injOn (fun p : ℕ × ℕ => (p.1-(p.2-p.1), p.1))
      · rintro ⟨i,j⟩ h
        simp only [S, B, mem_coe, mem_filter, mem_product, mem_range] at h
        simp only [D, mem_coe, mem_filter, mem_product, mem_range]
        refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
        rw [show i+1-(i-(j-i)) = j+1-i by omega]
        calc
          (j+1-i) * A i = ∑ _t ∈ Icc i j, A i := by simp [Nat.card_Icc]
          _ ≤ ∑ t ∈ Icc i j, A t :=
            sum_le_sum fun t ht => ha.2.1.monotone (mem_Icc.mp ht).1
          _ ≤ N := h.1.2.2
      · rintro ⟨i,j⟩ h ⟨a,b⟩ g e
        simp only [S, B, mem_coe, mem_filter, Prod.mk.injEq] at h g e ⊢
        omega
    have bad : (B N \ S).card ≤ (2*M k)^2 := by
      rw [sq, ← card_range (2*M k), ← card_product]
      apply card_le_card
      rintro ⟨i,j⟩ h
      obtain ⟨hb, hn⟩ := mem_sdiff.mp h
      have hij : i < j := (mem_filter.mp hb).2.1
      have hl := hk i j (mem_filter.mp hb).2.2
      have hx : ¬ j-i ≤ i := fun he => hn (mem_filter.mpr ⟨hb,he⟩)
      simp only [mem_product, mem_range]
      omega
    have upper : (B N).card ≤ (D N).card + (2*M k)^2 := by
      have he := card_sdiff_add_card_eq_card (show S ⊆ B N from filter_subset _ _)
      omega
    change ‖((B N).card : ℝ) - (D N).card‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast lower)),
      Real.norm_eq_abs, abs_of_nonneg (by positivity), sub_le_iff_le_add', ← Nat.cast_pow]
    exact_mod_cast upper
  have he : (fun k => ((B (A k)).card : ℝ)) ~[atTop] L := by
    apply (err.add_isEquivalent hd).congr_left
    filter_upwards with k
    exact sub_add_cancel _ _
  apply (he.div (IsEquivalent.refl (u := fun k => (A k : ℝ) * Real.log 2))).congr_right
  filter_upwards with k
  change L k / ((A k : ℝ) * Real.log 2) = _
  dsimp [L]
  rw [mul_div_mul_right _ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne', div_div_eq_mul_div]

end OMA.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R2_H1_R1
