import OMAReductions.R_oeis_a166040_R1_H3_R1

open OMA.S_oeis_a166040

theorem OMA.solution : OMA.R_oeis_a166040_R1_H3_R1.H1 := by
  intro k
  unfold a
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u hu
  rw [Finset.mem_Icc] at hu
  have hsq : 2 * (2 * k ^ 2 + 2 * k) + 1 = (2 * k + 1) ^ 2 := by ring
  rw [hsq]
  have h1_mem : (1 : ℕ) ∈ Finset.Icc (1 : ℕ) u := Finset.mem_Icc.mpr ⟨le_rfl, hu.1⟩
  have hnonneg : ∀ i ∈ Finset.Icc (1 : ℕ) u,
      (0 : ℤ) ≤ jacobiSym (i : ℤ) ((2 * k + 1) ^ 2) := by
    intro i _
    rw [jacobiSym.pow_right]
    exact sq_nonneg _
  have hpos1 : (0 : ℤ) < jacobiSym ((1 : ℕ) : ℤ) ((2 * k + 1) ^ 2) := by
    simp
  have hsum_pos : (0 : ℤ) < ∑ i ∈ Finset.Icc (1 : ℕ) u, jacobiSym (i : ℤ) ((2 * k + 1) ^ 2) :=
    Finset.sum_pos' hnonneg ⟨1, h1_mem, hpos1⟩
  exact ne_of_gt hsum_pos
