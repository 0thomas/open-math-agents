import OMAReductions.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R2_H1_R1

open Finset

theorem OMA.solution : OMA.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R2_H1_R1.H1 := by
  intro A N hA
  rw [card_filter, sum_product, sum_comm]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  change (∑ i ∈ range (N+1), if i < j ∧ (j+1-i) * A j ≤ N then 1 else 0) = _
  rw [← card_filter]
  have he : ((range (N+1)).filter fun i => i < j ∧ (j+1-i) * A j ≤ N) =
      Ico (j+1-N / A j) j := by
    ext i
    rw [mem_filter, mem_range, mem_Ico, ← Nat.le_div_iff_mul_le (hA j)]
    omega
  rw [he, Nat.card_Ico]
  omega
