import OMAReductions.R_Erdos654_erdos_654_parts_ii_R1_H2_R2

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos654_erdos_654_parts_ii_R1_H2_R2.H1 := by
  intro n i f
  let s := univ.erase i
  let F := fun y : ℝ => s.filter fun j => f j = y
  let row := fun j : Fin n => ∑ k : Fin n,
    if i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ f j = f k then 1 else 0
  have maps : ∀ j ∈ s, f j ∈ s.image f := fun j hj => mem_image_of_mem f hj
  have rows : (∑ j, row j) = ∑ j ∈ s, row j := by
    symm
    apply sum_subset (subset_univ s)
    intro j _ hj
    have : j = i := by simpa [s] using hj
    simp [this, row]
  have size : (∑ _j ∈ s, (4 : ℕ)) = 4 * (n - 1) := by
    simp [s, card_erase_of_mem, Nat.mul_comm]
  change 4 * (n - 1) ≤ (∑ j, row j) + 6 * (s.image f).card
  rw [← size, rows, ← sum_fiberwise_of_maps_to maps (fun _ => (4 : ℕ)),
    ← sum_fiberwise_of_maps_to maps row,
    show 6 * (s.image f).card = ∑ _y ∈ s.image f, (6 : ℕ) by simp [Nat.mul_comm],
    ← sum_add_distrib]
  apply sum_le_sum
  intro y _
  have count : (∑ j ∈ F y, row j) = ∑ _j ∈ F y, ((F y).card - 1) := by
    apply sum_congr rfl
    intro j hj
    obtain ⟨hs, he⟩ := mem_filter.mp hj
    have hij := (mem_erase.mp hs).1.symm
    rw [← card_erase_of_mem hj, card_eq_sum_ones]
    have eq : (F y).erase j = univ.filter fun k =>
        i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ f j = f k := by
      ext k
      simp [F, s, hij, he, ne_comm, eq_comm, and_comm, and_left_comm, and_assoc]
    rw [eq, sum_filter]
  change (∑ _j ∈ F y, (4 : ℕ)) ≤ (∑ j ∈ F y, row j) + 6
  rw [count]
  simp only [sum_const, smul_eq_mul]
  generalize (F y).card = t
  by_cases h : t ≤ 2
  · interval_cases t <;> decide
  · have ht : t - 1 + 1 = t := by omega
    nlinarith [Nat.mul_le_mul_left (t - 1) (show 3 ≤ t by omega),
      congrArg (fun z : ℕ => t * z) ht, Nat.mul_le_mul_left t (show 3 ≤ t by omega),
      Nat.zero_le ((t - 3) * (t - 2)), show t - 3 + 3 = t by omega,
      show t - 2 + 2 = t by omega]
