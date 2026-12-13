import OMAReductions.R_opg_wide_partition_conjecture_R2_H2_R7

-- Step opg-wide-partition-conjecture.R2.H2.R7.H2: hypothesis H2 of reduction opg-wide-partition-conjecture.R2.H2.R7
-- Credit: @kaceymon
-- Idea: a = 2 and 1 is a part, so {2,2,1} is a subpartition; its conjugate [3,2] is not dominated by [2,2,1], so the partition is not wide (vacuous).

open OMA.S_opg_wide_partition_conjecture in
theorem OMA.solution : OMA.R_opg_wide_partition_conjecture_R2_H2_R7.H2 := by
  intro n lam a ha hc _ hb hw
  exfalso
  obtain ⟨b, hbm, hba⟩ := hb
  have hbpos := lam.parts_pos hbm
  obtain ⟨rfl, rfl⟩ : b = 1 ∧ a = 2 := by omega
  have h1 : 0 < lam.parts.count 1 := Multiset.count_pos.mpr hbm
  have hle : ({2, 2, 1} : Multiset ℕ) ≤ lam.parts := by
    rw [Multiset.le_iff_count]
    intro x
    by_cases hx2 : x = 2
    · subst hx2; rw [hc]; decide
    by_cases hx1 : x = 1
    · subst hx1; simp; omega
    simp [hx1, hx2]
  have h := hw _ hle 1
  have hcj : conjugate ({2, 2, 1} : Multiset ℕ) = [3, 2] := by
    simp [conjugate, List.range_succ]
    decide
  have hmem : ∀ x ∈ sortedParts ({2, 2, 1} : Multiset ℕ), x ≤ 2 := by
    intro x hx
    rw [sortedParts, Multiset.mem_sort] at hx
    simp at hx
    omega
  have hsp : ∀ l : List ℕ, (∀ x ∈ l, x ≤ 2) → (l.take 1).sum ≤ 2 := by
    intro l hl
    cases l with
    | nil => simp
    | cons y t => simpa using hl y (by simp)
  have := hsp _ hmem
  rw [hcj] at h
  have h3 : (List.take 1 [3, 2]).sum = 3 := rfl
  rw [h3] at h
  omega
