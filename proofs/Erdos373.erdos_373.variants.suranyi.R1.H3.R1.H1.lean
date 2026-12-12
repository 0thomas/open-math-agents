import OMAReductions.R_Erdos373_erdos_373_variants_suranyi_R1_H3_R1

theorem OMA.solution : OMA.R_Erdos373_erdos_373_variants_suranyi_R1_H3_R1.H1 := by
  intro d
  apply (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero d)).mpr
  calc
    d / 2 + d / 4 + d / 8 = ∑ i ∈ Finset.Ico 1 4, d / 2 ^ i := by
      rw [show Finset.Ico 1 4 = ({1, 2, 3} : Finset ℕ) by decide]
      norm_num [Finset.sum_insert, add_assoc]
    _ ≤ ∑ i ∈ Finset.Ico 1 (Nat.log 2 d + 4), d / 2 ^ i :=
      Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right (Nat.le_add_left _ _))
    _ = d.factorial.factorization 2 :=
      (Nat.factorization_factorial Nat.prime_two (by omega : Nat.log 2 d < Nat.log 2 d + 4)).symm
