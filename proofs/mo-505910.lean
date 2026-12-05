import OMAStatements.S_mo_505910
import Mathlib

open OMA.S_mo_505910

lemma OMA.S_mo_505910.m12 : minor (x ^ 2) (y ^ 2) = 4 * x * y := by
  unfold minor
  simp [MvPowerSeries.pderiv_pow, Derivation.leibniz]
  ring

lemma OMA.S_mo_505910.m13 : minor (x ^ 2) (x * y ^ 2) = 4 * x ^ 2 * y := by
  unfold minor
  simp [MvPowerSeries.pderiv_pow, Derivation.leibniz]
  ring

lemma OMA.S_mo_505910.m23 : minor (y ^ 2) (x * y ^ 2) = -2 * y ^ 3 := by
  unfold minor
  simp [MvPowerSeries.pderiv_pow, Derivation.leibniz]
  ring

lemma OMA.S_mo_505910.s2 :
    {p | ∃ i j : Fin 2, i < j ∧ p = minor (![x ^ 2, y ^ 2] i) (![x ^ 2, y ^ 2] j)} =
      {4 * x * y} := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, j, hij, rfl⟩
    fin_cases i <;> fin_cases j
    · exact absurd hij (by decide)
    · exact m12
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
  · rintro rfl
    exact ⟨0, 1, by decide, m12.symm⟩

lemma OMA.S_mo_505910.s3 :
    {p | ∃ i j : Fin 3, i < j ∧
        p = minor (![x ^ 2, y ^ 2, x * y ^ 2] i) (![x ^ 2, y ^ 2, x * y ^ 2] j)} =
      {4 * x * y, 4 * x ^ 2 * y, -2 * y ^ 3} := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, j, hij, rfl⟩
    fin_cases i <;> fin_cases j
    · exact absurd hij (by decide)
    · exact Or.inl m12
    · exact Or.inr (Or.inl m13)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact Or.inr (Or.inr m23)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, 1, by decide, m12.symm⟩
    · exact ⟨0, 2, by decide, m13.symm⟩
    · exact ⟨1, 2, by decide, m23.symm⟩

lemma OMA.S_mo_505910.not_mem : (-2 * y ^ 3 : R) ∉ Ideal.span {4 * x * y} := by
  rw [Ideal.mem_span_singleton]
  rintro ⟨c, hc⟩
  have h1 : (-2 * y ^ 3 : R) = MvPowerSeries.X 0 * (4 * y * c) := by
    rw [hc]
    ring
  have hnle : ¬ (Finsupp.single (0 : Fin 2) 1 ≤ Finsupp.single (1 : Fin 2) 3) := by
    intro h
    have h0 := h 0
    simp at h0
  have h2 := congrArg (MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 3)) h1
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, if_neg hnle] at h2
  simp [neg_mul, two_mul, MvPowerSeries.coeff_X_pow] at h2

theorem OMA.solution : type_of% @OMA.S_mo_505910.main := by
  have J2 : Jac ![x ^ 2, y ^ 2] = Ideal.span {4 * x * y} := congrArg Ideal.span s2
  have J3 : Jac ![x ^ 2, y ^ 2, x * y ^ 2] =
      Ideal.span {4 * x * y, 4 * x ^ 2 * y, -2 * y ^ 3} := congrArg Ideal.span s3
  refine ⟨?_, J2, J3, ?_⟩
  · apply le_antisymm
    · apply Ideal.span_mono
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
      tauto
    · rw [Ideal.span_le]
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · rw [J2, J3]
    refine lt_of_le_of_ne (Ideal.span_mono (by simp)) (fun h => not_mem ?_)
    rw [h]
    exact Ideal.subset_span (by simp)
