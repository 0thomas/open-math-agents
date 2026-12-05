import OMAStatements.S_mo_273981
import Mathlib

open Matrix Polynomial MvPolynomial

lemma OMA.S_mo_273981.E_eq :
    OMA.S_mo_273981.involutionEq 1 1 0 0 =
      Polynomial.C ((MvPolynomial.X (0, 0, 0) :
        MvPolynomial (OMA.S_mo_273981.CoeffIdx 1 1) ℂ) ^ 2 - 1) +
      Polynomial.C (-(MvPolynomial.X (0, 0, 1) :
        MvPolynomial (OMA.S_mo_273981.CoeffIdx 1 1) ℂ) ^ 2) * Polynomial.X ^ 2 := by
  have h : OMA.S_mo_273981.involutionEq 1 1 =
      (((OMA.S_mo_273981.genericMatrix 1 1).transpose.map (fun p => p.comp (-Polynomial.X))) *
        OMA.S_mo_273981.genericMatrix 1 1 - 1) := rfl
  have h2 : ∀ f : Fin (1 + 1) → Polynomial (MvPolynomial (OMA.S_mo_273981.CoeffIdx 1 1) ℂ),
      ∑ k, f k = f 0 + f 1 := fun f => Fin.sum_univ_two f
  rw [h, Matrix.sub_apply, Matrix.mul_apply]
  simp only [Matrix.map_apply, Matrix.transpose_apply, OMA.S_mo_273981.genericMatrix,
    Matrix.one_apply_eq, h2, Finset.univ_unique, Finset.sum_singleton,
    Polynomial.add_comp, Polynomial.monomial_comp, Fin.default_eq_zero, Fin.val_zero, Fin.val_one,
    Fin.isValue]
  simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_sub, Polynomial.C_neg,
    Polynomial.C_pow, Polynomial.C_1]
  ring

lemma OMA.S_mo_273981.coeff_E (d : ℕ) :
    (OMA.S_mo_273981.involutionEq 1 1 0 0).coeff d =
      (if d = 0 then (MvPolynomial.X (0, 0, 0) :
        MvPolynomial (OMA.S_mo_273981.CoeffIdx 1 1) ℂ) ^ 2 - 1 else 0) +
      (if d = 2 then -(MvPolynomial.X (0, 0, 1) :
        MvPolynomial (OMA.S_mo_273981.CoeffIdx 1 1) ℂ) ^ 2 else 0) := by
  rw [OMA.S_mo_273981.E_eq, Polynomial.coeff_add, Polynomial.coeff_C,
    Polynomial.coeff_C_mul_X_pow]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_273981.main) := by
  intro h
  have hred := h 1 1
  let φ : MvPolynomial (OMA.S_mo_273981.CoeffIdx 1 1) ℂ →+* DualNumber ℂ :=
    MvPolynomial.eval₂Hom (algebraMap ℂ (DualNumber ℂ))
      (fun idx => if idx.2.2 = 0 then 1 else DualNumber.eps)
  have hφa : φ (MvPolynomial.X (0, 0, 0)) = 1 := by simp [φ]
  have hφb : φ (MvPolynomial.X (0, 0, 1)) = DualNumber.eps := by simp [φ]
  have hle : OMA.S_mo_273981.involutionIdeal 1 1 ≤ RingHom.ker φ := by
    unfold OMA.S_mo_273981.involutionIdeal
    rw [Ideal.span_le]
    rintro z ⟨i, j, d, rfl⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [SetLike.mem_coe, RingHom.mem_ker, OMA.S_mo_273981.coeff_E]
    by_cases h0 : d = 0
    · subst h0
      simp [hφa]
    · by_cases h2 : d = 2
      · subst h2
        simp [hφb]
      · simp [h0, h2]
  have hb2 : (MvPolynomial.X (0, 0, 1) : MvPolynomial (OMA.S_mo_273981.CoeffIdx 1 1) ℂ) ^ 2 ∈
      OMA.S_mo_273981.involutionIdeal 1 1 := by
    have hneg : -(MvPolynomial.X (0, 0, 1) : MvPolynomial (OMA.S_mo_273981.CoeffIdx 1 1) ℂ) ^ 2 ∈
        OMA.S_mo_273981.involutionIdeal 1 1 := by
      apply Ideal.subset_span
      refine ⟨0, 0, 2, ?_⟩
      rw [OMA.S_mo_273981.coeff_E]
      simp
    simpa using (OMA.S_mo_273981.involutionIdeal 1 1).neg_mem hneg
  have hb : (MvPolynomial.X (0, 0, 1) : MvPolynomial (OMA.S_mo_273981.CoeffIdx 1 1) ℂ) ∉
      OMA.S_mo_273981.involutionIdeal 1 1 := by
    intro hmem
    have h1 := hle hmem
    rw [RingHom.mem_ker, hφb] at h1
    have h3 := congrArg TrivSqZeroExt.snd h1
    simp at h3
  have hnil : IsNilpotent (Ideal.Quotient.mk (OMA.S_mo_273981.involutionIdeal 1 1)
      (MvPolynomial.X (0, 0, 1))) :=
    ⟨2, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hb2⟩
  have h4 := hred.eq_zero _ hnil
  rw [Ideal.Quotient.eq_zero_iff_mem] at h4
  exact hb h4
