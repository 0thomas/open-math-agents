import OMAStatements.S_mo_259177
import Mathlib

open IntermediateField Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_259177.main := by
  intro n z hn hz S hα
  classical
  have hzint : IsIntegral ℚ z := (hz.isIntegral hn).tower_top
  let K : IntermediateField ℚ ℂ := ℚ⟮z⟯
  haveI : FiniteDimensional ℚ K := adjoin.finiteDimensional hzint
  let g : K := AdjoinSimple.gen ℚ z
  have hg : (g : ℂ) = z := AdjoinSimple.coe_gen ℚ z
  have hgn : g ^ n = 1 := by
    apply Subtype.ext
    simp [hg, hz.pow_eq_one]
  let a : K := ∑ i ∈ S, g ^ i.val
  have ha : (a : ℂ) = ∑ i ∈ S, z ^ i.val := by
    simp [a, hg]
  have ha0 : a ≠ 0 := by
    intro h
    apply hα
    rw [← ha, h]
    rfl
  have hgint : IsIntegral ℤ g :=
    ⟨X ^ n - 1, monic_X_pow_sub_C 1 hn.ne', by simp [hgn]⟩
  have haint : IsIntegral ℤ a := IsIntegral.sum _ (fun i _ => hgint.pow _)
  have hNint : IsIntegral ℤ (Algebra.norm ℚ a) := Algebra.isIntegral_norm ℚ haint
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hNint
  have hN0 : Algebra.norm ℚ a ≠ 0 := Algebra.norm_ne_zero_iff.mpr ha0
  have hm0 : m ≠ 0 := by
    rintro rfl
    apply hN0
    rw [← hm]
    simp
  have hprod : algebraMap ℚ ℂ (Algebra.norm ℚ a) = ∏ σ : K →ₐ[ℚ] ℂ, σ a :=
    Algebra.norm_eq_prod_embeddings ℚ ℂ a
  have h1 : (1 : ℝ) ≤ ∏ σ : K →ₐ[ℚ] ℂ, ‖σ a‖ := by
    rw [← norm_prod, ← hprod, ← hm]
    simp
    exact_mod_cast Int.one_le_abs hm0
  have hbound : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ a‖ ≤ (S.card : ℝ) := by
    intro σ
    have hσg : ∀ k : ℕ, ‖σ g ^ k‖ = 1 := by
      intro k
      have : ‖σ g‖ = 1 :=
        Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hgn, map_one]) hn.ne'
      rw [norm_pow, this, one_pow]
    calc ‖σ a‖ = ‖∑ i ∈ S, σ g ^ i.val‖ := by simp [a, map_sum]
      _ ≤ ∑ i ∈ S, ‖σ g ^ i.val‖ := norm_sum_le _ _
      _ = S.card := by simp [hσg]
  have hcard : Fintype.card (K →ₐ[ℚ] ℂ) = n.totient := by
    rw [AlgHom.card, adjoin.finrank hzint, ← cyclotomic_eq_minpoly_rat hz hn,
      natDegree_cyclotomic]
  let σ₀ : K →ₐ[ℚ] ℂ := K.val
  have hσ₀ : σ₀ a = ∑ i ∈ S, z ^ i.val := ha
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ σ₀), hσ₀] at h1
  refine h1.trans ?_
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc ∏ σ ∈ Finset.univ.erase σ₀, ‖σ a‖
      ≤ ∏ σ ∈ Finset.univ.erase σ₀, (S.card : ℝ) :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun σ _ => hbound σ)
    _ = (S.card : ℝ) ^ (n.totient - 1) := by
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        hcard]
