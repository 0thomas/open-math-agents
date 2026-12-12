import OMAReductions.R_Erdos19_erdos_19_variants_large_n_R1_H2_R2

/-! Large blocks with pairwise intersections of size at most one have linearly independent
shifted incidence vectors. This bounds the number of blocks by the size of the ground set. -/

open Finset

theorem OMA.solution : OMA.R_Erdos19_erdos_19_variants_large_n_R1_H2_R2.H1 := by
  classical
  intro n L hsize hinter
  let χ (A : ↥L) : Fin n → ℝ := fun i => if i ∈ A.val then 1 else 0
  have hsum (A : ↥L) : χ A ⬝ᵥ 1 = (A.val.card : ℝ) := by
    rw [dotProduct_one]
    simp [χ]
  have hsum' (A : ↥L) : 1 ⬝ᵥ χ A = (A.val.card : ℝ) := by
    rw [dotProduct_comm, hsum]
  have hdot (A B : ↥L) : χ A ⬝ᵥ χ B = ((A.val ∩ B.val).card : ℝ) := by
    simp [dotProduct, χ, inter_comm]
  -- Shift the centered vectors by one in every coordinate. Their sums become n,
  -- and the integer gap |A||B| ≥ n + 1 compensates for the shift.
  let v (A : ↥L) : Fin n → ℝ :=
    (n : ℝ) • χ A - ((A.val.card : ℝ) - 1) • (1 : Fin n → ℝ)
  let D : LinearMap.BilinForm ℝ (Fin n → ℝ) := dotProductBilin ℝ ℝ
  have hD : D.toQuadraticMap.PosDef := by
    intro x hx
    change 0 < x ⬝ᵥ x
    exact lt_of_le_of_ne (sum_nonneg fun i _ => mul_self_nonneg (x i))
      (Ne.symm (mt dotProduct_self_eq_zero.mp hx))
  have hpos (A : ↥L) : 0 < D 1 (v A) := by
    have hn : 0 < n := by
      have hcard : A.val.card ≤ n := by simpa using card_le_univ A.val
      have hs := hsize A.val A.property
      by_contra! h
      have hz : A.val.card = 0 := by omega
      simp [hz] at hs
    change 0 < (1 : Fin n → ℝ) ⬝ᵥ v A
    simp only [v, dotProduct_sub, dotProduct_smul, smul_eq_mul, hsum',
      one_dotProduct_one, Fintype.card_fin]
    linarith [show (0 : ℝ) < n by exact_mod_cast hn]
  have hpair : Pairwise fun A B => D (v A) (v B) ≤ 0 := by
    intro A B hne
    have hab : n < A.val.card * B.val.card := by
      rcases le_total A.val.card B.val.card with h | h
      · exact (hsize _ A.property).trans_le (Nat.mul_le_mul_left _ h)
      · exact (hsize _ B.property).trans_le (Nat.mul_le_mul_right _ h)
    have hle : n * (A.val ∩ B.val).card + 1 ≤ A.val.card * B.val.card := by
      have hi := hinter _ A.property _ B.property (fun e => hne (Subtype.ext e))
      exact (Nat.add_le_add_right ((Nat.mul_le_mul_left n hi).trans_eq (Nat.mul_one n)) 1).trans hab
    have hr : (n : ℝ) * (A.val ∩ B.val).card + 1 ≤ (A.val.card : ℝ) * B.val.card := by
      exact_mod_cast hle
    change v A ⬝ᵥ v B ≤ 0
    simp only [v, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, hdot, hsum, hsum', one_dotProduct_one, Fintype.card_fin]
    linarith only [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) n)]
  have hlin : LinearIndependent ℝ v :=
    D.linearIndependent_of_pairwise_le_zero hD (D 1) v hpos hpair
  simpa [Module.finrank_pi] using hlin.fintype_card_le_finrank
