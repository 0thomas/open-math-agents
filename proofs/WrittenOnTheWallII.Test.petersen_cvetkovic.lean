import FormalConjectures.WrittenOnTheWallII.Test

open SimpleGraph Matrix Polynomial WrittenOnTheWallII.Test Multiset

theorem OMA.solution : type_of% @WrittenOnTheWallII.Test.petersen_cvetkovic := by
  let A := PetersenGraph.adjMatrix ℚ
  let B : Matrix PetersenVertex (Fin 5) ℚ := fun v i => if i ∈ v.1 then 1 else 0
  let J : Matrix (Fin 5) (Fin 5) ℚ := vecMulVec 1 1
  let D := B * ((1 / 4 : ℚ) • J - 1)
  have hp : A.charpoly = (X - C 1)^5 * (X + C 2)^4 * (X - C 3) := by
    rw [show A = A - 1 - scalar _ (-1) by rw [map_neg, map_one]; abel,
      charpoly_sub_scalar, show A - 1 = D * Bᵀ by decide +kernel,
      charpoly_mul_comm_of_le _ _ (by decide +kernel),
      show Bᵀ * D = J - scalar _ 3 by decide +kernel,
      charpoly_sub_scalar, charpoly_vecMulVec, card_petersenVertex]
    norm_num [dotProduct, Fin.sum_univ_five, smul_eq_C_mul, C_ofNat]
    ring
  rw [cvetkovic, show PetersenGraph.adjMatrix ℝ = A.map (Rat.castHom ℝ) by
      ext i j; simp [A, adjMatrix_apply, apply_ite], charpoly_map, hp]
  norm_num [-map_one, roots_mul, X_sub_C_ne_zero, X_add_C_ne_zero,
    countP_eq_card_filter, filter_nsmul, filter_singleton]
