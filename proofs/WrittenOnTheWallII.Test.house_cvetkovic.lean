import FormalConjectures.WrittenOnTheWallII.Test

open SimpleGraph Matrix Polynomial WrittenOnTheWallII.Test

theorem OMA.solution : type_of% @WrittenOnTheWallII.Test.house_cvetkovic := by
  classical
  have h : (HouseGraph.adjMatrix ℝ).charpoly = X * (X + 2) * (X^3 - 2*X^2 - 2*X + 2) := by
    simp [charpoly, det_succ_row_zero, Fin.sum_univ_succ, charmatrix_apply, Fin.succAbove,
      HouseGraph]
    ring
  let g (x : ℝ) := x^3 - 2*x^2 - 2*x + 2
  have f (u v : ℝ) (k : u ≤ v) (m : 0 ∈ Set.uIcc (g u) (g v)) : ∃ x ∈ Set.Icc u v, g x = 0 :=
    Set.uIcc_of_le k ▸ intermediate_value_uIcc (by fun_prop) m
  obtain ⟨a, ha, fa⟩ := f (-3/2) (-1) (by norm_num) (by norm_num [g, Set.uIcc])
  obtain ⟨b, hb, fb⟩ := f (1/2) 1 (by norm_num) (by norm_num [g, Set.uIcc])
  obtain ⟨c, hc, fc⟩ := f 2 3 (by norm_num) (by norm_num [g, Set.uIcc])
  let r : List ℝ := [a, b, c, -2, 0]
  have q : (HouseGraph.adjMatrix ℝ).charpoly.roots = r := by
    refine roots_eq_of_natDegree_le_card_of_ne_zero (S := (⟨r, by simp [r]; grind⟩ : Finset ℝ))
      (fun x hx => ?_) (by change _ ≤ 5; simp) (charpoly_monic _).ne_zero
    simp [r] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp [h, fa, fb, fc, g] at *
  simp [cvetkovic, q, r, List.countP_cons]
  clear h q f
  grind
