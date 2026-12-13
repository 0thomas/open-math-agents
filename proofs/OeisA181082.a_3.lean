import FormalConjectures.OEIS.«181082»

open OeisA181082 PowerSeries Finset

theorem OMA.solution : type_of% @OeisA181082.a_3 := by
  rw [a, hannaExp, coeff_subst' ⟨1, rfl⟩, finsum_eq_sum_of_support_subset (s := {1,2,3})] <;>
    (try rintro (_|_|_|_|_)) <;>
    simp [pow_succ, coeff_mul, Nat.antidiagonal_succ, hannaLog, sum_Icc_succ_top]
  norm_num
