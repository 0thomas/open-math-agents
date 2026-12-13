import FormalConjectures.OEIS.«181076»

open PowerSeries OeisA181076 Finset Nat

theorem OMA.solution : type_of% @OeisA181076.a_3 := by
  rw [a, hannaExp, coeff_subst' ⟨1, rfl⟩,
    finsum_eq_sum_of_support_subset (s := Icc 1 3)] <;>
    (try rintro (_|_|_|_|d) <;> simp) <;>
    norm_num [pow_succ, coeff_mul, antidiagonal_succ, hannaLog, sum_Icc_succ_top]
