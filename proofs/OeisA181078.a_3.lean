import FormalConjectures.OEIS.«181078»

open PowerSeries OeisA181078

theorem OMA.solution : type_of% @OeisA181078.a_3 := by
  erw [a, coeff_subst', hannaLog, eq_X_mul_shift_add_const (mk _),
    finsum_eq_sum_of_support_subset (s := {0, 1, 2, 3})] <;>
    simp [mul_pow, coeff_X_pow_mul', coeff_one_pow]
  decide +kernel
  lia
  rfl
