import FormalConjectures.OEIS.«181076»

open PowerSeries OeisA181076 Finset.Nat

theorem OMA.solution : type_of% @OeisA181076.a_4 := by
  erw [a, coeff_subst' ⟨1, rfl⟩, finsum_eq_sum_of_support_subset (s := {1,2,3,4})] <;>
    (try rintro (_|_|_|_|_|d)) <;>
    simp [pow_succ, coeff_mul, antidiagonal_succ] <;>
    simp [hannaLog]
  decide +kernel
