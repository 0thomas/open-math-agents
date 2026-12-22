import OMAStatements.S_mo_254941
open OMA.S_mo_254941 Nat Real
-- Leibniz rule for the iterated derivative gives laguerre n a 1 = laguerreNumerator n a / n!, and both parts follow.
theorem OMA.solution : type_of% @OMA.S_mo_254941.main := by
  intro n a _
  have k n : laguerre n a 1 = laguerreNumerator n a / n ! := by
    rw [laguerre, iteratedDeriv_fun_mul (by fun_prop) (by fun_prop)]
    simp only [iteratedDeriv_exp_const_mul, iteratedDeriv_pow]
    simp [laguerreNumerator, Finset.mul_sum, exp_neg, mul_comm, mul_left_comm]
  simp [k, factorial_ne_zero, factorial_succ]
  intro
  field_simp
