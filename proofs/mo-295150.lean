import OMAStatements.S_mo_295150
import Mathlib

lemma OMA.aux2 (k : Fin 7) :
    MvPolynomial.pderiv k (2 : MvPolynomial (Fin 7) ℝ) = 0 := by
  have h : (2 : MvPolynomial (Fin 7) ℝ) = MvPolynomial.C (2 : ℝ) := by
    first
      | exact (map_ofNat MvPolynomial.C 2).symm
      | simp
  rw [h]
  exact MvPolynomial.pderiv_C

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_mo_295150.main := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [OMA.S_mo_295150.act, OMA.S_mo_295150.fields, OMA.S_mo_295150.invariants,
      Fin.sum_univ_succ, MvPolynomial.pderiv_X, Pi.single_apply, OMA.aux2] <;>
    ring
