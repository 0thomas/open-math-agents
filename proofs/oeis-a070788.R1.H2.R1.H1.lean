import OMAReductions.R_oeis_a070788_R1_H2_R1
import Mathlib

open OMA.S_oeis_a070788

theorem OMA.solution : OMA.R_oeis_a070788_R1_H2_R1.H1 := by
  intro y j
  induction j generalizing y with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hstep : y ≤ T y := by
      unfold T
      omega
    exact le_trans hstep (ih (T y))
