import OMAReductions.R_oeis_a016742_R1_H2_R1
import Mathlib

open Matrix

theorem OMA.solution : OMA.R_oeis_a016742_R1_H2_R1.H1 := by
  let H : Matrix (Fin 4) (Fin 4) ℤ := fun i j => if i = j then -1 else 1
  refine ⟨H, ?_, ?_, 2, ?_, ?_⟩
  · intro i j
    dsimp [H]
    split_ifs <;> simp
  · ext i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i
    fin_cases i <;> decide
  · intro j
    fin_cases j <;> decide
