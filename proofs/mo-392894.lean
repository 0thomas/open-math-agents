import OMAStatements.S_mo_392894

open OMA.S_mo_392894

theorem OMA.solution : type_of% @OMA.S_mo_392894.main := by
  constructor
  · refine ⟨1, ?_⟩
    intro i j h
    unfold d1 at h
    exact if_neg (by omega)
  · rintro ⟨R,h⟩
    have hR := h R (R+1) (by
      unfold d2
      push_cast
      rw [show (R:ℤ)^2 - (R+1:ℤ)^2 = -(2*R+1) by ring]
      omega)
    simp [shiftOp] at hR
