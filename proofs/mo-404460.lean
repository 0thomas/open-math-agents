import OMAStatements.S_mo_404460

open OMA.S_mo_404460 Real

-- Test the law at the point side: its first normal coordinate vanishes at both base points,
-- while the meridian point has first coordinate t.
theorem OMA.solution : type_of% @OMA.S_mo_404460.main := fun t h k => by
  have := sin_pos_of_pos_of_lt_pi h (by linarith)
  have := cos_pos_of_mem_Ioo ⟨by linarith, k⟩
  simp [meridian, dot, ← sq, coords, sphereLog, tangent, side, arccos_cos h.le (by linarith)]
  use by linarith, 0, 1, 0
  grind
