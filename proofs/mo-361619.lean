import OMAStatements.S_mo_361619

theorem OMA.solution : type_of% @OMA.S_mo_361619.main := by
  intro f ε g α
  refine ⟨?_,?_,?_⟩
  · intro x y h
    have e : 1 - x^2 - y^2 = 0 := by linarith
    constructor
    · simp [g,e]
    · intro a b
      unfold α
      linarith
  · intro x y t u v w
    have d : HasDerivAt (fun s => g x y + s) 1 t := (hasDerivAt_id' t).const_add _
    have e : HasDerivAt (fun s => w*s+t) w 0 := by
      simpa using (((hasDerivAt_id' (0:ℝ)).const_mul w).add_const t)
    rw [d.deriv,e.deriv]
    exact ⟨rfl,rfl⟩
  · intro a b
    simp [Matrix.det_fin_three]
