import OMAStatements.S_mo_420709

theorem OMA.solution : type_of% @OMA.S_mo_420709.main := by
  intro P U V R _ _ _ _ q e L
  let f := L.comp (e.symm.toAddMonoidHom.comp q)
  refine ⟨f, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x u h
    change L (e.symm (q x)) = L u
    rw [h, e.symm_apply_apply]
  · intro x
    constructor
    · exact fun h => ⟨e.symm (q x), h, e.apply_symm_apply _⟩
    · rintro ⟨u,hu,h⟩
      change L (e.symm (q x)) = 0
      rw [← h, e.symm_apply_apply,hu]
  · intro h
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨e.symm (q x),rfl⟩
    · rintro ⟨u,rfl⟩
      obtain ⟨x,hx⟩ := h (e u)
      exact ⟨x,by change L (e.symm (q x)) = L u; rw [hx, e.symm_apply_apply]⟩
  · intro g h
    exact AddMonoidHom.ext fun x => h.1 x (e.symm (q x)) (e.apply_symm_apply _).symm
