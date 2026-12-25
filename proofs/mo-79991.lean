import OMAStatements.S_mo_79991

theorem OMA.solution : type_of% @OMA.S_mo_79991.main := by
  intro X Y G _ f allowed ind act h
  constructor
  · rintro ⟨g,hg,he⟩
    rw [h g hg] at he
    exact ⟨g,hg,eq_inv_of_mul_eq_one_left he⟩
  · rintro ⟨g,hg,he⟩
    exact ⟨g,hg,by rw [h g hg, he, inv_mul_cancel]⟩
