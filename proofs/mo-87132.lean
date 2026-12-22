import OMAStatements.S_mo_87132

-- k[t] tensor over k[t] with k[t] is k[t], which is not finite over k, while Z/B is.
theorem OMA.solution : type_of% @OMA.S_mo_87132.main := fun k _ _ _ _ _ _ _ ⟨e⟩ =>
  Polynomial.not_finite (.equiv (e.trans ((TensorProduct.rid _ _).restrictScalars k)))
