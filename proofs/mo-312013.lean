import OMAStatements.S_mo_312013

theorem OMA.solution : type_of% @OMA.S_mo_312013.main := by
  intro X T _ _ w h D
  ext x z
  obtain ⟨e,he⟩ := h x z
  let f (p : X × T × T) := w x p.1 p.2.1 * w p.1 z p.2.2
  have ha : ∑ p, f p = -(∑ p, f p) := by
    calc
      _ = ∑ p, f (e p) := (Equiv.sum_comp e f).symm
      _ = ∑ p, -f p := Finset.sum_congr rfl (fun p _ => he p)
      _ = _ := Finset.sum_neg_distrib f
  have hz : ∑ p, f p = 0 := by omega
  simp only [D, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, Finset.sum_mul]
  simpa only [f, Fintype.sum_prod_type, Finset.mul_sum] using hz
