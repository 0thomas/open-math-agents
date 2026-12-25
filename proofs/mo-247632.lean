import OMAStatements.S_mo_247632

theorem OMA.solution : type_of% @OMA.S_mo_247632.main := by
  constructor
  · intro a b x y t hx hy hn
    refine ⟨by linarith, by linarith, ?_⟩
    simpa [or_comm] using hn
  · intro I e v h s
    have a := e.tsum_eq (fun i => v i / |v i| ^ (s+1))
    simp only [h,abs_neg,neg_div,tsum_neg] at a
    linarith
