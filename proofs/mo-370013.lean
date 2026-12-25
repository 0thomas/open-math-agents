import OMAStatements.S_mo_370013

theorem OMA.solution : type_of% @OMA.S_mo_370013.main := by
  intro C _ two d s t hd hs ht x hx
  constructor
  · rw [hs,hx,map_zero,AddMonoidHom.zero_apply,map_zero,zero_add,zero_add,two]
  · intro a
    refine ⟨s x a + s a x + s a (d a) + t a a,?_⟩
    simp only [map_add,AddMonoidHom.add_apply,hs,ht,hd,hx,map_zero,
      AddMonoidHom.zero_apply,add_zero,zero_add]
    have h : t x a + t a x + t a (d a) + t (d a) a +
        (t x a + t a x + t a (d a) + t (d a) a) = 0 := two _
    symm
    apply sub_eq_zero.mp
    exact Eq.trans (by abel : _ = t x a + t a x + t a (d a) + t (d a) a +
        (t x a + t a x + t a (d a) + t (d a) a)) h
