import OMAStatements.S_mo_365548

theorem OMA.solution : type_of% @OMA.S_mo_365548.main := by
  intro A B C _ _ _ d e a p D u v H K hp hu hv Hh Kh x y hx hy hb
  have h : e (p x) = 0 := by rw [hp,hx,map_zero]
  have c : a (u (p x)) = 0 := by rw [hu,h,map_zero]
  refine ⟨c, by rw [hv,hp,hy,map_zero,map_zero], ?_⟩
  obtain ⟨z,hz⟩ := hb
  have h1 := Hh (p x)
  rw [h, map_zero, add_zero] at h1
  have h2 := Kh (u (p x))
  rw [c,map_zero,add_zero] at h2
  refine ⟨v (H (p x)) - K (u (p x)) + v (p z),?_⟩
  rw [map_add,map_sub,hv,hv,← h1,← h2,hp,← hz,map_sub,map_sub,map_sub]
  abel
