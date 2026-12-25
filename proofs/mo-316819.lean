import OMAStatements.S_mo_316819

theorem OMA.solution : type_of% @OMA.S_mo_316819.main := by
  rintro a b c d ⟨x,y,h⟩
  constructor
  · by_contra! he
    obtain ⟨u,v,w⟩ := he
    apply h
    have u' : (a:ℝ)*c-b^2=0 := by exact_mod_cast u
    have v' : (b:ℝ)*d-c^2=0 := by exact_mod_cast v
    have w' : ((a:ℝ)+b)*(c+d)-(b+c)^2=0 := by exact_mod_cast w
    linear_combination (x^2-x*y)*u' + (y^2-x*y)*v' + x*y*w'
  · by_contra! he
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    have hc : c = 0 := by omega
    have hd : d = 0 := by omega
    simp [ha,hb,hc,hd] at h
