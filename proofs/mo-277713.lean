import OMAStatements.S_mo_277713

theorem OMA.solution : type_of% @OMA.S_mo_277713.main := by
  intro A B C D E _ _ _ _ _ f g h k hf hg hh
  constructor
  · intro hc
    refine ⟨fun b => (hf b).mp (hc.elim _ _), ?_⟩
    intro x y he
    obtain ⟨c,hc'⟩ := (hh (x-y)).mp (by rw [map_sub, he, sub_self])
    rw [hc.elim c 0,map_zero] at hc'
    exact sub_eq_zero.mp hc'.symm
  · rintro ⟨hs,hi⟩
    have hz (c : C) : c = 0 := by
      have hk := (hh (h c)).mpr ⟨c,rfl⟩
      obtain ⟨b,rfl⟩ := (hg c).mp (hi (hk.trans (map_zero k).symm))
      exact (hf b).mpr (hs b)
    exact ⟨fun c d => (hz c).trans (hz d).symm⟩
