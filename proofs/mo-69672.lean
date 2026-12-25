import OMAStatements.S_mo_69672

theorem OMA.solution : type_of% @OMA.S_mo_69672.main := by
  intro A B C _ _ _
  refine ⟨⟨fun f => ⟨fun a => ⟨fun b => f (a,b), ?_⟩, ?_⟩,
    fun g => ⟨fun p => g p.1 p.2, ?_⟩, ?_, ?_⟩⟩
  · intro b b' h
    exact f.monotone (show (a,b) ≤ (a,b') from ⟨le_rfl,h⟩)
  · intro a a' h b
    exact f.monotone (show (a,b) ≤ (a',b) from ⟨h,le_rfl⟩)
  · intro p q h
    exact (g.monotone h.1 p.2).trans ((g q.1).monotone h.2)
  · intro f
    rfl
  · intro g
    rfl
