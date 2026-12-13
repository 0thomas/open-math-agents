import OMAReductions.R_Erdos595_erdos_595_R2_H1_R2

theorem OMA.solution : OMA.R_Erdos595_erdos_595_R2_H1_R2.H2 := by
  classical
  intro W R sym irr free I inst p
  letI := Fintype.ofFinite (Set.range p)
  let e := Fintype.equivFin (Set.range p)
  let G : SimpleGraph (Fin (Fintype.card (Set.range p))) :=
    { Adj := fun i j => R (e.symm i).val (e.symm j).val
      symm := ⟨fun _ _ h => sym _ _ h⟩
      loopless := ⟨fun _ => irr _⟩ }
  refine ⟨_, G, ?_, fun i => e (Set.rangeFactorization p i), ?_, ?_⟩
  · rw [SimpleGraph.cliqueFree_iff, isEmpty_iff]
    intro f
    exact free ⟨fun i => (e.symm (f i)).val, fun i j hij =>
      f.toHom.map_rel' (show (SimpleGraph.completeGraph (Fin 4)).Adj i j from hij)⟩
  · intro i j h
    exact congrArg e (Subtype.ext h)
  · intro i j h
    simpa only [G, Equiv.symm_apply_apply, Set.rangeFactorization] using h
