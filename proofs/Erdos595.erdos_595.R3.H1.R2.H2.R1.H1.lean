import OMAReductions.R_Erdos595_erdos_595_R3_H1_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos595_erdos_595_R3_H1_R2_H2_R1.H1 := by
  intro X E
  -- Inclusion of predecessor sets records reachability.
  let pred (y : X) : Set X := {x | Relation.ReflTransGen E x y}
  refine ⟨LinearExtension (Set X), inferInstance, fun x => toLinearExtension (pred x), ?_, ?_⟩
  · intro x y h
    apply toLinearExtension.monotone
    intro z hz
    exact Relation.ReflTransGen.tail hz h
  · intro x y h
    change pred x = pred y at h
    change x ∈ pred y
    rw [← h]
    exact Relation.ReflTransGen.refl
