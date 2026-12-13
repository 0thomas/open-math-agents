import FormalConjectures.WrittenOnTheWallII.Test

open SimpleGraph Walk

theorem OMA.solution : type_of% @WrittenOnTheWallII.Test.petersen_girth :=
  congrArg (·.toNat) <| le_antisymm
    (let ⟨_, ⟨_, u⟩, h⟩ := (by decide :
      ∃ a, ∃ p : {p : petersenGraph.Walk a a | p.length = 5}, p.1.edges.Nodup)
    u ▸ IsCircuit.egirth_le_length ⟨⟨h⟩, by grind⟩)
    (le_egirth.2 fun a w h => not_lt.1 fun l => h.1.2
      ((by decide : ∀ a (p : {p : petersenGraph.Walk a a | p.length < 5}),
        p.1.edges.Nodup → p.1 = nil) a ⟨w, by simp_all⟩ h.1.1.1))
