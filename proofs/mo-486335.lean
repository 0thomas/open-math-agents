import OMAStatements.S_mo_486335

-- Countermodel: propositions are Fin 3 with Holds = nonzero, so top = 1 and P = 2 are distinct true propositions.
open OMA.S_mo_486335 in
theorem OMA.solution : type_of% @OMA.S_mo_486335.main :=
  ⟨fun _ _ => Classical.em, fun _ _ => Classical.em, fun _ _ h => ⟨fun i => Classical.choice (h i)⟩,
    { Prp := Fin 3, Holds := (· ≠ 0), top := 1, bot := 0, or p q := if p = 0 then q else p, not p := if p = 0 then 1 else 0,
      holds_top := by decide, not_holds_bot := by decide, holds_or := by decide, holds_not := by decide },
    2, by decide, by decide, fun p => ⟨decide (p.1.1 = 2), by rcases p with ⟨_, rfl | rfl⟩ <;> exact (by decide : (1 : Fin 3) ≠ 0)⟩, rfl, rfl⟩
