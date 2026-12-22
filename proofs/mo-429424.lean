import OMAStatements.S_mo_429424

-- Give both maps explicitly; grind checks the side conditions and that they are mutually inverse.
theorem OMA.solution : type_of% @OMA.S_mo_429424.main :=
  ⟨⟨fun p => ⟨(p.1.1, _), by grind⟩, fun q => ⟨(q.1.1, (q.1.2-1)/q.1.1), by grind⟩, fun _ => by grind, fun _ => by grind⟩, fun _ => rfl⟩
