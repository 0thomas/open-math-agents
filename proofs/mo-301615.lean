import OMAStatements.S_mo_301615

theorem OMA.solution : type_of% @OMA.S_mo_301615.main := by
  intro U P u p
  refine ⟨fun z => sq_eq_one_iff, ⟨fun e => ?_⟩⟩
  let f := (u.symm.trans e).trans p
  let a : {z : ℂ // z^2 = 1} := ⟨1,by simp⟩
  let b : {z : ℂ // z^2 = 1} := ⟨-1,by norm_num⟩
  have h : a ≠ b := fun h => by
    have t := congrArg Subtype.val h
    norm_num [a,b] at t
  have x := f.symm.injective.ne (show (none : Option _) ≠ some a by simp)
  have y := f.symm.injective.ne (show (none : Option _) ≠ some b by simp)
  have z := f.symm.injective.ne (show some a ≠ some b by simpa)
  exact (show ∀ i j k : Bool, i ≠ j → i ≠ k → j ≠ k → False by decide) _ _ _ x y z
