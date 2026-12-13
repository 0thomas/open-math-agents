import OMAReductions.R_Erdos561_erdos_561_R1_H2_R1

open SimpleGraph

theorem OMA.solution : OMA.R_Erdos561_erdos_561_R1_H2_R1.H1 := by
  classical
  intro s v n hn A B z keep contained
  obtain ⟨f⟩ := contained
  let X := Σ i, Fin (n i + 1)
  let Y := Σ i : Fin s, Fin (n i.succ + 1)
  -- If z is outside the copy, we may skip any component.
  obtain ⟨p, hp⟩ : ∃ p : Fin (s+1), ∀ x : X, f.toHom x = z → x.1 = p := by
    by_cases h : ∃ x : X, f.toHom x = z
    · obtain ⟨x, hx⟩ := h
      exact ⟨x.1, fun y hy => congrArg Sigma.fst (f.injective (hy.trans hx.symm))⟩
    · exact ⟨0, fun x hx => False.elim (h ⟨x, hx⟩)⟩
  have size (i : Fin s) : n i.succ ≤ n (p.succAbove i) := by
    apply hn
    unfold Fin.succAbove
    split
    · exact Fin.le_of_lt Fin.castSucc_lt_succ
    · exact le_rfl
  let g : Y → X := fun x =>
    ⟨p.succAbove x.1, ⟨x.2.val, lt_of_lt_of_le x.2.isLt (Nat.succ_le_succ (size x.1))⟩⟩
  have inj : Function.Injective g := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    have hij : i = j := Fin.succAbove_right_injective (p := p) (congrArg Sigma.fst h)
    subst j
    have hab : a = b := Fin.ext (congrArg (fun x : X => x.2.val) h)
    subst b
    rfl
  have avoid (x : Y) : f.toHom (g x) ≠ z :=
    fun h => Fin.succAbove_ne p x.1 (hp (g x) h)
  refine ⟨⟨⟨fun x => f.toHom (g x), ?_⟩, f.injective.comp inj⟩⟩
  intro x y e
  apply keep _ _ _ (avoid x) (avoid y)
  apply f.toHom.map_rel
  refine ⟨inj.ne e.1, ?_⟩
  rcases e.2 with h | h
  · exact Or.inl ⟨congrArg p.succAbove h.1, h.2⟩
  · exact Or.inr ⟨congrArg p.succAbove h.1, h.2⟩
