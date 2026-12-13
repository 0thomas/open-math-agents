import OMAReductions.R_Erdos78_erdos_78_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos78_erdos_78_R2_H2_R2.H1 := by
  intro n k A B hA hB _
  have halves (S : Finset (Fin n)) (hS : S.card = k) :
      ∃ L U : Finset (Fin n), L ⊆ S ∧ U ⊆ S ∧ L.card = k / 2 ∧ U.card = k / 2 ∧
        ∀ x ∈ L, ∀ y ∈ U, x < y := by
    let lo : Fin (k / 2) ↪ Fin k :=
      ⟨fun i => ⟨i.val, by omega⟩, by
        intro i j h
        exact Fin.ext (congrArg (@Fin.val k) h)⟩
    let hi : Fin (k / 2) ↪ Fin k :=
      ⟨fun i => ⟨k / 2 + i.val, by omega⟩, by
        intro i j h
        exact Fin.ext (Nat.add_left_cancel (congrArg (@Fin.val k) h))⟩
    let block := fun e : Fin (k / 2) ↪ Fin k =>
      Finset.univ.map (e.trans (S.orderEmbOfFin hS).toEmbedding)
    have sub (e : Fin (k / 2) ↪ Fin k) : block e ⊆ S := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      exact S.orderEmbOfFin_mem hS (e i)
    refine ⟨block lo, block hi, sub lo, sub hi, by simp [block], by simp [block], ?_⟩
    intro x hx y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hy
    exact (S.orderEmbOfFin hS).strictMono (show lo i < hi j from
      Fin.mk_lt_mk.mpr (i.isLt.trans_le (Nat.le_add_right _ j.val)))
  obtain ⟨L, U, sl, su, cl, cu, a⟩ := halves A hA
  obtain ⟨M, V, sm, sv, cm, cv, b⟩ := halves B hB
  by_cases sep : ∀ x ∈ L, ∀ y ∈ V, x < y
  · exact ⟨L, V, cl, cv, sep, Or.inl ⟨sl, sv⟩⟩
  push Not at sep
  obtain ⟨x, hx, y, hy, h⟩ := sep
  refine ⟨M, U, cm, cu, ?_, Or.inr ⟨sm, su⟩⟩
  intro m hm u hu
  exact (b m hm y hy).trans_le h |>.trans (a x hx u hu)
