import OMAStatements.S_mo_510948

theorem OMA.solution : type_of% @OMA.S_mo_510948.main := by
  intro R S _ _ h F N h0 h1 hm hz
  have step (l : List R) (hl : ∀ x ∈ l, h x = 0) : l.prod ∈ F l.length := by
    induction l with
    | nil => exact h0
    | cons a l ih =>
      rw [List.prod_cons, List.length_cons, Nat.add_comm]
      exact hm _ _ _ _ (h1 _ (hl _ (by simp))) (ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)))
  have vanish (l : List R) (hn : l.length = N) (hl : ∀ x ∈ l, h x = 0) : l.prod = 0 :=
    hz _ (hn ▸ step l hl)
  refine ⟨vanish,fun x hx => ?_⟩
  simpa using vanish (List.replicate N x) (by simp)
    (fun y hy => by obtain rfl := (List.mem_replicate.mp hy).2; exact hx)
