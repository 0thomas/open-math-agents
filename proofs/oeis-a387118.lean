import OMAStatements.S_oeis_a387118
/- Formalization of Clément Garrot’s distinct-representative argument in OEIS A387112. -/
-- Direct counting: an injective choice maps the indices from the i-th on into the interval up to the i-th part.

open OMA.S_oeis_a387118

theorem OMA.solution : type_of% @OMA.S_oeis_a387118.main := fun n => Nat.card_congr (.subtypeEquivRight fun p => not_congr (by
  have s : (parts n p).SortedGE := (Multiset.pairwise_sort _ _).sortedGE
  generalize parts n p = y at *
  refine ⟨fun ⟨z, i, h⟩ k => ?_, fun h => ⟨fun i => y.length - i, fun i j => by grind, fun i => by grind [h (i.rev.cast (by simp))]⟩⟩
  let m := (k.cast y.length_reverse).rev
  have := Finset.card_le_card_of_injOn (s := .Ici m) (t := .Icc 1 (y.get m)) z (fun j e => by
    have := h j
    have := @s.antitone_get
    grind [Antitone]) i.injOn
  simp [m] at this ⊢
  grind))
