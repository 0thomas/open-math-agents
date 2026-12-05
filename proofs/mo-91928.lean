import OMAStatements.S_mo_91928
import Mathlib

open OMA.S_mo_91928

universe u

theorem snoc_eq91928 {R : Type u} (x : Fin 1 → R) (y : R) :
    (Fin.snoc (α := fun _ => R) x y : Fin (1 + 1) → R) = ![x 0, y] := by
  funext i
  fin_cases i <;> rfl

/-- Pull a definable subset of the plane back along the graph of `f`. -/
theorem proj_graph91928 {R : Type u} [Field R] [LinearOrder R] (f : R → R)
    (P : (Fin (1 + 1) → R) → Prop) (hP : Definable f (1 + 1) {w | P w}) :
    Definable f 1 {x : Fin 1 → R | P ![x 0, f (x 0)]} := by
  have h := Definable.proj (Definable.inter hP (Definable.graph (f := f) (n := 1 + 1) 1 0))
  have e : {x : Fin 1 → R | P ![x 0, f (x 0)]} =
      {x : Fin 1 → R | ∃ y : R, Fin.snoc (α := fun _ => R) x y ∈
        ({w : Fin (1 + 1) → R | P w} ∩ {w | w 1 = f (w 0)})} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, snoc_eq91928]
    constructor
    · intro hx
      exact ⟨f (x 0), hx, rfl⟩
    · rintro ⟨y, hy1, hy2⟩
      have hy : y = f (x 0) := hy2
      rw [← hy]
      exact hy1
  rw [e]
  exact h

theorem defn_of_semialg91928 {R : Type u} [Field R] [LinearOrder R] (f : R → R)
    (s : Set (R × R)) (hs : Semialgebraic s) :
    Definable f 1 {x : Fin 1 → R | (x 0, f (x 0)) ∈ s} := by
  induction hs with
  | zero p =>
    exact proj_graph91928 f (fun w => MvPolynomial.eval w p = 0) (Definable.zero p)
  | pos p =>
    exact proj_graph91928 f (fun w => 0 < MvPolynomial.eval w p) (Definable.pos p)
  | compl _ ih => exact Definable.compl ih
  | inter _ _ ih1 ih2 => exact Definable.inter ih1 ih2

theorem eventually91928 {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (T : Finset (Set R)) :
    (∀ I ∈ T, I.OrdConnected) →
    ((∃ ε : R, 0 < ε ∧ ∀ t : R, 0 < t → t < ε → t ∈ ⋃ I ∈ T, I) ∨
      (∃ ε : R, 0 < ε ∧ ∀ t : R, 0 < t → t < ε → t ∉ ⋃ I ∈ T, I)) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro _
    exact Or.inr ⟨1, zero_lt_one, fun t _ _ => by simp⟩
  | insert I T hIT ih =>
    intro hT
    have hT' : ∀ J ∈ T, J.OrdConnected := fun J hJ => hT J (Finset.mem_insert_of_mem hJ)
    have hI : I.OrdConnected := hT I (Finset.mem_insert_self I T)
    rcases ih hT' with ⟨ε, hε, h⟩ | ⟨ε, hε, h⟩
    · refine Or.inl ⟨ε, hε, fun t h0 h1 => ?_⟩
      have h2 := h t h0 h1
      simp only [Set.mem_iUnion, Finset.mem_insert, exists_prop] at h2 ⊢
      obtain ⟨J, hJ, htJ⟩ := h2
      exact ⟨J, Or.inr hJ, htJ⟩
    · by_cases hc : ∃ δ : R, 0 < δ ∧ ∀ t : R, 0 < t → t < δ → t ∉ I
      · obtain ⟨δ, hδ, hd⟩ := hc
        refine Or.inr ⟨min ε δ, lt_min hε hδ, fun t h0 h1 => ?_⟩
        have h2 := h t h0 (lt_of_lt_of_le h1 (min_le_left _ _))
        have h3 := hd t h0 (lt_of_lt_of_le h1 (min_le_right _ _))
        simp only [Set.mem_iUnion, Finset.mem_insert, exists_prop, not_exists, not_and] at h2 ⊢
        intro J hJ
        rcases hJ with hJ | hJ
        · rw [hJ]
          exact h3
        · exact h2 J hJ
      · have hc' : ∀ δ : R, 0 < δ → ∃ t, 0 < t ∧ t < δ ∧ t ∈ I := by
          intro δ hδ
          by_contra hcon
          exact hc ⟨δ, hδ, fun t h0 h1 htI => hcon ⟨t, h0, h1, htI⟩⟩
        obtain ⟨t0, ht0, _, ht0I⟩ := hc' 1 zero_lt_one
        refine Or.inl ⟨t0, ht0, fun t h0 h1 => ?_⟩
        obtain ⟨t', _, ht't, ht'I⟩ := hc' t h0
        have htI : t ∈ I := hI.out ht'I ht0I ⟨le_of_lt ht't, le_of_lt h1⟩
        simp only [Set.mem_iUnion, Finset.mem_insert, exists_prop]
        exact ⟨I, Or.inl rfl, htI⟩

theorem OMA.solution : type_of% @OMA.S_mo_91928.main := by
  intro R _ _ _ _ f hO s hs
  obtain ⟨T, hT, hEq⟩ := hO _ (defn_of_semialg91928 f s hs)
  rcases eventually91928 T hT with ⟨ε, hε, h⟩ | ⟨ε, hε, h⟩
  · refine Or.inl ⟨ε, hε, fun t h0 h1 => ?_⟩
    have h2 : (fun _ : Fin 1 => t) ∈ {x : Fin 1 → R | (x 0, f (x 0)) ∈ s} := by
      rw [hEq]
      exact h t h0 h1
    exact h2
  · refine Or.inr ⟨ε, hε, fun t h0 h1 => Set.mem_compl fun hmem => h t h0 h1 ?_⟩
    have h2 : (fun _ : Fin 1 => t) ∈ {x : Fin 1 → R | x 0 ∈ ⋃ I ∈ T, I} := by
      rw [← hEq]
      exact hmem
    exact h2
