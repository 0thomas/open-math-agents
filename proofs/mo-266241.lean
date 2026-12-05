import OMAStatements.S_mo_266241
import Mathlib

open OMA.S_mo_266241 in
theorem OMA.key266241 {V : Type} [DecidableEq V] (skip : Bool) :
    ∀ (groups : List (Finset (Finset V))) (s t : Finset V × ℕ),
      t ∈ reachable skip groups s ↔
        ∃ cs, valid skip groups cs ∧ applyChoices s cs = t := by
  intro groups
  induction groups with
  | nil =>
    intro s t
    constructor
    · intro h
      have h1 : t = s := by simpa [reachable] using h
      exact ⟨[], trivial, h1.symm⟩
    · rintro ⟨cs, hv, ha⟩
      cases cs with
      | nil =>
        have h1 : s = t := ha
        simp [reachable, h1]
      | cons b bs => exact False.elim hv
  | cons A rest ih =>
    intro s t
    constructor
    · intro h
      simp only [reachable] at h
      have h' : (∃ B ∈ A, t ∈ reachable skip rest (s.1 ∪ B, s.2 + 1)) ∨
          (skip = true ∧ t ∈ reachable skip rest s) := by
        split_ifs at h with hs
        · rcases Finset.mem_union.1 h with h | h
          · left
            simpa using h
          · right
            exact ⟨hs, h⟩
        · left
          simpa using h
      rcases h' with ⟨B, hB, hmem⟩ | ⟨hs, hmem⟩
      · obtain ⟨cs, hv, ha⟩ := (ih _ _).1 hmem
        exact ⟨some B :: cs, And.intro hB hv, ha⟩
      · obtain ⟨cs, hv, ha⟩ := (ih _ _).1 hmem
        exact ⟨none :: cs, And.intro hs hv, ha⟩
    · rintro ⟨cs, hv, ha⟩
      cases cs with
      | nil => exact False.elim hv
      | cons b bs =>
        simp only [reachable]
        cases b with
        | none =>
          have hv2 : skip = true ∧ valid skip rest bs := hv
          have h1 : t ∈ reachable skip rest s := (ih _ _).2 ⟨bs, hv2.2, ha⟩
          rw [if_pos hv2.1]
          exact Finset.mem_union_right _ h1
        | some B =>
          have hv2 : B ∈ A ∧ valid skip rest bs := hv
          have h1 : t ∈ reachable skip rest (s.1 ∪ B, s.2 + 1) :=
            (ih _ _).2 ⟨bs, hv2.2, ha⟩
          have h2 : t ∈ A.biUnion fun B => reachable skip rest (s.1 ∪ B, s.2 + 1) :=
            Finset.mem_biUnion.2 ⟨B, hv2.1, h1⟩
          split_ifs
          · exact Finset.mem_union_left _ h2
          · exact h2

theorem OMA.solution : type_of% @OMA.S_mo_266241.main := by
  intro V _ U groups _
  dsimp only
  refine ⟨fun n => ?_, fun n => ?_⟩
  · simp only [Finset.mem_image, Finset.mem_filter, OMA.key266241]
    constructor
    · rintro ⟨⟨c, k⟩, ⟨⟨cs, hv, ha⟩, hU⟩, hn⟩
      refine ⟨cs, hv, ?_⟩
      rw [ha]
      simp only at hU hn
      rw [hU, hn]
    · rintro ⟨cs, hv, ha⟩
      exact ⟨(U, n), ⟨⟨cs, hv, ha⟩, rfl⟩, rfl⟩
  · simp only [Finset.mem_image, OMA.key266241]
    constructor
    · rintro ⟨p, ⟨cs, hv, ha⟩, hn⟩
      exact ⟨cs, hv, by rw [ha]; exact hn⟩
    · rintro ⟨cs, hv, ha⟩
      exact ⟨_, ⟨cs, hv, rfl⟩, ha⟩
