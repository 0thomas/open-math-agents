import OMAStatements.S_mo_33656
import Mathlib

/-- Sets of points of `Set (ℕ × I)` covered by finitely many `I`-indexed families. -/
def OMA.Small33656 (I : Type) (A : Set (Set (ℕ × I))) : Prop :=
  ∃ L : List (I → Set (ℕ × I)), ∀ k ∈ A, ∃ g ∈ L, ∃ i, g i = k

/-- Diagonal argument: a small set misses some point. -/
theorem OMA.small_ne_univ33656 (I : Type) (A : Set (Set (ℕ × I))) (hA : OMA.Small33656 I A) :
    ∃ k, k ∉ A := by
  obtain ⟨L, hL⟩ := hA
  refine ⟨{p : ℕ × I | ∀ g, L[p.1]? = some g → p ∉ g p.2}, fun hD => ?_⟩
  obtain ⟨g, hg, i, hgi⟩ := hL _ hD
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hg
  have h1 : ((n, i) : ℕ × I) ∈ g i ↔ ∀ g', L[n]? = some g' → ((n, i) : ℕ × I) ∉ g' i := by
    rw [hgi]; exact Iff.rfl
  by_cases h : ((n, i) : ℕ × I) ∈ g i
  · exact (h1.mp h) g hn h
  · apply h
    rw [h1]
    intro g' hg'
    rw [hn] at hg'
    cases hg'
    exact h

abbrev OMA.J33656 (I : Type) := {A : Set (Set (ℕ × I)) // OMA.Small33656 I A}

abbrev OMA.X33656 (I : Type) (A : OMA.J33656 I) : Type := Option {k : Set (ℕ × I) // k ∉ A.1}

def OMA.trX33656 (I : Type) {A B : OMA.J33656 I} (h : A ≤ B) :
    OMA.X33656 I B → OMA.X33656 I A :=
  Option.map (fun k => ⟨k.1, fun hk => k.2 ((show A.1 ⊆ B.1 from h) hk)⟩)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_33656.main) := by
  rintro ⟨I, instI, _, _, G, ptG, trG, _, _, _, H⟩
  have hdir : ∀ j₁ j₂ : OMA.J33656 I, ∃ j₃ : OMA.J33656 I, j₁ ≤ j₃ ∧ j₂ ≤ j₃ := by
    rintro ⟨A, LA, hA⟩ ⟨B, LB, hB⟩
    refine ⟨⟨A ∪ B, LA ++ LB, ?_⟩, Set.subset_union_left, Set.subset_union_right⟩
    rintro k (hk | hk)
    · obtain ⟨g, hg, hi⟩ := hA k hk
      exact ⟨g, List.mem_append_left _ hg, hi⟩
    · obtain ⟨g, hg, hi⟩ := hB k hk
      exact ⟨g, List.mem_append_right _ hg, hi⟩
  have hbot : OMA.J33656 I := ⟨∅, [], fun k hk => absurd hk (Set.notMem_empty k)⟩
  have hX1 : ∀ (j : OMA.J33656 I) (x : OMA.X33656 I j), OMA.trX33656 I (le_refl j) x = x := by
    intro j x; cases x <;> rfl
  have hX2 : ∀ {j₁ j₂ j₃ : OMA.J33656 I} (h₁ : j₁ ≤ j₂) (h₂ : j₂ ≤ j₃) (x : OMA.X33656 I j₃),
      OMA.trX33656 I h₁ (OMA.trX33656 I h₂ x) = OMA.trX33656 I (le_trans h₁ h₂) x := by
    intro _ _ _ h₁ h₂ x; cases x <;> rfl
  have hX3 : ∀ {j₁ j₂ : OMA.J33656 I} (h : j₁ ≤ j₂),
      OMA.trX33656 I h (none : OMA.X33656 I j₂) = (none : OMA.X33656 I j₁) := fun _ => rfl
  have hX4 : ∃ j : OMA.J33656 I, ∀ j' (h : j ≤ j'), ∃ x : OMA.X33656 I j',
      OMA.trX33656 I h x ≠ (none : OMA.X33656 I j) := by
    refine ⟨hbot, fun j' h => ?_⟩
    obtain ⟨k, hk⟩ := OMA.small_ne_univ33656 I j'.1 j'.2
    exact ⟨some ⟨k, hk⟩, by simp [OMA.trX33656]⟩
  obtain ⟨idx, f, _, hcompat, j, hj⟩ := H (OMA.J33656 I) inferInstance ⟨hbot⟩ hdir
    (OMA.X33656 I) (fun _ => none) (@OMA.trX33656 I) hX1 hX2 hX3 hX4
  choose zc hz using hj
  classical
  let g : I → Set (ℕ × I) := fun i =>
    if h : idx j ≤ i then (f j (trG h (zc i h))).elim ∅ (fun k => k.1) else ∅
  obtain ⟨L, hL⟩ := j.2
  have hsmall : OMA.Small33656 I (j.1 ∪ Set.range g) := by
    refine ⟨g :: L, ?_⟩
    rintro k (hk | ⟨i, rfl⟩)
    · obtain ⟨g', hg', hi⟩ := hL k hk
      exact ⟨g', List.mem_cons_of_mem _ hg', hi⟩
    · exact ⟨g, List.mem_cons_self, i, rfl⟩
  have hle : j ≤ (⟨j.1 ∪ Set.range g, hsmall⟩ : OMA.J33656 I) :=
    (Set.subset_union_left : j.1 ⊆ j.1 ∪ Set.range g)
  obtain ⟨i, h₁, h₂, hc⟩ := hcompat hle
  have hc' := hc (zc i h₁)
  have hgi : g i = (f j (trG h₁ (zc i h₁))).elim ∅ (fun k => k.1) := dif_pos h₁
  obtain hy | ⟨y, hy⟩ := Option.eq_none_or_eq_some
    (f ⟨j.1 ∪ Set.range g, hsmall⟩ (trG h₂ (zc i h₁)))
  · rw [hy] at hc'
    exact hz i h₁ hc'.symm
  · rw [hy] at hc'
    have hgy : g i = y.1 := by rw [hgi, ← hc']; rfl
    exact y.2 (Or.inr ⟨i, hgy⟩)
