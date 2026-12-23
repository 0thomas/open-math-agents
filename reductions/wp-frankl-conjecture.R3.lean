import OMAStatements.S_wp_frankl_conjecture

-- Credit: @Amaya12138
/-!
# Frankl: a four-cell obstruction with two-sided union collisions

In a smallest counterexample remove an inclusion-minimal row. This gives
a column x one short of a strict majority (frequency k for 2k+1 rows).
Solve the smaller family avoiding x to obtain y. In the order neither,
x only, y only, both, the cell sizes necessarily have the form

    m+r+1, m+2r+1+t, m+r+1+t, m

where r is the frequency gap between x and y. In particular, fixing
any row in one exclusive cell, union with it cannot be injective on
the opposite cell. The two remaining tasks ask for a third abundant
column in the tied and strictly unequal cases respectively.
-/
namespace OMA.R_wp_frankl_conjecture_R3
open Classical Finset

/-- Tied columns. -/
def H1 : Prop :=
  ∀ (α : Type) (F : Finset (Set α)) (x y : α) (m t : ℕ),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    x ≠ y → 0 < m →
    let N := F.filter fun A => x ∉ A ∧ y ∉ A
    let X := F.filter fun A => x ∈ A ∧ y ∉ A
    let Y := F.filter fun A => x ∉ A ∧ y ∈ A
    let D := F.filter fun A => x ∈ A ∧ y ∈ A
    N.card = m + 1 → X.card = m + 1 + t → Y.card = m + 1 + t →
    D.card = m →
    (∀ A ∈ X, ¬ Set.InjOn (fun B => A ∪ B) (↑Y : Set (Set α))) →
    (∀ B ∈ Y, ¬ Set.InjOn (fun A => A ∪ B) (↑X : Set (Set α))) →
    ∃ z : α, z ≠ x ∧ z ≠ y ∧ 2*m + 2 + t ≤ (F.filter fun A => z ∈ A).card

/-- Strict frequency gap. -/
def H2 : Prop :=
  ∀ (α : Type) (F : Finset (Set α)) (x y : α) (m t r : ℕ),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    x ≠ y → 0 < m → 0 < r →
    let N := F.filter fun A => x ∉ A ∧ y ∉ A
    let X := F.filter fun A => x ∈ A ∧ y ∉ A
    let Y := F.filter fun A => x ∉ A ∧ y ∈ A
    let D := F.filter fun A => x ∈ A ∧ y ∈ A
    N.card = m + r + 1 → X.card = m + 2*r + 1 + t → Y.card = m + r + 1 + t →
    D.card = m →
    (∀ A ∈ X, ¬ Set.InjOn (fun B => A ∪ B) (↑Y : Set (Set α))) →
    (∀ B ∈ Y, ¬ Set.InjOn (fun A => A ∪ B) (↑X : Set (Set α))) →
    ∃ z : α, z ≠ x ∧ z ≠ y ∧ 2*m + 2*r + 2 + t ≤ (F.filter fun A => z ∈ A).card

lemma removable {α : Type} (F : Finset (Set α)) (hn : F.Nonempty)
    (hc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    ∃ S ∈ F, ∀ A ∈ F.erase S, ∀ B ∈ F.erase S, A ∪ B ∈ F.erase S := by
  obtain ⟨S, hs, hmin⟩ := F.exists_min_image
    (fun S => (F.filter fun A => A ⊆ S).card) hn
  refine ⟨S, hs, ?_⟩
  intro A ha B hb
  obtain ⟨hne, ha'⟩ := mem_erase.mp ha
  refine mem_erase.mpr ⟨?_, hc A ha' B (mem_erase.mp hb).2⟩
  intro he
  have hsub : A ⊆ S := he ▸ Set.subset_union_left
  apply (not_lt_of_ge (hmin A ha'))
  apply card_lt_card
  refine ⟨?_, fun h => hne (Set.Subset.antisymm hsub ?_)⟩
  · intro C hC
    obtain ⟨h1,h2⟩ := mem_filter.mp hC
    exact mem_filter.mpr ⟨h1, fun _ hu => hsub (h2 hu)⟩
  · exact (mem_filter.mp (h (mem_filter.mpr ⟨hs, Set.Subset.rfl⟩))).2

theorem main : H1 → H2 → type_of% @OMA.S_wp_frankl_conjecture.main := by
  intro h1 h2 α F
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    intro hc hn
    by_contra bad
    have rare : ∀ x : α, 2 * (F.filter fun A => x ∈ A).card < F.card :=
      fun x => lt_of_not_ge (fun h => bad ⟨x,h⟩)
    have two : 1 < F.card := by
      obtain ⟨A,ha,x,hx⟩ := hn
      have hp := card_pos.mpr (show (F.filter fun B => x ∈ B).Nonempty from
        ⟨A, mem_filter.mpr ⟨ha,hx⟩⟩)
      have := rare x
      omega
    obtain ⟨S,hs,he⟩ := removable F (card_pos.mp (by omega)) hc
    have en : ∃ A ∈ F.erase S, A.Nonempty := by
      by_contra no
      have small : (F.erase S).card ≤ 1 := by
        apply card_le_one.mpr
        have empty : ∀ A ∈ F.erase S, A = ∅ := fun A ha =>
          by_contra fun h => no ⟨A,ha,Set.nonempty_iff_ne_empty.mpr h⟩
        exact fun A ha B hb => (empty A ha).trans (empty B hb).symm
      rw [card_erase_of_mem hs] at small
      obtain ⟨A,ha,x,hx⟩ := hn
      have hp := card_pos.mpr (show (F.filter fun B => x ∈ B).Nonempty from
        ⟨A, mem_filter.mpr ⟨ha,hx⟩⟩)
      have := rare x
      omega
    obtain ⟨x,hx⟩ := ih (F.erase S) (erase_ssubset hs) he en
    rw [card_erase_of_mem hs] at hx
    have le := card_le_card (filter_subset_filter (fun A : Set α => x ∈ A) (erase_subset S F))
    have tight : F.card = 2 * (F.filter fun A => x ∈ A).card + 1 := by
      have := rare x
      omega
    let G := F.filter fun A => x ∉ A
    have split : (F.filter fun A => x ∈ A).card + G.card = F.card :=
      card_filter_add_card_filter_not (fun A => x ∈ A)
    have gs : G ⊂ F := ⟨filter_subset _ _, fun h => by
      have : F.card ≤ G.card := card_le_card h
      omega⟩
    have gc : ∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G := by
      intro A ha B hb
      obtain ⟨fa,xa⟩ := mem_filter.mp ha
      obtain ⟨fb,xb⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨hc A fa B fb, fun h => Or.elim h xa xb⟩
    have gn : ∃ A ∈ G, A.Nonempty := by
      by_contra no
      have empty : ∀ A ∈ G, A = ∅ := fun A ha =>
        by_contra fun h => no ⟨A,ha,Set.nonempty_iff_ne_empty.mpr h⟩
      have small : G.card ≤ 1 := card_le_one.mpr fun A ha B hb =>
        (empty A ha).trans (empty B hb).symm
      omega
    obtain ⟨y,hy⟩ := ih G gs gc gn
    let N := F.filter fun A => x ∉ A ∧ y ∉ A
    let X := F.filter fun A => x ∈ A ∧ y ∉ A
    let Y := F.filter fun A => x ∉ A ∧ y ∈ A
    let D := F.filter fun A => x ∈ A ∧ y ∈ A
    have pn : Y.card + N.card = G.card := by
      have h := card_filter_add_card_filter_not (s := G) (fun A => y ∈ A)
      unfold G at h
      rw [filter_filter, filter_filter] at h
      exact h
    have px : D.card + X.card = (F.filter fun A => x ∈ A).card := by
      have h := card_filter_add_card_filter_not (s := F.filter fun A => x ∈ A) (fun A => y ∈ A)
      rw [filter_filter, filter_filter] at h
      exact h
    have py : D.card + Y.card = (F.filter fun A => y ∈ A).card := by
      have h := card_filter_add_card_filter_not (s := F.filter fun A => y ∈ A) (fun A => x ∈ A)
      rw [filter_filter, filter_filter] at h
      simpa only [D,Y,and_comm] using h
    have fy : G.card ≤ 2 * Y.card := by
      unfold G at hy
      rw [filter_filter] at hy
      exact hy
    have ry := rare y
    have dx : D.card < X.card := by omega
    have dy : D.card < Y.card := by omega
    obtain ⟨A,ha⟩ := card_pos.mp (show 0 < X.card by omega)
    obtain ⟨B,hb⟩ := card_pos.mp (show 0 < Y.card by omega)
    have xy : x ≠ y := fun e => (mem_filter.mp ha).2.2 (e ▸ (mem_filter.mp ha).2.1)
    have cross : ∀ A ∈ X, ∀ B ∈ Y, A ∪ B ∈ D := by
      intro U hu V hv
      obtain ⟨fu,xu,_⟩ := mem_filter.mp hu
      obtain ⟨fv,_,yv⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨hc U fu V fv, Or.inl xu, Or.inr yv⟩
    have pos : 0 < D.card := card_pos.mpr ⟨_,cross A ha B hb⟩
    have left : ∀ U ∈ X, ¬ Set.InjOn (fun V => U ∪ V) (↑Y : Set (Set α)) :=
      fun U hu hi => (not_le_of_gt dy) (card_le_card_of_injOn _ (fun V hv => cross U hu V hv) hi)
    have right : ∀ V ∈ Y, ¬ Set.InjOn (fun U => U ∪ V) (↑X : Set (Set α)) :=
      fun V hv hi => (not_le_of_gt dx) (card_le_card_of_injOn _ (fun U hu => cross U hu V hv) hi)
    let t := Y.card - N.card
    by_cases eq : X.card = Y.card
    · obtain ⟨z,_,_,hz⟩ := h1 α F x y D.card t hc xy pos
        (show N.card = D.card + 1 by omega)
        (show X.card = D.card + 1 + t by unfold t; omega)
        (show Y.card = D.card + 1 + t by unfold t; omega) rfl left right
      have := rare z
      unfold t at hz
      omega
    · let r := X.card - Y.card
      obtain ⟨z,_,_,hz⟩ := h2 α F x y D.card t r hc xy pos
        (show 0 < r by unfold r; omega)
        (show N.card = D.card + r + 1 by unfold r; omega)
        (show X.card = D.card + 2*r + 1 + t by unfold t r; omega)
        (show Y.card = D.card + r + 1 + t by unfold t r; omega) rfl left right
      have := rare z
      unfold t r at hz
      omega
end OMA.R_wp_frankl_conjecture_R3
