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

The both-cell D cannot have a least member, so m ≥ 3. In both cases,
two members of D whose intersection is the core of D encode each Y-row
by two unions. For tied columns even the pair of masks is unreachable.
For unequal columns there are more Y-rows to encode. Both exclude m = 3.
-/
namespace OMA.R_wp_frankl_conjecture_R3
open Classical Finset

/-- Tied columns. -/
def H1 : Prop :=
  ∀ (α : Type) (F : Finset (Set α)) (x y : α) (m t : ℕ),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    x ≠ y → 4 ≤ m →
    let N := F.filter fun A => x ∉ A ∧ y ∉ A
    let X := F.filter fun A => x ∈ A ∧ y ∉ A
    let Y := F.filter fun A => x ∉ A ∧ y ∈ A
    let D := F.filter fun A => x ∈ A ∧ y ∈ A
    N.card = m + 1 → X.card = m + 1 + t → Y.card = m + 1 + t →
    D.card = m →
    (∀ A ∈ X, ¬ Set.InjOn (fun B => A ∪ B) (↑Y : Set (Set α))) →
    (∀ B ∈ Y, ¬ Set.InjOn (fun A => A ∪ B) (↑X : Set (Set α))) →
    (∀ U ∈ D, ¬ ∀ W ∈ D, U ⊆ W) →
    (∀ P ∈ D, ∀ Q ∈ D, (∀ W ∈ D, P ∩ Q ⊆ W) →
      Y.card < (D.filter fun W => P ⊆ W).card * (D.filter fun W => Q ⊆ W).card) →
    ∃ z : α, z ≠ x ∧ z ≠ y ∧ 2*m + 2 + t ≤ (F.filter fun A => z ∈ A).card

/-- Strict frequency gap. -/
def H2 : Prop :=
  ∀ (α : Type) (F : Finset (Set α)) (x y : α) (m t r : ℕ),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    x ≠ y → 4 ≤ m → 0 < r →
    let N := F.filter fun A => x ∉ A ∧ y ∉ A
    let X := F.filter fun A => x ∈ A ∧ y ∉ A
    let Y := F.filter fun A => x ∉ A ∧ y ∈ A
    let D := F.filter fun A => x ∈ A ∧ y ∈ A
    N.card = m + r + 1 → X.card = m + 2*r + 1 + t → Y.card = m + r + 1 + t →
    D.card = m →
    (∀ A ∈ X, ¬ Set.InjOn (fun B => A ∪ B) (↑Y : Set (Set α))) →
    (∀ B ∈ Y, ¬ Set.InjOn (fun A => A ∪ B) (↑X : Set (Set α))) →
    (∀ U ∈ D, ¬ ∀ W ∈ D, U ⊆ W) →
    (∀ P ∈ D, ∀ Q ∈ D, (∀ W ∈ D, P ∩ Q ⊆ W) →
      Y.card ≤ (D.filter fun W => P ⊆ W).card * (D.filter fun W => Q ⊆ W).card) →
    ∃ z : α, z ≠ x ∧ z ≠ y ∧ 2*m + 2*r + 2 + t ≤ (F.filter fun A => z ∈ A).card

/-- A column common to D cannot vary among the rows in Y. Indeed, if one
Y-row omits it, union with this row forces it onto every x-row. -/
lemma rigid {α : Type} (F : Finset (Set α)) (x y : α)
    (hc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmax : ∀ z : α, (F.filter fun A => z ∈ A).card ≤ (F.filter fun A => x ∈ A).card)
    {B C : Set α} (hb : B ∈ F) (xb : x ∉ B) (hc' : C ∈ F) (yc : y ∈ C)
    {z : α} (hz : z ∈ B) (core : ∀ W ∈ F, x ∈ W → y ∈ W → z ∈ W) : z ∈ C := by
  by_contra hn
  apply not_lt_of_ge (hmax z)
  apply card_lt_card
  constructor
  · intro A ha
    obtain ⟨fa,xa⟩ := mem_filter.mp ha
    have hu := core (A ∪ C) (hc A fa C hc') (Or.inl xa) (Or.inr yc)
    exact mem_filter.mpr ⟨fa, Or.resolve_right hu hn⟩
  · exact fun h => xb (mem_filter.mp (h (mem_filter.mpr ⟨hb,hz⟩))).2

/-- If S lies in the common intersection, joining S loses no information on Y. -/
lemma faithful {α : Type} (F : Finset (Set α)) (x y : α)
    (hc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmax : ∀ z : α, (F.filter fun A => z ∈ A).card ≤ (F.filter fun A => x ∈ A).card)
    (S : Set α) (hs : ∀ W ∈ F, x ∈ W → y ∈ W → S ⊆ W) :
    Set.InjOn (fun B => S ∪ B) (↑(F.filter fun B => x ∉ B ∧ y ∈ B) : Set (Set α)) := by
  intro B hb C hC e
  obtain ⟨fb,xb,yb⟩ := mem_filter.mp hb
  obtain ⟨fc,xc,yc⟩ := mem_filter.mp hC
  change S ∪ B = S ∪ C at e
  apply Set.Subset.antisymm
  · intro z hz
    have h : z ∈ S ∪ C := e ▸ (show z ∈ S ∪ B from Or.inr hz)
    exact Or.elim h (fun hS => rigid F x y hc hmax fb xb fc yc hz
      (fun W fw xw yw => hs W fw xw yw hS)) id
  · intro z hz
    have h : z ∈ S ∪ B := e.symm ▸ (show z ∈ S ∪ C from Or.inr hz)
    exact Or.elim h (fun hS => rigid F x y hc hmax fc xc fb yb hz
      (fun W fw xw yw => hs W fw xw yw hS)) id

/-- Two joins identify a row if their common mask is faithful. With
no row below this mask, the pair (U,V) itself is unreachable. -/
lemma pair_bound {α : Type} (D Y : Finset (Set α)) (U V : Set α)
    (hu : U ∈ D) (hv : V ∈ D) (act : ∀ B ∈ Y, ∀ W ∈ D, W ∪ B ∈ D)
    (hi : Set.InjOn (fun B => (U ∩ V) ∪ B) (↑Y : Set (Set α)))
    (gap : ℕ) (hg : gap ≤ 1) (hn : gap = 1 → ∀ B ∈ Y, ¬ B ⊆ U ∩ V) :
    Y.card + gap ≤ (D.filter fun W => U ⊆ W).card * (D.filter fun W => V ⊆ W).card := by
  let P := (D.filter fun W => U ⊆ W) ×ˢ (D.filter fun W => V ⊆ W)
  have hp : (U,V) ∈ P := mem_product.mpr ⟨mem_filter.mpr ⟨hu,Set.Subset.rfl⟩,
    mem_filter.mpr ⟨hv,Set.Subset.rfl⟩⟩
  let T := if gap = 1 then P.erase (U,V) else P
  have le : Y.card ≤ T.card := by
    apply card_le_card_of_injOn (fun B => (U ∪ B,V ∪ B))
    · intro B hb
      have mem : (U ∪ B,V ∪ B) ∈ P := mem_product.mpr ⟨mem_filter.mpr
        ⟨act B hb U hu,Set.subset_union_left⟩,mem_filter.mpr
        ⟨act B hb V hv,Set.subset_union_left⟩⟩
      change (U ∪ B,V ∪ B) ∈ T
      unfold T
      split
      · next he =>
          refine mem_erase.mpr ⟨?_,mem⟩
          intro e
          obtain ⟨e1,e2⟩ := Prod.mk.inj e
          apply hn he B hb
          intro z hz
          exact ⟨e1 ▸ (show z ∈ U ∪ B from Or.inr hz),e2 ▸ (show z ∈ V ∪ B from Or.inr hz)⟩
      · exact mem
    · intro B hb C hC e
      obtain ⟨e1,e2⟩ := Prod.mk.inj e
      apply hi hb hC
      change U ∩ V ∪ B = U ∩ V ∪ C
      rw [Set.inter_union_distrib_right, Set.inter_union_distrib_right, e1, e2]
  rw [← card_product]
  change Y.card + gap ≤ P.card
  unfold T at le
  split at le
  · have := card_erase_add_one hp
    omega
  · omega

/-- A nonempty union-closed family without a least member contains
two incomparable members and their distinct join. -/
lemma fork {α : Type} (D : Finset (Set α)) (hd : D.Nonempty)
    (hc : ∀ U ∈ D, ∀ V ∈ D, U ∪ V ∈ D)
    (hn : ∀ U ∈ D, ¬ ∀ W ∈ D, U ⊆ W) :
    ∃ U ∈ D, ∃ V ∈ D, ¬ U ⊆ V ∧ ¬ V ⊆ U ∧ U ∪ V ∈ D := by
  obtain ⟨U,hu,hmin⟩ := D.exists_min_image (fun U => (D.filter fun A => A ⊆ U).card) hd
  have ex : ∃ V ∈ D, ¬ U ⊆ V := by
    by_contra h
    exact hn U hu (fun V hv => by_contra fun hne => h ⟨V,hv,hne⟩)
  obtain ⟨V,hv,hnot⟩ := ex
  refine ⟨U,hu,V,hv,hnot,?_,hc U hu V hv⟩
  intro h
  apply not_lt_of_ge (hmin V hv)
  apply card_lt_card
  constructor
  · intro W hw
    obtain ⟨fw,sw⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨fw,fun _ hz => h (sw hz)⟩
  · exact fun sub => hnot (mem_filter.mp (sub (mem_filter.mpr ⟨hu,Set.Subset.rfl⟩))).2

lemma fork_size {α : Type} (D : Finset (Set α)) (U V : Set α)
    (hu : U ∈ D) (hv : V ∈ D) (h : ¬ U ⊆ V) (g : ¬ V ⊆ U) (hj : U ∪ V ∈ D) :
    3 ≤ D.card ∧ (D.card = 3 → ∀ W ∈ D, U ∩ V ⊆ W) := by
  let P : Finset (Set α) := {U,V,U ∪ V}
  have uv : U ≠ V := fun e => h (e ▸ Set.Subset.rfl)
  have uj : U ≠ U ∪ V := fun e => g (e.symm ▸ (show V ⊆ U ∪ V from Set.subset_union_right))
  have vj : V ≠ U ∪ V := fun e => h (e.symm ▸ (show U ⊆ U ∪ V from Set.subset_union_left))
  have cp : P.card = 3 := by
    unfold P
    rw [card_insert_of_notMem (by simp [uv,uj]),card_pair vj]
  have sub : P ⊆ D := by
    intro W hw
    simp only [P,mem_insert,mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact hu
    · exact hv
    · exact hj
  refine ⟨cp ▸ card_le_card sub, ?_⟩
  intro eq W hw
  have e := eq_of_subset_of_card_le sub (by omega)
  rw [← e] at hw
  simp only [P,mem_insert,mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact Set.inter_subset_left
  · exact Set.inter_subset_right
  · exact fun _ hz => Or.inl hz.1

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
    have mx : ∀ z : α, (F.filter fun A => z ∈ A).card ≤ (F.filter fun A => x ∈ A).card := by
      intro z
      have := rare z
      omega
    have act : ∀ B ∈ Y, ∀ W ∈ D, W ∪ B ∈ D := by
      intro C hC W hw
      obtain ⟨fw,xw,yw⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨hc W fw C (mem_filter.mp hC).1,Or.inl xw,Or.inl yw⟩
    have dc : ∀ U ∈ D, ∀ V ∈ D, U ∪ V ∈ D := by
      intro U hu V hv
      obtain ⟨fu,xu,yu⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨hc U fu V (mem_filter.mp hv).1,Or.inl xu,Or.inl yu⟩
    have nl : ∀ U ∈ D, ¬ ∀ W ∈ D, U ⊆ W := by
      intro U hu low
      have inj := faithful F x y hc mx U
        (fun W fw xw yw => low W (mem_filter.mpr ⟨fw,xw,yw⟩))
      exact not_le_of_gt dy (card_le_card_of_injOn _ (fun C hC => act C hC U hu) inj)
    obtain ⟨U,hu,V,hv,uv,vu,hj⟩ := fork D (card_pos.mp pos) dc nl
    obtain ⟨three,cover⟩ := fork_size D U V hu hv uv vu hj
    let t := Y.card - N.card
    let gap := if X.card = Y.card then 1 else 0
    have bound : ∀ P ∈ D, ∀ Q ∈ D, (∀ W ∈ D, P ∩ Q ⊆ W) →
        Y.card + gap ≤ (D.filter fun W => P ⊆ W).card * (D.filter fun W => Q ⊆ W).card := by
      intro P hp Q hq low
      apply pair_bound D Y P Q hp hq act (faithful F x y hc mx (P ∩ Q)
        (fun W fw xw yw => low W (mem_filter.mpr ⟨fw,xw,yw⟩))) gap (by unfold gap; split <;> omega)
      intro hg
      have eq : X.card = Y.card := by
        by_contra ne
        simp [gap,ne] at hg
      have my : ∀ z : α, (F.filter fun A => z ∈ A).card ≤ (F.filter fun A => y ∈ A).card := by
        intro z
        have := rare z
        omega
      intro C hC sub
      apply right C hC
      have inj := faithful F y x hc my C (fun W fw yw xw =>
        fun _ hz => low W (mem_filter.mpr ⟨fw,xw,yw⟩) (sub hz))
      intro L hl M hm e
      obtain ⟨fl,xl,yl⟩ := mem_filter.mp hl
      obtain ⟨fm,xm,ym⟩ := mem_filter.mp hm
      apply inj (mem_filter.mpr ⟨fl,yl,xl⟩) (mem_filter.mpr ⟨fm,ym,xm⟩)
      change L ∪ C = M ∪ C at e
      simpa only [Set.union_comm] using e
    have four : 4 ≤ D.card := by
      by_contra small
      have c3 : D.card = 3 := by omega
      have lim := bound U hu V hv (cover c3)
      have pu : (D.filter fun W => U ⊆ W).card < D.card :=
        card_lt_card (filter_ssubset.mpr ⟨V,hv,uv⟩)
      have pv : (D.filter fun W => V ⊆ W).card < D.card :=
        card_lt_card (filter_ssubset.mpr ⟨U,hu,vu⟩)
      have le4 := Nat.mul_le_mul (show (D.filter fun W => U ⊆ W).card ≤ 2 by omega)
        (show (D.filter fun W => V ⊆ W).card ≤ 2 by omega)
      unfold gap at lim
      split at lim <;> omega
    by_cases eq : X.card = Y.card
    · simp only [gap, if_pos eq] at bound
      obtain ⟨z,_,_,hz⟩ := h1 α F x y D.card t hc xy four
        (show N.card = D.card + 1 by omega)
        (show X.card = D.card + 1 + t by unfold t; omega)
        (show Y.card = D.card + 1 + t by unfold t; omega) rfl left right nl bound
      have := rare z
      unfold t at hz
      omega
    · simp only [gap, if_neg eq, Nat.add_zero] at bound
      let r := X.card - Y.card
      obtain ⟨z,_,_,hz⟩ := h2 α F x y D.card t r hc xy four
        (show 0 < r by unfold r; omega)
        (show N.card = D.card + r + 1 by unfold r; omega)
        (show X.card = D.card + 2*r + 1 + t by unfold t r; omega)
        (show Y.card = D.card + r + 1 + t by unfold t r; omega) rfl left right nl bound
      have := rare z
      unfold t r at hz
      omega
end OMA.R_wp_frankl_conjecture_R3
