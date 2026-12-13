import OMAReductions.R_Erdos210_erdos_210_variants_green_tao_odd_R2_H1_R1_H1_R1

/-! Repair approximate closure by composing reflections with few exceptions. -/
open Finset
open scoped Classical

namespace ReflectionRepair

variable {G : Type} [AddCommGroup G]

def r (x y : G) := -(x+y)

lemma inj (x : G) : Function.Injective (r x) := by
  intro a b h
  simpa [r] using h

noncomputable def miss (S : Finset G) (f : G → G) :=
  (S.filter fun a => f a ∉ S).card

omit [AddCommGroup G] in
lemma comp (S : Finset G) (f g : G → G) (hi : Function.Injective g) :
    miss S (f ∘ g) ≤ miss S g + miss S f := by
  let T := S.filter fun a => (f ∘ g) a ∉ S
  rw [show miss S (f ∘ g) = T.card from rfl,
    ← card_filter_add_card_filter_not (s := T) (fun a => g a ∈ S), Nat.add_comm]
  apply Nat.add_le_add
  · apply card_le_card
    intro a ha
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ha).1).1,(mem_filter.mp ha).2⟩
  · apply card_le_card_of_injOn g _ hi.injOn
    intro a ha
    exact mem_filter.mpr ⟨(mem_filter.mp ha).2,(mem_filter.mp (mem_filter.mp ha).1).2⟩

lemma triple (S : Finset G) (a b c : G) :
    miss S (r (a+b-c)) ≤ miss S (r a) + miss S (r b) + miss S (r c) := by
  have eq : r (a+b-c) = r a ∘ (r c ∘ r b) := by
    funext t
    simp only [Function.comp_apply, r]
    abel
  rw [eq]
  have h := comp S (r a) (r c ∘ r b) ((inj c).comp (inj b))
  have k := comp S (r c) (r b) (inj b)
  omega

lemma rows (S : Finset G) :
    ∑ x ∈ S, miss S (r x) =
    ((S ×ˢ S).filter fun z => -(z.1 + z.2) ∉ S).card := by
  rw [card_filter, sum_product]
  apply sum_congr rfl
  intro x _
  unfold miss r
  rw [card_filter]

lemma outside (S T : Finset G) (ht : ∀ x ∈ T, x ∉ S) :
    ∑ x ∈ T, (S.filter fun a => r x a ∈ S).card ≤ ∑ a ∈ S, miss S (r a) := by
  simp only [card_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro a ha
  rw [← card_filter]
  apply card_le_card_of_injOn (r a) _ (inj a).injOn
  intro x hx
  obtain ⟨h,h'⟩ := mem_filter.mp hx
  apply mem_filter.mpr
  rw [show r a x = r x a by simp [r, add_comm]]
  exact ⟨h', by rw [show r a (r x a) = x by unfold r; abel]; exact ht x h⟩

end ReflectionRepair

open ReflectionRepair

theorem OMA.solution : OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R2_H1_R1_H1_R1.H3 := by
  intro K
  refine ⟨48*K, ?_⟩
  intro G inst S h
  by_cases small : S.card ≤ 48*K
  · exact ⟨∅, by simp, by simpa using small⟩
  rw [← rows] at h
  have pos : 0 < S.card := by omega
  let A := S.filter fun x => 12 * miss S (r x) ≤ S.card
  have good (x : G) (hx : x ∈ A) : 12 * miss S (r x) ≤ S.card :=
    (mem_filter.mp hx).2
  have few : (S \ A).card ≤ 12*K := by
    apply Nat.le_of_mul_le_mul_right _ pos
    calc
      _ = ∑ _x ∈ S \ A, S.card := by simp
      _ ≤ ∑ x ∈ S \ A, 12 * miss S (r x) := by
        apply sum_le_sum
        intro x hx
        obtain ⟨hs,hn⟩ := mem_sdiff.mp hx
        exact le_of_not_ge fun he => hn (mem_filter.mpr ⟨hs,he⟩)
      _ ≤ ∑ x ∈ S, 12 * miss S (r x) :=
        sum_le_sum_of_subset (sdiff_subset)
      _ ≤ _ := by rw [← mul_sum, mul_assoc]; exact Nat.mul_le_mul_left _ h
  let U := (A ×ˢ A).image fun p => r p.1 p.2
  have pair (x : G) (hx : 2 * miss S (r x) ≤ S.card) :
      ∃ a ∈ A, r x a ∈ A := by
    by_contra! hn
    have bound : (A.filter fun a => r x a ∈ S).card ≤ (S \ A).card := by
      apply card_le_card_of_injOn (r x) _ (inj x).injOn
      intro a ha
      exact mem_sdiff.mpr ⟨(mem_filter.mp ha).2, hn a (mem_filter.mp ha).1⟩
    have other : (A.filter fun a => r x a ∉ S).card ≤ miss S (r x) :=
      card_le_card (filter_subset_filter _ (filter_subset _ _))
    have split := card_filter_add_card_filter_not (s := A) (fun a => r x a ∈ S)
    have size := card_sdiff_add_card_eq_card (show A ⊆ S from filter_subset _ _)
    omega
  have incl (x : G) (hx : 2 * miss S (r x) ≤ S.card) : x ∈ U := by
    obtain ⟨a,ha,hb⟩ := pair x hx
    exact mem_image.mpr ⟨(a,r x a),mem_product.mpr ⟨ha,hb⟩, by dsimp [r]; abel⟩
  have combine (x y : G) (hx : 2 * miss S (r x) ≤ S.card) :
      12 * miss S (r (r x y)) ≤ 2*S.card + 12 * miss S (r y) := by
    obtain ⟨a,ha,hb⟩ := pair x hx
    have t := triple S a (r x a) y
    rw [show a + r x a - y = r x y by unfold r; abel] at t
    have := good a ha
    have := good _ hb
    omega
  have strong (x : G) (hx : x ∈ U) : 4 * miss S (r x) ≤ S.card := by
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    have := good a ha
    have := good b hb
    change 4 * miss S (r (r a b)) ≤ S.card
    have := combine a b (by omega)
    omega
  refine ⟨U, ?_, ?_⟩
  · intro x hx y hy
    apply incl (r x y)
    have := strong x hx
    have := strong y hy
    have := combine x y (by omega)
    omega
  have lost : (S \ U).card ≤ 12*K := by
    apply le_trans _ few
    apply card_le_card
    intro x hx
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨hs,fun ha => hn (incl x (by have := good x ha; omega))⟩
  have extra : (U \ S).card ≤ 2*K := by
    apply Nat.le_of_mul_le_mul_right _ pos
    calc
      _ = ∑ _x ∈ U \ S, S.card := by simp
      _ ≤ ∑ x ∈ U \ S, 2 * (S.filter fun a => r x a ∈ S).card := by
        apply sum_le_sum
        intro x hx
        have hs := strong x (mem_sdiff.mp hx).1
        unfold miss at hs
        have := card_filter_add_card_filter_not (s := S) (fun a => r x a ∈ S)
        omega
      _ ≤ _ := by
        rw [← mul_sum, mul_assoc]
        exact Nat.mul_le_mul_left _ ((outside S (U \ S) fun _ hx =>
          (mem_sdiff.mp hx).2).trans h)
  omega
