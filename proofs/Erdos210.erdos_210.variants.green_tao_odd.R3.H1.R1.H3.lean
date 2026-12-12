import OMAReductions.R_Erdos210_erdos_210_variants_green_tao_odd_R3_H1_R1

/-! Counting ordinary lines under insertion of points off a fixed line. -/
open Finset EuclideanGeometry
open scoped Classical

private theorem countUnique {α β : Type} (I : Finset α) (S : Finset β)
    (P : α → β → Prop)
    (h : ∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ S, P i x → P j x → i = j) :
    ∑ i ∈ I, (S.filter (P i)).card ≤ S.card := by
  rw [← card_biUnion]
  · apply card_le_card
    intro x hx
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hi).1
  · intro i hi j hj hij
    apply disjoint_left.mpr
    intro x hx hy
    exact hij (h i hi j hj x (mem_filter.mp hx).1 (mem_filter.mp hx).2 (mem_filter.mp hy).2)

theorem OMA.solution : OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R3_H1_R1.H3 := by
  intro s t a b K ht A U E ha hk
  have total (L : AffineSubspace ℝ ℝ²) :
      (E.filter (· ∈ L)).card + (t.filter (· ∈ L)).card = (s.filter (· ∈ L)).card := by
    have eq : E.filter (· ∈ L) = s.filter (· ∈ L) \ t.filter (· ∈ L) := by
      ext z
      simp only [E, mem_filter, mem_sdiff]
      tauto
    rw [eq]
    exact card_sdiff_add_card_eq_card (filter_subset_filter _ ht)
  let G := fun q : ℝ² => (ordinaryLines s).filter fun l => E.filter (· ∈ l) = {q}
  let B := fun q : ℝ² => (ordinaryLines t).filter fun l => q ∈ l
  have per : ∀ q ∈ E, 2*A.card ≤ 2*(G q).card + U.card + K + 2*E.card := by
    intro q hq
    obtain ⟨qs, qt⟩ := mem_sdiff.mp hq
    have qo : q ∉ line[ℝ,a,b] := by
      intro h
      have h' : q ∈ A := ha.symm ▸ (show q ∈ s.filter (· ∈ line[ℝ,a,b]) from mem_filter.mpr ⟨qs,h⟩)
      exact qt (mem_filter.mp h').1
    let R := A.image fun x => line[ℝ,q,x]
    have inj : Set.InjOn (fun x => line[ℝ,q,x]) (A : Set ℝ²) := by
      intro x hx y hy he
      by_contra hn
      have xx := (mem_filter.mp hx).2
      have yy := (mem_filter.mp hy).2
      change line[ℝ,q,x] = line[ℝ,q,y] at he
      have yx : y ∈ line[ℝ,q,x] := he.symm ▸ right_mem_affineSpan_pair ℝ q y
      apply qo
      rw [← affineSpan_pair_eq_of_mem_of_mem_of_ne xx yy hn,
        affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ q x) yx hn]
      exact left_mem_affineSpan_pair ℝ q x
    have rays : ∀ D : Finset ℝ², q ∉ D →
        ∑ l ∈ R, (D.filter (· ∈ l)).card ≤ D.card := by
      intro D hd
      apply countUnique R D (fun l z => z ∈ l)
      intro l hl m hm z hz zl zm
      obtain ⟨x,_,rfl⟩ := mem_image.mp hl
      obtain ⟨y,_,rfl⟩ := mem_image.mp hm
      have ne : q ≠ z := by rintro rfl; contradiction
      exact (affineSpan_pair_eq_of_mem_of_mem_of_ne
        (left_mem_affineSpan_pair ℝ q x) zl ne).symm.trans
        (affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ q y) zm ne)
    have ru := rays U (fun h => qt (mem_filter.mp h).1)
    have re := rays (E.erase q) (notMem_erase _ _)
    have point : ∀ l ∈ R, 2 ≤ 2*(if l ∈ G q then 1 else 0) +
        (U.filter (· ∈ l)).card + (if l ∈ B q then 1 else 0) +
        2*((E.erase q).filter (· ∈ l)).card := by
      intro l hl
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
      have xt := (mem_filter.mp hx).1
      have ne : q ≠ x := by rintro rfl; contradiction
      let L := line[ℝ,q,x]
      have ql : q ∈ L := left_mem_affineSpan_pair ℝ q x
      have xl : x ∈ L := right_mem_affineSpan_pair ℝ q x
      have one : A.filter (· ∈ L) = {x} := by
        apply eq_singleton_iff_unique_mem.mpr
        refine ⟨mem_filter.mpr ⟨hx,xl⟩, ?_⟩
        intro y hy
        obtain ⟨ya,yl⟩ := mem_filter.mp hy
        have ny : q ≠ y := fun h => qt (h.symm ▸ (mem_filter.mp ya).1)
        exact inj ya hx (affineSpan_pair_eq_of_mem_of_mem_of_ne ql yl ny)
      have split : (t.filter (· ∈ L)).card = 1 + (U.filter (· ∈ L)).card := by
        have h := card_filter_add_card_filter_not (s := t.filter (· ∈ L))
          (fun z => z ∈ line[ℝ,a,b])
        rw [← h, filter_filter, filter_filter]
        simp only [A, filter_filter] at one
        simp only [U, filter_filter, and_comm (a := _ ∈ L), one, card_singleton]
      change 2 ≤ 2*(if L ∈ G q then 1 else 0) + (U.filter (· ∈ L)).card +
        (if L ∈ B q then 1 else 0) + 2*((E.erase q).filter (· ∈ L)).card
      by_cases hz : ((E.erase q).filter (· ∈ L)).card = 0
      · have onlyq : E.filter (· ∈ L) = {q} := by
          apply eq_singleton_iff_unique_mem.mpr
          refine ⟨mem_filter.mpr ⟨hq,ql⟩, ?_⟩
          intro y hy
          obtain ⟨ye,yl⟩ := mem_filter.mp hy
          by_contra hn
          exact (card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_erase.mpr ⟨hn,ye⟩,yl⟩⟩).ne' hz
        by_cases hu : (U.filter (· ∈ L)).card = 0
        · have good : L ∈ G q := by
            refine mem_filter.mpr ⟨mem_ordinaryLines.mpr ⟨⟨q,qs,x,ht xt,ne,rfl⟩,?_⟩,onlyq⟩
            have c := total L
            rw [onlyq,card_singleton,split,hu] at c
            omega
          rw [if_pos good]
          omega
        by_cases hu' : (U.filter (· ∈ L)).card = 1
        · obtain ⟨y,hy⟩ := card_eq_one.mp hu'
          have ym := mem_filter.mp (show y ∈ U.filter (· ∈ L) by rw [hy]; simp)
          have yt := mem_filter.mp ym.1
          have xy : x ≠ y := fun h => yt.2 (h ▸ (mem_filter.mp hx).2)
          have bad : L ∈ B q := by
            refine mem_filter.mpr ⟨mem_ordinaryLines.mpr ⟨⟨x,xt,y,yt.1,xy,
              affineSpan_pair_eq_of_mem_of_mem_of_ne xl ym.2 xy⟩,?_⟩,ql⟩
            omega
          rw [if_pos bad]
          omega
        omega
      omega
    have h := sum_le_sum point
    simp only [sum_add_distrib, ← mul_sum, ← card_filter, sum_const, smul_eq_mul] at h
    have cr : R.card = A.card := card_image_of_injOn inj
    have small (D : Finset (AffineSubspace ℝ ℝ²)) :
        (R.filter (· ∈ D)).card ≤ D.card :=
      card_le_card fun _ hm => (mem_filter.mp hm).2
    have kb : (B q).card ≤ K := hk q hq
    have e := card_erase_le (s := E) (a := q)
    have g := small (G q)
    have d := small (B q)
    omega
  let D := E.biUnion B
  let T := ordinaryLines t \ D
  have loss : D.card ≤ E.card * K := by
    calc
      D.card ≤ ∑ q ∈ E, (B q).card := card_biUnion_le
      _ ≤ ∑ _q ∈ E, K := sum_le_sum hk
      _ = _ := by simp
  have old : T.card + D.card = (ordinaryLines t).card := by
    apply card_sdiff_add_card_eq_card
    intro l hl
    obtain ⟨q,_,h⟩ := mem_biUnion.mp hl
    exact (mem_filter.mp h).1
  have safe : ∀ l ∈ T, E.filter (· ∈ l) = ∅ := by
    intro l hl
    obtain ⟨ho,hn⟩ := mem_sdiff.mp hl
    apply eq_empty_of_forall_notMem
    intro q hq
    obtain ⟨qe,ql⟩ := mem_filter.mp hq
    exact hn (mem_biUnion.mpr ⟨q,qe,mem_filter.mpr ⟨ho,ql⟩⟩)
  have sub : T ⊆ ordinaryLines s := by
    intro l hl
    obtain ⟨⟨x,hx,y,hy,ne,eq⟩,hc⟩ := mem_ordinaryLines.mp (mem_sdiff.mp hl).1
    refine mem_ordinaryLines.mpr ⟨⟨x,ht hx,y,ht hy,ne,eq⟩,?_⟩
    rw [← total l,safe l hl,card_empty,hc,zero_add]
  have gain : (∑ q ∈ E, (G q).card) ≤ (ordinaryLines s \ T).card := by
    rw [← card_biUnion]
    · apply card_le_card
      intro l hl
      obtain ⟨q,_,h⟩ := mem_biUnion.mp hl
      obtain ⟨ho,he⟩ := mem_filter.mp h
      refine mem_sdiff.mpr ⟨ho,fun hT => ?_⟩
      rw [safe l hT] at he
      simp at he
    · intro q _ r _ ne
      apply disjoint_left.mpr
      intro l hq hr
      exact ne (singleton_injective ((mem_filter.mp hq).2.symm.trans (mem_filter.mp hr).2))
  have c := card_sdiff_add_card_eq_card sub
  have h := sum_le_sum per
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at h
  nlinarith only [h,c,gain,old,loss]
