import OMAReductions.R_Erdos210_erdos_210_variants_green_tao_R1_H1_R1

open Finset EuclideanGeometry
open scoped Classical

private lemma weights {ι : Type} (F : Finset ι) (t m : ι → ℕ)
    (cap : ∀ l ∈ F, t l ≤ 3)
    (core : ∀ l ∈ F, 0 < t l → m l ≤ 1) :
    let c := fun i j => (F.filter fun l => t l = i ∧ m l = j).card
    (∑ l ∈ F, t l * (t l - 1)) = 2*c 2 0 + 2*c 2 1 + 6*c 3 0 + 6*c 3 1 ∧
    (∑ l ∈ F, t l * m l) = c 1 1 + 2*c 2 1 + 3*c 3 1 := by
  let w := fun (i j : ℕ) (l : ι) => if t l = i ∧ m l = j then 1 else (0 : ℕ)
  have count (i j : ℕ) : (F.filter fun l => t l = i ∧ m l = j).card =
      ∑ l ∈ F, w i j l := by simp [w]
  dsimp only
  simp only [count, mul_sum, ← sum_add_distrib]
  constructor <;> apply sum_congr rfl <;> intro l hl <;>
    have ht := cap l hl <;> have hm := core l hl <;>
    by_cases h : t l = 0
  · simp [w,h]
  · specialize hm (by omega)
    dsimp only [w]
    interval_cases t l <;> interval_cases m l <;> decide
  · simp [w,h]
  · specialize hm (by omega)
    dsimp only [w]
    interval_cases t l <;> interval_cases m l <;> decide

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos210_erdos_210_variants_green_tao_R1_H1_R1.H2 := by
  intro s a b A T F c cap
  let t := fun L : AffineSubspace ℝ ℝ² => (T.filter (· ∈ L)).card
  let m := fun L : AffineSubspace ℝ ℝ² => (A.filter (· ∈ L)).card
  let f := fun p : ℝ² × ℝ² => line[ℝ,p.1,p.2]
  have gen (L : AffineSubspace ℝ ℝ²) (hL : L ∈ F) :
      ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ line[ℝ,x,y] = L := by
    obtain ⟨⟨x,y⟩,hp,e⟩ := mem_image.mp hL
    obtain ⟨hp,hne⟩ := mem_filter.mp hp
    exact ⟨x,(mem_product.mp hp).1,y,(mem_product.mp hp).2,hne,e⟩
  have through (L : AffineSubspace ℝ ℝ²) (hL : L ∈ F) {x y : ℝ²}
      (hne : x ≠ y) : line[ℝ,x,y] = L ↔ x ∈ L ∧ y ∈ L := by
    obtain ⟨u,_,v,_,_,rfl⟩ := gen L hL
    constructor
    · intro e
      rw [← e]
      exact ⟨left_mem_affineSpan_pair .., right_mem_affineSpan_pair ..⟩
    · exact fun h => affineSpan_pair_eq_of_mem_of_mem_of_ne h.1 h.2 hne
  have core (L : AffineSubspace ℝ ℝ²) (hL : L ∈ F) (ht : 0 < t L) : m L ≤ 1 := by
    obtain ⟨p,hp⟩ := card_pos.mp ht
    obtain ⟨hp,pl⟩ := mem_filter.mp hp
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,xl⟩ := mem_filter.mp hx
    obtain ⟨hy,yl⟩ := mem_filter.mp hy
    by_contra ne
    have le : line[ℝ,x,y] ≤ line[ℝ,a,b] :=
      affineSpan_pair_le_of_mem_of_mem (mem_filter.mp hx).2 (mem_filter.mp hy).2
    rw [(through L hL ne).mpr ⟨xl,yl⟩] at le
    exact (mem_filter.mp hp).2 (le pl)
  obtain ⟨wt,wm⟩ := weights F t m cap core
  have sep {x y : ℝ²} (hx : x ∈ T) (hy : y ∈ A) : x ≠ y := by
    rintro rfl
    exact (mem_filter.mp hx).2 (mem_filter.mp hy).2
  refine ⟨Eq.trans ?_ wt, Eq.trans ?_ wm, ?_⟩
  · have maps : (T.offDiag : Set (ℝ² × ℝ²)).MapsTo f F := by
      intro p hp
      obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp hp
      exact mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_product.mpr
        ⟨(mem_filter.mp hx).1,(mem_filter.mp hy).1⟩,ne⟩,rfl⟩
    rw [Nat.mul_sub_one, ← offDiag_card, card_eq_sum_card_fiberwise maps]
    apply sum_congr rfl
    intro L hL
    change _ = (T.filter (· ∈ L)).card * ((T.filter (· ∈ L)).card - 1)
    rw [Nat.mul_sub_one, ← offDiag_card]
    congr 1
    ext ⟨x,y⟩
    simp only [mem_filter, mem_offDiag, f]
    by_cases ne : x = y
    · simp [ne]
    rw [through L hL ne]
    tauto
  · have maps : (↑(T ×ˢ A) : Set (ℝ² × ℝ²)).MapsTo f F := by
      intro p hp
      obtain ⟨hx,hy⟩ := mem_product.mp hp
      exact mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_product.mpr
        ⟨(mem_filter.mp hx).1,(mem_filter.mp hy).1⟩,sep hx hy⟩,rfl⟩
    rw [← card_product, card_eq_sum_card_fiberwise maps]
    apply sum_congr rfl
    intro L hL
    dsimp only [t,m]
    rw [← card_product]
    congr 1
    ext ⟨x,y⟩
    simp only [mem_filter, mem_product, f]
    exact ⟨fun ⟨⟨hx,hy⟩,e⟩ =>
      let h := (through L hL (sep hx hy)).mp e
      ⟨⟨hx,h.1⟩,hy,h.2⟩, fun ⟨⟨hx,xl⟩,hy,yl⟩ =>
      ⟨⟨hx,hy⟩,(through L hL (sep hx hy)).mpr ⟨xl,yl⟩⟩⟩
  · let B := fun i j => F.filter fun L => t L = i ∧ m L = j
    have dis : Disjoint (B 2 0) (B 1 1) := by
      apply disjoint_left.mpr
      intro L h k
      exact absurd ((mem_filter.mp h).2.1.symm.trans (mem_filter.mp k).2.1) (by decide)
    change (B 2 0).card + (B 1 1).card ≤ _
    rw [← card_union_of_disjoint dis]
    apply card_le_card
    intro L h
    have split : m L + t L = (s.filter (· ∈ L)).card := by
      dsimp only [m,t,A,T]
      simpa only [filter_filter, and_comm] using
        (card_filter_add_card_filter_not (s := s.filter (· ∈ L)) (· ∈ line[ℝ,a,b]))
    apply mem_ordinaryLines.mpr
    rcases mem_union.mp h with h | h <;>
      obtain ⟨hl,ht,hm⟩ := mem_filter.mp h <;>
      exact ⟨gen L hl, by omega⟩
