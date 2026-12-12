import OMAReductions.R_Erdos210_erdos_210_variants_green_tao_odd_R3_H1_R1
/-! Count mixed pairs and ordered off-line pairs by their spanning lines. -/
open Finset EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R3_H1_R1.H2 := by
  intro t a b A U X arc
  let g := fun p : ℝ² × ℝ² => line[ℝ,p.1,p.2]
  let D := t.offDiag.image g
  let n := fun l : AffineSubspace ℝ ℝ² => (t.filter (· ∈ l)).card
  let u := fun l : AffineSubspace ℝ ℝ² => (U.filter (· ∈ l)).card
  let c := fun l : AffineSubspace ℝ ℝ² => (A.filter (· ∈ l)).card
  have ord : ordinaryLines t = D.filter (fun l => n l = 2) := by
    have e : t.offDiag = (t ×ˢ t).filter (fun p => p.1 ≠ p.2) := by
      ext p
      simp [and_assoc]
    unfold D
    rw [e]
    ext l
    simp only [ordinaryLines, mem_filter, mem_image, mem_product, g, n]
  have mix : ∀ p ∈ U ×ˢ A, p.1 ≠ p.2 := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx, hy⟩ := mem_product.mp h
    exact fun e => (mem_filter.mp hx).2 (e.symm ▸ (mem_filter.mp hy).2)
  have count (s : Finset (ℝ² × ℝ²)) (hs : s ⊆ t.offDiag) :
      ∑ l ∈ D, (s.filter (fun p => g p = l)).card = s.card := by
    simpa using sum_fiberwise_of_maps_to
      (s := s) (t := D) (g := g) (fun p hp => mem_image_of_mem g (hs hp))
      (fun _ => (1 : ℕ))
  have uu := count U.offDiag (by
    intro p hp
    obtain ⟨h,k,e⟩ := mem_offDiag.mp hp
    exact mem_offDiag.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp k).1,e⟩)
  have ua := count (U ×ˢ A) (by
    intro p hp
    obtain ⟨h,k⟩ := mem_product.mp hp
    exact mem_offDiag.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp k).1,mix p hp⟩)
  have xx : X.card = ∑ l ∈ D, if n l = 2 ∧ u l = 1 then 1 else 0 := by
    unfold X
    rw [ord, filter_filter, card_filter]
  rw [offDiag_card] at uu
  rw [card_product] at ua
  suffices 3 * X.card + (U.card * U.card - U.card) ≤
      2 * (ordinaryLines t).card + U.card * A.card by omega
  rw [xx, ord, card_filter (fun l => n l = 2) D, ← uu, ← ua, mul_sum, mul_sum, ← sum_add_distrib,
    ← sum_add_distrib]
  apply sum_le_sum
  intro l hl
  obtain ⟨⟨x,y⟩,_,rfl⟩ := mem_image.mp hl
  let L := line[ℝ,x,y]
  have same (p : ℝ² × ℝ²) (h : p.1 ≠ p.2) :
      g p = L ↔ p.1 ∈ L ∧ p.2 ∈ L := by
    constructor
    · intro e
      rw [← e]
      exact ⟨left_mem_affineSpan_pair _ _ _, right_mem_affineSpan_pair _ _ _⟩
    · exact fun z => affineSpan_pair_eq_of_mem_of_mem_of_ne z.1 z.2 h
  have eu : U.offDiag.filter (fun p => g p = L) = (U.filter (· ∈ L)).offDiag := by
    ext p
    simp only [mem_filter, mem_offDiag]
    by_cases h : p.1 = p.2
    · simp [h]
    rw [same p h]
    tauto
  have ea : (U ×ˢ A).filter (fun p => g p = L) =
      (U.filter (· ∈ L)) ×ˢ (A.filter (· ∈ L)) := by
    ext p
    rw [mem_filter]
    by_cases h : p ∈ U ×ˢ A
    · rw [same p (mix p h)]
      simp only [mem_product, mem_filter]
      tauto
    simp only [mem_product, mem_filter] at h ⊢
    tauto
  change 3 * (if n L = 2 ∧ u L = 1 then 1 else 0) +
    (U.offDiag.filter (fun p => g p = L)).card ≤
    2 * (if n L = 2 then 1 else 0) + ((U ×ˢ A).filter (fun p => g p = L)).card
  rw [eu, ea, offDiag_card, card_product]
  have splitL : c L + u L = n L := by
    unfold c u n A U
    rw [filter_comm (fun z => z ∈ line[ℝ,a,b]), filter_comm (fun z => z ∉ line[ℝ,a,b])]
    exact card_filter_add_card_filter_not _
  have small : u L ≤ 2 := arc x y
  have one (pos : 0 < u L) : c L ≤ 1 := by
    obtain ⟨z,hz⟩ := card_pos.mp pos
    obtain ⟨hz',hzL⟩ := mem_filter.mp hz
    apply card_le_one.mpr
    intro v hv w hw
    obtain ⟨hv',hvL⟩ := mem_filter.mp hv
    obtain ⟨hw',hwL⟩ := mem_filter.mp hw
    by_contra ne
    apply (mem_filter.mp hz').2
    rw [← affineSpan_pair_eq_of_mem_of_mem_of_ne (mem_filter.mp hv').2
      (mem_filter.mp hw').2 ne, affineSpan_pair_eq_of_mem_of_mem_of_ne hvL hwL ne]
    exact hzL
  change 3 * (if n L = 2 ∧ u L = 1 then 1 else 0) +
    (u L * u L - u L) ≤ 2 * (if n L = 2 then 1 else 0) + u L * c L
  by_cases h : u L = 0
  · simp [h]
  have hc := one (Nat.pos_of_ne_zero h)
  rw [← splitL]
  rcases (show u L = 1 ∨ u L = 2 by omega) with hu|hu <;>
    rcases (show c L = 0 ∨ c L = 1 by omega) with ha|ha <;>
    rw [hu, ha] <;> decide
