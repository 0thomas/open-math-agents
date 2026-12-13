import OMAReductions.R_Erdos104_erdos_104_R2_H3_R1_H2_R1

open Finset SimpleGraph EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos104_erdos_104_R2_H3_R1_H2_R1.H1 := by
  intro ε hε
  have hb := triangleRemovalBound_pos (show 0 < ε / 2 by positivity)
  refine ⟨triangleRemovalBound (ε / 2) / 2, by positivity, 1, ?_⟩
  intro P E hn hs hi ht
  let G : SimpleGraph P :=
    { Adj := fun x y => E x y
      symm := ⟨fun x y => hs x y⟩
      loopless := ⟨fun x => hi x⟩ }
  let T := (P ×ˢ P ×ˢ P).filter (fun t => E t.1 t.2.1 ∧ E t.2.1 t.2.2 ∧ E t.2.2 t.1)
  let verts : ℝ² × ℝ² × ℝ² → Finset P := fun t =>
    if h : t.1 ∈ P ∧ t.2.1 ∈ P ∧ t.2.2 ∈ P then
      {⟨t.1,h.1⟩, ⟨t.2.1,h.2.1⟩, ⟨t.2.2,h.2.2⟩}
    else ∅
  have hc : (G.cliqueFinset 3).card ≤ T.card := by
    refine le_trans (card_le_card (t := T.image verts) ?_) card_image_le
    intro s h
    obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := is3Clique_iff.mp (mem_cliqueFinset_iff.mp h)
    refine mem_image.mpr ⟨(x,y,z), mem_filter.mpr ⟨?_,xy,yz,xz.symm⟩, ?_⟩
    · exact mem_product.mpr ⟨x.property, mem_product.mpr ⟨y.property,z.property⟩⟩
    · simp [verts]
  have small : ((G.cliqueFinset 3).card : ℝ) <
      triangleRemovalBound (ε / 2) * (Fintype.card P : ℝ)^3 := by
    rw [Fintype.card_coe]
    have hp : 0 < P.card := hn
    refine lt_of_le_of_lt (Nat.cast_le.mpr hc) (lt_of_le_of_lt ht ?_)
    exact mul_lt_mul_of_pos_right (half_lt_self hb) (by positivity)
  obtain ⟨H, sub, dec, size, free⟩ := triangle_removal small
  let A := (univ : Finset (P × P)).filter fun p => G.Adj p.1 p.2
  let B := (univ : Finset (P × P)).filter fun p => H.Adj p.1 p.2
  let proj : P × P → ℝ² × ℝ² := fun p => (p.1,p.2)
  refine ⟨(A \ B).image proj, ?_, ?_, ?_⟩
  · have incl : B ⊆ A := fun p h =>
      mem_filter.mpr ⟨mem_univ _, sub (mem_filter.mp h).2⟩
    have ha : A.card = 2 * G.edgeFinset.card := G.two_mul_card_edgeFinset.symm
    have hB : B.card = 2 * H.edgeFinset.card := H.two_mul_card_edgeFinset.symm
    have he := card_le_card incl
    refine le_trans (Nat.cast_le.mpr card_image_le) ?_
    rw [card_sdiff_of_subset incl, Nat.cast_sub he, ha, hB]
    rw [Fintype.card_coe] at size
    push_cast at size ⊢
    linarith
  · intro e h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact ⟨p.1.property,p.2.property,(mem_filter.mp (mem_sdiff.mp hp).1).2⟩
  · have keep (x y : P) (h : G.Adj x y) (hm : proj (x,y) ∉ (A \ B).image proj) :
        H.Adj x y := by
      by_contra bad
      exact hm (mem_image_of_mem proj (mem_sdiff.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,h⟩, fun b => bad (mem_filter.mp b).2⟩))
    intro x hx y hy z hz xy yz zx
    by_contra! miss
    let a : P := ⟨x,hx⟩
    let b : P := ⟨y,hy⟩
    let c : P := ⟨z,hz⟩
    exact free {a,b,c} (is3Clique_iff.mpr ⟨a,b,c,keep a b xy miss.1,
      (keep c a zx miss.2.2).symm,keep b c yz miss.2.1,rfl⟩)
