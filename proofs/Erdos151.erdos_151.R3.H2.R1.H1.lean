import OMAReductions.R_Erdos151_erdos_151_R3_H2_R1

open Finset SimpleGraph
open scoped Classical

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R3_H2_R1.H1 := by
  intro n G R q big sub cover
  have misses (z : Fin n) (hz : z ∉ q) : ∃ x ∈ q, ¬ R.Adj x z := by
    by_contra! all
    have larger : G.IsClique (↑(insert z q) : Set (Fin n)) := by
      rw [coe_insert]
      exact big.1.1.insert (fun x hx _ => (sub (all x hx)).symm)
    exact hz (big.1.2 larger (subset_insert _ _) (mem_insert_self _ _))
  obtain ⟨a, b, ha, hb, hab⟩ := one_lt_card_iff.mp big.2
  have two (x : Fin n) (hx : x ∈ q) :
      2 ≤ (univ.filter fun z => z ∉ q ∧ R.Adj x z).card := by
    obtain ⟨y, hy, hxy⟩ : ∃ y ∈ q, x ≠ y := by
      by_cases h : x = a
      · exact ⟨b, hb, h ▸ hab⟩
      · exact ⟨a, ha, h⟩
    obtain ⟨z, hz, xz, _⟩ := cover x hx y hy hxy
    obtain ⟨u, hu, uz⟩ := misses z hz
    obtain ⟨w, hw, xw, uw⟩ := cover x hx u hu (by rintro rfl; exact uz xz)
    exact one_lt_card_iff.mpr ⟨z, w, mem_filter.mpr ⟨mem_univ _, hz, xz⟩,
      mem_filter.mpr ⟨mem_univ _, hw, xw⟩, by rintro rfl; exact uz uw⟩
  refine ⟨?_, two⟩
  obtain ⟨z, hz, az, _⟩ := cover a ha b hb hab
  obtain ⟨x, hx, xz⟩ := misses z hz
  refine Nat.succ_le_of_lt (lt_of_le_of_lt (two x hx) ?_)
  apply card_lt_card
  constructor
  · intro w hw
    obtain ⟨hw', out, adj⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨hw', out, x, hx, adj⟩
  · intro rev
    exact xz (mem_filter.mp (rev (mem_filter.mpr ⟨mem_univ z, hz, a, ha, az⟩))).2.2
