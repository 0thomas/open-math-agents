import OMAReductions.R_Erdos104_erdos_104_R2_H3_R2

/-!
Choose three contacts per center. After thinning to a linear triple system,
a loose triangle consists of three triples meeting pairwise at three different
points. Each such cycle is determined by its ordered intersection points.
Only the upper bound on these cycles uses Euclidean geometry.
-/

namespace OMA.R_Erdos104_erdos_104_R2_H3_R2_H2_R1

open scoped EuclideanGeometry Classical

/-- The conflict graph joins triples sharing a pair. Its maximum degree is
three, so a maximal independent set covers all indices by closed neighborhoods. -/
def H1 : Prop :=
  ∀ (P C : Finset ℝ²) (T : ℝ² → Finset ℝ²),
    (∀ c ∈ C, T c ⊆ P ∧ (T c).card = 3) →
    (∀ x ∈ P, ∀ y ∈ P, x ≠ y →
      (C.filter fun c => x ∈ T c ∧ y ∈ T c).card ≤ 2) →
    ∃ D ⊆ C, C.card ≤ 4 * D.card ∧
      ∀ c ∈ D, ∀ d ∈ D, c ≠ d → (T c ∩ T d).card ≤ 1

/-- Combinatorial supersaturation from triangle removal. The graph formed by
the sides of the triples has one edge-disjoint triangle per index. All other
triangles give loose cycles, and the original triangles contribute only O(n²). -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ (P D : Finset ℝ²) (T : ℝ² → Finset ℝ²), N ≤ P.card →
    (∀ c ∈ D, T c ⊆ P ∧ (T c).card = 3) →
    (∀ c ∈ D, ∀ d ∈ D, c ≠ d → (T c ∩ T d).card ≤ 1) →
    ε * (P.card : ℝ) ^ 2 < D.card →
    δ * (P.card : ℝ) ^ 3 <
      (((D ×ˢ (D ×ˢ D)).filter fun s =>
        (T s.1 ∩ T s.2.1).Nonempty ∧
        (T s.2.1 ∩ T s.2.2).Nonempty ∧
        (T s.2.2 ∩ T s.1).Nonempty ∧
        T s.1 ∩ T s.2.1 ∩ T s.2.2 = ∅).card : ℝ)

/-- Geometric core. Bound ordered loose cycles in a linear selection of
algebraic unit-circle triples, uniformly over all selections. -/
def H3 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ,
    ∀ (P D : Finset ℝ²) (T : ℝ² → Finset ℝ²), N ≤ P.card →
    (∀ p ∈ P, IsAlgebraic ℚ (p 0) ∧ IsAlgebraic ℚ (p 1)) →
    (∀ c ∈ D, IsAlgebraic ℚ (c 0) ∧ IsAlgebraic ℚ (c 1)) →
    (∀ c ∈ D, T c ⊆ P ∧ (T c).card = 3) →
    (∀ c ∈ D, ∀ d ∈ D, c ≠ d → (T c ∩ T d).card ≤ 1) →
    (∀ c ∈ D, ∀ p ∈ T c, dist p c = 1) →
      (((D ×ˢ (D ×ˢ D)).filter fun s =>
        (T s.1 ∩ T s.2.1).Nonempty ∧
        (T s.2.1 ∩ T s.2.2).Nonempty ∧
        (T s.2.2 ∩ T s.1).Nonempty ∧
        T s.1 ∩ T s.2.1 ∩ T s.2.2 = ∅).card : ℝ) ≤
        δ * (P.card : ℝ) ^ 3

theorem main : H1 → H2 → H3 → OMA.R_Erdos104_erdos_104_R2_H3_R2.H2 := by
  intro thin cycles sparse η hη
  obtain ⟨δ, hδ, N, lower⟩ := cycles (η / 4) (by positivity)
  obtain ⟨M, upper⟩ := sparse δ hδ
  refine ⟨max N M, ?_⟩
  intro P C hn hp hc pair rich _
  have sel : ∀ c : ℝ², ∃ S : Finset ℝ², c ∈ C →
      S ⊆ P ∧ S.card = 3 ∧ ∀ p ∈ S, dist p c = 1 := by
    intro c
    by_cases h : c ∈ C
    · obtain ⟨S, hs, hk⟩ := Finset.exists_subset_card_eq (rich c h)
      exact ⟨S, fun _ => ⟨hs.trans (Finset.filter_subset _ _), hk,
        fun _ hx => (Finset.mem_filter.mp (hs hx)).2⟩⟩
    · exact ⟨∅, fun he => (h he).elim⟩
  choose T ht using sel
  have triples : ∀ c ∈ C, T c ⊆ P ∧ (T c).card = 3 :=
    fun c h => ⟨(ht c h).1, (ht c h).2.1⟩
  have cap : ∀ x ∈ P, ∀ y ∈ P, x ≠ y →
      (C.filter fun c => x ∈ T c ∧ y ∈ T c).card ≤ 2 := by
    intro x hx y hy hne
    refine le_trans (Finset.card_le_card ?_) (pair x hx y hy hne)
    intro c h
    obtain ⟨hC, hx', hy'⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨hC, (ht c hC).2.2 x hx', (ht c hC).2.2 y hy'⟩
  obtain ⟨D, sub, size, lin⟩ := thin P C T triples cap
  have td : ∀ c ∈ D, T c ⊆ P ∧ (T c).card = 3 := fun c h => triples c (sub h)
  have bound := upper P D T (le_of_max_le_right hn) hp (fun c h => hc c (sub h))
    td lin (fun c h => (ht c (sub h)).2.2)
  by_contra! big
  have size' : (C.card : ℝ) ≤ 4 * (D.card : ℝ) := by exact_mod_cast size
  exact (lower P D T (le_of_max_le_left hn) td lin (by linarith)) |>.not_ge bound

end OMA.R_Erdos104_erdos_104_R2_H3_R2_H2_R1
