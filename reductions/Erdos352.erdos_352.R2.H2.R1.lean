import OMAReductions.R_Erdos352_erdos_352_R2

open MeasureTheory Set
open scoped ENNReal

namespace OMA.R_Erdos352_erdos_352_R2_H2_R1

/-- Single polygon estimate. For a nondegenerate maximizing triple the
two edge vectors give coordinates in which all vertices lie in [-1,1]².
In the degenerate case the hull has area zero. -/
def H1 : Prop :=
  let det := fun (p q r : (ℝ × ℝ)) => (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  ∀ (s : Finset (ℝ × ℝ)) (d : ℝ), 0 ≤ d →
    (∀ p ∈ s, ∀ q ∈ s, ∀ r ∈ s, |det p q r| ≤ d) →
    volume (convexHull ℝ (s : Set (ℝ × ℝ))) ≤ 4 * ENNReal.ofReal d

/-- Triangle packing only. Each ordered choice of labels has just 27
determinants to test. The objective is a finite sum with no measure. -/
def H2 : Prop :=
  let det := fun (p q r : (ℝ × ℝ)) => (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  ∃ b : ℕ, ∀ (ι : Type) (I : Finset ι) (v : ι → ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (convexHull ℝ (({(v i).1, (v i).2.1, (v i).2.2} : Set (ℝ × ℝ)))) (convexHull ℝ (({(v j).1, (v j).2.1, (v j).2.2} : Set (ℝ × ℝ))))) →
    (∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I,
      (∀ p ∈ ({(v i).1, (v i).2.1, (v i).2.2} : Set (ℝ × ℝ)), ∀ q ∈ ({(v j).1, (v j).2.1, (v j).2.2} : Set (ℝ × ℝ)), ∀ r ∈ ({(v k).1, (v k).2.1, (v k).2.2} : Set (ℝ × ℝ)), det p q r < 2) ∨
      (∀ p ∈ ({(v i).1, (v i).2.1, (v i).2.2} : Set (ℝ × ℝ)), ∀ q ∈ ({(v j).1, (v j).2.1, (v j).2.2} : Set (ℝ × ℝ)), ∀ r ∈ ({(v k).1, (v k).2.1, (v k).2.2} : Set (ℝ × ℝ)), 2 < det p q r)) →
    ∑ i ∈ I, ENNReal.ofReal (|det (v i).1 (v i).2.1 (v i).2.2|) ≤ (b : ℝ≥0∞)

lemma select_triangle (estimate : H1) (s : Finset (ℝ × ℝ)) (hs : s.Nonempty) :
  let det := fun (p q r : (ℝ × ℝ)) => (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
    ∃ v : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)), ({v.1, v.2.1, v.2.2} : Set (ℝ × ℝ)) ⊆ (s : Set (ℝ × ℝ)) ∧
      volume (convexHull ℝ (s : Set (ℝ × ℝ))) ≤ 4 * ENNReal.ofReal (|det v.1 v.2.1 v.2.2|) := by
  dsimp only
  let det := fun (p q r : (ℝ × ℝ)) => (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  obtain ⟨v,hv,hm⟩ := (s ×ˢ (s ×ˢ s)).exists_max_image (fun v : ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) => |det v.1 v.2.1 v.2.2|)
    (hs.product (hs.product hs))
  simp only [Finset.mem_product] at hv
  refine ⟨v, ?_, estimate s _ (abs_nonneg _) ?_⟩
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hv.1
    · exact hv.2.1
    · exact hv.2.2
  · intro p hp q hq r hr
    exact hm (p,q,r) (Finset.mem_product.mpr ⟨hp,Finset.mem_product.mpr ⟨hq,hr⟩⟩)

theorem main : H1 → H2 → OMA.R_Erdos352_erdos_352_R2.H2 := by
  classical
  rintro estimate ⟨b,pack⟩
  refine ⟨4*b, ?_⟩
  intro T disj sep
  let det := fun (p q r : (ℝ × ℝ)) => (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
  let I := T.filter Finset.Nonempty
  have mem (s : Finset (ℝ × ℝ)) (hs : s ∈ I) := (Finset.mem_filter.mp hs).1
  have sel (s : Finset (ℝ × ℝ)) (hs : s ∈ I) :=
    select_triangle estimate s (Finset.mem_filter.mp hs).2
  choose! v sub cost using sel
  have inc (s : Finset (ℝ × ℝ)) (hs : s ∈ I) :=
    convexHull_mono (𝕜 := ℝ) (sub s hs)
  have bound : ∑ s ∈ I, ENNReal.ofReal (|det (v s).1 (v s).2.1 (v s).2.2|) ≤ (b : ℝ≥0∞) := by
    apply pack _ I v
    · intro s hs t ht ne
      exact (disj s (mem s hs) t (mem t ht) ne).mono (inc s hs) (inc t ht)
    · intro s hs t ht u hu
      rcases sep s (mem s hs) t (mem t ht) u (mem u hu) with h | h
      · exact Or.inl fun p hp q hq r hr => h p (sub s hs hp) q (sub t ht hq) r (sub u hu hr)
      · exact Or.inr fun p hp q hq r hr => h p (sub s hs hp) q (sub t ht hq) r (sub u hu hr)
  let hull := fun s : Finset (ℝ × ℝ) => convexHull ℝ (s : Set (ℝ × ℝ))
  apply le_trans _ (show 4 * (b : ℝ≥0∞) ≤ ((4*b : ℕ) : ℝ≥0∞) by simp)
  apply le_trans _ (mul_le_mul_right bound 4)
  rw [Finset.mul_sum]
  apply le_trans _ (Finset.sum_le_sum cost)
  apply le_trans _ (measure_biUnion_finset_le (μ := volume) I hull)
  apply measure_mono
  rintro x ⟨s,hs,hx⟩
  have hn : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at hx
    simp at hx
  exact mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨hs,hn⟩,hx⟩⟩

end OMA.R_Erdos352_erdos_352_R2_H2_R1
