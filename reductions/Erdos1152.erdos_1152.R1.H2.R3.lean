import OMAReductions.R_Erdos1152_erdos_1152_R1

namespace OMA.R_Erdos1152_erdos_1152_R1_H2_R3

open Filter MeasureTheory
open scoped Topology Polynomial Classical ENNReal BoundedContinuousFunction

/-- Finite extension in a uniform ball. One can interpolate the changes linearly
between successive points and extend constantly on the two exterior rays. -/
def H1 : Prop :=
  ∀ (g : ℝ →ᵇ ℝ) (r : ℝ), 0 < r → ∀ (s : Finset ℝ) (a : ℝ → ℝ),
    (∀ x ∈ s, dist (a x) (g x) < r) →
    ∃ f : ℝ →ᵇ ℝ, dist f g < r ∧ ∀ x ∈ s, f x = a x

/-- Robust finite obstruction. Data on the union of finitely many rows can be
perturbed arbitrarily little so that, even with positive tolerance at the nodes,
the region where all the polynomials stay bounded has small measure. -/
def H2 : Prop :=
  ∀ nodes : ℕ → Finset ℝ, (∀ n, (nodes n).card = n) →
    (∀ n, ∀ x ∈ nodes n, x ∈ Set.Icc (-1 : ℝ) 1) →
    ∀ d : ℕ → ℕ, Tendsto (fun n : ℕ => (d n : ℝ) / n) atTop (𝓝 1) →
    ∀ (k m : ℕ) (g : ℝ →ᵇ ℝ) (r : ℝ), 0 < r →
    ∃ (S : Finset ℕ) (a : ℝ → ℝ) (δ : ℝ), 0 < δ ∧
      (∀ x ∈ S.biUnion nodes, dist (a x) (g x) < r) ∧
      ∀ p : ℕ → ℝ[X],
        (∀ n ∈ S, 1 ≤ n → (p n).natDegree ≤ d n) →
        (∀ n ∈ S, ∀ x ∈ nodes n, dist ((p n).eval x) (a x) < δ) →
        volume.restrict (Set.Icc (-1 : ℝ) 1)
          {t | ∀ n ∈ S, |(p n).eval t| ≤ (k : ℝ)} ≤ (m : ℝ≥0∞)⁻¹

theorem main : H1 → H2 → OMA.R_Erdos1152_erdos_1152_R1.H2 := by
  intro extend block nodes hc hi d hd
  let μ := volume.restrict (Set.Icc (-1 : ℝ) 1)
  let U : ℕ × ℕ → Set (ℝ →ᵇ ℝ) := fun i =>
    {f | ∀ p : ℕ → ℝ[X],
      (∀ n, 1 ≤ n → (p n).natDegree ≤ d n) →
      (∀ n, ∀ x ∈ nodes n, (p n).eval x = f x) →
      μ {t | ∀ n, |(p n).eval t| ≤ (i.1 : ℝ)} ≤ (i.2 : ℝ≥0∞)⁻¹}
  have dense : ∀ i, Dense (interior (U i)) := by
    intro i
    refine Metric.dense_iff.mpr ?_
    intro g r hr
    obtain ⟨S, a, δ, hδ, ha, hS⟩ := block nodes hc hi d hd i.1 i.2 g r hr
    obtain ⟨f, hf, he⟩ := extend g r hr (S.biUnion nodes) a ha
    refine ⟨f, Metric.mem_ball.mpr hf, mem_interior_iff_mem_nhds.mpr ?_⟩
    refine Metric.mem_nhds_iff.mpr ⟨δ, hδ, ?_⟩
    intro b hb p hp hpb
    refine le_trans (measure_mono ?_) (hS p (fun n _ => hp n) ?_)
    · exact fun t ht n _ => ht n
    · intro n hn x hx
      rw [hpb n x hx, ← he x (Finset.mem_biUnion.mpr ⟨n, hn, hx⟩)]
      exact lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist x)
        (Metric.mem_ball.mp hb)
  obtain ⟨f, hf⟩ := (dense_iInter_of_isOpen (fun i => isOpen_interior) dense).nonempty
  refine ⟨f, f.continuous, ?_⟩
  intro p hp he
  have null : ∀ k : ℕ, μ {t | ∀ n, |(p n).eval t| ≤ (k : ℝ)} = 0 := by
    intro k
    by_contra h
    obtain ⟨m, _, hm⟩ := ENNReal.exists_nat_pos_inv_mul_lt ENNReal.one_ne_top h
    rw [mul_one] at hm
    have hu : f ∈ U (k, m) := interior_subset (Set.mem_iInter.mp hf (k, m))
    exact (not_lt_of_ge (hu p hp he)) hm
  rw [ae_iff]
  refine measure_mono_null ?_ (measure_iUnion_null null)
  intro t ht
  have hlim : Tendsto (fun n => (p n).eval t) atTop (𝓝 (f t)) := not_not.mp ht
  obtain ⟨c, hbound⟩ := hlim.abs.bddAbove_range
  obtain ⟨k, hk⟩ := exists_nat_gt c
  exact Set.mem_iUnion.mpr ⟨k, fun n => (hbound ⟨n, rfl⟩).trans hk.le⟩

end OMA.R_Erdos1152_erdos_1152_R1_H2_R3
