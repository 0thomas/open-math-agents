import OMAReductions.R_Erdos1152_erdos_1152_R1_H2_R1

/-!
# Finite node assignments and Baire category

At each measure scale and starting row, prescribe values on a finite set.
A margin proportional to the absolute node weights makes the prescription
stable under uniform perturbations. Baire category combines the scales.
-/

namespace OMA.R_Erdos1152_erdos_1152_R1_H2_R1_H2_R1

open Filter MeasureTheory Finset
open scoped Topology Classical BoundedContinuousFunction

/-- Finite interpolation inside an open uniform ball, obtainable by adding
disjoint tent functions to the centre. -/
def H1 : Prop :=
  ∀ (g : ℝ →ᵇ ℝ) (r : ℝ), 0 < r → ∀ (A : Finset ℝ) (a : ℝ → ℝ),
    (∀ x ∈ A, |a x - g x| < r) →
    ∃ h : ℝ →ᵇ ℝ, dist h g < r ∧ ∀ x ∈ A, h x = a x

/-- Finite amplification problem. For arbitrary bounded background data,
change finitely many entries by less than r. For each sufficiently large
compact set the prescribed part alone must dominate the free weights,
with a common positive tolerance on the prescribed entries. -/
def H2 : Prop :=
  ∀ s : ℕ → Finset ℝ, (∀ n, (s n).card = n) →
    (∀ n, ∀ x ∈ s n, x ∈ Set.Icc (-1 : ℝ) 1) →
    ∀ d : ℕ → ℕ, Tendsto (fun n : ℕ => (d n : ℝ) / (n : ℝ)) atTop (𝓝 1) →
    ∀ (N : ℕ) (b r M : ℝ), 0 < b → 0 < r → 0 < M →
    ∀ g : ℝ → ℝ, (∀ x, |g x| ≤ M) →
    ∃ (A : Finset ℝ) (a : ℝ → ℝ) (δ : ℝ), 0 < δ ∧ (∀ x ∈ A, |a x - g x| < r) ∧
      ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Icc (-1 : ℝ) 1 → b ≤ (volume K).toReal →
        ∃ n ≥ N, ∃ u t : Finset ℝ,
          u ⊆ A ∧ u ⊆ s n ∧ u ⊆ t ∧ t.card = d n + 2 ∧ (∀ x ∈ t \ u, x ∈ K) ∧
          let w (x : ℝ) := (∏ y ∈ t.erase x, (x - y))⁻¹
          M * (∑ x ∈ t \ u, |w x|) + δ * (∑ x ∈ u, |w x|) < |∑ x ∈ u, a x * w x|

theorem main : H1 → H2 → OMA.R_Erdos1152_erdos_1152_R1_H2_R1.H2 := by
  intro extend amplify s hs hi d hd
  let G (i : ℕ × ℕ) : Set (ℝ →ᵇ ℝ) := {f |
    ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Icc (-1 : ℝ) 1 →
      1 / ((i.1 : ℝ) + 1) ≤ (volume K).toReal →
      ∃ n ≥ i.2, ∃ u t : Finset ℝ,
        u ⊆ s n ∧ u ⊆ t ∧ t.card = d n + 2 ∧ (∀ x ∈ t \ u, x ∈ K) ∧
        let w (x : ℝ) := (∏ y ∈ t.erase x, (x - y))⁻¹
        (∑ x ∈ t \ u, |w x|) < |∑ x ∈ t, f x * w x|}
  have dense (i : ℕ × ℕ) : Dense (interior (G i)) := by
    rw [Metric.dense_iff]
    intro g r hr
    let M := ‖g‖ + r + 1
    have bg (x : ℝ) : |g x| ≤ ‖g‖ := by
      simpa using g.norm_coe_le_norm x
    obtain ⟨A, a, δ, hδ, ha, tests⟩ := amplify s hs hi d hd i.2
      (1 / ((i.1 : ℝ) + 1)) r M (by positivity) hr (by unfold M; positivity)
      g (fun x => by unfold M; linarith [bg x])
    obtain ⟨h, hh, he⟩ := extend g r hr A a ha
    refine ⟨h, hh, mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [Metric.ball_mem_nhds h hδ, Metric.isOpen_ball.mem_nhds
      (show h ∈ Metric.ball g r from hh)] with f hf hfg
    intro K hc hk hb
    obtain ⟨n, hn, u, t, hu, hus, hut, ht, hK, hw⟩ := tests K hc hk hb
    refine ⟨n, hn, u, t, hus, hut, ht, hK, ?_⟩
    let w (x : ℝ) := (∏ y ∈ t.erase x, (x - y))⁻¹
    have bound (v : Finset ℝ) (q : ℝ → ℝ) (c : ℝ) (hq : ∀ x ∈ v, |q x| ≤ c) :
        |∑ x ∈ v, q x * w x| ≤ c * ∑ x ∈ v, |w x| := by
      rw [mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hq x hx) (abs_nonneg _)
    have err := bound u (fun x => a x - f x) δ (by
      intro x hx
      rw [← he x (hu hx), abs_sub_comm, ← Real.dist_eq]
      exact (BoundedContinuousFunction.dist_coe_le_dist (f := f) (g := h) x).trans (Metric.mem_ball.mp hf).le)
    simp only [sub_mul, sum_sub_distrib] at err
    have free := bound (t \ u) f (M - 1) (by
      intro x _
      have hx := (BoundedContinuousFunction.dist_coe_le_dist (f := f) (g := g) x).trans (Metric.mem_ball.mp hfg).le
      rw [Real.dist_eq] at hx
      unfold M
      linarith [abs_sub_abs_le_abs_sub (f x) (g x), bg x])
    dsimp only at hw ⊢
    rw [← sum_sdiff hut (f := fun x => f x * w x)]
    have tri (x y z : ℝ) : |x| ≤ |x - y| + |z + y| + |z| := by
      linarith [abs_sub_abs_le_abs_sub x y, abs_sub_abs_le_abs_sub (z + y) z,
        abs_sub_abs_le_abs_sub y (z + y), show |y - (z + y)| = |z| by
          rw [show y - (z + y) = -z by ring, abs_neg]]
    linarith only [hw, err, free, tri (∑ x ∈ u, a x * w x)
      (∑ x ∈ u, f x * w x) (∑ x ∈ t \ u, f x * w x)]
  obtain ⟨f, hf⟩ := (dense_iInter_of_isOpen (fun i => isOpen_interior) dense).nonempty
  refine ⟨f, f.continuous, ?_⟩
  intro K hc hk hp
  obtain ⟨k, hk'⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hp hc.measure_ne_top)
  refine ⟨1, one_pos, fun N => ?_⟩
  have h : f ∈ G (k, N) := interior_subset (Set.mem_iInter.mp hf (k, N))
  simpa only [one_mul] using h K hc hk hk'.le

end OMA.R_Erdos1152_erdos_1152_R1_H2_R1_H2_R1
