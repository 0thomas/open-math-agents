import OMAStatements.S_mo_501459
import Mathlib

open MeasureTheory
open scoped ENNReal

theorem OMA.part1_501459 :
    (∀ (n : ℕ) (D : Set (EuclideanSpace ℝ (Fin n))), IsOpen D → Bornology.IsBounded D →
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → BoundedContinuousFunction ℝ ℝ),
        AEStronglyMeasurable f μ →
        ∀ u : Lp ℝ 2 (volume.restrict D),
          ∃ y : Ω → Lp ℝ 2 (volume.restrict D),
            (∀ ω, (y ω : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict D]
              fun x => f ω (u x)) ∧
            AEStronglyMeasurable y μ) := by
  intro n D hDo hDb Ω _ μ f hf u
  have : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hDb.measure_lt_top⟩
  have hmem : ∀ g : BoundedContinuousFunction ℝ ℝ,
      MemLp (fun x => g (u x)) 2 (volume.restrict D) := fun g =>
    MemLp.of_bound (g.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)) ‖g‖
      (Filter.Eventually.of_forall fun x => g.norm_coe_le_norm _)
  refine ⟨fun ω => (hmem (f ω)).toLp _, fun ω => MemLp.coeFn_toLp _, ?_⟩
  have hcont : Continuous (fun g : BoundedContinuousFunction ℝ ℝ => (hmem g).toLp _) := by
    refine (LipschitzWith.of_dist_le_mul
      (K := measureUnivNNReal (volume.restrict D) ^ (2 : ℝ≥0∞).toReal⁻¹) ?_).continuous
    intro g g'
    rw [dist_eq_norm, NNReal.coe_rpow]
    refine Lp.norm_le_of_ae_bound dist_nonneg ?_
    filter_upwards [Lp.coeFn_sub ((hmem g).toLp _) ((hmem g').toLp _),
      MemLp.coeFn_toLp (hmem g), MemLp.coeFn_toLp (hmem g')] with x e1 e2 e3
    rw [e1, Pi.sub_apply, e2, e3, ← dist_eq_norm]
    exact BoundedContinuousFunction.dist_coe_le_dist _
  exact hcont.comp_aestronglyMeasurable hf

theorem OMA.part2_501459 :
    ¬ (∀ (n : ℕ) (D : Set (EuclideanSpace ℝ (Fin n))), IsOpen D → Bornology.IsBounded D →
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → BoundedContinuousFunction ℝ ℝ),
        AEStronglyMeasurable f μ →
        (∀ᵐ ω ∂μ, ∃ K : ℝ, ∀ u v : Lp ℝ 2 (volume.restrict D),
          eLpNorm (fun x => f ω (u x) - f ω (v x)) 2 (volume.restrict D) ≤
            ENNReal.ofReal K * eLpNorm (fun x => u x - v x) 2 (volume.restrict D)) →
        ∀ᵐ ω ∂μ, ∃ (a : Lp ℝ 2 (volume.restrict D))
            (b : Lp ℝ 2 (volume.restrict D) →ₗ[ℝ] Lp ℝ 2 (volume.restrict D)),
          ∀ u : Lp ℝ 2 (volume.restrict D),
            (fun x => f ω (u x)) =ᵐ[volume.restrict D] fun x => a x + b u x) := by
  intro H
  obtain ⟨s, hs⟩ : ∃ s : BoundedContinuousFunction ℝ ℝ, ∀ t, s t = Real.sin t :=
    ⟨BoundedContinuousFunction.ofNormedAddCommGroup Real.sin Real.continuous_sin 1
      (fun x => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one x), fun t => rfl⟩
  have hDb : Bornology.IsBounded (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    Metric.isBounded_ball
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hDb.measure_lt_top⟩
  have H1 := H 1 (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) Metric.isOpen_ball hDb Unit
    (Measure.dirac ()) (fun _ => s) aestronglyMeasurable_const
    (Filter.Eventually.of_forall fun ω => ⟨1, fun u v => by
      rw [ENNReal.ofReal_one, one_mul]
      refine eLpNorm_mono fun x => ?_
      rw [hs, hs, Real.norm_eq_abs, Real.norm_eq_abs]
      exact Real.abs_sin_sub_sin_le _ _⟩)
  rw [ae_dirac_eq, Filter.eventually_pure] at H1
  obtain ⟨a, b, hab⟩ := H1
  obtain ⟨u1, hu1⟩ : ∃ u1 : Lp ℝ 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)),
      ⇑u1 =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)]
        fun _ => Real.pi / 2 :=
    ⟨(memLp_const (Real.pi / 2)).toLp _, MemLp.coeFn_toLp _⟩
  have h0 := hab 0
  have h1 := hab u1
  have h2 := hab ((2 : ℝ) • u1)
  rw [map_zero] at h0
  rw [map_smul] at h2
  have hF : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)), False := by
    filter_upwards [h0, h1, h2,
      Lp.coeFn_zero ℝ 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)),
      hu1, Lp.coeFn_smul (2 : ℝ) u1, Lp.coeFn_smul (2 : ℝ) (b u1)] with x e0 e1 e2 e3 e4 e5 e6
    simp only [Pi.zero_apply] at e3
    simp only [Pi.smul_apply, smul_eq_mul] at e5 e6
    simp only [hs] at e0 e1 e2
    rw [e3, Real.sin_zero] at e0
    rw [e4, Real.sin_pi_div_two] at e1
    rw [e5, e4, e6] at e2
    have h3 : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
    rw [h3, Real.sin_pi] at e2
    linarith
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at hF
  exact (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 1)) one_pos).ne' hF

theorem OMA.solution : type_of% @OMA.S_mo_501459.main := by
  exact ⟨OMA.part1_501459, OMA.part2_501459⟩
