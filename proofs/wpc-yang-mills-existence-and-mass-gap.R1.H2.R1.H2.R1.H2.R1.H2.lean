import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R1.H2.R1
-- Credit: @EugeneDraitsev
-- H2 := ∀ (μ : Measure Spacetime) [IsFiniteMeasure μ] (s : ℝ), 0 < s →     (∫ p, Real.exp (-s * |time p|) ∂μ) ≤ μ.real Set.univ / 16 →     ∃ t ∈ Set.Icc (0 : ℝ) (8*s),       (∫ p, Real.cos (time p * t) ∂μ) ≤ μ.real Set.univ / 2

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set

/- The interval integration and Fubini setup is adapted from
   YMTime.cosine_escape by @William7743 (PR #80144).
   Here low frequencies are allowed, including an atom at zero. -/
namespace YMAverage

lemma one_frequency {s : ℝ} (hs : 0 < s) (x : ℝ) :
    (∫ t in Ioc (0 : ℝ) (3*s), Real.cos (x*t)) ≤
      (3*s) * (1/3 + 2 * Real.exp (-s * |x|)) := by
  have ht : 0 ≤ 3*s := by positivity
  rcases le_total (s * |x|) 1 with h | h
  · have hsmall : 1/3 ≤ Real.exp (-s * |x|) := by
      rw [neg_mul, Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (Real.exp_pos _) ((Real.exp_le_exp.mpr h).trans
        Real.exp_one_lt_three.le)
    calc
      _ ≤ ∫ _ : ℝ in Ioc 0 (3*s), (1:ℝ) := by
        have hi : Continuous (fun t : ℝ => Real.cos (x*t)) := by fun_prop
        exact integral_mono (hi.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (integrableOn_const measure_Ioc_lt_top.ne) (fun _ => Real.cos_le_one _)
      _ = 3*s := by simp [Real.volume_real_Ioc_of_le ht]
      _ ≤ _ := le_mul_of_one_le_right ht (by linarith)
  · have hx : 0 < |x| := pos_of_mul_pos_right (by linarith : 0 < s * |x|) hs.le
    have hc (t : ℝ) : Real.cos (x*t) = Real.cos (|x| * t) := by
      rcases le_total 0 x with hp|hn
      · rw [abs_of_nonneg hp]
      · rw [abs_of_nonpos hn, neg_mul, Real.cos_neg]
    simp_rw [hc]
    rw [← intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_comp_mul_left Real.cos hx.ne', integral_cos,
      mul_zero, Real.sin_zero, sub_zero, smul_eq_mul]
    calc
      _ ≤ |x|⁻¹ := mul_le_of_le_one_right (by positivity) (Real.sin_le_one _)
      _ ≤ s := (inv_le_iff_one_le_mul₀ hx).mpr h
      _ ≤ _ := by nlinarith [mul_pos hs (Real.exp_pos (-s * |x|))]

/-- A Laplace average controls a real-time test, with no support assumption. -/
theorem short_test (μ : Measure Spacetime) [IsFiniteMeasure μ] {s : ℝ} (hs : 0 < s)
    (hl : (∫ p, Real.exp (-s * |time p|) ∂μ) ≤ μ.real univ / 16) :
    ∃ t ∈ Icc (0:ℝ) (3*s), (∫ p, Real.cos (time p * t) ∂μ) ≤ μ.real univ / 2 := by
  by_contra! h
  have hp := h 0 ⟨le_rfl, by positivity⟩
  simp only [mul_zero, Real.cos_zero, integral_const, smul_eq_mul, mul_one] at hp
  have hm : 0 < μ.real univ := by linarith
  let ν : Measure ℝ := volume.restrict (Ioc 0 (3*s))
  have : IsFiniteMeasure ν := by unfold ν; infer_instance
  have hi : Integrable (Function.uncurry (fun (t : ℝ) (p : Spacetime) =>
      Real.cos (time p * t))) (ν.prod μ) := by
    refine (integrable_const (1:ℝ)).mono' ?_ (ae_of_all _ fun x => ?_)
    · apply Continuous.aestronglyMeasurable
      simp only [time]
      fun_prop
    · exact Real.norm_eq_abs _ ▸ Real.abs_cos_le_one _
  have hlo : (∫ _ : ℝ, μ.real univ / 2 ∂ν) ≤
      ∫ t, ∫ p, Real.cos (time p * t) ∂μ ∂ν := by
    apply integral_mono_ae (integrable_const _) hi.integral_prod_left
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 3*s))]
      with t ht using (h t ⟨ht.1.le, ht.2⟩).le
  rw [integral_const, smul_eq_mul, integral_integral_swap hi] at hlo
  have hv : ν.real univ = 3*s := by
    simp [ν, Measure.real_def, Real.volume_Ioc, hs.le]
  rw [hv] at hlo
  have he : Integrable (fun p => Real.exp (-s * |time p|)) μ := by
    refine (integrable_const (1:ℝ)).mono' ?_ (ae_of_all _ fun p => ?_)
    · unfold time
      fun_prop
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_mul]
      exact neg_nonpos.mpr (by positivity)
  have hc : Integrable (fun p => 1/3 + 2 * Real.exp (-s * |time p|)) μ :=
    (integrable_const _).add (he.const_mul _)
  have hhi := integral_mono hi.integral_prod_right (hc.const_mul (3*s))
    (fun p => one_frequency hs (time p))
  rw [integral_const_mul, integral_add (integrable_const _) (he.const_mul _),
    integral_const, smul_eq_mul, integral_const_mul] at hhi
  have hk := le_of_mul_le_mul_left (hlo.trans hhi) (by positivity : 0 < 3*s)
  linarith

end YMAverage

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro μ _ s hs hl
  obtain ⟨t, ht, ht'⟩ := YMAverage.short_test μ hs hl
  exact ⟨t, ⟨ht.1, ht.2.trans (by linarith)⟩, ht'⟩
