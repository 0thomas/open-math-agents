import OMAStatements.S_mo_365958
-- p c is the Gaussian density changed by adding c at the single point (t, y) = (1, 1), still a density of the same law.
-- The integral does not depend on c but the target value does, so the limits for c = 0 and c = 1 contradict each other.
open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_365958.main := by
  let p (c t y : ℝ) := gaussianPDFReal 0 t.toNNReal y + if t = 1 ∧ y = 1 then c else 0
  have a c t : p c t =ᵐ[volume] gaussianPDFReal 0 t.toNNReal := (Measure.ae_ne _ 1).mono fun y h => by simp [p, h]
  by_contra! h
  have k (c : NNReal) := h (p c) (fun t i => ⟨fun y => add_nonneg (gaussianPDFReal_nonneg _ _ _) (by positivity), (integrable_gaussianPDFReal 0 _).congr (a c t).symm, fun B _ => by
    simp [gaussianReal_apply_eq_integral, i, integral_congr_ae (ae_restrict_of_ae (a c t))]⟩) 1 one_pos 1 one_pos
  simpa [p] using tendsto_nhds_unique (k 0) ((k 1).congr fun x => intervalIntegral.integral_congr_ae ((Measure.ae_ne _ 1).mono fun s h i => by
    simp [p, h, show s ≠ 0 by rintro rfl; simp at i]))
