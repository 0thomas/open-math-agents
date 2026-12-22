import OMAStatements.S_mo_281977

-- Part 1: minimum over the closed half ball. Part 2: the quadratics (t - 1/4)^2/2 + c/32 on the line.
open Metric in
theorem OMA.solution : type_of% @OMA.S_mo_281977.main := by
  refine ⟨fun E _ _ _ w h => ?_, fun h => ?_⟩
  · have ⟨x, k, m⟩ := (isCompact_closedBall (0 : E) (1 / 2)).exists_isMinOn ⟨0, by simp⟩
      (h.1.continuousOn.mono (closedBall_subset_ball (by norm_num)))
    have a := (h.2 0 (by simp)).1
    exact ⟨w x / w 0, div_pos (h.2 x (closedBall_subset_ball (by norm_num) k)).1 a,
      fun y l => by simpa [a.ne'] using m (ball_subset_closedBall l)⟩
  · have ⟨c, h, k⟩ := h ℝ
    have := k (fun t => 2⁻¹ * (t - 1 / 4) ^ 2 + c / 32) ⟨by fun_prop, fun x _ => ⟨by positivity,
      by simp [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ]⟩⟩
      (1 / 4) (by norm_num [abs_of_pos])
    nlinarith
