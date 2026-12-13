import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R3

open Filter Real
open scoped Topology

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R3.H2 := by
  intro x y hx h
  have hy := tendsto_atTop_mono (fun k => (h k).1) hx
  have hz : Tendsto (fun k => log 2 / log (y k)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp hy)
  have hl := (tendsto_const_nhds (x := (1 : ℝ))).sub hz
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [hx.eventually (eventually_gt_atTop 1)] with k hk
    obtain ⟨hxy, hyx⟩ := h k
    have hp := log_pos (hk.trans_le hxy)
    have hu := log_le_log (zero_lt_one.trans (hk.trans_le hxy)) hyx
    rw [log_mul (by norm_num) (zero_lt_one.trans hk).ne'] at hu
    change 1 - log 2 / log (y k) ≤ log (x k) / log (y k)
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hp]
    linarith
  · filter_upwards [hx.eventually (eventually_gt_atTop 1)] with k hk
    exact (div_le_one (log_pos (hk.trans_le (h k).1))).2
      (log_le_log (zero_lt_one.trans hk) (h k).1)
