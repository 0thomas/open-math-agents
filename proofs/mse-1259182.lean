import OMAStatements.S_mse_1259182

namespace OMA_mse_1259182_Aux

open OMA.S_mse_1259182

private lemma exists_norm_one_dual {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (y : X) :
    ∃ f : StrongDual ℝ X, ‖f‖ ≤ 1 ∧ f y = ‖y‖ := by
  by_cases hy : y = 0
  · subst hy
    exact ⟨0, by simp, by simp⟩
  · obtain ⟨f, hf1, hfy⟩ := exists_dual_vector ℝ y (norm_ne_zero_iff.mpr hy)
    exact ⟨f, hf1.le, hfy⟩

theorem main_proof : type_of% @OMA.S_mse_1259182.main := by
  intro X _ _ _ _
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq X
  let f : ℕ → StrongDual ℝ X := fun n => Classical.choose (exists_norm_one_dual (d n))
  have hf_norm : ∀ n, ‖f n‖ ≤ 1 := fun n => (Classical.choose_spec (exists_norm_one_dual (d n))).1
  have hf_val : ∀ n, f n (d n) = ‖d n‖ := fun n =>
    (Classical.choose_spec (exists_norm_one_dual (d n))).2
  have hmem : ∀ x : X, Memℓp (fun n : ℕ => f n x) ⊤ := by
    intro x
    rw [memℓp_infty_iff]
    refine ⟨‖x‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    calc
      ‖f n x‖ ≤ ‖f n‖ * ‖x‖ := (f n).le_opNorm x
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (hf_norm n) (norm_nonneg x)
      _ = ‖x‖ := one_mul _
  let Tfun : X → lp (fun _ : ℕ => ℝ) ⊤ := fun x => ⟨fun n => f n x, hmem x⟩
  have hT_le : ∀ x : X, ‖Tfun x‖ ≤ ‖x‖ := by
    intro x
    refine lp.norm_le_of_forall_le (norm_nonneg x) fun n => ?_
    change ‖f n x‖ ≤ ‖x‖
    calc
      ‖f n x‖ ≤ ‖f n‖ * ‖x‖ := (f n).le_opNorm x
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (hf_norm n) (norm_nonneg x)
      _ = ‖x‖ := one_mul _
  have hT_eq : ∀ x : X, ‖Tfun x‖ = ‖x‖ := by
    intro x
    refine le_antisymm (hT_le x) ?_
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hball : Metric.ball x (ε / 2) ∈ nhds x := Metric.ball_mem_nhds x (half_pos hε)
    obtain ⟨n, hn⟩ := hd.exists_mem_open Metric.isOpen_ball ⟨x, Metric.mem_ball_self (half_pos hε)⟩
    have hdist : ‖d n - x‖ < ε / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hn
    have hfnx : ‖f n x‖ ≤ ‖Tfun x‖ := lp.norm_apply_le_norm (by norm_num) (Tfun x) n
    have h1 : ‖x‖ ≤ ‖d n‖ + ‖d n - x‖ := by
      have := norm_sub_le (d n) (d n - x)
      simpa using this
    have h2 : ‖d n‖ = f n x + f n (d n - x) := by
      rw [← hf_val n, ← map_add, add_sub_cancel]
    have h3 : f n x ≤ ‖Tfun x‖ := le_trans (le_abs_self _) hfnx
    have h4 : f n (d n - x) ≤ ‖d n - x‖ := by
      calc
        f n (d n - x) ≤ ‖f n (d n - x)‖ := le_abs_self _
        _ ≤ ‖f n‖ * ‖d n - x‖ := (f n).le_opNorm _
        _ ≤ 1 * ‖d n - x‖ := mul_le_mul_of_nonneg_right (hf_norm n) (norm_nonneg _)
        _ = ‖d n - x‖ := one_mul _
    linarith
  let T : X →ₗᵢ[ℝ] lp (fun _ : ℕ => ℝ) ⊤ :=
    { toFun := Tfun
      map_add' := fun x y => by ext n; exact (f n).map_add x y
      map_smul' := fun c x => by ext n; exact (f n).map_smul c x
      norm_map' := hT_eq }
  refine ⟨LinearMap.range T.toLinearMap, ?_, ?_⟩
  · have hcomp : IsComplete (Set.range T) := T.isometry.isUniformInducing.isComplete_range
    exact hcomp.isClosed
  · exact ⟨T.equivRange.toContinuousLinearEquiv⟩

end OMA_mse_1259182_Aux

theorem OMA.solution : type_of% @OMA.S_mse_1259182.main :=
  OMA_mse_1259182_Aux.main_proof
