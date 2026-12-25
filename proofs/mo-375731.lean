import OMAStatements.S_mo_375731

open OMA.S_mo_375731 Filter Topology

private theorem tendsto_arsinh_div_log (a : ℝ) (ha : 0 < a) :
    Tendsto (fun t : ℝ => Real.arsinh (a * t) / Real.log t) atTop (𝓝 (1 : ℝ)) := by
  have hlog_inv : Tendsto (fun t : ℝ => (Real.log t)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hlo_lim : Tendsto (fun t : ℝ => 1 + Real.log (2 * a) / Real.log t) atTop (𝓝 (1 : ℝ)) := by
    have h0 : Tendsto (fun t : ℝ => Real.log (2 * a) / Real.log t) atTop (𝓝 (0 : ℝ)) := by
      simpa [div_eq_mul_inv] using hlog_inv.const_mul (Real.log (2 * a))
    simpa using h0.const_add 1
  have hhi_lim : Tendsto (fun t : ℝ => 1 + Real.log (2 * a + 1) / Real.log t) atTop (𝓝 (1 : ℝ)) := by
    have h0 : Tendsto (fun t : ℝ => Real.log (2 * a + 1) / Real.log t) atTop (𝓝 (0 : ℝ)) := by
      simpa [div_eq_mul_inv] using hlog_inv.const_mul (Real.log (2 * a + 1))
    simpa using h0.const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have hlog_pos : 0 < Real.log t := Real.log_pos ht
    have hat_pos : 0 < a * t := by positivity
    have hsqrt_ge : a * t ≤ Real.sqrt (1 + (a * t) ^ 2) := by
      calc
        a * t = Real.sqrt ((a * t) ^ 2) := (Real.sqrt_sq hat_pos.le).symm
        _ ≤ Real.sqrt (1 + (a * t) ^ 2) := Real.sqrt_le_sqrt (by linarith)
    have harg_ge : 2 * a * t ≤ a * t + Real.sqrt (1 + (a * t) ^ 2) := by linarith
    have hlog_le : Real.log (2 * a * t) ≤ Real.arsinh (a * t) := by
      rw [Real.arsinh]
      exact Real.log_le_log (by positivity) harg_ge
    have hlog_mul : Real.log (2 * a * t) = Real.log (2 * a) + Real.log t :=
      Real.log_mul (by positivity) (by linarith)
    have hdiv : (Real.log (2 * a) + Real.log t) / Real.log t ≤ Real.arsinh (a * t) / Real.log t :=
      div_le_div_of_nonneg_right (hlog_mul ▸ hlog_le) hlog_pos.le
    have hsimp : (Real.log (2 * a) + Real.log t) / Real.log t =
        1 + Real.log (2 * a) / Real.log t := by
      field_simp [hlog_pos.ne']
      ring
    linarith
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have hlog_pos : 0 < Real.log t := Real.log_pos ht
    have hat_pos : 0 < a * t := by positivity
    have hsqrt_le : Real.sqrt (1 + (a * t) ^ 2) ≤ 1 + a * t := by
      have hsq : 1 + (a * t) ^ 2 ≤ (1 + a * t) ^ 2 := by nlinarith
      calc
        Real.sqrt (1 + (a * t) ^ 2) ≤ Real.sqrt ((1 + a * t) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 1 + a * t := Real.sqrt_sq (by linarith)
    have harg_le : a * t + Real.sqrt (1 + (a * t) ^ 2) ≤ (2 * a + 1) * t := by nlinarith
    have harg_pos : 0 < a * t + Real.sqrt (1 + (a * t) ^ 2) := by positivity
    have hlog_le : Real.arsinh (a * t) ≤ Real.log ((2 * a + 1) * t) := by
      rw [Real.arsinh]
      exact Real.log_le_log harg_pos harg_le
    have hlog_mul : Real.log ((2 * a + 1) * t) = Real.log (2 * a + 1) + Real.log t :=
      Real.log_mul (by positivity) (by linarith)
    have hdiv : Real.arsinh (a * t) / Real.log t ≤ (Real.log (2 * a + 1) + Real.log t) / Real.log t :=
      div_le_div_of_nonneg_right (hlog_mul ▸ hlog_le) hlog_pos.le
    have hsimp : (Real.log (2 * a + 1) + Real.log t) / Real.log t =
        1 + Real.log (2 * a + 1) / Real.log t := by
      field_simp [hlog_pos.ne']
      ring
    linarith

private theorem tendsto_log_div_self :
    Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 (0 : ℝ)) := by
  have hsqrt_atTop : Tendsto Real.sqrt atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b =>
      ⟨max 0 b ^ 2, fun x hx => by
        calc
          b ≤ max 0 b := le_max_right 0 b
          _ = Real.sqrt (max 0 b ^ 2) := (Real.sqrt_sq (le_max_left 0 b)).symm
          _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx⟩
  have hhi : Tendsto (fun t : ℝ => 2 / Real.sqrt t) atTop (𝓝 (0 : ℝ)) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hsqrt_atTop).const_mul (2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    exact div_nonneg (Real.log_pos ht).le (by linarith)
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have hst_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr (by linarith)
    have hlog_sq : Real.log t = 2 * Real.log (Real.sqrt t) := by
      have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt (by linarith)
      calc
        Real.log t = Real.log (Real.sqrt t * Real.sqrt t) := by rw [hsq]
        _ = Real.log (Real.sqrt t) + Real.log (Real.sqrt t) :=
          Real.log_mul hst_pos.ne' hst_pos.ne'
        _ = 2 * Real.log (Real.sqrt t) := by ring
    have hlog_le : Real.log (Real.sqrt t) ≤ Real.sqrt t := by
      have := Real.log_le_sub_one_of_pos hst_pos
      linarith
    have hnum : Real.log t ≤ 2 * Real.sqrt t := by linarith
    have hdiv : Real.log t / t ≤ 2 * Real.sqrt t / t :=
      div_le_div_of_nonneg_right hnum (by linarith)
    have hsimp : 2 * Real.sqrt t / t = 2 / Real.sqrt t := by
      have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt (by linarith)
      calc
        2 * Real.sqrt t / t = 2 * Real.sqrt t / (Real.sqrt t * Real.sqrt t) := by rw [hsq]
        _ = 2 / Real.sqrt t := by field_simp [hst_pos.ne']
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_375731.main := by
  intro T _ D
  have h1 : ∀ t : ℝ, 0 ≤ t →
      halfLogDilatation (D.H t) (D.L t) =
        (1 / 2 : ℝ) * Real.arsinh (2 * (D.c₀ * t) / (D.H t - D.L t)) := by
    intro t ht
    have hL : 0 ≤ D.L t := D.hL_nonneg t ht
    have hHL_lt : D.L t < D.H t := D.hH_gt_L t ht
    have hH : 0 < D.H t := by linarith
    have hJ : 0 < D.H t - D.L t := by linarith
    have hct : 0 ≤ D.c₀ * t := mul_nonneg D.hc₀.le ht
    have hsqrt_prod : Real.sqrt (D.H t) * Real.sqrt (D.L t) = D.c₀ * t := by
      rw [← Real.sqrt_mul hH.le, D.hHL t ht, Real.sqrt_sq hct]
    have hsq_sum : (D.H t - D.L t) ^ 2 + (2 * (D.c₀ * t)) ^ 2 = (D.H t + D.L t) ^ 2 := by
      have hhl := D.hHL t ht
      nlinarith
    have hsqrt_term :
        Real.sqrt (1 + (2 * (D.c₀ * t) / (D.H t - D.L t)) ^ 2) =
          (D.H t + D.L t) / (D.H t - D.L t) := by
      have heq : 1 + (2 * (D.c₀ * t) / (D.H t - D.L t)) ^ 2 =
          ((D.H t + D.L t) / (D.H t - D.L t)) ^ 2 := by
        field_simp [hJ.ne']
        linarith
      rw [heq, Real.sqrt_sq (by positivity)]
    have hnum_eq : 2 * (D.c₀ * t) + (D.H t + D.L t) =
        (Real.sqrt (D.H t) + Real.sqrt (D.L t)) ^ 2 := by
      have h1' : Real.sqrt (D.H t) ^ 2 = D.H t := Real.sq_sqrt hH.le
      have h2' : Real.sqrt (D.L t) ^ 2 = D.L t := Real.sq_sqrt hL
      nlinarith
    have hden_eq : D.H t - D.L t =
        (Real.sqrt (D.H t) + Real.sqrt (D.L t)) * (Real.sqrt (D.H t) - Real.sqrt (D.L t)) := by
      have h1' : Real.sqrt (D.H t) ^ 2 = D.H t := Real.sq_sqrt hH.le
      have h2' : Real.sqrt (D.L t) ^ 2 = D.L t := Real.sq_sqrt hL
      nlinarith
    have hs_pos : 0 < Real.sqrt (D.H t) + Real.sqrt (D.L t) := by
      have : 0 < Real.sqrt (D.H t) := Real.sqrt_pos.mpr hH
      have : 0 ≤ Real.sqrt (D.L t) := Real.sqrt_nonneg _
      linarith
    have hs_diff_pos : 0 < Real.sqrt (D.H t) - Real.sqrt (D.L t) := by
      have : Real.sqrt (D.L t) < Real.sqrt (D.H t) := Real.sqrt_lt_sqrt hL hHL_lt
      linarith
    unfold halfLogDilatation
    rw [Real.arsinh, hsqrt_term]
    congr 2
    calc
      (Real.sqrt (D.H t) + Real.sqrt (D.L t)) / (Real.sqrt (D.H t) - Real.sqrt (D.L t))
          = (Real.sqrt (D.H t) + Real.sqrt (D.L t)) ^ 2 /
              ((Real.sqrt (D.H t) + Real.sqrt (D.L t)) * (Real.sqrt (D.H t) - Real.sqrt (D.L t))) := by
        field_simp [hs_pos.ne', hs_diff_pos.ne']
      _ = (2 * (D.c₀ * t) + (D.H t + D.L t)) / (D.H t - D.L t) := by
        rw [hnum_eq, hden_eq]
      _ = 2 * (D.c₀ * t) / (D.H t - D.L t) + (D.H t + D.L t) / (D.H t - D.L t) := by
        rw [add_div]
  have h2 : ∀ t : ℝ, 0 ≤ t →
      (1 / 2 : ℝ) * Real.arsinh (2 * D.c₀ * t / D.j₂) - D.A₁ ≤ dist D.X (D.Y' t) ∧
      dist D.X (D.Y' t) ≤ (1 / 2 : ℝ) * Real.arsinh (2 * D.c₀ * t / D.j₁) + D.A₂ := by
    intro t ht
    have hj₂ : 0 < D.j₂ := lt_of_lt_of_le D.hj₁ D.hj₁₂
    have hJlo : D.j₁ ≤ D.H t - D.L t := D.hJ_lo t ht
    have hJhi : D.H t - D.L t ≤ D.j₂ := D.hJ_hi t ht
    have hJpos : 0 < D.H t - D.L t := lt_of_lt_of_le D.hj₁ hJlo
    have hc₀ : 0 < D.c₀ := D.hc₀
    have hnum_nn : 0 ≤ 2 * (D.c₀ * t) := by positivity
    have harg_lo : 2 * D.c₀ * t / D.j₂ ≤ 2 * (D.c₀ * t) / (D.H t - D.L t) := by
      have : 2 * D.c₀ * t = 2 * (D.c₀ * t) := by ring
      rw [this]
      exact div_le_div_of_nonneg_left hnum_nn hJpos hJhi
    have harg_hi : 2 * (D.c₀ * t) / (D.H t - D.L t) ≤ 2 * D.c₀ * t / D.j₁ := by
      have : 2 * D.c₀ * t = 2 * (D.c₀ * t) := by ring
      rw [this]
      exact div_le_div_of_nonneg_left hnum_nn D.hj₁ hJlo
    have hmono_lo := Real.arsinh_strictMono.monotone harg_lo
    have hmono_hi := Real.arsinh_strictMono.monotone harg_hi
    have hdil := h1 t ht
    have hdlo := D.hdist_lo t ht
    have hdhi := D.hdist_hi t ht
    constructor <;> linarith
  have h3 : ∀ t : ℝ, 0 ≤ t →
      t - (1 / 2 : ℝ) * Real.arsinh (2 * D.c₀ * t / D.j₁) - D.A₂ ≤ dist (D.Y t) (D.Y' t) ∧
      dist (D.Y t) (D.Y' t) ≤ t + (1 / 2 : ℝ) * Real.arsinh (2 * D.c₀ * t / D.j₁) + D.A₂ := by
    intro t ht
    have hYt := D.hY_dist t ht
    have h2hi := (h2 t ht).2
    have htri1 : dist (D.Y t) (D.Y' t) ≤ dist (D.Y t) D.X + dist D.X (D.Y' t) :=
      dist_triangle (D.Y t) D.X (D.Y' t)
    have htri2 : dist D.X (D.Y t) ≤ dist D.X (D.Y' t) + dist (D.Y' t) (D.Y t) :=
      dist_triangle D.X (D.Y' t) (D.Y t)
    rw [dist_comm (D.Y t) D.X, hYt] at htri1
    rw [dist_comm (D.Y' t) (D.Y t), hYt] at htri2
    constructor <;> linarith
  have h4 : Tendsto (fun t : ℝ => dist D.X (D.Y' t) / Real.log t) atTop (𝓝 (1 / 2 : ℝ)) := by
    have hj₂ : 0 < D.j₂ := lt_of_lt_of_le D.hj₁ D.hj₁₂
    have hlog_inv : Tendsto (fun t : ℝ => (Real.log t)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
    have hc₀ : 0 < D.c₀ := D.hc₀
    have hj₁ : 0 < D.j₁ := D.hj₁
    have ha₂ : 0 < 2 * D.c₀ / D.j₂ := by positivity
    have ha₁ : 0 < 2 * D.c₀ / D.j₁ := by positivity
    have hlo_lim : Tendsto (fun t : ℝ =>
        (1 / 2 : ℝ) * (Real.arsinh ((2 * D.c₀ / D.j₂) * t) / Real.log t) -
          D.A₁ / Real.log t) atTop (𝓝 (1 / 2 : ℝ)) := by
      have h1' := (tendsto_arsinh_div_log (2 * D.c₀ / D.j₂) ha₂).const_mul (1 / 2 : ℝ)
      have h2' : Tendsto (fun t : ℝ => D.A₁ / Real.log t) atTop (𝓝 (0 : ℝ)) := by
        simpa [div_eq_mul_inv] using hlog_inv.const_mul D.A₁
      simpa using h1'.sub h2'
    have hhi_lim : Tendsto (fun t : ℝ =>
        (1 / 2 : ℝ) * (Real.arsinh ((2 * D.c₀ / D.j₁) * t) / Real.log t) +
          D.A₂ / Real.log t) atTop (𝓝 (1 / 2 : ℝ)) := by
      have h1' := (tendsto_arsinh_div_log (2 * D.c₀ / D.j₁) ha₁).const_mul (1 / 2 : ℝ)
      have h2' : Tendsto (fun t : ℝ => D.A₂ / Real.log t) atTop (𝓝 (0 : ℝ)) := by
        simpa [div_eq_mul_inv] using hlog_inv.const_mul D.A₂
      simpa using h1'.add h2'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      have hlog_pos : 0 < Real.log t := Real.log_pos ht
      have hle := (h2 t (by linarith)).1
      have hdiv := div_le_div_of_nonneg_right hle hlog_pos.le
      have harg : 2 * D.c₀ * t / D.j₂ = (2 * D.c₀ / D.j₂) * t := by ring
      rw [harg] at hdiv
      have heq : ((1 / 2 : ℝ) * Real.arsinh ((2 * D.c₀ / D.j₂) * t) - D.A₁) / Real.log t =
          (1 / 2 : ℝ) * (Real.arsinh ((2 * D.c₀ / D.j₂) * t) / Real.log t) -
            D.A₁ / Real.log t := by ring
      linarith
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      have hlog_pos : 0 < Real.log t := Real.log_pos ht
      have hle := (h2 t (by linarith)).2
      have hdiv := div_le_div_of_nonneg_right hle hlog_pos.le
      have harg : 2 * D.c₀ * t / D.j₁ = (2 * D.c₀ / D.j₁) * t := by ring
      rw [harg] at hdiv
      have heq : ((1 / 2 : ℝ) * Real.arsinh ((2 * D.c₀ / D.j₁) * t) + D.A₂) / Real.log t =
          (1 / 2 : ℝ) * (Real.arsinh ((2 * D.c₀ / D.j₁) * t) / Real.log t) +
            D.A₂ / Real.log t := by ring
      linarith
  have h5 : Tendsto (fun t : ℝ => dist (D.Y t) (D.Y' t) / t) atTop (𝓝 (1 : ℝ)) := by
    have hc₀ : 0 < D.c₀ := D.hc₀
    have hj₁ : 0 < D.j₁ := D.hj₁
    have ha₁ : 0 < 2 * D.c₀ / D.j₁ := by positivity
    have hars_div_t : Tendsto (fun t : ℝ => Real.arsinh ((2 * D.c₀ / D.j₁) * t) / t)
        atTop (𝓝 (0 : ℝ)) := by
      have hprod : Tendsto (fun t : ℝ =>
          (Real.arsinh ((2 * D.c₀ / D.j₁) * t) / Real.log t) * (Real.log t / t))
          atTop (𝓝 (1 * 0 : ℝ)) :=
        (tendsto_arsinh_div_log (2 * D.c₀ / D.j₁) ha₁).mul tendsto_log_div_self
      rw [mul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      have hlog_ne : Real.log t ≠ 0 := (Real.log_pos ht).ne'
      field_simp [hlog_ne]
    have hA2_div_t : Tendsto (fun t : ℝ => D.A₂ / t) atTop (𝓝 (0 : ℝ)) := by
      simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul D.A₂
    have herr : Tendsto (fun t : ℝ =>
        (1 / 2 : ℝ) * (Real.arsinh ((2 * D.c₀ / D.j₁) * t) / t) + D.A₂ / t)
        atTop (𝓝 (0 : ℝ)) := by
      simpa using (hars_div_t.const_mul (1 / 2 : ℝ)).add hA2_div_t
    have hlo_lim : Tendsto (fun t : ℝ =>
        1 - ((1 / 2 : ℝ) * (Real.arsinh ((2 * D.c₀ / D.j₁) * t) / t) + D.A₂ / t))
        atTop (𝓝 (1 : ℝ)) := by
      simpa using herr.const_sub 1
    have hhi_lim : Tendsto (fun t : ℝ =>
        1 + ((1 / 2 : ℝ) * (Real.arsinh ((2 * D.c₀ / D.j₁) * t) / t) + D.A₂ / t))
        atTop (𝓝 (1 : ℝ)) := by
      simpa using herr.const_add 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hle := (h3 t ht.le).1
      have hdiv := div_le_div_of_nonneg_right hle ht.le
      have harg : 2 * D.c₀ * t / D.j₁ = (2 * D.c₀ / D.j₁) * t := by ring
      rw [harg] at hdiv
      have heq : (t - (1 / 2 : ℝ) * Real.arsinh ((2 * D.c₀ / D.j₁) * t) - D.A₂) / t =
          1 - ((1 / 2 : ℝ) * (Real.arsinh ((2 * D.c₀ / D.j₁) * t) / t) + D.A₂ / t) := by
        field_simp [ht.ne']
        ring
      linarith
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hle := (h3 t ht.le).2
      have hdiv := div_le_div_of_nonneg_right hle ht.le
      have harg : 2 * D.c₀ * t / D.j₁ = (2 * D.c₀ / D.j₁) * t := by ring
      rw [harg] at hdiv
      have heq : (t + (1 / 2 : ℝ) * Real.arsinh ((2 * D.c₀ / D.j₁) * t) + D.A₂) / t =
          1 + ((1 / 2 : ℝ) * (Real.arsinh ((2 * D.c₀ / D.j₁) * t) / t) + D.A₂ / t) := by
        field_simp [ht.ne']
        ring
      linarith
  exact ⟨h1, h2, h3, h4, h5⟩
