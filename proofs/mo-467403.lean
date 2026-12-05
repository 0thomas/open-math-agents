import OMAStatements.S_mo_467403
import Mathlib

open Set

namespace OMA.S_mo_467403

theorem eval_nil (t : ℝ) : eval [] t = 0 := by simp [eval]

theorem eval_cons (p : ℝ × ℝ) (L : ExpSum) (t : ℝ) :
    eval (p :: L) t = p.1 * Real.exp (p.2 * t) + eval L t := by simp [eval]

theorem eval_append (L R : ExpSum) (t : ℝ) : eval (L ++ R) t = eval L t + eval R t := by
  simp [eval]

theorem eval_map_mul (p : ℝ × ℝ) (R : ExpSum) (t : ℝ) :
    eval (R.map fun q => (p.1 * q.1, p.2 + q.2)) t = p.1 * Real.exp (p.2 * t) * eval R t := by
  induction R with
  | nil => simp [eval]
  | cons q R ih =>
    rw [List.map_cons, eval_cons, eval_cons, ih]
    simp only
    rw [add_mul, Real.exp_add]
    ring

theorem eval_mul (L R : ExpSum) (t : ℝ) : eval (mul L R) t = eval L t * eval R t := by
  induction L with
  | nil => simp [mul, eval]
  | cons p L ih =>
    have h : mul (p :: L) R = (R.map fun q => (p.1 * q.1, p.2 + q.2)) ++ mul L R := by
      simp [mul, List.flatMap_cons]
    rw [h, eval_append, eval_map_mul, ih, eval_cons]
    ring

theorem eval_scale (c : ℝ) (L : ExpSum) (t : ℝ) : eval (scale c L) t = c * eval L t := by
  induction L with
  | nil => simp [scale, eval]
  | cons p L ih =>
    have h : scale c (p :: L) = (c * p.1, p.2) :: scale c L := by simp [scale]
    rw [h, eval_cons, eval_cons, ih]
    ring

theorem eval_powers (L : ExpSum) (k : ℕ) (t : ℝ) : eval (powers L k) t = eval L t ^ k := by
  induction k with
  | zero => simp [powers, eval]
  | succ k ih => rw [powers, eval_mul, ih, pow_succ]

theorem continuous_eval (L : ExpSum) : Continuous (eval L) := by
  induction L with
  | nil =>
    have h : eval [] = fun _ => (0 : ℝ) := funext eval_nil
    rw [h]
    exact continuous_const
  | cons p L ih =>
    have h : eval (p :: L) = fun t => p.1 * Real.exp (p.2 * t) + eval L t :=
      funext (eval_cons p L)
    rw [h]
    exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).add ih

theorem integral_eval (a b : ℝ) (L : ExpSum) :
    (L.map (integralTerm a b)).sum = ∫ t in a..b, eval L t := by
  induction L with
  | nil => simp [eval_nil]
  | cons p L ih =>
    have hc : Continuous fun t : ℝ => p.1 * Real.exp (p.2 * t) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    simp only [List.map_cons, List.sum_cons, eval_cons]
    rw [ih, intervalIntegral.integral_add (hc.intervalIntegrable a b)
      ((continuous_eval L).intervalIntegrable a b)]
    congr 1
    rw [intervalIntegral.integral_const_mul]
    unfold integralTerm
    congr 1
    split_ifs with h0
    · simp [h0]
    · rw [intervalIntegral.integral_comp_mul_left (f := Real.exp) h0, integral_exp, smul_eq_mul]
      field_simp

theorem main_proof (A B : ExpSum) (a b : ℝ) (hab : a ≤ b) (hB : ∀ t ∈ Icc a b, eval B t ≠ 0) :
    ∃ M > 0, HasSum (terms A B M a b) (∫ t in a..b, eval A t / eval B t) := by
  have hcA := continuous_eval A
  have hcB := continuous_eval B
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (f := fun t => eval B t ^ 2) (hcB.pow 2).continuousOn
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (f := fun t => eval A t * eval B t) (hcA.mul hcB).continuousOn
  obtain ⟨t0, ht0, hmin⟩ := (isCompact_Icc (a := a) (b := b)).exists_isMinOn
    (nonempty_Icc.mpr hab) (f := fun t => eval B t ^ 2) (hcB.pow 2).continuousOn
  rw [isMinOn_iff] at hmin
  have hδ0 : 0 < eval B t0 ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (hB t0 ht0)))
  have hK0 : 0 ≤ K := le_trans (norm_nonneg _) (hK t0 ht0)
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = |C| + 1 := ⟨_, rfl⟩
  have hM : 0 < M := by rw [hMdef]; positivity
  have hMi : 0 < M⁻¹ := inv_pos.mpr hM
  have hg2M : ∀ t ∈ Icc a b, eval B t ^ 2 ≤ M := by
    intro t ht
    have h1 := hC t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h1
    have h2 := le_abs_self C
    rw [hMdef]
    linarith
  have hr0 : ∀ t ∈ Icc a b, 0 ≤ 1 - M⁻¹ * eval B t ^ 2 := by
    intro t ht
    have h1 := mul_le_mul_of_nonneg_left (hg2M t ht) hMi.le
    rw [inv_mul_cancel₀ hM.ne'] at h1
    linarith
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = 1 - M⁻¹ * eval B t0 ^ 2 := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρdef]; exact hr0 t0 ht0
  have hρ1 : ρ < 1 := by
    rw [hρdef]
    have := mul_pos hMi hδ0
    linarith
  have hrρ : ∀ t ∈ Icc a b, 1 - M⁻¹ * eval B t ^ 2 ≤ ρ := by
    intro t ht
    have h1 := mul_le_mul_of_nonneg_left (hmin t ht) hMi.le
    rw [hρdef]
    linarith
  have hsub : ∀ t, t ∈ Set.uIoc a b → t ∈ Icc a b := by
    intro t ht
    rw [uIoc_of_le hab] at ht
    exact Ioc_subset_Icc_self ht
  refine ⟨M, hM, ?_⟩
  have hterms : terms A B M a b = fun k => ∫ t in a..b,
      (M⁻¹ * (eval A t * eval B t)) * (1 - M⁻¹ * eval B t ^ 2) ^ k := by
    funext k
    unfold terms
    rw [integral_eval]
    congr 1
    funext t
    rw [eval_mul, eval_scale, eval_mul, eval_powers, eval_cons, eval_scale, eval_mul]
    simp only [zero_mul, Real.exp_zero]
    ring
  rw [hterms]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun k _ => M⁻¹ * K * ρ ^ k) ?_ ?_ ?_ ?_ ?_
  · intro k
    exact ((continuous_const.mul (hcA.mul hcB)).mul
      ((continuous_const.sub (continuous_const.mul (hcB.pow 2))).pow k)).aestronglyMeasurable
  · intro k
    refine Filter.Eventually.of_forall (fun t ht => ?_)
    have ht' := hsub t ht
    rw [norm_mul, norm_pow, norm_mul, Real.norm_eq_abs M⁻¹, abs_of_pos hMi]
    have hr : ‖1 - M⁻¹ * eval B t ^ 2‖ ≤ ρ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (hr0 t ht')]
      exact hrρ t ht'
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hK t ht') hMi.le)
      (pow_le_pow_left₀ (norm_nonneg _) hr k) (by positivity) (by positivity)
  · exact Filter.Eventually.of_forall
      (fun t _ => (summable_geometric_of_lt_one hρ0 hρ1).mul_left _)
  · exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall (fun t ht => ?_)
    have ht' := hsub t ht
    have hg := hB t ht'
    have h1 : HasSum (fun k => (1 - M⁻¹ * eval B t ^ 2) ^ k)
        (1 - (1 - M⁻¹ * eval B t ^ 2))⁻¹ :=
      hasSum_geometric_of_lt_one (hr0 t ht') (lt_of_le_of_lt (hrρ t ht') hρ1)
    have h2 := h1.mul_left (M⁻¹ * (eval A t * eval B t))
    have hM' := hM.ne'
    have h5 : eval A t / eval B t =
        M⁻¹ * (eval A t * eval B t) * (1 - (1 - M⁻¹ * eval B t ^ 2))⁻¹ := by
      have h3 : 1 - (1 - M⁻¹ * eval B t ^ 2) = M⁻¹ * eval B t ^ 2 := by ring
      rw [h3, mul_inv, inv_inv, div_eq_mul_inv]
      have h4 : (eval B t ^ 2)⁻¹ = (eval B t)⁻¹ * (eval B t)⁻¹ := by rw [pow_two, mul_inv]
      rw [h4]
      calc eval A t * (eval B t)⁻¹
          = (M⁻¹ * M) * (eval B t * (eval B t)⁻¹) * (eval A t * (eval B t)⁻¹) := by
            rw [inv_mul_cancel₀ hM', mul_inv_cancel₀ hg, one_mul, one_mul]
        _ = M⁻¹ * (eval A t * eval B t) * (M * ((eval B t)⁻¹ * (eval B t)⁻¹)) := by ring
    rw [← h5] at h2
    exact h2

end OMA.S_mo_467403

theorem OMA.solution : type_of% @OMA.S_mo_467403.main := by
  intro A B a b hab hB
  exact OMA.S_mo_467403.main_proof A B a b hab hB
