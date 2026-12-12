import OMAReductions.R_Erdos352_erdos_352_R1_H1_R2

/-!
# Integration over shifted lines

For fixed abscissas, first translate the intercept to the first ordinate.
The second ordinate then differs from the first by the slope times the gap.
-/

open MeasureTheory Set
open scoped ENNReal

private lemma integrate_slope {d : ℝ} (hd : 0 < d) (y : ℝ)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ m : ℝ, ENNReal.ofReal d * g (y + m * d)) = ∫⁻ w, g w := by
  have hmap := Real.smul_map_volume_mul_right hd.ne'
  rw [abs_of_pos hd] at hmap
  have h := congrArg (fun μ : Measure ℝ => ∫⁻ t, g (y + t) ∂μ) hmap
  rw [lintegral_smul_measure, smul_eq_mul,
    lintegral_map (show Measurable (fun t : ℝ => g (y + t)) by fun_prop) (measurable_mul_const d),
    lintegral_add_left_eq_self g y] at h
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact h

private lemma integrate_line {x z : ℝ} (c : ℝ) (f g : ℝ → ℝ≥0∞)
    (hf : Measurable f) (hg : Measurable g)
    (ordered : ∀ y w : ℝ, f y * g w ≠ 0 → x < z) :
    (∫⁻ l : ℝ × ℝ, ENNReal.ofReal (z - x) *
      (f (l.2 + l.1 * x - c) * g (l.2 + l.1 * z - c))) =
      (∫⁻ y, f y) * ∫⁻ w, g w := by
  by_cases hx : x < z
  · rw [Measure.volume_eq_prod, lintegral_prod _ (by fun_prop)]
    calc
      _ = ∫⁻ m : ℝ, ∫⁻ y : ℝ, f y * (ENNReal.ofReal (z - x) * g (y + m * (z - x))) := by
        refine lintegral_congr fun m => ?_
        refine Eq.trans ?_ (lintegral_add_right_eq_self
          (fun y => f y * (ENNReal.ofReal (z - x) * g (y + m * (z - x)))) (m * x - c))
        refine lintegral_congr fun b => ?_
        dsimp only
        rw [show b + (m * x - c) + m * (z - x) = b + m * z - c by ring,
          ← add_sub_assoc, mul_left_comm]
      _ = ∫⁻ y : ℝ, ∫⁻ m : ℝ, f y * (ENNReal.ofReal (z - x) * g (y + m * (z - x))) :=
        lintegral_lintegral_swap (by fun_prop)
      _ = _ := by
        rw [← lintegral_lintegral_mul hf.aemeasurable hg.aemeasurable]
        refine lintegral_congr fun y => ?_
        rw [lintegral_const_mul _ (by fun_prop), integrate_slope (sub_pos.mpr hx) y g hg,
          lintegral_const_mul _ hg]
  · have hzero (y w : ℝ) : f y * g w = 0 := by
      by_contra h
      exact hx (ordered y w h)
    rw [← lintegral_lintegral_mul hf.aemeasurable hg.aemeasurable]
    simp [hzero]

theorem OMA.solution : OMA.R_Erdos352_erdos_352_R1_H1_R2.H1 := by
  intro S T hS hT ordered pt
  let f := S.indicator (1 : ℝ × ℝ → ℝ≥0∞)
  let g := T.indicator (1 : ℝ × ℝ → ℝ≥0∞)
  have hf : Measurable f := measurable_one.indicator hS
  have hg : Measurable g := measurable_one.indicator hT
  let F := fun (l u : ℝ × ℝ) =>
    ENNReal.ofReal (u.2 - u.1) * (f (pt l u u.1) * g (pt l u u.2))
  have hF : Measurable (Function.uncurry F) := by
    unfold Function.uncurry F pt
    fun_prop
  symm
  calc
    _ = ∫⁻ l : ℝ × ℝ, ∫⁻ u : ℝ × ℝ, F l u := by
      refine lintegral_congr fun l => ?_
      have hm : MeasurableSet {u : ℝ × ℝ | pt l u u.1 ∈ S ∧ pt l u u.2 ∈ T} :=
        (hS.preimage (show Measurable (fun u : ℝ × ℝ => pt l u u.1) by unfold pt; fun_prop)).inter
          (hT.preimage (show Measurable (fun u : ℝ × ℝ => pt l u u.2) by unfold pt; fun_prop))
      rw [← lintegral_indicator hm]
      refine lintegral_congr fun u => ?_
      by_cases hs : pt l u u.1 ∈ S <;> by_cases ht : pt l u u.2 ∈ T <;>
        simp [F, f, g, Set.indicator, hs, ht]
    _ = ∫⁻ u : ℝ × ℝ, ∫⁻ l : ℝ × ℝ, F l u := lintegral_lintegral_swap hF.aemeasurable
    _ = ∫⁻ u : ℝ × ℝ, (∫⁻ y : ℝ, f (u.1, y)) * ∫⁻ w : ℝ, g (u.2, w) := by
      refine lintegral_congr fun u => ?_
      refine integrate_line (x := u.1) (z := u.2) (2 / (u.2 - u.1))
        (fun y => f (u.1, y)) (fun w => g (u.2, w)) (by fun_prop) (by fun_prop) ?_
      intro y w hn
      by_cases hs : (u.1, y) ∈ S
      · by_cases ht : (u.2, w) ∈ T
        · exact ordered _ hs _ ht
        · simp [g, ht] at hn
      · simp [f, hs] at hn
    _ = volume S * volume T := by
      rw [Measure.volume_eq_prod ℝ ℝ,
        lintegral_prod_mul hf.lintegral_prod_right'.aemeasurable
          hg.lintegral_prod_right'.aemeasurable,
        ← lintegral_prod f hf.aemeasurable, ← lintegral_prod g hg.aemeasurable]
      exact congrArg₂ (· * ·) (lintegral_indicator_one hS) (lintegral_indicator_one hT)
