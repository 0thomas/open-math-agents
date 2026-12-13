import OMAStatements.S_mo_389625

open OMA.S_mo_389625
open MeasureTheory Set Filter Topology

namespace OMA.Mo389625

lemma constant_test {D : Set ℝ} {ρ : ℝ → ℝ} (hρ : IntegrableOn ρ D) (c : ℝ) :
    Test D ρ (fun _ => c) := by
  refine ⟨contDiffOn_const, ?_, ?_, hρ.mul_const c⟩ <;> simp

lemma zero_mass (D : Set ℝ) (ρ : ℝ → ℝ) (hρ : IntegrableOn ρ D)
    (hb : ∃ C : ℝ, ∀ h, Test D ρ h → |pairing D ρ h| ≤ C) : (∫ x in D, ρ x) = 0 := by
  obtain ⟨C, hC⟩ := hb
  by_contra hn
  have h := hC _ (constant_test hρ ((C + 1) / (∫ x in D, ρ x)))
  rw [pairing, integral_mul_const, mul_div_cancel₀ _ hn] at h
  linarith [le_abs_self (C + 1)]

lemma constant_on_line (ρ : ℝ → ℝ) (hρ : Integrable ρ) :
    ∃ h, Test univ ρ h ∧ ¬ Integrable (fun x => h x ^ 2) := by
  refine ⟨fun _ => 1, constant_test hρ.integrableOn _, ?_⟩
  simp [integrable_const_iff, isFiniteMeasure_iff]

def L : Set ℝ := Icc 10 11
def R : Set ℝ := Icc 12 13

noncomputable def ρ (x : ℝ) : ℝ :=
  L.indicator (1 : ℝ → ℝ) x - R.indicator (1 : ℝ → ℝ) x

lemma leftInside : L ⊆ punctured := by
  intro x hx
  change 10 ≤ x ∧ x ≤ 11 at hx
  change (9 < x ∧ x < 14) ∧ x ≠ 23 / 2
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

lemma rightInside : R ⊆ punctured := by
  intro x hx
  change 12 ≤ x ∧ x ≤ 13 at hx
  change (9 < x ∧ x < 14) ∧ x ≠ 23 / 2
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

lemma sub : punctured ⊆ interval := sdiff_subset

lemma size {D : Set ℝ} (hd : D ⊆ interval) : volume D ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp [interval, Real.volume_Ioo]) (measure_mono hd)

lemma test_integral {D : Set ℝ} (hp : punctured ⊆ D) (h : ℝ → ℝ)
    (hi : IntegrableOn h D) :
    IntegrableOn (fun x => ρ x * h x) D ∧
    pairing D ρ h = (∫ x in L, h x) - ∫ x in R, h x := by
  have e : (fun x => ρ x * h x) = fun x => L.indicator h x - R.indicator h x := by
    ext x
    simp [ρ, sub_mul, Set.indicator]
  have hl := hi.indicator (show MeasurableSet L from measurableSet_Icc)
  have hr := hi.indicator (show MeasurableSet R from measurableSet_Icc)
  unfold pairing
  rw [e]
  refine ⟨hl.sub hr, ?_⟩
  rw [integral_sub hl hr, setIntegral_indicator (show MeasurableSet L from measurableSet_Icc),
    setIntegral_indicator (show MeasurableSet R from measurableSet_Icc), inter_eq_self_of_subset_right (leftInside.trans hp),
    inter_eq_self_of_subset_right (rightInside.trans hp)]

/-- An integrable nonnegative spike whose square is not integrable. -/
noncomputable def spike : ℝ → ℝ :=
  (Ioo 0 1).indicator (fun x : ℝ => x ^ (-1 / 2 : ℝ))

lemma spike_pos (x : ℝ) : 0 ≤ spike x := by
  by_cases h : x ∈ Ioo (0 : ℝ) 1
  · rw [spike, Set.indicator_of_mem h]
    exact Real.rpow_nonneg h.1.le _
  · rw [spike, Set.indicator_of_notMem h]

lemma spike_int : Integrable spike := by
  exact ((intervalIntegral.integrableOn_Ioo_rpow_iff (s := (-1 / 2 : ℝ)) zero_lt_one).mpr
    (by norm_num)).integrable_indicator measurableSet_Ioo

lemma spike_sq : ¬ Integrable (fun x => spike x ^ 2) := by
  intro hi
  have he : EqOn (fun x => spike x ^ 2) (fun x : ℝ => x ^ (-1 : ℝ)) (Ioo 0 1) := by
    intro x hx
    change spike x ^ 2 = x ^ (-1 : ℝ)
    rw [spike, Set.indicator_of_mem hx, ← Real.rpow_mul_natCast hx.1.le]
    norm_num
  have h := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp
    (hi.integrableOn.congr_fun he measurableSet_Ioo)
  exact (lt_irrefl _ h)

lemma with_spike (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ¬ Integrable (fun x => (f x + spike x) ^ 2) := by
  intro hi
  refine spike_sq (hi.mono' ((spike_int.aemeasurable.pow_const 2).aestronglyMeasurable) ?_)
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (sq_le_sq₀ (spike_pos x) (add_nonneg (hf x) (spike_pos x))).mpr
    (le_add_of_nonneg_left (hf x))

lemma decomposition (f g : ℝ → ℝ) (hf : Integrable f) (hg : Integrable g)
    (pf : ∀ x, 0 ≤ f x) (pg : ∀ x, 0 ≤ g x) :
    ∃ F G : ℝ → ℝ, Integrable F ∧ Integrable G ∧
      (∀ x, 0 ≤ F x ∧ 0 ≤ G x ∧ F x - G x = f x - g x) ∧
      ¬ Integrable (fun x => F x ^ 2) ∧ ¬ Integrable (fun x => G x ^ 2) := by
  exact ⟨fun x => f x + spike x, fun x => g x + spike x, hf.add spike_int, hg.add spike_int,
    fun x => ⟨add_nonneg (pf x) (spike_pos x), add_nonneg (pg x) (spike_pos x),
      add_sub_add_right_eq_sub _ _ _⟩, with_spike f pf, with_spike g pg⟩

noncomputable def raised (B : Set ℝ) (x : ℝ) : ℝ := 1 + B.indicator (1 : ℝ → ℝ) x

lemma raised_pos (B : Set ℝ) (x : ℝ) : 0 < raised B x := by
  by_cases h : x ∈ B <;> simp [raised, Set.indicator, h]

lemma raised_int {D B : Set ℝ} (hd : D ⊆ interval) (hB : MeasurableSet B) :
    IntegrableOn (raised B) D ∧ IntegrableOn (fun x => raised B x ^ 2) D := by
  have hi : IntegrableOn (fun _ => (1 : ℝ)) D := integrableOn_const (size hd)
  refine ⟨hi.add (hi.indicator hB), ?_⟩
  have he : (fun x => raised B x ^ 2) = fun x => 1 + B.indicator (fun _ => (3 : ℝ)) x := by
    ext x
    by_cases h : x ∈ B <;> norm_num [raised, Set.indicator, h]
  rw [he]
  exact hi.add ((integrableOn_const (size hd)).indicator hB)

lemma density {D : Set ℝ} (hp : punctured ⊆ D) (hd : D ⊆ interval) : Data D ρ := by
  obtain ⟨hi,hv⟩ := test_integral hp (fun _ => 1) (integrableOn_const (size hd))
  simp only [mul_one] at hi
  have hz : (∫ x in D, ρ x) = 0 := by
    norm_num [pairing, L, R, setIntegral_const, Real.volume_real_Icc] at hv
    exact hv
  obtain ⟨hl,hl₂⟩ := raised_int hd (show MeasurableSet L from measurableSet_Icc)
  obtain ⟨hr,hr₂⟩ := raised_int hd (show MeasurableSet R from measurableSet_Icc)
  have he (x : ℝ) : ρ x = raised L x - raised R x := by simp [ρ, raised]
  refine ⟨hi,hz,raised L,raised R,fun x _ => ⟨raised_pos _ _, raised_pos _ _, he x⟩,
    hl,hr,hl₂,hr₂,?_⟩
  rw [← sub_eq_zero, ← integral_sub hl hr]
  simpa only [← he] using hz

lemma wave_cont (ξ : ℝ) : Continuous (wave ξ) := by
  unfold wave
  fun_prop

lemma transform_eq {D : Set ℝ} (hp : punctured ⊆ D) (hd : D ⊆ interval) (ξ : ℝ) :
    transform D ρ ξ = (∫ x in L, wave ξ x) - ∫ x in R, wave ξ x := by
  have hi : IntegrableOn (wave ξ) D :=
    ((wave_cont ξ).continuousOn.integrableOn_compact
      (isCompact_Icc (a := (9 : ℝ)) (b := 14))).mono_set (hd.trans Ioo_subset_Icc_self)
  have e : (fun x => ρ x • wave ξ x) =
      fun x => L.indicator (wave ξ) x - R.indicator (wave ξ) x := by
    ext x
    simp [ρ, sub_smul, Set.indicator]
  have ml : MeasurableSet L := measurableSet_Icc
  have mr : MeasurableSet R := measurableSet_Icc
  rw [transform, e, integral_sub (hi.indicator ml) (hi.indicator mr),
    setIntegral_indicator ml, setIntegral_indicator mr,
    inter_eq_self_of_subset_right (leftInside.trans hp),
    inter_eq_self_of_subset_right (rightInside.trans hp)]

lemma transform_cont {D : Set ℝ} (hp : punctured ⊆ D) (hd : D ⊆ interval) :
    Continuous (transform D ρ) := by
  have hc : Continuous (Function.uncurry wave) := by
    unfold Function.uncurry wave
    fun_prop
  rw [funext (transform_eq hp hd)]
  exact (continuous_parametric_integral_of_continuous hc (show IsCompact L from isCompact_Icc)).sub
    (continuous_parametric_integral_of_continuous hc (show IsCompact R from isCompact_Icc))

lemma wave_norm (ξ x : ℝ) : ‖wave ξ x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma wave_shift (ξ x : ℝ) : ‖wave ξ x - 1‖ ≤ 2 * (|ξ| * |x|) := by
  by_cases h : |ξ| * |x| ≤ 1
  · have hnorm : ‖((-ξ * x : ℝ) : ℂ) * Complex.I‖ = |ξ| * |x| := by
      simp
    unfold wave
    rw [← hnorm]
    exact Complex.norm_exp_sub_one_le (hnorm.trans_le h)
  · have he := norm_sub_le (wave ξ x) 1
    rw [wave_norm, norm_one] at he
    linarith

lemma box_estimate {S : Set ℝ} (hc : IsCompact S) (hs : volume.real S = 1)
    (hb : ∀ x ∈ S, |x| ≤ 13) (ξ : ℝ) :
    ‖∫ x in S, wave ξ x‖ ≤ 1 ∧ ‖(∫ x in S, wave ξ x) - 1‖ ≤ 26 * |ξ| := by
  have hm := hc.measure_lt_top (μ := volume)
  constructor
  · simpa [hs] using norm_setIntegral_le_of_norm_le_const (f := wave ξ) hm
      (fun x _ => (wave_norm ξ x).le)
  have hh : ∀ x ∈ S, ‖wave ξ x - 1‖ ≤ 26 * |ξ| := by
    intro x hx
    refine (wave_shift ξ x).trans ?_
    linarith [mul_le_mul_of_nonneg_left (hb x hx) (abs_nonneg ξ)]
  have hh' := norm_setIntegral_le_of_norm_le_const (f := fun x => wave ξ x - 1) hm hh
  rw [integral_sub ((wave_cont ξ).continuousOn.integrableOn_compact hc)
    (integrableOn_const hm.ne), setIntegral_const, hs, one_smul, mul_one] at hh'
  exact hh'

lemma transform_bounds {D : Set ℝ} (hp : punctured ⊆ D) (hd : D ⊆ interval) (ξ : ℝ) :
    ‖transform D ρ ξ‖ ≤ 2 ∧ ‖transform D ρ ξ‖ ≤ 52 * |ξ| := by
  have hl := box_estimate (S := L) isCompact_Icc (by norm_num [L, Real.volume_real_Icc])
    (by intro x hx; rw [abs_le]; change 10 ≤ x ∧ x ≤ 11 at hx; constructor <;> linarith) ξ
  have hr := box_estimate (S := R) isCompact_Icc (by norm_num [R, Real.volume_real_Icc])
    (by intro x hx; rw [abs_le]; change 12 ≤ x ∧ x ≤ 13 at hx; constructor <;> linarith) ξ
  rw [transform_eq hp hd]
  constructor
  · refine (norm_sub_le _ _).trans ?_
    linarith [hl.1, hr.1]
  · rw [← sub_sub_sub_cancel_right (∫ x in L, wave ξ x) (∫ x in R, wave ξ x) 1]
    refine (norm_sub_le _ _).trans ?_
    linarith [hl.2, hr.2]

lemma integrable_weight {D : Set ℝ} (hp : punctured ⊆ D) (hd : D ⊆ interval) :
    Integrable (weight D ρ) := by
  refine (integrable_inv_one_add_sq.const_mul (2708 : ℝ)).mono' ?_ ?_
  · have hm := (transform_cont hp hd).measurable
    exact ((hm.norm.pow_const 2).div (measurable_id.pow_const 2)).aestronglyMeasurable
  refine ae_of_all _ fun ξ => ?_
  rw [weight, Real.norm_eq_abs, abs_of_nonneg (by positivity), ← div_eq_mul_inv]
  obtain ⟨h₁,h₂⟩ := transform_bounds hp hd ξ
  by_cases hξ : ξ = 0
  · subst ξ
    norm_num
  have hA : ‖transform D ρ ξ‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (transform D ρ ξ)]
  have hB : ‖transform D ρ ξ‖ ^ 2 ≤ 2704 * ξ ^ 2 := by
    have he := (sq_le_sq₀ (norm_nonneg _) (show 0 ≤ 52 * |ξ| by positivity)).mpr h₂
    rw [mul_pow, sq_abs] at he
    linarith
  rw [div_le_div_iff₀ (sq_pos_of_ne_zero hξ) (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hA (sq_nonneg ξ)]

lemma restricted :
    (∫ ξ in interval, weight interval ρ ξ) ≤ 20 / 81 := by
  have hbound (ξ : ℝ) (hξ : ξ ∈ interval) : weight interval ρ ξ ≤ 4 / 81 := by
    have hp : 9 < ξ := hξ.1
    rw [weight, div_le_div_iff₀ (by positivity) (by positivity)]
    have h₁ := (transform_bounds sub (Subset.refl _) ξ).1
    nlinarith [norm_nonneg (transform interval ρ ξ)]
  have he := setIntegral_mono_on (integrable_weight sub (Subset.refl _)).integrableOn
    (integrableOn_const (size (Subset.refl _))) (show MeasurableSet interval from measurableSet_Ioo)
    hbound
  norm_num [interval, setIntegral_const, Real.volume_real_Ioo] at he ⊢
  exact he

lemma affine :
    ∃ h, Test interval ρ h ∧ IntegrableOn (fun x => h x ^ 2) interval ∧
      (∫ ξ in interval, weight interval ρ ξ) < pairing interval ρ h ^ 2 := by
  let h := fun x : ℝ => x / 3
  have hc : Continuous h := continuous_id.div_const _
  have hi : IntegrableOn h interval :=
    (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hs : IntegrableOn (fun x => h x ^ 2) interval :=
    ((hc.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  obtain ⟨hp,hv⟩ := test_integral sub h hi
  have hd : deriv h = fun _ => 1 / 3 := funext fun x =>
    ((hasDerivAt_id x).div_const 3).deriv
  refine ⟨h, ⟨contDiffOn_id.div_const _, ?_, ?_, hp⟩, hs, ?_⟩
  · rw [hd]
    exact integrableOn_const (size (Subset.refl _))
  · rw [hd]
    norm_num [interval, setIntegral_const, Real.volume_real_Ioo]
  have eval (a b : ℝ) (hab : a ≤ b) :
      (∫ x in Icc a b, h x) = (b ^ 2 - a ^ 2) / 2 / 3 := by
    unfold h
    rw [integral_div, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab, integral_id]
  rw [hv, L, R, eval _ _ (by norm_num), eval _ _ (by norm_num)]
  exact lt_of_le_of_lt restricted (by norm_num)

lemma disconnected (C : ℝ) :
    ∃ h, Test punctured ρ h ∧ IntegrableOn (fun x => h x ^ 2) punctured ∧
      C < |pairing punctured ρ h| := by
  let c := C + 1
  let h : ℝ → ℝ := (Iio (23 / 2)).indicator (fun _ => c)
  have hc (x : ℝ) (hx : x ∈ punctured) :
      ∃ k : ℝ, h =ᶠ[𝓝 x] (fun _ => k) := by
    rcases lt_or_gt_of_ne (show x ≠ 23 / 2 from hx.2) with hl | hr
    · refine ⟨c, ?_⟩
      filter_upwards [Iio_mem_nhds hl] with y hy
      exact Set.indicator_of_mem hy _
    · refine ⟨0, ?_⟩
      filter_upwards [Ioi_mem_nhds hr] with y hy
      exact Set.indicator_of_notMem (show y ∉ Iio (23 / 2) from not_lt_of_ge (mem_Ioi.mp hy).le) _
  have hs : ContDiffOn ℝ 1 h punctured := by
    intro x hx
    obtain ⟨_,he⟩ := hc x hx
    exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt
  have hd : EqOn (fun _ => (0 : ℝ)) (fun x => deriv h x ^ 2) punctured := by
    intro x hx
    obtain ⟨k,he⟩ := hc x hx
    simp [he.deriv_eq]
  have hm : MeasurableSet punctured :=
    measurableSet_Ioo.diff (measurableSet_singleton _)
  have hi : IntegrableOn h punctured :=
    (integrableOn_const (size sub)).indicator measurableSet_Iio
  have hi₂ : IntegrableOn (fun x => h x ^ 2) punctured := by
    have he : (fun x => h x ^ 2) = (Iio (23 / 2)).indicator (fun _ => c ^ 2) := by
      ext x
      by_cases hx : x < 23 / 2 <;> simp [h, indicator, hx]
    rw [he]
    exact (integrableOn_const (size sub)).indicator measurableSet_Iio
  obtain ⟨hp,hv⟩ := test_integral (Subset.refl _) h hi
  refine ⟨h, ⟨hs,(integrableOn_const (size sub)).congr_fun hd hm,?_,hp⟩,hi₂,?_⟩
  · rw [← setIntegral_congr_fun hm hd]
    simp
  have hl : EqOn h (fun _ => c) L := by
    intro x hx
    change 10 ≤ x ∧ x ≤ 11 at hx
    exact Set.indicator_of_mem (show x ∈ Iio (23 / 2) from by rw [mem_Iio]; linarith) _
  have hr : EqOn h (fun _ => 0) R := by
    intro x hx
    change 12 ≤ x ∧ x ≤ 13 at hx
    exact Set.indicator_of_notMem (show x ∉ Iio (23 / 2) from by rw [mem_Iio]; linarith) _
  rw [hv, setIntegral_congr_fun (show MeasurableSet L from measurableSet_Icc) hl,
    setIntegral_congr_fun (show MeasurableSet R from measurableSet_Icc) hr]
  norm_num [L, setIntegral_const, Real.volume_real_Icc]
  exact lt_of_lt_of_le (lt_add_one C) (le_abs_self _)

end OMA.Mo389625

open OMA.Mo389625

theorem OMA.solution : type_of% @OMA.S_mo_389625.main := by
  exact ⟨zero_mass, constant_on_line, decomposition, ρ, density OMA.Mo389625.sub (Subset.refl _),
    density (Subset.refl _) OMA.Mo389625.sub, funext (fun ξ =>
      (transform_eq OMA.Mo389625.sub (Subset.refl _) ξ).trans
        (transform_eq (Subset.refl _) OMA.Mo389625.sub ξ).symm),
    integrable_weight OMA.Mo389625.sub (Subset.refl _),
    integrable_weight (Subset.refl _) OMA.Mo389625.sub, affine, disconnected⟩
