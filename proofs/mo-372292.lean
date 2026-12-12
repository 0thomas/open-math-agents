import OMAStatements.S_mo_372292

/-!
The endpoint sign observation in the MathOverflow answer for a quadratic
field extends to all the flows here. The Cauchy kernel gives a pathwise
flux identity, so the passage to expectation needs only the endpoints.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
open OMA.S_mo_372292

namespace GradientFlowRice

variable {Ω : Type*} {T : ℝ} {f : ℝ → ℝ} {u : Ω → ℝ → ℝ}

private theorem zero_segment (ha : AntitoneOn f (Icc 0 T)) {a b : ℝ}
    (ha₀ : a ∈ zeros T f) (hb₀ : b ∈ zeros T f) : Icc a b ⊆ zeros T f := by
  intro t ht
  have ht' : t ∈ Icc 0 T := ⟨ha₀.1.1.trans ht.1, ht.2.trans hb₀.1.2⟩
  exact ⟨ht', le_antisymm ((ha ha₀.1 ht' ht.1).trans_eq ha₀.2)
    (hb₀.2.ge.trans (ha ht' hb₀.1 ht.2))⟩

private theorem finite_simple (ha : AntitoneOn f (Icc 0 T))
    (h : ¬ (zeros T f).Infinite) : (zeros T f).Subsingleton := by
  intro a ha₀ b hb₀
  rcases lt_trichotomy a b with hab | hab | hab
  · exact (h ((Icc_infinite hab).mono (zero_segment ha ha₀ hb₀))).elim
  · exact hab
  · exact (h ((Icc_infinite hab).mono (zero_segment ha hb₀ ha₀))).elim

private theorem plateau_meas [MeasurableSpace Ω]
    (ha : ∀ ω, AntitoneOn (u ω) (Icc 0 T))
    (hm : ∀ t ∈ Icc 0 T, Measurable (fun ω => u ω t)) :
    MeasurableSet (plateau T u) := by
  let Z := fun p : ℚ => {ω | (p : ℝ) ∈ zeros T (u ω)}
  have hmZ : ∀ p, MeasurableSet (Z p) := by
    intro p
    by_cases h : (p : ℝ) ∈ Icc 0 T
    · simpa only [Z, zeros, mem_ofPred_eq, h, true_and] using measurableSet_eq_fun (hm p h) (measurable_const (a := (0 : ℝ)))
    · simp only [Z, zeros, mem_ofPred_eq, h, false_and, ofPred_false, MeasurableSet.empty]
  have he : plateau T u = ⋃ p : ℚ, ⋃ q : ℚ, ⋃ (_ : (p : ℝ) < q), Z p ∩ Z q := by
    ext ω
    simp only [mem_iUnion, mem_inter_iff]
    constructor
    · intro hi
      change (zeros T (u ω)).Infinite at hi
      have ex : ∃ a ∈ zeros T (u ω), ∃ b ∈ zeros T (u ω), a < b := by
        by_contra! h
        have hsub : (zeros T (u ω)).Subsingleton :=
          fun a ha' b hb' => le_antisymm (h b hb' a ha') (h a ha' b hb')
        exact hi hsub.finite
      obtain ⟨a, h₁, b, h₂, hab⟩ := ex
      obtain ⟨p, hp, hp'⟩ := exists_rat_btwn hab
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hp'
      have hs := zero_segment (ha ω) h₁ h₂
      exact ⟨p, q, hq, hs ⟨hp.le, hp'.le⟩, hs ⟨(hp.trans hq).le, hq'.le⟩⟩
    · rintro ⟨p, q, hpq, hp, hq⟩
      exact (Icc_infinite hpq).mono (zero_segment (ha ω) hp hq)
  rw [he]
  exact MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun q =>
    MeasurableSet.iUnion fun _ => (hmZ p).inter (hmZ q)

private theorem count_path {ω : Ω} (hT : 0 ≤ T) (hc : ContinuousOn (u ω) (Icc 0 T))
    (ha : AntitoneOn (u ω) (Icc 0 T)) :
    (zeros T (u ω)).encard.toENNReal =
      (hit T u).indicator (fun _ => (1 : ℝ≥0∞)) ω +
      (plateau T u).indicator (fun _ => (⊤ : ℝ≥0∞)) ω := by
  by_cases hb : ω ∈ plateau T u
  · rw [encard_eq_top hb, indicator_of_mem hb]
    simp
  rw [indicator_of_notMem hb, add_zero]
  by_cases hh : ω ∈ hit T u
  · obtain ⟨x, hx, hx'⟩ := intermediate_value_Icc' hT hc (show (0 : ℝ) ∈ _ from ⟨hh.2, hh.1⟩)
    have h₀ : x ∈ zeros T (u ω) := ⟨hx, hx'⟩
    have he : zeros T (u ω) = {x} := by
      exact Subset.antisymm (fun _ hy => finite_simple ha hb hy h₀) (singleton_subset_iff.mpr h₀)
    rw [indicator_of_mem hh, he]
    simp
  · have he : zeros T (u ω) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun t ht => hh ?_
      exact ⟨ht.2.ge.trans (ha (left_mem_Icc.mpr hT) ht.1 ht.1.1),
        (ha ht.1 (right_mem_Icc.mpr hT) ht.1.2).trans_eq ht.2⟩
    rw [indicator_of_notMem hh, he]
    simp

private noncomputable def step (n : ℕ) (x : ℝ) :=
  Real.arctan (n * x) / Real.pi + 1 / 2 + if x = 0 then 1 / 2 else 0

private theorem step_limit (x : ℝ) :
    Tendsto (fun n => step n x) atTop (𝓝 (if 0 ≤ x then (1 : ℝ) else 0)) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h := (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
      (hn.atTop_mul_const_of_neg hx)
    have he : -(Real.pi / 2) / Real.pi + 1 / 2 = 0 := by
      field_simp [Real.pi_ne_zero]
      ring
    simpa only [step, Function.comp_def, ite_eq_right hx.ne, ite_eq_right (not_le.mpr hx), add_zero, he] using
      ((h.div_const Real.pi).add_const (1 / 2 : ℝ))
  · norm_num [step]
  · have h := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (hn.atTop_mul_const hx)
    have he : Real.pi / 2 / Real.pi + 1 / 2 = 1 := by
      field_simp [Real.pi_ne_zero]
      ring
    simpa only [step, Function.comp_def, ite_eq_right hx.ne', ite_eq_left hx.le, add_zero, he] using
      ((h.div_const Real.pi).add_const (1 / 2 : ℝ))

private theorem step_bounds (n : ℕ) (x : ℝ) : step n x ∈ Icc (0 : ℝ) 2 := by
  have hl : -(1 / 2 : ℝ) < Real.arctan (n * x) / Real.pi :=
    (lt_div_iff₀ Real.pi_pos).mpr (by linarith [Real.neg_pi_div_two_lt_arctan (n * x)])
  have hu : Real.arctan (n * x) / Real.pi < (1 / 2 : ℝ) :=
    (div_lt_iff₀ Real.pi_pos).mpr (by linarith [Real.arctan_lt_pi_div_two (n * x)])
  unfold step
  split <;> constructor <;> linarith

private theorem step_meas [MeasurableSpace Ω] {Y : Ω → ℝ} (h : Measurable Y) (n : ℕ) :
    Measurable (fun ω => step n (Y ω)) := by
  unfold step
  exact (((Real.continuous_arctan.measurable.comp
    (measurable_const.mul h)).div_const _).add measurable_const).add
      (Measurable.ite (measurableSet_eq_fun h measurable_const) measurable_const measurable_const)

private theorem flux (hT : 0 ≤ T) {s : ℝ → ℝ}
    (hc : ContinuousOn s (Icc 0 T))
    (hf : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (-(s t) ^ 2) (Icc 0 T) t) (n : ℕ) :
    rice T f s n = step n (f 0) + step n (-f T) - 1 := by
  let F := fun t => -(Real.arctan (n * f t) / Real.pi)
  let K := fun t => ((n : ℝ) / Real.pi) * s t ^ 2 / (1 + (n * f t) ^ 2)
  have hc' : ContinuousOn f (Icc 0 T) := fun t ht => (hf t ht).continuousWithinAt
  have hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt F (K t) (Icc 0 T) t := by
    intro t ht
    convert ((((hf t ht).const_mul (n : ℝ)).arctan).div_const Real.pi).neg using 1
    dsimp [K]
    ring
  have hk : ContinuousOn K (Icc 0 T) := by
    exact (continuousOn_const.mul (hc.pow 2)).div
      (continuousOn_const.add ((continuousOn_const.mul hc').pow 2)) fun t _ => by positivity
  have he : (∫ t in (0 : ℝ)..T, K t) = F T - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT
      (fun t ht => (hd t ht).continuousWithinAt)
      (fun t ht => ((hd t (Ioo_subset_Icc_self ht)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt) (hk.intervalIntegrable_of_Icc hT)
  unfold rice
  change (∫ t in (0 : ℝ)..T, K t) + _ + _ = _
  rw [he]
  simp only [F, step, mul_neg, Real.arctan_neg, neg_eq_zero]
  ring

end GradientFlowRice

open GradientFlowRice

theorem OMA.solution : type_of% @OMA.S_mo_372292.main := by
  intro Ω _ P _ T m x₀ g G X hT hinit hg hG hX hm hgauss u M
  have h0 := left_mem_Icc.mpr hT
  have h1 := right_mem_Icc.mpr hT
  let s := fun ω t => ‖G ω (X ω t)‖
  have hd : ∀ ω t, t ∈ Icc 0 T →
      HasDerivWithinAt (u ω) (-(s ω t) ^ 2) (Icc 0 T) t := by
    intro ω t ht
    have H := (hg ω (X ω t)).hasFDerivAt.comp_hasDerivWithinAt t (hX ω t ht)
    rw [InnerProductSpace.toDual_apply_apply, inner_neg_right, real_inner_self_eq_norm_sq] at H
    exact H
  have hc : ∀ ω, ContinuousOn (u ω) (Icc 0 T) :=
    fun ω t ht => (hd ω t ht).continuousWithinAt
  have hanti : ∀ ω, AntitoneOn (u ω) (Icc 0 T) := by
    intro ω
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T) (hc ω)
    · exact fun t ht => (hd ω t (interior_subset ht)).differentiableWithinAt.mono interior_subset
    · intro t ht
      rw [((hd ω t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).deriv]
      exact neg_nonpos.mpr (sq_nonneg _)
  have hA : MeasurableSet (hit T u) :=
    (measurableSet_le measurable_const (hm 0 h0)).inter (measurableSet_le (hm T h1) measurable_const)
  have hB := plateau_meas hanti hm
  obtain ⟨v, hv⟩ := hgauss 1 (fun _ => x₀) (fun _ => 1)
  have hlaw : HasLaw (fun ω => g ω x₀) (gaussianReal 0 v) P := by simpa using hv
  have hmax : ∀ ω, M ω = g ω x₀ := by
    intro ω
    have hgreat : IsGreatest (u ω '' Icc 0 T) (u ω 0) := by
      refine ⟨mem_image_of_mem _ h0, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      exact hanti ω h0 ht ht.1
    exact hgreat.csSup_eq.trans (congrArg (g ω) (hinit ω))
  have hlawM : HasLaw M (gaussianReal 0 v) P := hlaw.congr (ae_of_all _ hmax)
  refine ⟨hB, ?_, ?_, hmax, v, hlaw, hlawM, ?_⟩
  · simp_rw [fun ω => count_path hT (hc ω) (hanti ω)]
    rw [lintegral_add_left (measurable_const.indicator hA),
      lintegral_indicator_const hA, lintegral_indicator_const hB, one_mul]
  · have hs : ∀ ω, ContinuousOn (s ω) (Icc 0 T) := by
      intro ω
      have hcx : ContinuousOn (X ω) (Icc 0 T) := fun t ht => (hX ω t ht).continuousWithinAt
      exact ((hG ω).comp_continuousOn hcx).norm
    change Tendsto (fun n => ∫ ω, rice T (u ω) (s ω) n ∂P) atTop (𝓝 (P.real (hit T u)))
    simp_rw [fun ω => flux hT (hs ω) (hd ω)]
    rw [← integral_indicator_one hA]
    refine tendsto_integral_of_dominated_convergence (fun _ => 4) ?_ (integrable_const _) ?_ ?_
    · intro n
      exact (((step_meas (hm 0 h0) n).add
        (step_meas (hm T h1).neg n)).sub measurable_const).aestronglyMeasurable
    · intro n
      apply ae_of_all
      intro ω
      rw [Real.norm_eq_abs]
      obtain ⟨hl, hu⟩ := step_bounds n (u ω 0)
      obtain ⟨hl', hu'⟩ := step_bounds n (-u ω T)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · apply ae_of_all
      intro ω
      have he : (hit T u).indicator (1 : Ω → ℝ) ω =
          (if 0 ≤ u ω 0 then (1 : ℝ) else 0) + (if 0 ≤ -u ω T then 1 else 0) - 1 := by
        have hle := hanti ω h0 h1 hT
        by_cases ha : 0 ≤ u ω 0
        · by_cases hb : u ω T ≤ 0 <;> simp [indicator, hit, ha, hb]
        · have hb := hle.trans (not_le.mp ha).le
          simp [indicator, hit, ha, hb]
      rw [he]
      exact ((step_limit (u ω 0)).add (step_limit (-u ω T))).sub_const 1
  · intro r hr
    have hsub : HasSubgaussianMGF M v P := by
      constructor
      · intro t
        apply mgf_pos_iff.mp
        rw [mgf_gaussianReal hlawM]
        exact Real.exp_pos _
      · intro t
        simp [mgf_gaussianReal hlawM]
    exact hsub.measure_ge_le hr
