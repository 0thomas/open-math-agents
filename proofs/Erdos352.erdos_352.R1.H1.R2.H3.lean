import OMAReductions.R_Erdos352_erdos_352_R1_H1_R2

/-! Vertical Plancherel and a translated geometric majorant. -/

open MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap ContDiff

private lemma agreeFT (f : ℝ → ℂ) (hi : Integrable f) (h : MemLp f 2) :
    (𝓕 (h.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] 𝓕 f := by
  have hc : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hi
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num))
    hc.locallyIntegrable
  intro g gs gc
  have hg : HasCompactSupport (Complex.ofRealCLM ∘ g) := gc.comp_left rfl
  have hs : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let G := hg.toSchwartzMap hs
  calc
    _ = (Lp.toTemperedDistribution (𝓕 (h.toLp f))) G := by simp [G]
    _ = ∫ x, 𝓕 G x • f x := by
      rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
        Lp.toTemperedDistribution_apply]
      apply integral_congr_ae
      filter_upwards [h.coeFn_toLp] with x hx
      rw [hx]
    _ = ∫ x, G x • 𝓕 f x := by
      simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
        Real.continuous_fourierChar continuous_inner G.integrable hi
    _ = _ := by simp [G]

private lemma energy (f : ℝ → ℂ) (hi : Integrable f) (h : MemLp f 2) :
    (∫⁻ x, ENNReal.ofReal (‖𝓕 f x‖ ^ 2)) = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) := by
  have aux (g : Lp ℂ 2 (volume : Measure ℝ)) :
      (∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2)) = ‖g‖ₑ ^ 2 := by
    rw [Lp.enorm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  calc
    _ = ∫⁻ x, ENNReal.ofReal (‖(𝓕 (h.toLp f)) x‖ ^ 2) := by
      apply lintegral_congr_ae
      filter_upwards [agreeFT f hi h] with x hx
      rw [hx]
    _ = ∫⁻ x, ENNReal.ofReal (‖h.toLp f x‖ ^ 2) := by
      rw [aux, aux, ← ofReal_norm, ← ofReal_norm, Lp.norm_fourier_eq]
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [h.coeFn_toLp] with x hx
      rw [hx]

private noncomputable def wt (t : ℝ) := min (t ^ (1/100 : ℝ)) (t ^ (-1/100 : ℝ))

private lemma weights : ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ t : ℝ, 0 ≤ t →
    (∑' j : ℤ, ENNReal.ofReal (wt (t / 2^j))) ≤ B := by
  let a : ℝ := 1/100
  let r : ℝ := 2 ^ a
  have ha : 0 < a := by unfold a; norm_num
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) ha
  have hp : 0 < r := by linarith
  let b := fun n : ℤ => r * r⁻¹ ^ n.natAbs
  have hs : Summable b := by
    have s := (summable_geometric_of_lt_one (inv_nonneg.mpr hp.le)
      (inv_lt_one_of_one_lt₀ hr)).mul_left r
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa [b] using s
  refine ⟨_, (ENNReal.ofReal_ne_top (r := ∑' n, b n)), fun t ht => ?_⟩
  rcases ht.eq_or_lt with h|h
  · subst t
    simp [wt, Real.zero_rpow]
  obtain ⟨k,lo,hi⟩ := exists_mem_Ico_zpow h (by norm_num : (1:ℝ) < 2)
  rw [ENNReal.ofReal_tsum_of_nonneg (fun n => show 0 ≤ b n by unfold b; positivity) hs,
    ← (Equiv.addLeft k).tsum_eq]
  apply ENNReal.tsum_le_tsum
  intro n
  apply ENNReal.ofReal_le_ofReal
  change wt (t / 2^(k+n)) ≤ b n
  have pow (i : ℤ) : ((2:ℝ)^i)^a = r^i := by
    rw [← Real.rpow_intCast_mul (by norm_num), mul_comm, Real.rpow_mul_intCast (by norm_num)]
  cases n with
  | ofNat m =>
    refine (min_le_left _ _).trans ?_
    have le := div_le_div_of_nonneg_right hi.le (show 0 ≤ (2:ℝ)^(k+Int.ofNat m) by positivity)
    refine (Real.rpow_le_rpow (by positivity) le ha.le).trans ?_
    rw [← zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0), show k+1-(k+Int.ofNat m) = 1-(m:ℤ) by change k+1-(k+(m:ℤ)) = _; ring,
      pow, zpow_sub₀ hp.ne', zpow_one, zpow_natCast]
    simp [b, div_eq_mul_inv]
  | negSucc m =>
    refine (min_le_right _ _).trans ?_
    have le := div_le_div_of_nonneg_right lo (show 0 ≤ (2:ℝ)^(k+Int.negSucc m) by positivity)
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) le (by norm_num : (-1/100:ℝ) ≤ 0)).trans ?_
    rw [← zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0), show k-(k+Int.negSucc m) = ((m+1:ℕ):ℤ) by omega,
      neg_div, Real.rpow_neg (by positivity), pow, zpow_natCast, ← inv_pow]
    exact le_mul_of_one_le_left (by positivity) hr.le

theorem OMA.solution : OMA.R_Erdos352_erdos_352_R1_H1_R2.H3 := by
  obtain ⟨B,hB,hb⟩ := weights
  refine ⟨B,hB,?_⟩
  intro K hK w F
  have hm : Measurable F := by
    unfold F
    simp_rw [Real.fourier_real_eq_integral_exp_smul]
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    apply Measurable.stronglyMeasurable
    unfold Function.uncurry
    have hI : Measurable (K.indicator (fun _ => (1:ℂ))) := (measurable_const (a := (1:ℂ))).indicator hK.measurableSet
    exact (show Measurable (fun a : (ℝ × ℝ) × ℝ =>
      Complex.exp (↑(-2 * Real.pi * a.2 * a.1.2) * Complex.I)) by fun_prop).smul
        (hI.comp (measurable_fst.fst.prodMk measurable_snd))
  have he : (∫⁻ p, ENNReal.ofReal (‖F p‖ ^ 2)) = volume K := by
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      Measure.prod_apply hK.measurableSet, lintegral_prod _ (by fun_prop)]
    apply lintegral_congr
    intro x
    let S := Prod.mk x ⁻¹' K
    have ms : MeasurableSet S := hK.measurableSet.preimage (by fun_prop)
    have fs : volume S ≠ ⊤ := (measure_mono (show S ⊆ Prod.snd '' K from
      fun y hy => ⟨(x,y),hy,rfl⟩)).trans_lt (hK.image continuous_snd).measure_lt_top |>.ne
    let f := S.indicator (fun _ => (1:ℂ))
    have eq : (fun y => K.indicator (fun _ => (1:ℂ)) (x,y)) = f := by
      funext y
      by_cases hy : (x,y) ∈ K
      · exact (indicator_of_mem hy _).trans (indicator_of_mem (show y ∈ S from hy) (fun _ => (1:ℂ))).symm
      · exact (indicator_of_notMem hy _).trans (indicator_of_notMem (show y ∉ S from hy) (fun _ => (1:ℂ))).symm
    dsimp only [F]
    rw [eq, energy f (memLp_one_iff_integrable.mp
      (memLp_indicator_const 1 ms _ (.inr fs))) (memLp_indicator_const 2 ms _ (.inr fs))]
    calc
      _ = ∫⁻ y, S.indicator (fun _ => (1:ℝ≥0∞)) y := by
        apply lintegral_congr
        intro y
        by_cases hy : y ∈ S <;> simp [f,hy]
      _ = _ := by rw [lintegral_indicator ms]; simp [S]
  rw [← he, ← lintegral_const_mul' _ _ hB, ← lintegral_tsum]
  · apply lintegral_mono
    intro p
    simp_rw [ENNReal.ofReal_mul' (sq_nonneg _), ENNReal.tsum_mul_right]
    exact mul_le_mul_left (hb (2 * |p.2|) (by positivity)) _
  · intro j
    unfold w
    fun_prop
