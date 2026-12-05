import OMAStatements.S_mo_308811
import Mathlib

open OMA.S_mo_308811 MeasureTheory

def OMA.g (x : Fin 6) : ℕ := if x = 5 then 0 else 1

def OMA.T6 (x : Fin 6) : Fin 6 := x + 1

lemma OMA.comb : ∀ e : Fin 2, ∀ ω : Fin 6, ∃ n : Fin 3, 1 ≤ n.val ∧
    2 ^ n.val ≤ ∑ i ∈ Finset.Ico ((2 * 1 - 1) * 2 ^ n.val) (2 * 1 * 2 ^ n.val + e.val),
      OMA.g (OMA.T6^[i] ω) := by
  decide +kernel

lemma OMA.notMET (e : ℕ) (he : e ≤ 1) : ¬ MET e := by
  intro h
  have hprob : IsProbabilityMeasure ((6 : ENNReal)⁻¹ • (Measure.count : Measure (Fin 6))) := ⟨by
    rw [Measure.smul_apply, ← Finset.coe_univ, Measure.count_apply_finset, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  have hT : MeasurePreserving OMA.T6 ((6 : ENNReal)⁻¹ • (Measure.count : Measure (Fin 6)))
      ((6 : ENNReal)⁻¹ • (Measure.count : Measure (Fin 6))) :=
    measurePreserving_add_right _ (1 : Fin 6)
  have hmet := h (Fin 6) _ OMA.T6 hT 1 le_rfl (fun x => (OMA.g x : ℝ)) Integrable.of_finite
    (20 / 21) (by norm_num)
  have hall : ∀ ω : Fin 6,
      ENNReal.ofReal (20 / 21) < maxFun e 1 OMA.T6 (fun x => (OMA.g x : ℝ)) ω := by
    intro ω
    obtain ⟨n, hn1, hsum⟩ := OMA.comb ⟨e, by omega⟩ ω
    have hsum' : 2 ^ n.val ≤ ∑ i ∈ Finset.Ico ((2 * 1 - 1) * 2 ^ n.val) (2 * 1 * 2 ^ n.val + e),
        OMA.g (OMA.T6^[i] ω) := hsum
    have key : ENNReal.ofReal (|∑ i ∈ Finset.Ico ((2 * 1 - 1) * 2 ^ n.val)
        (2 * 1 * 2 ^ n.val + e), (fun x => (OMA.g x : ℝ)) (OMA.T6^[i] ω)| / 2 ^ n.val) ≤
        maxFun e 1 OMA.T6 (fun x => (OMA.g x : ℝ)) ω := by
      unfold maxFun
      exact le_iSup₂_of_le n.val hn1 le_rfl
    refine lt_of_lt_of_le ?_ key
    rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)]
    have hs : ((2 : ℝ) ^ n.val) ≤ ∑ i ∈ Finset.Ico ((2 * 1 - 1) * 2 ^ n.val)
        (2 * 1 * 2 ^ n.val + e), ((OMA.g (OMA.T6^[i] ω) : ℕ) : ℝ) := by
      have h2 : ((2 ^ n.val : ℕ) : ℝ) ≤ ((∑ i ∈ Finset.Ico ((2 * 1 - 1) * 2 ^ n.val)
          (2 * 1 * 2 ^ n.val + e), OMA.g (OMA.T6^[i] ω) : ℕ) : ℝ) := by exact_mod_cast hsum'
      rw [Nat.cast_sum, Nat.cast_pow] at h2
      exact h2
    have hpos : (0 : ℝ) < 2 ^ n.val := by positivity
    calc (20 / 21 : ℝ) < 1 := by norm_num
      _ ≤ _ := by
        rw [le_div_iff₀ hpos, one_mul]
        exact hs.trans (le_abs_self _)
  have huniv : {ω | ENNReal.ofReal (20 / 21) <
      maxFun e 1 OMA.T6 (fun x => (OMA.g x : ℝ)) ω} = Set.univ := Set.eq_univ_of_forall hall
  rw [huniv, measure_univ] at hmet
  have hpt : ∀ u ∈ Set.Ioi (1 : ℝ),
      ((6 : ENNReal)⁻¹ • (Measure.count : Measure (Fin 6)))
        {ω | 20 / 21 * u / 2 < |(fun x => (OMA.g x : ℝ)) ω|} ≤
      (Set.Iio (21 / 10 : ℝ)).indicator
        (fun _ => ((6 : ENNReal)⁻¹ • (Measure.count : Measure (Fin 6))) {5}ᶜ) u := by
    intro u hu
    have hu1 : (1 : ℝ) < u := hu
    by_cases hu2 : u < 21 / 10
    · rw [Set.indicator_of_mem (Set.mem_Iio.mpr hu2)]
      apply measure_mono
      intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      rintro rfl
      have h5 : ((OMA.g 5 : ℕ) : ℝ) = 0 := by simp [OMA.g]
      simp only [Set.mem_setOf_eq, h5, abs_zero] at hω
      linarith
    · rw [Set.indicator_of_notMem (by simpa using hu2)]
      have hempty : {ω | 20 / 21 * u / 2 < |(fun x => (OMA.g x : ℝ)) ω|} = ∅ := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        have hfω : |((OMA.g ω : ℕ) : ℝ)| ≤ 1 := by
          simp only [OMA.g]
          split_ifs <;> norm_num
        have hu3 : (21 / 10 : ℝ) ≤ u := not_lt.mp hu2
        linarith
      rw [hempty, measure_empty]
  have hint := setLIntegral_mono' (μ := (volume : Measure ℝ)) measurableSet_Ioi hpt
  have hval : ∫⁻ u in Set.Ioi (1 : ℝ), (Set.Iio (21 / 10 : ℝ)).indicator
      (fun _ => ((6 : ENNReal)⁻¹ • (Measure.count : Measure (Fin 6))) {5}ᶜ) u =
      ((6 : ENNReal)⁻¹ • (Measure.count : Measure (Fin 6))) {5}ᶜ * ENNReal.ofReal (11 / 10) := by
    rw [lintegral_indicator_const measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
      Set.inter_comm, Set.Ioi_inter_Iio, Real.volume_Ioo]
    norm_num
  have hc : ((6 : ENNReal)⁻¹ • (Measure.count : Measure (Fin 6))) {5}ᶜ =
      ENNReal.ofReal (5 / 6) := by
    rw [prob_compl_eq_one_sub (measurableSet_singleton _), Measure.smul_apply,
      Measure.count_singleton, smul_eq_mul, mul_one,
      show (5 / 6 : ℝ) = 1 - 6⁻¹ by norm_num, ENNReal.ofReal_sub _ (by norm_num),
      ENNReal.ofReal_one, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have hfinal : (1 : ENNReal) ≤ ENNReal.ofReal (5 / 6 * (11 / 10)) := by
    rw [ENNReal.ofReal_mul (by norm_num), ← hc, ← hval]
    exact hmet.trans hint
  rw [ENNReal.one_le_ofReal] at hfinal
  norm_num at hfinal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_308811.main) := by
  rintro (h | h)
  · exact OMA.notMET 1 le_rfl h
  · exact OMA.notMET 0 (by norm_num) h
