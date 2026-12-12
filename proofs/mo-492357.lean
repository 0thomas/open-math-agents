import OMAStatements.S_mo_492357

-- Problem: mo-492357 (statement written in this run, statements/mo-492357.lean)
-- Credit: @julianibarz

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace OMA.Mo492357

noncomputable def half : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by constructor <;> norm_num⟩

noncomputable def coinLaw : Measure Bool := bernoulliMeasure true false half

instance : IsProbabilityMeasure coinLaw := inferInstanceAs
  (IsProbabilityMeasure (bernoulliMeasure true false half))

noncomputable def law : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ => coinLaw)

instance : IsProbabilityMeasure law := inferInstanceAs
  (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => coinLaw)))

noncomputable def score (b : Bool) : ℝ := if b then 1 else 0

noncomputable def coin (i : ℕ) (ω : ℕ → Bool) : ℝ := score (ω i)

theorem measurable_score : Measurable score := Measurable.of_discrete

theorem measurable_coin (i : ℕ) : Measurable (coin i) :=
  measurable_score.comp (measurable_pi_apply i)

theorem coin_nonneg (i : ℕ) (ω : ℕ → Bool) : 0 ≤ coin i ω := by
  cases h : ω i <;> simp [coin, score, h]

theorem coin_bound (i : ℕ) (ω : ℕ → Bool) : |coin i ω| ≤ 1 := by
  cases h : ω i <;> simp [coin, score, h]

theorem coin_integrable (i : ℕ) : Integrable (coin i) law :=
  Integrable.of_bound (measurable_coin i).aestronglyMeasurable 1
    (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using coin_bound i ω)

noncomputable def history : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) :=
  Filtration.natural coin fun i => (measurable_coin i).stronglyMeasurable

theorem coin_indep : iIndepFun coin law :=
  iIndepFun_infinitePi (P := fun _ : ℕ => coinLaw) (X := fun _ => score)
    (fun _ => measurable_score)

theorem coin_mean (i : ℕ) : ∫ ω, coin i ω ∂law = 1 / 2 := by
  have hm : law.map (fun ω => ω i) = coinLaw := Measure.infinitePi_map_eval _ i
  calc
    _ = ∫ b, score b ∂coinLaw := by
      rw [← hm, integral_map (measurable_pi_apply i).aemeasurable
        measurable_score.aestronglyMeasurable]
      rfl
    _ = _ := by
      rw [coinLaw, integral_bernoulliMeasure]
      norm_num [half, score]

theorem coin_condMean (n : ℕ) :
    law[coin (n + 1) | history n] =ᵐ[law] fun _ => (1 / 2 : ℝ) := by
  have h := coin_indep.condExp_natural_ae_eq_of_lt
    (fun i => (measurable_coin i).stronglyMeasurable) (Nat.lt_succ_self n)
  simpa only [coin_mean, history] using h

theorem coin_condVar (n : ℕ) :
    condVar (history n) (coin (n + 1)) law =ᵐ[law] fun _ => (1 / 4 : ℝ) := by
  unfold condVar
  refine (condExp_congr_ae (g := fun _ => (1 / 4 : ℝ)) ?_).trans ?_
  · filter_upwards [coin_condMean n] with ω hω
    change (coin (n + 1) ω - law[coin (n + 1) | history n] ω) ^ 2 = 1 / 4
    rw [hω]
    cases h : ω (n + 1) <;> norm_num [coin, score, h]
  · rw [condExp_const (history.le n)]

noncomputable def tally (n : ℕ) (ω : ℕ → Bool) : ℝ :=
  ∑ i ∈ Finset.range n, coin (i + 1) ω

theorem tally_step (n : ℕ) (ω : ℕ → Bool) :
    tally (n + 1) ω = tally n ω + coin (n + 1) ω :=
  Finset.sum_range_succ _ _

theorem tally_nonneg (n : ℕ) (ω : ℕ → Bool) : 0 ≤ tally n ω :=
  Finset.sum_nonneg fun i _ => coin_nonneg (i + 1) ω

theorem tally_jump (n : ℕ) (ω : ℕ → Bool) :
    tally (n + 1) ω - tally n ω = coin (n + 1) ω := by
  rw [tally_step]
  ring

theorem tally_submartingale : Submartingale tally history law := by
  have hInt (n : ℕ) : Integrable (tally n) law :=
    integrable_finsetSum _ fun i _ => coin_integrable (i + 1)
  refine submartingale_of_setIntegral_le_succ ?_ hInt ?_
  · intro n
    induction n with
    | zero =>
      change StronglyMeasurable[history 0] (fun _ : ℕ → Bool => (0 : ℝ))
      exact stronglyMeasurable_const
    | succ n ih =>
      have hcoin : StronglyMeasurable[history (n + 1)] (coin (n + 1)) :=
        Filtration.stronglyAdapted_natural (fun i => (measurable_coin i).stronglyMeasurable) (n + 1)
      have h := (ih.mono (history.mono (Nat.le_succ n))).add hcoin
      simpa only [show tally (n + 1) = tally n + coin (n + 1) from funext (tally_step n)] using h
  · intro n s _
    exact integral_mono (hInt n).integrableOn (hInt (n + 1)).integrableOn fun ω => by
      rw [tally_step]
      exact le_add_of_nonneg_right (coin_nonneg _ _)

theorem first_false_mass : law.real {ω | ω 1 = false} = 1 / 2 := by
  have hm : law.map (fun ω => ω 1) = coinLaw := Measure.infinitePi_map_eval _ 1
  change law.real ((fun ω : ℕ → Bool => ω 1) ⁻¹' {false}) = 1 / 2
  rw [← map_measureReal_apply (measurable_pi_apply 1)
    (measurableSet_singleton false), hm, coinLaw]
  rw [bernoulliMeasure_real_apply_of_notMem_of_mem half (measurableSet_singleton false)
    (by simp) (by simp)]
  norm_num [half]

end OMA.Mo492357

open OMA.Mo492357

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492357.main) := by
  intro h
  have hJumps : ∃ K : ℝ, ∀ n, ∀ᵐ ω ∂law, |tally (n + 1) ω - tally n ω| ≤ K := by
    refine ⟨1, fun n => ae_of_all _ fun ω => ?_⟩
    rw [tally_jump]
    exact coin_bound _ _
  have hVar : ∃ v > (0 : ℝ), ∀ n, ∀ᵐ ω ∂law,
      v ≤ condVar (history n) (tally (n + 1) - tally n) law ω := by
    refine ⟨1 / 4, by norm_num, fun n => ?_⟩
    have hEq : tally (n + 1) - tally n = coin (n + 1) := funext (tally_jump n)
    rw [hEq]
    filter_upwards [coin_condVar n] with ω hω
    exact hω.ge
  obtain ⟨C, hC, hEstimate⟩ :=
    h law history tally tally_submartingale
      (fun n => ae_of_all _ (tally_nonneg n)) hJumps hVar
  let a : ℝ := (1 / 2) / C
  have ha : 0 < a := div_pos (by norm_num) hC
  have hLower : (1 / 2 : ℝ) ≤ law.real {ω | tally 1 ω < a} := by
    rw [← first_false_mass]
    refine measureReal_mono ?_ (measure_ne_top law _)
    intro ω hω
    change ω 1 = false at hω
    change tally 1 ω < a
    rw [show tally 1 ω = coin 1 ω from Finset.sum_range_one _]
    simpa [coin, score, hω] using ha
  have hRight : C * a = 1 / 2 := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hC.ne'
  have hUpper := hEstimate 1 Nat.zero_lt_one a ha
  norm_num only [Nat.cast_one, Real.sqrt_one, div_one] at hUpper
  rw [hRight] at hUpper
  exact (not_lt_of_ge hLower) hUpper
