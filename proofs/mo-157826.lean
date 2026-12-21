import Mathlib
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The backward sign in an almost-monotone evolution equation

Source: https://mathoverflow.net/questions/157826
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

With the minus sign in u'−Au=f, even a linear coercive positive
operator can give an ill-posed evolution. Represent the energy space
V by square-summable coordinates after multiplying them by the square
root of the weight. The ambient pivot inclusion divides by the square root of the
weight, and A is the Riesz map in V.
-/

namespace OMA.S_mo_157826

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

noncomputable abbrev Sequence := lp (fun _ : ℕ => ℝ) 2

noncomputable def timeMeasure (T : ℝ) : Measure ℝ :=
  volume.restrict (Ioo 0 T)

def weakBackwardSolution (T : ℝ) (j : Sequence →L[ℝ] Sequence)
    (u₀ : Sequence) (U u : ℝ → Sequence) : Prop :=
  ContinuousOn U (Icc 0 T) ∧
  MemLp u 2 (timeMeasure T) ∧
  (∀ᵐ t ∂timeMeasure T, U t = j (u t)) ∧
  ∀ (v : Sequence) (t : ℝ), t ∈ Icc 0 T →
    ⟪U t, j v⟫ = ⟪u₀, j v⟫ + ∫ r in 0..t, ⟪u r, v⟫


lemma sqrt_pos' (n : ℕ) : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)

lemma one_le_sqrt' (n : ℕ) : 1 ≤ Real.sqrt ((n : ℝ) + 1) := by
  rw [Real.one_le_sqrt]; have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith

lemma scale_norm_le (v : Sequence) (n : ℕ) :
    ‖v n / Real.sqrt ((n : ℝ) + 1)‖ ≤ ‖v n‖ := by
  rw [norm_div, Real.norm_of_nonneg (sqrt_pos' n).le]
  exact div_le_self (norm_nonneg _) (one_le_sqrt' n)

noncomputable def jlin : Sequence →ₗ[ℝ] Sequence where
  toFun v := ⟨fun n => v n / Real.sqrt ((n : ℝ) + 1),
    (lp.memℓp v).mono' (fun n => scale_norm_le v n)⟩
  map_add' v w := by
    ext n
    show (v + w) n / _ = v n / _ + w n / _
    rw [lp.coeFn_add, Pi.add_apply, add_div]
  map_smul' c v := by
    ext n
    simp [mul_div_assoc]

lemma jlin_apply (v : Sequence) (n : ℕ) : jlin v n = v n / Real.sqrt ((n : ℝ) + 1) := rfl

lemma jlin_norm_le (v : Sequence) : ‖jlin v‖ ≤ 1 * ‖v‖ := by
  rw [one_mul]
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  refine lp.norm_le_of_forall_sum_le hp (norm_nonneg _) (fun s => ?_)
  refine le_trans ?_ (lp.sum_rpow_le_norm_rpow hp v s)
  refine Finset.sum_le_sum (fun n _ => ?_)
  exact Real.rpow_le_rpow (norm_nonneg _) (scale_norm_le v n) hp.le

noncomputable def jop : Sequence →L[ℝ] Sequence :=
  LinearMap.mkContinuous jlin 1 jlin_norm_le

lemma jop_apply (v : Sequence) (n : ℕ) : jop v n = v n / Real.sqrt ((n : ℝ) + 1) := rfl

lemma jop_single (n : ℕ) (a : ℝ) :
    jop (lp.single 2 n a) = lp.single 2 n (a / Real.sqrt ((n : ℝ) + 1)) := by
  ext m
  rw [jop_apply]
  by_cases h : m = n
  · subst h; simp
  · simp [h]

lemma inner_single_eq (x : Sequence) (n : ℕ) (a : ℝ) :
    ⟪x, lp.single 2 n a⟫ = x n * a := by
  rw [lp.inner_single_right]
  simp [RCLike.inner_apply, mul_comm]

noncomputable def v0fun (n : ℕ) : ℝ := Real.sqrt ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2

lemma memℓp_inv : Memℓp (fun n : ℕ => (((n : ℝ) + 1))⁻¹) 2 := by
  apply memℓp_gen
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2]
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    simpa using this
  refine hs.congr (fun n => ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_two]
  field_simp

lemma memℓp_v0 : Memℓp v0fun 2 := by
  refine memℓp_inv.mono (fun n => ?_)
  have hk : (0:ℝ) < (n:ℝ) + 1 := by positivity
  have hs := sqrt_pos' n
  have hsle : Real.sqrt ((n:ℝ)+1) ≤ (n:ℝ) + 1 := by
    rw [Real.sqrt_le_left]; nlinarith [one_le_sqrt' n]
    all_goals positivity
  unfold v0fun
  rw [Real.norm_of_nonneg (by positivity)]
  rw [div_le_iff₀ (by positivity)]
  calc Real.sqrt ((n:ℝ)+1) ≤ (n:ℝ) + 1 := hsle
    _ = ((n:ℝ)+1)⁻¹ * ((n:ℝ)+1)^2 := by field_simp

noncomputable def v0 : Sequence := ⟨v0fun, memℓp_v0⟩

noncomputable def u0 : Sequence := jop v0

lemma u0_apply (n : ℕ) : u0 n = (((n : ℝ) + 1) ^ 2)⁻¹ := by
  show v0fun n / Real.sqrt ((n : ℝ) + 1) = _
  unfold v0fun
  have := sqrt_pos' n
  field_simp

theorem main :
    ∃ (j : Sequence →L[ℝ] Sequence) (u₀ : Sequence),
      Function.Injective j ∧ DenseRange j ∧
      (∀ (v : Sequence) (n : ℕ), j v n = v n / Real.sqrt ((n : ℝ) + 1)) ∧
      (∀ n : ℕ, u₀ n = (((n : ℝ) + 1) ^ 2)⁻¹) ∧
      u₀ ∈ range j ∧
      ∀ T : ℝ, 0 < T → ¬ ∃ U u : ℝ → Sequence, weakBackwardSolution T j u₀ U u := by
  refine ⟨jop, u0, ?_, ?_, fun v n => jop_apply v n, u0_apply, ⟨v0, rfl⟩, ?_⟩
  · intro v w h
    ext n
    have := congrArg (fun x : Sequence => x n) h
    simp only [jop_apply] at this
    exact (div_left_inj' (sqrt_pos' n).ne').mp this
  · rw [DenseRange, show Set.range jop = ((LinearMap.range (jop : Sequence →ₗ[ℝ] Sequence) : Submodule ℝ Sequence) : Set Sequence) from (LinearMap.coe_range _).symm]
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff]
    rw [Submodule.eq_bot_iff]
    intro w hw
    ext n
    have h1 := (Submodule.mem_orthogonal _ _).mp hw (jop (lp.single 2 n 1)) (LinearMap.mem_range_self _ _)
    rw [real_inner_comm, jop_single, inner_single_eq] at h1
    have := sqrt_pos' n
    simp only [lp.coeFn_zero, Pi.zero_apply]
    rcases mul_eq_zero.mp h1 with h | h
    · exact h
    · exfalso; rw [one_div] at h; exact (inv_ne_zero this.ne') h
  · intro T hT ⟨U, u, hUc, hmem, hae, heq⟩
    simp only [timeMeasure] at hae
    have hae0 := (ae_restrict_iff' measurableSet_Ioo).mp hae
    set t₀ : ℝ := T / 2 with ht₀
    have ht₀pos : 0 < t₀ := by positivity
    have ht₀T : t₀ < T := by linarith
    have key : ∀ n : ℕ, U t₀ n = u0 n * Real.exp (((n:ℝ)+1) * t₀) := by
      intro n
      set k : ℝ := (n:ℝ) + 1 with hk
      set lam := Real.sqrt k with hlam
      have hlam_pos : 0 < lam := sqrt_pos' n
      have hlam2 : lam * lam = k := Real.mul_self_sqrt (by positivity)
      have hcoord : Continuous (fun x : Sequence => x n) := by
        have : (fun x : Sequence => x n) = fun x => ⟪x, lp.single 2 n (1:ℝ)⟫ := by
          funext x; rw [inner_single_eq, mul_one]
        rw [this]; exact continuous_id.inner continuous_const
      have hφc : ContinuousOn (fun t => U t n) (Icc 0 T) := hcoord.comp_continuousOn hUc
      have heqn : ∀ t ∈ Icc 0 T, U t n / lam = u0 n / lam + ∫ r in (0:ℝ)..t, u r n := by
        intro t ht
        have := heq (lp.single 2 n 1) t ht
        simp_rw [jop_single, inner_single_eq, mul_one] at this
        simpa [one_div, div_eq_mul_inv] using this
      have hae' : ∀ᵐ r, r ∈ Ioo 0 T → u r n = lam * U r n := by
        filter_upwards [hae0] with r hr hrI
        rw [hr hrI, jop_apply, ← hk, ← hlam]; field_simp
      have hint : ∀ t, 0 ≤ t → t < T →
          ∫ r in (0:ℝ)..t, u r n = lam * ∫ r in (0:ℝ)..t, U r n := by
        intro t h0 hT'
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr_ae
        filter_upwards [hae'] with r hr hrI
        rw [uIoc_of_le h0] at hrI
        exact hr ⟨hrI.1, lt_of_le_of_lt hrI.2 hT'⟩
      have hode : ∀ t, 0 ≤ t → t < T → U t n = u0 n + k * ∫ r in (0:ℝ)..t, U r n := by
        intro t h0 hT'
        have h := heqn t ⟨h0, hT'.le⟩
        rw [hint t h0 hT'] at h
        have e1 : U t n = (U t n / lam) * lam := by field_simp
        have e2 : u0 n = (u0 n / lam) * lam := by field_simp
        rw [e1, h, add_mul, ← e2, ← hlam2]; ring
      have hderiv : ∀ x ∈ Ioo 0 T, HasDerivAt (fun t => U t n) (k * U x n) x := by
        intro x hx
        have hcont_at : ContinuousAt (fun t => U t n) x :=
          hφc.continuousAt (Icc_mem_nhds hx.1 hx.2)
        have hII : IntervalIntegrable (fun t => U t n) MeasureTheory.volume 0 x :=
          (hφc.mono (by rw [uIcc_of_le hx.1.le]; exact Icc_subset_Icc le_rfl hx.2.le)).intervalIntegrable
        have hsm : StronglyMeasurableAtFilter (fun t => U t n) (nhds x) MeasureTheory.volume :=
          (hφc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx
        have hI := intervalIntegral.integral_hasDerivAt_right hII hsm hcont_at
        have h2 := (hI.const_mul k).const_add (u0 n)
        refine h2.congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
        exact hode t ht.1.le ht.2
      have hg : ∀ x ∈ Ioo 0 t₀, HasDerivAt (fun t => U t n * Real.exp (-(k*t))) 0 x := by
        intro x hx
        have h1 := hderiv x ⟨hx.1, hx.2.trans ht₀T⟩
        have h2 : HasDerivAt (fun t => Real.exp (-(k*t))) (Real.exp (-(k*x)) * (-(k*1))) x :=
          ((hasDerivAt_id x).const_mul k).neg.exp
        exact (h1.mul h2).congr_deriv (by ring)
      have hgc : ContinuousOn (fun t => U t n * Real.exp (-(k*t))) (Icc 0 t₀) :=
        (hφc.mono (Icc_subset_Icc le_rfl ht₀T.le)).mul (by fun_prop)
      obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope
        (fun t => U t n * Real.exp (-(k*t))) (fun _ => 0) ht₀pos hgc hg
      simp only at hc'
      rw [eq_div_iff (by linarith), zero_mul, eq_comm, sub_eq_zero] at hc'
      have h0 : U 0 n = u0 n := by
        have := hode 0 le_rfl hT; simpa using this
      rw [h0, mul_zero, neg_zero, Real.exp_zero, mul_one] at hc'
      calc U t₀ n = U t₀ n * Real.exp (-(k*t₀)) * Real.exp (k*t₀) := by
            rw [mul_assoc, ← Real.exp_add]; simp
        _ = u0 n * Real.exp (k * t₀) := by rw [hc']
    have hb : ∀ n : ℕ, |U t₀ n| ≤ ‖U t₀‖ := fun n => by
      have := lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞) ≠ 0) (U t₀) n
      simpa [Real.norm_eq_abs] using this
    obtain ⟨n, hn⟩ := exists_nat_gt (6 * ‖U t₀‖ / t₀ ^ 3)
    have hk := key n
    rw [u0_apply] at hk
    have hkpos : (0:ℝ) < (n:ℝ) + 1 := by positivity
    have hexp : (((n:ℝ)+1) * t₀) ^ 3 / 6 ≤ Real.exp (((n:ℝ)+1) * t₀) := by
      have := Real.pow_div_factorial_le_exp (((n:ℝ)+1) * t₀) (by positivity) 3
      simpa [Nat.factorial] using this
    have h1 : ((n:ℝ)+1) * t₀ ^ 3 / 6 ≤ U t₀ n := by
      rw [hk]
      calc ((n:ℝ)+1) * t₀ ^ 3 / 6 = (((n:ℝ)+1)^2)⁻¹ * ((((n:ℝ)+1)*t₀)^3/6) := by
            field_simp
        _ ≤ (((n:ℝ)+1)^2)⁻¹ * Real.exp (((n:ℝ)+1) * t₀) := by gcongr
    have h2 : ‖U t₀‖ < ((n:ℝ)+1) * t₀ ^ 3 / 6 := by
      have h3 : 6 * ‖U t₀‖ / t₀ ^ 3 < (n:ℝ) + 1 := by linarith
      rw [div_lt_iff₀ (by positivity)] at h3; linarith
    linarith [hb n, le_abs_self (U t₀ n)]

end OMA.S_mo_157826
