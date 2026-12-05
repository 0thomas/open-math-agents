import OMAStatements.S_mo_459313
import Mathlib

open MeasureTheory
open scoped ENNReal

lemma OMA.S_mo_459313.direction_add (a b : OMA.S_mo_459313.Phase) :
    OMA.S_mo_459313.direction (a + b) =
      OMA.S_mo_459313.direction a * OMA.S_mo_459313.direction b := by
  unfold OMA.S_mo_459313.direction
  rw [AddCircle.toCircle_add, Circle.coe_mul]

lemma OMA.S_mo_459313.norm_direction (a : OMA.S_mo_459313.Phase) :
    ‖OMA.S_mo_459313.direction a‖ = 1 := Circle.norm_coe _

lemma OMA.S_mo_459313.measurable_direction : Measurable OMA.S_mo_459313.direction := by
  unfold OMA.S_mo_459313.direction
  exact (continuous_subtype_val.comp AddCircle.continuous_toCircle).measurable

lemma OMA.S_mo_459313.measurable_endpoint {n : ℕ} (σ : ℝ) :
    Measurable (OMA.S_mo_459313.endpoint (n := n) σ) := by
  unfold OMA.S_mo_459313.endpoint
  refine Finset.measurable_sum _ (fun i _ => ?_)
  have h1 : Measurable (fun x : Fin n → OMA.S_mo_459313.Phase =>
      OMA.S_mo_459313.direction (x i)) :=
    OMA.S_mo_459313.measurable_direction.comp (measurable_pi_apply i)
  exact h1.const_smul ((((i.val + 1 : ℕ) : ℝ) ^ (-σ) : ℝ))

lemma OMA.S_mo_459313.measurableSet_nearBoth {n : ℕ} (σ ε : ℝ) :
    MeasurableSet (OMA.S_mo_459313.nearBoth (n := n) σ ε) := by
  unfold OMA.S_mo_459313.nearBoth
  exact (measurableSet_lt (OMA.S_mo_459313.measurable_endpoint σ).norm measurable_const).inter
    (measurableSet_lt (OMA.S_mo_459313.measurable_endpoint (1 - σ)).norm measurable_const)

lemma OMA.S_mo_459313.endpoint_shift {n : ℕ} (σ : ℝ) (s s' : OMA.S_mo_459313.Phase)
    (x : Fin (n + 1) → OMA.S_mo_459313.Phase) :
    OMA.S_mo_459313.endpoint σ (Pi.single 0 s + x) -
      OMA.S_mo_459313.endpoint σ (Pi.single 0 s' + x) =
      (OMA.S_mo_459313.direction s - OMA.S_mo_459313.direction s') *
        OMA.S_mo_459313.direction (x 0) := by
  unfold OMA.S_mo_459313.endpoint
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [OMA.S_mo_459313.direction_add]
  ring

lemma OMA.S_mo_459313.part1 (n : ℕ) (σ ε : ℝ) (S : Finset OMA.S_mo_459313.Phase)
    (hS : (↑S : Set OMA.S_mo_459313.Phase).Pairwise (fun a b =>
      2 * ε ≤ ‖OMA.S_mo_459313.direction a - OMA.S_mo_459313.direction b‖)) :
    (S.card : ℝ≥0∞) * OMA.S_mo_459313.phases (n + 1) (OMA.S_mo_459313.nearBoth σ ε) ≤ 1 := by
  have : IsProbabilityMeasure (OMA.S_mo_459313.phases (n + 1)) := by
    unfold OMA.S_mo_459313.phases
    infer_instance
  have : Measure.IsAddLeftInvariant (OMA.S_mo_459313.phases (n + 1)) := by
    unfold OMA.S_mo_459313.phases
    infer_instance
  have hsum : ∑ s ∈ S, OMA.S_mo_459313.phases (n + 1)
      ((fun x => (Pi.single 0 s : Fin (n + 1) → OMA.S_mo_459313.Phase) + x) ⁻¹'
        OMA.S_mo_459313.nearBoth σ ε) ≤
      OMA.S_mo_459313.phases (n + 1) Set.univ := by
    refine sum_measure_le_measure_univ (fun s _ => ?_) ?_
    · exact ((measurable_const_add _)
        (OMA.S_mo_459313.measurableSet_nearBoth σ ε)).nullMeasurableSet
    · intro s hs s' hs' hne
      refine Disjoint.aedisjoint (Set.disjoint_left.2 ?_)
      intro x hx hx'
      have h1 : ‖OMA.S_mo_459313.endpoint σ (Pi.single 0 s + x)‖ < ε := hx.1
      have h2 : ‖OMA.S_mo_459313.endpoint σ (Pi.single 0 s' + x)‖ < ε := hx'.1
      have h3 := hS hs hs' hne
      have h4 := norm_sub_le (OMA.S_mo_459313.endpoint σ (Pi.single 0 s + x))
        (OMA.S_mo_459313.endpoint σ (Pi.single 0 s' + x))
      rw [OMA.S_mo_459313.endpoint_shift, norm_mul, OMA.S_mo_459313.norm_direction,
        mul_one] at h4
      linarith
  simp only [measure_preimage_add, Finset.sum_const, nsmul_eq_mul, measure_univ] at hsum
  exact hsum

theorem OMA.solution : type_of% @OMA.S_mo_459313.main := by
  refine ⟨OMA.S_mo_459313.part1, ?_⟩
  intro n σ ε hε
  have hd0 : OMA.S_mo_459313.direction 0 = 1 := by
    unfold OMA.S_mo_459313.direction
    rw [AddCircle.toCircle_zero, Circle.coe_one]
  have hdh : OMA.S_mo_459313.direction (((1 / 2 : ℝ) : AddCircle (1 : ℝ))) = -1 := by
    unfold OMA.S_mo_459313.direction
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
    have : ((2 * Real.pi / 1 * (1 / 2) : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I := by
      push_cast
      ring
    rw [this, Complex.exp_pi_mul_I]
  have hne : (0 : OMA.S_mo_459313.Phase) ≠ (((1 / 2 : ℝ) : AddCircle (1 : ℝ))) := by
    intro h
    have h5 := congrArg OMA.S_mo_459313.direction h
    rw [hd0, hdh] at h5
    norm_num at h5
  have key := OMA.S_mo_459313.part1 n σ ε
    {(0 : OMA.S_mo_459313.Phase), (((1 / 2 : ℝ) : AddCircle (1 : ℝ)))} (by
      intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · rw [hd0, hdh]
        norm_num
        linarith
      · rw [hd0, hdh]
        norm_num
        linarith
      · exact absurd rfl hab)
  rw [Finset.card_pair hne] at key
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_comm]
  exact_mod_cast key
