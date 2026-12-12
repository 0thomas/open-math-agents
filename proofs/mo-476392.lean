import OMAStatements.S_mo_476392

/-!
# A contact criterion and failure of integrable dual attainment

Source: https://mathoverflow.net/questions/476392
Credit: @mmexicann

Take two infimal transforms of the price in the test. The first is finite
by comparing with any one contact point. Transporting along the plan
shows both transforms are integrable even without first moments.

For the counterexample, test against clipped identity functions to prove
optimality of translation. Equality forces a potential to have slope one
on every unit interval. The Cauchy law rules out its integrability.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set OMA.S_mo_476392
open scoped ENNReal NNReal Topology

namespace OMA.P_mo_476392

section
variable {E : Type} [MetricSpace E] [Nonempty E]
    {c : E × E → ℝ} {L : ℝ≥0}

omit [Nonempty E] in
lemma transform_lip {v u : E → ℝ} (hc : LipschitzWith L c)
    (ht : Transform c v u) : LipschitzWith L u := by
  apply LipschitzWith.of_le_add_mul
  intro x y
  rw [← sub_le_iff_le_add]
  apply (ht y).2
  rintro _ ⟨z, rfl⟩
  have a : u x ≤ c (x, z) - v z := (ht x).1 (mem_range_self z)
  have b := hc.dist_le_mul (x, z) (y, z)
  rw [Real.dist_eq, dist_prod_same_right] at b
  linarith [(abs_le.mp b).2]

lemma build_transform (hc : LipschitzWith L c) (v : E → ℝ) (x₀ : E) (b : ℝ)
    (hb : ∀ y, b ≤ c (x₀, y) - v y) :
    ∃ u, Transform c v u ∧ LipschitzWith L u := by
  let u := fun x ↦ ⨅ y, c (x, y) - v y
  have ht : Transform c v u := by
    intro x
    apply isGLB_ciInf
    refine ⟨b - L * dist x₀ x, ?_⟩
    rintro _ ⟨z, rfl⟩
    have a := hc.dist_le_mul (x₀, z) (x, z)
    rw [Real.dist_eq, dist_prod_same_right] at a
    linarith [(abs_le.mp a).2, hb z]
  exact ⟨u, ht, transform_lip hc ht⟩

end

section
variable {E : Type} [MeasurableSpace E] {μ ν : Measure E}
    {P : Measure (E × E)} {c : E × E → ℝ}

lemma int_fst (hp : Plan μ ν P) {u : E → ℝ} (h : Integrable u μ) :
    Integrable (fun z : E × E ↦ u z.1) P ∧
    (∫ z, u z.1 ∂P) = ∫ x, u x ∂μ := by
  rw [← hp.1] at h ⊢
  exact ⟨h.comp_measurable measurable_fst,
    (integral_map measurable_fst.aemeasurable h.aestronglyMeasurable).symm⟩

lemma int_snd (hp : Plan μ ν P) {v : E → ℝ} (h : Integrable v ν) :
    Integrable (fun z : E × E ↦ v z.2) P ∧
    (∫ z, v z.2 ∂P) = ∫ y, v y ∂ν := by
  rw [← hp.2] at h ⊢
  exact ⟨h.comp_measurable measurable_snd,
    (integral_map measurable_snd.aemeasurable h.aestronglyMeasurable).symm⟩

lemma contact (hp : Plan μ ν P) (hi : Integrable c P) {u v : E → ℝ}
    (hu : Integrable u μ) (hv : Integrable v ν) (ht : Transform c v u)
    (he : (∫ y, v y ∂ν) + (∫ x, u x ∂μ) = ∫ z, c z ∂P) :
    ∀ᵐ z ∂P, c z - u z.1 = v z.2 := by
  obtain ⟨i, e⟩ := int_fst hp hu
  obtain ⟨j, f⟩ := int_snd hp hv
  have h : (fun z : E × E ↦ c z - u z.1 - v z.2) =ᵐ[P] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ ((hi.sub i).sub j)).mp ?_
    · filter_upwards with z
      have h : u z.1 ≤ c z - v z.2 := (ht z.1).1 (mem_range_self z.2)
      change 0 ≤ c z - u z.1 - v z.2
      linarith
    · rw [integral_sub' (hi.sub i) j, integral_sub' hi i, e, f, ← he]
      ring
  filter_upwards [h] with z hz
  exact sub_eq_zero.mp hz

end

section
variable {E : Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} {P : Measure (E × E)} {c : E × E → ℝ} {L : ℝ≥0}

omit [BorelSpace E] in
lemma test_of_attains (hp : Plan μ ν P) (hi : Integrable c P)
    (h : Attains μ ν c (∫ z, c z ∂P) L) : PriceTest μ c P := by
  obtain ⟨v, u, _, hv, hu, ht, he⟩ := h
  refine ⟨u, hu, ?_⟩
  filter_upwards [contact hp hi hu hv ht he] with z hz
  intro x
  have a : u x ≤ c (x, z.2) - v z.2 := (ht x).1 (mem_range_self z.2)
  linarith

lemma build_pair (hc : LipschitzWith L c) (hp : Plan μ ν P)
    (hi : Integrable c P) [IsProbabilityMeasure μ] (h : PriceTest μ c P) :
    ∃ φ ψ : E → ℝ, LipschitzWith L φ ∧ LipschitzWith L ψ ∧ Integrable φ ν ∧
      Integrable ψ μ ∧ Transform c φ ψ ∧
      (∫ y, φ y ∂ν) + (∫ x, ψ x ∂μ) = ∫ z, c z ∂P := by
  have := nonempty_of_isProbabilityMeasure μ
  have : IsProbabilityMeasure P := by
    apply (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp
    rw [hp.1]
    infer_instance
  obtain ⟨u, hu, ha⟩ := h
  let d := fun z : E × E ↦ c (z.2, z.1)
  have hd : LipschitzWith L d := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa [d, Prod.dist_eq, max_comm] using hc.dist_le_mul (x.2, x.1) (y.2, y.1)
  obtain ⟨z₀, hz₀⟩ := ha.exists
  obtain ⟨v, ht, hv⟩ := build_transform hd u z₀.2 (c z₀ - u z₀.1)
    (fun x ↦ by dsimp [d]; linarith [hz₀ x])
  have le : ∀ x y, v y ≤ c (x, y) - u x :=
    fun x y ↦ (ht y).1 (mem_range_self x)
  have ve : ∀ᵐ z ∂P, v z.2 = c z - u z.1 := by
    filter_upwards [ha] with z hz
    refine le_antisymm (le z.1 z.2) ((ht z.2).2 ?_)
    rintro _ ⟨x, rfl⟩
    dsimp [d]
    linarith [hz x]
  obtain ⟨w, hw, lw⟩ := build_transform hc v z₀.1 (u z₀.1)
    (fun y ↦ by linarith [le z₀.1 y])
  have we : ∀ᵐ z ∂P, w z.1 = u z.1 := by
    filter_upwards [ve] with z hz
    apply le_antisymm
    · have a : w z.1 ≤ c z - v z.2 := (hw z.1).1 (mem_range_self z.2)
      linarith
    · apply (hw z.1).2
      rintro _ ⟨y, rfl⟩
      linarith [le z.1 y]
  obtain ⟨i, _⟩ := int_fst hp hu
  have iv : Integrable v ν := by
    rw [← hp.2]
    exact (integrable_map_measure hv.continuous.aestronglyMeasurable
      measurable_snd.aemeasurable).mpr ((hi.sub i).congr (ve.mono fun _ h ↦ h.symm))
  have iw : Integrable w μ := by
    rw [← hp.1]
    exact (integrable_map_measure lw.continuous.aestronglyMeasurable
      measurable_fst.aemeasurable).mpr (i.congr (we.mono fun _ h ↦ h.symm))
  refine ⟨v, w, hv, lw, iv, iw, hw, ?_⟩
  obtain ⟨j, f⟩ := int_snd hp iv
  obtain ⟨k, g⟩ := int_fst hp iw
  rw [← f, ← g, ← integral_add j k]
  apply integral_congr_ae
  filter_upwards [ve, we] with z h₁ h₂
  linarith

lemma printed (hc : LipschitzWith L c) (hn : ∀ z, 0 ≤ c z) (hp : Plan μ ν P)
    (hi : Integrable c P) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (r : ℝ) :
    ∃ (a : ℝ) (ψ : E → ℝ), Integrable ψ μ ∧ Transform c (fun _ ↦ a) ψ ∧
      (∫ _ : E, a ∂ν) - (∫ x, ψ x ∂μ) = r := by
  have := nonempty_of_isProbabilityMeasure μ
  obtain ⟨b, hb, lb⟩ := build_transform hc (fun _ ↦ 0) (Classical.arbitrary E) 0
    (fun y ↦ by rw [sub_zero]; apply hn)
  have h : ∀ x, IsGLB (range fun y ↦ c (x, y)) (b x) := by
    intro x
    simpa using hb x
  have ib : Integrable b μ := by
    rw [← hp.1]
    apply (integrable_map_measure lb.continuous.aestronglyMeasurable
      measurable_fst.aemeasurable).mpr
    apply hi.mono' (lb.continuous.measurable.comp measurable_fst).aestronglyMeasurable
    filter_upwards with z
    have bn : 0 ≤ b z.1 := (h z.1).2 (by rintro _ ⟨y, rfl⟩; apply hn)
    rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg bn]
    exact (h z.1).1 (mem_range_self z.2)
  let a := (r + ∫ x, b x ∂μ) / 2
  refine ⟨a, fun x ↦ b x - a, ib.sub (integrable_const a), ?_, ?_⟩
  · intro x
    constructor
    · rintro _ ⟨y, rfl⟩
      exact sub_le_sub_right ((h x).1 (mem_range_self y)) a
    · intro z hz
      rw [le_sub_iff_add_le]
      apply (h x).2
      rintro _ ⟨y, rfl⟩
      exact le_sub_iff_add_le.mp (hz (mem_range_self y))
  · rw [integral_sub ib (integrable_const a), integral_const, integral_const]
    simp [a]
    ring

end

def shift (x : ℝ) := x + 1
def lineCost (z : ℝ × ℝ) := dist z.1 z.2
def graph (x : ℝ) := (x, shift x)

lemma shift_meas : Measurable shift := by unfold shift; fun_prop
lemma graph_meas : Measurable graph := measurable_id.prodMk shift_meas

lemma line_lip : LipschitzWith 2 lineCost := by
  apply LipschitzWith.of_le_add_mul
  intro x y
  rw [Prod.dist_eq]
  norm_num [lineCost]
  linarith [dist_triangle x.1 y.1 x.2, dist_triangle y.1 y.2 x.2,
    dist_comm y.2 x.2, le_max_left (dist x.1 y.1) (dist x.2 y.2),
    le_max_right (dist x.1 y.1) (dist x.2 y.2)]

@[simp] lemma graph_cost (x : ℝ) : lineCost (graph x) = 1 := by
  simp [lineCost, graph, shift]

def clip (n : ℕ) (x : ℝ) := min (max x (-n : ℝ)) n

lemma clip_lip (n : ℕ) : LipschitzWith 1 (clip n) :=
  (LipschitzWith.id.max_const (-n : ℝ)).min_const n

lemma clip_int (n : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] : Integrable (clip n) μ := by
  apply Integrable.of_bound (clip_lip n).continuous.aestronglyMeasurable n
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨le_min (le_max_right _ _) (by linarith [Nat.cast_nonneg (α := ℝ) n]),
    min_le_right _ _⟩

lemma clip_eventual (x : ℝ) : ∀ᶠ n : ℕ in atTop, clip n x = x := by
  obtain ⟨n, hn⟩ := exists_nat_gt |x|
  filter_upwards [eventually_ge_atTop n] with k hk
  have h : |x| ≤ (k : ℝ) := hn.le.trans (by exact_mod_cast hk)
  rw [clip, max_eq_left (abs_le.mp h).1, min_eq_left (abs_le.mp h).2]

lemma clip_limit (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Tendsto (fun n ↦ ∫ x, clip n (shift x) - clip n x ∂μ) atTop (𝓝 1) := by
  have h := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n x ↦ clip n (shift x) - clip n x)
    (f := fun _ ↦ (1 : ℝ)) (fun _ ↦ 1)
    (fun n ↦ (((clip_lip n).continuous.measurable.comp shift_meas).sub
      (clip_lip n).continuous.measurable).aestronglyMeasurable)
    (integrable_const _) (by
      intro n
      filter_upwards with x
      have b := (clip_lip n).dist_le_mul (shift x) x
      rw [← dist_eq_norm]
      simpa [shift, Real.dist_eq] using b)
    (by
      filter_upwards with x
      apply tendsto_const_nhds.congr'
      filter_upwards [clip_eventual x, clip_eventual (shift x)] with n a b
      rw [b, a, shift]
      ring)
  simpa using h

lemma graph_plan (μ : Measure ℝ) : Plan μ (μ.map shift) (μ.map graph) := by
  constructor
  · rw [Measure.map_map measurable_fst graph_meas]
    exact Measure.map_id
  · rw [Measure.map_map measurable_snd graph_meas]
    rfl

lemma graph_int (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Integrable lineCost (μ.map graph) := by
  apply (integrable_map_measure line_lip.continuous.aestronglyMeasurable
    graph_meas.aemeasurable).mpr
  simp [Function.comp_def]

lemma graph_one (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∫ z, lineCost z ∂μ.map graph) = 1 := by
  rw [integral_map graph_meas.aemeasurable line_lip.continuous.aestronglyMeasurable]
  simp

lemma graph_optimal (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Optimal μ (μ.map shift) lineCost (μ.map graph) := by
  refine ⟨graph_plan μ, graph_int μ, ?_⟩
  intro Q hQ ic
  rw [graph_one]
  refine le_of_tendsto (clip_limit μ) (Eventually.of_forall fun n ↦ ?_)
  have : IsProbabilityMeasure (μ.map shift) :=
    (Measure.isProbabilityMeasure_map_iff shift_meas.aemeasurable).mpr inferInstance
  have h := clip_int n (μ.map shift)
  obtain ⟨i, e⟩ := int_fst hQ (clip_int n μ)
  obtain ⟨j, f⟩ := int_snd hQ h
  have ht : Integrable (fun x ↦ clip n (shift x)) μ := h.comp_measurable shift_meas
  rw [integral_sub ht (clip_int n μ),
    ← integral_map shift_meas.aemeasurable h.aestronglyMeasurable, ← f, ← e, ← integral_sub j i]
  apply integral_mono (j.sub i) ic
  intro z
  have b := (clip_lip n).dist_le_mul z.2 z.1
  rw [Real.dist_eq, dist_comm z.2 z.1, NNReal.coe_one, one_mul] at b
  exact (le_abs_self _).trans b

lemma cauchy_infinite : ¬ Integrable (fun x : ℝ ↦ x) (cauchyMeasure 0 1) := by
  intro hi
  rw [cauchyMeasure_of_scale_ne_zero _ one_ne_zero] at hi
  have h := (integrable_withDensity_iff_integrable_smul'
    (measurable_cauchyPDF 0 1)
    (Eventually.of_forall fun x ↦ ENNReal.ofReal_lt_top)).mp hi
  apply not_integrableOn_Ioi_inv (a := 1)
  apply (h.const_mul (2 * Real.pi)).integrableOn.mono'
    (measurable_id.inv.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx1 : 1 < x := hx
  have hx0 : 0 < x := by linarith
  change ‖x⁻¹‖ ≤ 2 * Real.pi * ((cauchyPDF 0 1 x).toReal • x)
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx0), cauchyPDF_def,
    ENNReal.toReal_ofReal (cauchyPDF_pos 0 one_ne_zero x).le,
    smul_eq_mul, cauchyPDFReal_def]
  norm_num
  have hπ := Real.pi_pos
  field_simp
  nlinarith

lemma volume_of_cauchy {p : ℝ → Prop} (hp : ∀ᵐ x ∂cauchyMeasure 0 1, p x) :
    ∀ᵐ x ∂(volume : Measure ℝ), p x := by
  rw [cauchyMeasure_of_scale_ne_zero _ one_ne_zero,
    ae_withDensity_iff (measurable_cauchyPDF 0 1)] at hp
  filter_upwards [hp] with x hx
  exact hx (ENNReal.ofReal_pos.mpr (cauchyPDF_pos 0 one_ne_zero x)).ne'

lemma affine_source {v u : ℝ → ℝ} (ht : Transform lineCost v u)
    (he : ∀ x, 1 - u x = v (shift x)) :
    ∀ x : ℝ, u x + x = u 0 := by
  have ineq : ∀ x y, x < y + 1 → u x + x ≤ u y + y := by
    intro x y h
    have a : u x ≤ lineCost (x, shift y) - v (shift y) :=
      (ht x).1 (mem_range_self (shift y))
    rw [← he y, lineCost, shift, Real.dist_eq, abs_of_neg (by linarith : x - (y + 1) < 0)] at a
    linarith
  have h : IsLocallyConstant (fun x ↦ u x + x) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    exact le_antisymm (ineq y x (by linarith)) (ineq x y (by linarith))
  intro x
  simpa using h.apply_eq_of_preconnectedSpace x 0

lemma shift_necessity (μ : Measure ℝ) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (L : ℝ≥0) (hm : Attains μ (μ.map shift) lineCost 1 L) :
    Integrable (fun x ↦ x) μ ∧ 1 ≤ L := by
  obtain ⟨v, u, hv, iv, iu, ht, he⟩ := hm
  have hu := transform_lip line_lip ht
  have hc := contact (graph_plan μ) (graph_int μ) iu iv ht (he.trans (graph_one μ).symm)
  have heq : ∀ᵐ x ∂μ, 1 - u x = v (shift x) := by
    filter_upwards [ae_of_ae_map graph_meas.aemeasurable hc] with x hx
    rw [graph_cost] at hx
    exact hx
  have hv' : Continuous (fun x ↦ v (shift x)) :=
    hv.continuous.comp (by unfold shift; fun_prop)
  have h := Measure.eq_of_ae_eq (f := fun x ↦ 1 - u x) (g := fun x ↦ v (shift x))
    heq (continuous_const.sub hu.continuous) hv'
  have e := affine_source ht (congrFun h)
  constructor
  · apply ((integrable_const (u 0)).sub iu).congr
    filter_upwards with x
    change u 0 - u x = x
    linarith [e x]
  · have b := hv.dist_le_mul (shift 1) (shift 0)
    rw [Real.dist_eq, ← congrFun h 1, ← congrFun h 0] at b
    have d : dist (shift 1) (shift 0) = 1 := by norm_num [shift, Real.dist_eq]
    rw [d, mul_one] at b
    have hL : (1 : ℝ) ≤ L := by linarith [(abs_le.mp b).2, e 1]
    exact_mod_cast hL

lemma shift_suffices (μ : Measure ℝ) [IsProbabilityMeasure μ] (L : ℝ≥0)
    (hi : Integrable (fun x ↦ x) μ) (hl : 1 ≤ L) :
    Attains μ (μ.map shift) lineCost 1 L := by
  refine ⟨fun y ↦ y, fun x ↦ -x, LipschitzWith.id.weaken hl, ?_, hi.neg, ?_, ?_⟩
  · apply (integrable_map_measure measurable_id.aestronglyMeasurable
      shift_meas.aemeasurable).mpr
    exact hi.add (integrable_const 1)
  · intro x
    constructor
    · rintro _ ⟨y, rfl⟩
      change -x ≤ lineCost (x, y) - y
      rw [lineCost, Real.dist_eq]
      linarith [neg_le_abs (x - y)]
    · intro z hz
      have h : z ≤ lineCost (x, x) - x := hz (mem_range_self x)
      simpa [lineCost] using h
  · rw [integral_map (f := fun y : ℝ ↦ y) shift_meas.aemeasurable
      measurable_id.aestronglyMeasurable]
    change (∫ x, shift x ∂μ) + (∫ x, -x ∂μ) = 1
    unfold shift
    rw [integral_add hi (integrable_const _), integral_neg]
    simp

lemma no_potential :
    ¬ ∃ L, Attains (cauchyMeasure 0 1) ((cauchyMeasure 0 1).map shift) lineCost 1 L := by
  have ha : ae (volume : Measure ℝ) ≤ ae (cauchyMeasure 0 1) :=
    fun _ h ↦ volume_of_cauchy h
  have : (cauchyMeasure 0 1).IsOpenPosMeasure :=
    ha.absolutelyContinuous_of_ae.isOpenPosMeasure
  rintro ⟨L, h⟩
  exact cauchy_infinite (shift_necessity _ L h).1

end OMA.P_mo_476392

open OMA.P_mo_476392

theorem OMA.solution : type_of% @OMA.S_mo_476392.main := by
  constructor
  · intro E _ _ _ _ μ ν _ _ c L hn hc P h
    have H := build_pair hc h.1 h.2.1
    refine ⟨printed hc hn h.1 h.2.1, ⟨?_, ?_⟩, H⟩
    · rintro ⟨M, hM⟩
      exact test_of_attains h.1 h.2.1 hM
    · intro ht
      obtain ⟨v, w, lv, _, iv, iw, hv, he⟩ := H ht
      exact ⟨L, v, w, lv, iv, iw, hv, he⟩
  · constructor
    · intro μ _ _
      exact ⟨graph_optimal μ, graph_one μ, fun L ↦
        ⟨shift_necessity μ L, fun h ↦ shift_suffices μ L h.1 h.2⟩⟩
    · refine ⟨?_, line_lip, graph_optimal _, graph_one _, no_potential⟩
      exact (Measure.isProbabilityMeasure_map_iff shift_meas.aemeasurable).mpr inferInstance

end
