import OMAStatements.S_mo_245089

open MeasureTheory Set Metric Filter Topology
open OMA.S_mo_245089

namespace OMA_mo_245089_Proof

/-- Coordinate directional derivative, definitionally equal to the statement's component derivative. -/
private noncomputable def dCoord (i : Fin 3) (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- Standard cross product on `Fin 3 → ℝ`. -/
private def cross (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

private lemma dot_cross_right (u z w : Fin 3 → ℝ) :
    dot u (cross z w) = dot (cross u z) w := by
  simp only [dot, cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma dot_add_right (u v w : Fin 3 → ℝ) :
    dot u (v + w) = dot u v + dot u w := by
  simp only [dot, Pi.add_apply]; ring

private lemma dot_smul_left (c : ℝ) (u v : Fin 3 → ℝ) :
    dot (c • u) v = c * dot u v := by
  simp only [dot, Pi.smul_apply, smul_eq_mul]; ring

private lemma dot_smul_right (c : ℝ) (u v : Fin 3 → ℝ) :
    dot u (c • v) = c * dot u v := by
  simp only [dot, Pi.smul_apply, smul_eq_mul]; ring

private lemma dot_zero_right (u : Fin 3 → ℝ) : dot u 0 = 0 := by simp [dot]

private lemma cross_smul_left (c : ℝ) (u v : Fin 3 → ℝ) :
    cross (c • u) v = c • cross u v := by
  ext i; fin_cases i <;> simp [cross] <;> ring

private lemma cross_zero_right (u : Fin 3 → ℝ) : cross u 0 = 0 := by
  ext i; fin_cases i <;> simp [cross]

private lemma abs_coord_le_norm (u : Fin 3 → ℝ) (i : Fin 3) : |u i| ≤ ‖u‖ := by
  simpa [Real.norm_eq_abs] using norm_le_pi_norm u i

private lemma norm_cross_le (u v : Fin 3 → ℝ) : ‖cross u v‖ ≤ 2 * ‖u‖ * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · simp only [cross, Matrix.cons_val_zero]
    calc |u 1 * v 2 - u 2 * v 1| ≤ |u 1 * v 2| + |u 2 * v 1| := abs_sub _ _
      _ = |u 1| * |v 2| + |u 2| * |v 1| := by rw [abs_mul, abs_mul]
      _ ≤ ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ := by gcongr <;> exact abs_coord_le_norm _ _
      _ = 2 * ‖u‖ * ‖v‖ := by ring
  · simp only [cross, Matrix.cons_val_one]
    calc |u 2 * v 0 - u 0 * v 2| ≤ |u 2 * v 0| + |u 0 * v 2| := abs_sub _ _
      _ = |u 2| * |v 0| + |u 0| * |v 2| := by rw [abs_mul, abs_mul]
      _ ≤ ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ := by gcongr <;> exact abs_coord_le_norm _ _
      _ = 2 * ‖u‖ * ‖v‖ := by ring
  · simp only [cross, Matrix.cons_val]
    calc |u 0 * v 1 - u 1 * v 0| ≤ |u 0 * v 1| + |u 1 * v 0| := abs_sub _ _
      _ = |u 0| * |v 1| + |u 1| * |v 0| := by rw [abs_mul, abs_mul]
      _ ≤ ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ := by gcongr <;> exact abs_coord_le_norm _ _
      _ = 2 * ‖u‖ * ‖v‖ := by ring

private lemma abs_dot_le (u v : Fin 3 → ℝ) : |dot u v| ≤ 3 * ‖u‖ * ‖v‖ := by
  unfold dot
  calc |u 0 * v 0 + u 1 * v 1 + u 2 * v 2|
      ≤ |u 0 * v 0 + u 1 * v 1| + |u 2 * v 2| := abs_add_le _ _
    _ ≤ |u 0 * v 0| + |u 1 * v 1| + |u 2 * v 2| := by gcongr; exact abs_add_le _ _
    _ = |u 0| * |v 0| + |u 1| * |v 1| + |u 2| * |v 2| := by simp only [abs_mul]
    _ ≤ ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ := by gcongr <;> exact abs_coord_le_norm _ _
    _ = 3 * ‖u‖ * ‖v‖ := by ring

private lemma continuous_cross :
    Continuous (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => cross p.1 p.2) := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp only [cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    fun_prop

private lemma continuous_dot :
    Continuous (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => dot p.1 p.2) := by
  unfold dot; fun_prop

private noncomputable def dotCLM (u : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  u 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0 +
  u 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1 +
  u 2 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2

private lemma dotCLM_apply (u v : Fin 3 → ℝ) : dotCLM u v = dot u v := by
  simp [dotCLM, dot]

private lemma integral_dot_const_left {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : Fin 3 → ℝ) {F : α → Fin 3 → ℝ} (hF : Integrable F μ) :
    ∫ a, dot u (F a) ∂μ = dot u (∫ a, F a ∂μ) := by
  simp_rw [← dotCLM_apply]
  exact (dotCLM u).integral_comp_comm hF

private lemma integral_dot_const_right {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : α → Fin 3 → ℝ} (v : Fin 3 → ℝ) (hF : Integrable F μ) :
    ∫ a, dot (F a) v ∂μ = dot (∫ a, F a ∂μ) v := by
  have hcomm : ∀ u : Fin 3 → ℝ, dot u v = dot v u := fun u => by simp [dot]; ring
  simp_rw [hcomm]
  exact integral_dot_const_left v hF

private lemma eval_integral_fin3 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : α → Fin 3 → ℝ} (hF : Integrable F μ) (i : Fin 3) :
    (∫ a, F a ∂μ) i = ∫ a, F a i ∂μ := by
  simpa using ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).integral_comp_comm hF).symm

private lemma setIntegral_eq_of_subset_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t)
    {f : α → E} (hf : ∀ x ∈ t, x ∉ s → f x = 0) :
    ∫ x in t, f x ∂μ = ∫ x in s, f x ∂μ := by
  rw [← integral_indicator ht, ← integral_indicator hs]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hxs : x ∈ s
  · simp [Set.indicator_of_mem hxs, Set.indicator_of_mem (hst hxs)]
  · rw [Set.indicator_of_notMem hxs]
    by_cases hxt : x ∈ t
    · rw [Set.indicator_of_mem hxt, hf x hxt hxs]
    · rw [Set.indicator_of_notMem hxt]

private def subLeftEquiv (y : Fin 3 → ℝ) : (Fin 3 → ℝ) ≃ᵐ (Fin 3 → ℝ) where
  toFun := fun a => y - a
  invFun := fun a => y - a
  left_inv := fun a => sub_sub_cancel y a
  right_inv := fun a => sub_sub_cancel y a
  measurable_toFun := by dsimp; fun_prop
  measurable_invFun := by dsimp; fun_prop

private lemma mp_sub_left (y : Fin 3 → ℝ) :
    MeasurePreserving (subLeftEquiv y) volume volume := by
  have h1 : (subLeftEquiv y : (Fin 3 → ℝ) → (Fin 3 → ℝ)) =
      (fun a => y + a) ∘ (fun a => -a) := by
    ext a; simp [subLeftEquiv, sub_eq_add_neg]
  rw [h1]
  exact (measurePreserving_add_left volume y).comp (Measure.measurePreserving_neg volume)

private lemma integrable_comp_sub_left {F : Type*} [NormedAddCommGroup F]
    {f : (Fin 3 → ℝ) → F} (hf : Integrable f volume) (y : Fin 3 → ℝ) :
    Integrable (fun a : Fin 3 → ℝ => f (y - a)) volume :=
  ((mp_sub_left y).integrable_comp_emb (subLeftEquiv y).measurableEmbedding).mpr hf

private lemma integral_sub_left_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : (Fin 3 → ℝ) → F) (y : Fin 3 → ℝ) :
    ∫ a : Fin 3 → ℝ, f (y - a) = ∫ a : Fin 3 → ℝ, f a :=
  (mp_sub_left y).integral_comp' f

private def subProdEquiv : (Fin 3 → ℝ) × (Fin 3 → ℝ) ≃ᵐ (Fin 3 → ℝ) × (Fin 3 → ℝ) where
  toFun := fun p => (p.1 - p.2, p.2)
  invFun := fun p => (p.1 + p.2, p.2)
  left_inv := fun ⟨_, _⟩ => by simp
  right_inv := fun ⟨_, _⟩ => by simp
  measurable_toFun := by dsimp; fun_prop
  measurable_invFun := by dsimp; fun_prop

private def addProdEquiv : (Fin 3 → ℝ) × (Fin 3 → ℝ) ≃ᵐ (Fin 3 → ℝ) × (Fin 3 → ℝ) where
  toFun := fun p => (p.1 + p.2, p.2)
  invFun := fun p => (p.1 - p.2, p.2)
  left_inv := fun ⟨_, _⟩ => by simp
  right_inv := fun ⟨_, _⟩ => by simp
  measurable_toFun := by dsimp; fun_prop
  measurable_invFun := by dsimp; fun_prop

/-- Convex join of two sets `A` and `B`. -/
private def segJoin (A B : Set (Fin 3 → ℝ)) : Set (Fin 3 → ℝ) :=
  (fun p : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) => (1 - p.1) • p.2.1 + p.1 • p.2.2) ''
    (Icc (0 : ℝ) 1 ×ˢ (A ×ˢ B))

private lemma isCompact_segJoin {A B : Set (Fin 3 → ℝ)} (hA : IsCompact A) (hB : IsCompact B) :
    IsCompact (segJoin A B) :=
  (isCompact_Icc.prod (hA.prod hB)).image (by fun_prop)

private lemma segJoin_subset_of_convex {Ω A B : Set (Fin 3 → ℝ)} (hΩ : Convex ℝ Ω)
    (hA : A ⊆ Ω) (hB : B ⊆ Ω) : segJoin A B ⊆ Ω := by
  rintro _ ⟨⟨l, a, b⟩, ⟨hl, ha, hb⟩, rfl⟩
  exact hΩ (hA ha) (hB hb) (by linarith [hl.2]) hl.1 (by ring)

private lemma right_subset_segJoin {A B : Set (Fin 3 → ℝ)} (hA : A.Nonempty) :
    B ⊆ segJoin A B := by
  intro b hb
  rcases hA with ⟨a, ha⟩
  exact ⟨(1, a, b), ⟨⟨zero_le_one, le_rfl⟩, ha, hb⟩, by simp⟩

private lemma mem_segJoin_of_pos_t {A B : Set (Fin 3 → ℝ)} {a b : Fin 3 → ℝ} {t : ℝ}
    (ht : 0 < t) (ha : a ∈ A) (hb : b ∈ B) :
    (1 / (1 + t)) • a + (t / (1 + t)) • b ∈ segJoin A B := by
  have h1t : 0 < 1 + t := by linarith
  refine ⟨(t / (1 + t), a, b), ⟨⟨by positivity, (div_le_one h1t).mpr (by linarith)⟩, ha, hb⟩, ?_⟩
  have hsub : 1 - t / (1 + t) = 1 / (1 + t) := by field_simp [h1t.ne']; ring
  dsimp only; rw [hsub]

/-! Measure-zero hyperplanes and `L¹` dominating functions -/

private lemma ae_coord_ne (c : Fin 3 → ℝ) (i : Fin 3) :
    ∀ᵐ z : Fin 3 → ℝ ∂volume, z i ≠ c i := by
  have hsub : (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)) ≠ ⊤ := by
    intro htop
    have hmem : (Pi.single i (1 : ℝ)) ∈
        LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) := by
      rw [htop]; trivial
    simp [LinearMap.mem_ker] at hmem
  have hker0 : volume (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) :
      Set (Fin 3 → ℝ)) = 0 :=
    Measure.addHaar_submodule volume _ hsub
  have hset : {z : Fin 3 → ℝ | z i = c i} =
      (fun z => z - c) ⁻¹' (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) :
        Set (Fin 3 → ℝ)) := by
    ext z; simp [LinearMap.mem_ker, sub_eq_zero]
  rw [ae_iff]
  simp only [not_not]
  rw [show {z : Fin 3 → ℝ | z i = c i} = _ from hset]
  have hmp : MeasurePreserving (fun z : Fin 3 → ℝ => z - c) volume volume :=
    measurePreserving_sub_right volume c
  rw [hmp.measure_preimage (Submodule.closed_of_finiteDimensional _).measurableSet.nullMeasurableSet]
  exact hker0

private lemma ae_all_coords_ne_zero :
    ∀ᵐ z : Fin 3 → ℝ ∂volume, ∀ i : Fin 3, z i ≠ 0 := by
  filter_upwards [ae_coord_ne 0 0, ae_coord_ne 0 1, ae_coord_ne 0 2] with z h0 h1 h2 i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma integrable_abs_rpow_neg_two_thirds (D : ℝ) :
    Integrable (Set.indicator (Icc (-D) D) (fun t : ℝ => |t| ^ (-(2 : ℝ) / 3))) volume := by
  by_cases hD : D < 0
  · rw [Icc_eq_empty (by linarith), Set.indicator_empty]
    exact integrable_zero _ _ _
  push_neg at hD
  have hpos : IntegrableOn (fun t : ℝ => |t| ^ (-(2 : ℝ) / 3)) (Icc 0 D) volume := by
    have hint : IntervalIntegrable (fun t : ℝ => t ^ (-(2 : ℝ) / 3)) volume 0 D :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hD] at hint
    have hIcc : IntegrableOn (fun t : ℝ => t ^ (-(2 : ℝ) / 3)) (Icc 0 D) volume :=
      (integrableOn_Icc_iff_integrableOn_Ioc).mpr hint
    refine hIcc.congr_fun (fun t ht => ?_) measurableSet_Icc
    rw [abs_of_nonneg ht.1]
  have hneg : IntegrableOn (fun t : ℝ => |t| ^ (-(2 : ℝ) / 3)) (Icc (-D) 0) volume := by
    have h1 : Integrable (Set.indicator (Icc 0 D) (fun t : ℝ => |t| ^ (-(2 : ℝ) / 3))) volume :=
      hpos.integrable_indicator measurableSet_Icc
    let eNeg : ℝ ≃ᵐ ℝ :=
      { toFun := fun t => -t, invFun := fun t => -t,
        left_inv := neg_neg, right_inv := neg_neg,
        measurable_toFun := by dsimp; fun_prop, measurable_invFun := by dsimp; fun_prop }
    have hmp : MeasurePreserving eNeg volume volume := Measure.measurePreserving_neg volume
    have h2 : Integrable (fun t : ℝ => Set.indicator (Icc 0 D) (fun s : ℝ => |s| ^ (-(2 : ℝ) / 3)) (-t)) volume :=
      (hmp.integrable_comp_emb eNeg.measurableEmbedding).mpr h1
    rw [← integrable_indicator_iff measurableSet_Icc]
    refine h2.congr (ae_of_all _ fun t => ?_)
    by_cases ht : t ∈ Icc (-D) 0
    · have hnt : -t ∈ Icc 0 D := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      simp [Set.indicator_of_mem ht, Set.indicator_of_mem hnt]
    · have hnt : -t ∉ Icc 0 D := fun h => ht ⟨by linarith [h.2], by linarith [h.1]⟩
      simp [Set.indicator_of_notMem ht, Set.indicator_of_notMem hnt]
  have hunion : Icc (-D) 0 ∪ Icc 0 D = Icc (-D) D := Icc_union_Icc_eq_Icc (by linarith) hD
  have hfull : IntegrableOn (fun t : ℝ => |t| ^ (-(2 : ℝ) / 3)) (Icc (-D) D) volume := by
    rw [← hunion]; exact hneg.union hpos
  exact hfull.integrable_indicator measurableSet_Icc

private noncomputable def dom3 (D : ℝ) (z : Fin 3 → ℝ) : ℝ :=
  ∏ i : Fin 3, Set.indicator (Icc (-D) D) (fun t : ℝ => |t| ^ (-(2 : ℝ) / 3)) (z i)

private lemma dom3_nonneg (D : ℝ) (z : Fin 3 → ℝ) : 0 ≤ dom3 D z := by
  refine Finset.prod_nonneg fun i _ => ?_
  by_cases hi : z i ∈ Icc (-D) D
  · rw [Set.indicator_of_mem hi]; positivity
  · rw [Set.indicator_of_notMem hi]

private lemma integrable_dom3 (D : ℝ) : Integrable (dom3 D) volume :=
  Integrable.fintype_prod (fun _ => integrable_abs_rpow_neg_two_thirds D)

private lemma inv_norm_sq_le_dom3 {D : ℝ} {z : Fin 3 → ℝ} (hz : ∀ i : Fin 3, z i ≠ 0)
    (hD : ‖z‖ ≤ D) : (‖z‖ ^ 2)⁻¹ ≤ dom3 D z := by
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (abs_pos.mpr (hz 0)) (abs_coord_le_norm z 0)
  have hmem : ∀ i : Fin 3, z i ∈ Icc (-D) D := fun i => abs_le.mp ((abs_coord_le_norm z i).trans hD)
  unfold dom3
  have hprod : ∏ i : Fin 3,
      Set.indicator (Icc (-D) D) (fun t : ℝ => |t| ^ (-(2 : ℝ) / 3)) (z i) =
      ∏ i : Fin 3, |z i| ^ (-(2 : ℝ) / 3) :=
    Finset.prod_congr rfl fun i _ => Set.indicator_of_mem (hmem i) _
  rw [hprod]
  have hle : ∀ i : Fin 3, ‖z‖ ^ (-(2 : ℝ) / 3) ≤ |z i| ^ (-(2 : ℝ) / 3) := fun i =>
    Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (hz i)) (abs_coord_le_norm z i) (by norm_num)
  calc (‖z‖ ^ 2)⁻¹ = ‖z‖ ^ (-(2 : ℝ)) := by rw [Real.rpow_neg hz_pos.le, Real.rpow_two]
    _ = ∏ _i : Fin 3, ‖z‖ ^ (-(2 : ℝ) / 3) := by
        rw [Fin.prod_univ_three, ← Real.rpow_add hz_pos, ← Real.rpow_add hz_pos]
        congr 1; norm_num
    _ ≤ ∏ i : Fin 3, |z i| ^ (-(2 : ℝ) / 3) :=
        Finset.prod_le_prod (fun _ _ => by positivity) (fun i _ => hle i)

private noncomputable def dom4 (D : ℝ) (p : (Fin 3 → ℝ) × ℝ) : ℝ :=
  if 0 < p.2 ∧ (1 + p.2) * ‖p.1‖ ≤ D then (1 + p.2) ^ 2 * ‖p.1‖ else 0

private lemma dom4_nonneg (D : ℝ) (p : (Fin 3 → ℝ) × ℝ) : 0 ≤ dom4 D p := by
  unfold dom4; split_ifs <;> positivity

private lemma integrable_dom4 (D : ℝ) (hD : 0 ≤ D) :
    Integrable (dom4 D) (volume.prod volume) := by
  have hset : MeasurableSet {p : (Fin 3 → ℝ) × ℝ | 0 < p.2 ∧ (1 + p.2) * ‖p.1‖ ≤ D} :=
    MeasurableSet.inter (measurableSet_lt measurable_const measurable_snd)
      (measurableSet_le ((measurable_const.add measurable_snd).mul measurable_fst.norm) measurable_const)
  have hmeas : AEStronglyMeasurable (dom4 D) (volume.prod volume) :=
    (Measurable.ite hset (((measurable_const.add measurable_snd).pow_const 2).mul measurable_fst.norm)
      measurable_const).aestronglyMeasurable
  rw [integrable_prod_iff hmeas]
  have hslice : ∀ z : Fin 3 → ℝ, (∀ i : Fin 3, z i ≠ 0) →
      Integrable (fun t : ℝ => dom4 D (z, t)) volume ∧
      ∫ t : ℝ, ‖dom4 D (z, t)‖ ≤ D ^ 3 * dom3 D z := by
    intro z hz
    have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (abs_pos.mpr (hz 0)) (abs_coord_le_norm z 0)
    by_cases hzD : ‖z‖ ≤ D
    · have hdom_le : ∀ t : ℝ, ‖dom4 D (z, t)‖ ≤
          Set.indicator (Ioc 0 (D / ‖z‖)) (fun _ => D ^ 2 / ‖z‖) t := by
        intro t
        rw [Real.norm_of_nonneg (dom4_nonneg D (z, t))]
        unfold dom4
        split_ifs with h
        · have ht_le : t ≤ D / ‖z‖ := by rw [le_div_iff₀ hz_pos]; linarith [h.2, hz_pos]
          rw [Set.indicator_of_mem (show t ∈ Ioc 0 (D / ‖z‖) from ⟨h.1, ht_le⟩)]
          have h1t : 1 + t ≤ D / ‖z‖ := (le_div_iff₀ hz_pos).mpr h.2
          have hsq : (1 + t) ^ 2 ≤ (D / ‖z‖) ^ 2 := by nlinarith [h.1]
          calc (1 + t) ^ 2 * ‖z‖ ≤ (D / ‖z‖) ^ 2 * ‖z‖ := by nlinarith [hz_pos]
            _ = D ^ 2 / ‖z‖ := by field_simp [hz_pos.ne']
        · by_cases hm : t ∈ Ioc 0 (D / ‖z‖)
          · rw [Set.indicator_of_mem hm]; positivity
          · rw [Set.indicator_of_notMem hm]
      have hind_int : Integrable (Set.indicator (Ioc 0 (D / ‖z‖)) (fun _ : ℝ => D ^ 2 / ‖z‖)) volume :=
        (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
      have hmeas_t : AEStronglyMeasurable (fun t : ℝ => dom4 D (z, t)) volume := by
        have hst : MeasurableSet {t : ℝ | 0 < t ∧ (1 + t) * ‖z‖ ≤ D} :=
          MeasurableSet.inter (measurableSet_lt measurable_const measurable_id)
            (measurableSet_le ((measurable_const.add measurable_id).mul measurable_const) measurable_const)
        have hm : Measurable (fun t : ℝ => dom4 D (z, t)) := by
          unfold dom4; dsimp only
          exact Measurable.ite hst
            (((measurable_const.add measurable_id).pow_const 2).mul measurable_const)
            measurable_const
        exact hm.aestronglyMeasurable
      have hint_t := hind_int.mono' hmeas_t (ae_of_all _ hdom_le)
      refine ⟨hint_t, ?_⟩
      calc ∫ t : ℝ, ‖dom4 D (z, t)‖
          ≤ ∫ t : ℝ, Set.indicator (Ioc 0 (D / ‖z‖)) (fun _ => D ^ 2 / ‖z‖) t :=
            integral_mono hint_t.norm hind_int hdom_le
        _ = (D / ‖z‖) * (D ^ 2 / ‖z‖) := by
            rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul,
              Real.volume_real_Ioc_of_le (by positivity), sub_zero]
        _ = D ^ 3 * (‖z‖ ^ 2)⁻¹ := by field_simp [hz_pos.ne']
        _ ≤ D ^ 3 * dom3 D z := by gcongr; exact inv_norm_sq_le_dom3 hz hzD
    · push_neg at hzD
      have hzero : ∀ t : ℝ, dom4 D (z, t) = 0 := by
        intro t; unfold dom4; rw [if_neg]; rintro ⟨ht, hle⟩
        have : ‖z‖ < (1 + t) * ‖z‖ := by nlinarith [hz_pos]
        linarith
      simp only [hzero, norm_zero, integral_zero]
      exact ⟨integrable_zero _ _ _, mul_nonneg (by positivity) (dom3_nonneg D z)⟩
  refine ⟨by filter_upwards [ae_all_coords_ne_zero] with z hz using (hslice z hz).1, ?_⟩
  refine ((integrable_dom3 D).const_mul (D ^ 3)).mono' hmeas.norm.integral_prod_right' ?_
  filter_upwards [ae_all_coords_ne_zero] with z hz
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact (hslice z hz).2

private lemma integrable_comp_sub_mul {u v : (Fin 3 → ℝ) → ℝ}
    (hu : Integrable u volume) (hv : Integrable v volume) :
    Integrable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => u (p.1 - p.2) * v p.2)
      (volume.prod volume) := by
  have hmp : MeasurePreserving subProdEquiv (volume.prod volume) (volume.prod volume) :=
    measurePreserving_sub_prod volume volume
  exact (hmp.integrable_comp_emb subProdEquiv.measurableEmbedding).mpr (hu.mul_prod hv)

/-! General smoothness of parametric integrals -/

set_option maxHeartbeats 400000 in
private lemma aestronglyMeasurable_fderiv_of_aestronglyMeasurable
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ψ : (Fin 3 → ℝ) → α → F}
    (hmeas : ∀ y, AEStronglyMeasurable (Ψ y) μ)
    (hdiff : ∀ a, Differentiable ℝ (fun y => Ψ y a)) (y : Fin 3 → ℝ) :
    AEStronglyMeasurable (fun a => fderiv ℝ (fun y' => Ψ y' a) y) μ := by
  have hcoord : ∀ i : Fin 3,
      AEStronglyMeasurable (fun a => fderiv ℝ (fun y' => Ψ y' a) y (Pi.single i 1)) μ := by
    intro i
    let seq : ℕ → α → F := fun n a =>
      ((n : ℝ) + 1) • (Ψ (y + ((n : ℝ) + 1)⁻¹ • Pi.single i 1) a - Ψ y a)
    have hseq_meas : ∀ n, AEStronglyMeasurable (seq n) μ := fun n =>
      ((hmeas _).sub (hmeas _)).const_smul _
    refine aestronglyMeasurable_of_tendsto_ae atTop hseq_meas (ae_of_all _ fun a => ?_)
    let e : Fin 3 → ℝ := Pi.single i 1
    have hfd : HasFDerivAt (fun y' => Ψ y' a) (fderiv ℝ (fun y' => Ψ y' a) y) (y + (0 : ℝ) • e) := by
      rw [zero_smul, add_zero]; exact (hdiff a y).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => y + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add y
    have hd := hfd.comp_hasDerivAt 0 hline
    have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
        Eventually.of_forall fun n => mem_Ioi.mpr (by positivity)⟩
    refine (hd.tendsto_slope_zero_right.comp hinv).congr fun n => ?_
    simp [seq, e, inv_inv]
  have hrep : ∀ a : α, fderiv ℝ (fun y' => Ψ y' a) y =
      ∑ i : Fin 3, ContinuousLinearMap.smulRight
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)
        (fderiv ℝ (fun y' => Ψ y' a) y (Pi.single i 1)) := by
    intro a; ext v
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
    have hvec : v = ∑ i : Fin 3, v i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hvec]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  have hsum : AEStronglyMeasurable (fun a =>
      ∑ i : Fin 3, ContinuousLinearMap.smulRight
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)
        (fderiv ℝ (fun y' => Ψ y' a) y (Pi.single i 1))) μ :=
    Finset.aestronglyMeasurable_sum (Finset.univ : Finset (Fin 3)) fun i _ =>
      (ContinuousLinearMap.smulRightL ℝ (Fin 3 → ℝ) F
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)).continuous.comp_aestronglyMeasurable
        (hcoord i)
  exact hsum.congr (ae_of_all _ fun a => (hrep a).symm)

private lemma contDiff_integral_of_iteratedFDeriv_bound
    {α : Type*} [MeasurableSpace α] {μ : Measure α} (n : ℕ) :
    ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (Ψ : (Fin 3 → ℝ) → α → F)
      (_hmeas : ∀ y, AEStronglyMeasurable (Ψ y) μ)
      (_hsmooth : ∀ a, ContDiff ℝ (⊤ : ℕ∞) (fun y => Ψ y a))
      (_hbound : ∀ k : ℕ, ∃ B : α → ℝ, Integrable B μ ∧
        ∀ y a, ‖iteratedFDeriv ℝ k (fun y' => Ψ y' a) y‖ ≤ B a),
      ContDiff ℝ (n : WithTop ℕ∞) (fun y => ∫ a, Ψ y a ∂μ) := by
  induction n with
  | zero =>
    intro F _ _ _ Ψ hmeas hsmooth hbound
    rw [Nat.cast_zero, contDiff_zero]
    rcases hbound 0 with ⟨B, hB_int, hB⟩
    refine continuous_of_dominated hmeas (fun y => ae_of_all _ fun a => ?_) hB_int
      (ae_of_all _ fun a => (hsmooth a).continuous)
    simpa [norm_iteratedFDeriv_zero] using hB y a
  | succ n ih =>
    intro F _ _ _ Ψ hmeas hsmooth hbound
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    let Ψ' : (Fin 3 → ℝ) → α → ((Fin 3 → ℝ) →L[ℝ] F) :=
      fun y a => fderiv ℝ (fun y' => Ψ y' a) y
    have hdiff_a : ∀ a, Differentiable ℝ (fun y => Ψ y a) :=
      fun a => (hsmooth a).differentiable (by simp)
    have hmeas' : ∀ y, AEStronglyMeasurable (Ψ' y) μ :=
      aestronglyMeasurable_fderiv_of_aestronglyMeasurable hmeas hdiff_a
    rcases hbound 0 with ⟨B0, hB0_int, hB0⟩
    rcases hbound 1 with ⟨B1, hB1_int, hB1⟩
    have hfderiv : ∀ y₀ : Fin 3 → ℝ,
        HasFDerivAt (fun y => ∫ a, Ψ y a ∂μ) (∫ a, Ψ' y₀ a ∂μ) y₀ := fun y₀ =>
      hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) univ_mem
        (Eventually.of_forall hmeas)
        (hB0_int.mono' (hmeas y₀) (ae_of_all _ fun a => by
          simpa [norm_iteratedFDeriv_zero] using hB0 y₀ a))
        (hmeas' y₀)
        (ae_of_all _ fun a y _ => by simpa [Ψ', norm_iteratedFDeriv_one] using hB1 y a)
        hB1_int
        (ae_of_all _ fun a y _ => (hdiff_a a y).hasFDerivAt)
    have hfderiv_eq : fderiv ℝ (fun y => ∫ a, Ψ y a ∂μ) = fun y => ∫ a, Ψ' y a ∂μ :=
      funext fun y₀ => (hfderiv y₀).fderiv
    refine ⟨fun y₀ => (hfderiv y₀).differentiableAt, by simp, ?_⟩
    rw [hfderiv_eq]
    refine ih Ψ' hmeas' (fun a => (hsmooth a).fderiv_right (by rw [ENat.coe_top_add_one])) (fun k => ?_)
    rcases hbound (k + 1) with ⟨Bk, hBk_int, hBk⟩
    exact ⟨Bk, hBk_int, fun y a => by simpa [Ψ', norm_iteratedFDeriv_fderiv] using hBk y a⟩

/-! Boundedness and support helpers -/

private lemma exists_bound_of_continuous_compact_supp {F : Type*} [NormedAddCommGroup F]
    {f : (Fin 3 → ℝ) → F} (hcont : Continuous f) (hsupp : HasCompactSupport f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖f x‖ ≤ M := by
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hC x hx).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_right _ _

private lemma iteratedFDeriv_eq_zero_of_notMem_tsupport {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : (Fin 3 → ℝ) → F} {x : Fin 3 → ℝ} (hx : x ∉ tsupport f) (k : ℕ) :
    iteratedFDeriv ℝ k f x = 0 := by
  have hev : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev k).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply]

private lemma exists_bound_iteratedFDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Fin 3 → ℝ) → F} (hsmooth : ContDiff ℝ (⊤ : ℕ∞) f) (hsupp : HasCompactSupport f)
    (k : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ M := by
  have hcont : Continuous (iteratedFDeriv ℝ k f) :=
    hsmooth.continuous_iteratedFDeriv (m := k) (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hC x hx).trans (le_max_left _ _)
  · rw [iteratedFDeriv_eq_zero_of_notMem_tsupport hx k, norm_zero]; exact le_max_right _ _

private lemma curl_eq_zero_of_notMem_tsupport {Φ : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {x : Fin 3 → ℝ} (hx : x ∉ tsupport Φ) : curl Φ x = 0 := by
  have hopen : IsOpen (tsupport Φ)ᶜ := (isClosed_tsupport Φ).isOpen_compl
  have hd : ∀ i j : Fin 3, dCoord i (fun y => Φ y j) x = 0 := by
    intro i j
    have hzero : (fun y => Φ y j) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
    unfold dCoord; rw [hzero.fderiv_eq]; simp
  ext k; fin_cases k
  · change dCoord 1 (fun y => Φ y 2) x - dCoord 2 (fun y => Φ y 1) x = 0; simp [hd]
  · change dCoord 2 (fun y => Φ y 0) x - dCoord 0 (fun y => Φ y 2) x = 0; simp [hd]
  · change dCoord 0 (fun y => Φ y 1) x - dCoord 1 (fun y => Φ y 0) x = 0; simp [hd]

private lemma grad_eq_zero_of_notMem_tsupport {φ : (Fin 3 → ℝ) → ℝ}
    {x : Fin 3 → ℝ} (hx : x ∉ tsupport φ) : grad φ x = 0 := by
  have hzero : φ =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  ext i; change dCoord i φ x = 0; unfold dCoord; rw [hzero.fderiv_eq]; simp

private lemma contDiff_curl {Φ : (Fin 3 → ℝ) → Fin 3 → ℝ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) :
    ContDiff ℝ (⊤ : ℕ∞) (curl Φ) := by
  have hcomp : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => dCoord i (fun y => Φ y j) x) := by
    intro i j
    have hΦj : ContDiff ℝ (⊤ : ℕ∞) (fun y => Φ y j) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).contDiff.comp hΦ
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.comp
      (hΦj.fderiv_right (by rw [ENat.coe_top_add_one]))
  rw [contDiff_pi]; intro k; fin_cases k
  · change ContDiff ℝ (⊤ : ℕ∞)
      (fun x => dCoord 1 (fun y => Φ y 2) x - dCoord 2 (fun y => Φ y 1) x)
    exact (hcomp 1 2).sub (hcomp 2 1)
  · change ContDiff ℝ (⊤ : ℕ∞)
      (fun x => dCoord 2 (fun y => Φ y 0) x - dCoord 0 (fun y => Φ y 2) x)
    exact (hcomp 2 0).sub (hcomp 0 2)
  · change ContDiff ℝ (⊤ : ℕ∞)
      (fun x => dCoord 0 (fun y => Φ y 1) x - dCoord 1 (fun y => Φ y 0) x)
    exact (hcomp 0 1).sub (hcomp 1 0)

private lemma tsupport_curl_subset {Φ : (Fin 3 → ℝ) → Fin 3 → ℝ} :
    tsupport (curl Φ) ⊆ tsupport Φ :=
  closure_minimal (fun _ hx => by by_contra h; exact hx (curl_eq_zero_of_notMem_tsupport h))
    (isClosed_tsupport Φ)

/-! 1D change of variables `s = 1 + t⁻¹` between `Ioi 0` and `Ioi 1` -/

private lemma integral_Ioi_one_eq_Ioi_zero (g : ℝ → ℝ) :
    ∫ s in Ioi (1 : ℝ), g s = ∫ t in Ioi (0 : ℝ), (t ^ 2)⁻¹ * g (1 + t⁻¹) := by
  let f : ℝ → ℝ := fun t => 1 + t⁻¹
  have himg : f '' Ioi (0 : ℝ) = Ioi (1 : ℝ) := by
    ext s; constructor
    · rintro ⟨t, ht, rfl⟩
      simp only [mem_Ioi] at ht ⊢
      have : 0 < t⁻¹ := inv_pos.mpr ht; linarith
    · intro hs; simp only [mem_Ioi] at hs
      exact ⟨(s - 1)⁻¹, mem_Ioi.mpr (inv_pos.mpr (sub_pos.mpr hs)), by simp only [f, inv_inv]; ring⟩
  have hinj : InjOn f (Ioi (0 : ℝ)) := by
    intro t₁ _ t₂ _ h; simp only [f, add_right_inj, inv_inj] at h; exact h
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt f (-(t ^ 2)⁻¹) (Ioi 0) t :=
    fun t ht => ((hasDerivAt_inv (ne_of_gt ht)).const_add 1).hasDerivWithinAt
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj g]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [smul_eq_mul, abs_neg, abs_of_nonneg (by positivity)]

/-! Pointwise vector calculus identity along rays -/

private lemma hasDerivAt_dot_ray {Φ : (Fin 3 → ℝ) → Fin 3 → ℝ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (a y : Fin 3 → ℝ) (i : Fin 3) (s : ℝ) :
    HasDerivAt
      (fun τ : ℝ => dot (y + τ • Pi.single i 1 - a) (Φ (a + s • (y + τ • Pi.single i 1 - a))))
      (Φ (a + s • (y - a)) i +
        s * (∑ j : Fin 3, (y j - a j) * dCoord i (fun w => Φ w j) (a + s • (y - a))))
      0 := by
  let e : Fin 3 → ℝ := Pi.single i 1
  let p : ℝ → Fin 3 → ℝ := fun τ => a + s • (y + τ • e - a)
  have hp0 : p 0 = a + s • (y - a) := by simp [p]
  have hdp : HasDerivAt p (s • e) 0 := by
    have h1 : HasDerivAt (fun τ : ℝ => y + τ • e - a) e 0 :=
      ((((hasDerivAt_id (0 : ℝ)).smul_const e).const_add y).sub_const a).congr_deriv (one_smul _ _)
    exact ((h1.const_smul s).const_add a)
  have hdΦj : ∀ j : Fin 3, HasDerivAt (fun τ : ℝ => Φ (p τ) j)
      (s * dCoord i (fun w => Φ w j) (a + s • (y - a))) 0 := by
    intro j
    have hΦj : Differentiable ℝ (fun w => Φ w j) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).contDiff.comp hΦ).differentiable
        (by simp)
    have hfd := (hΦj (p 0)).hasFDerivAt.comp_hasDerivAt 0 hdp
    rw [hp0, map_smul, smul_eq_mul] at hfd; exact hfd
  have hterm : ∀ j : Fin 3,
      HasDerivAt (fun τ : ℝ => (y + τ • e - a) j * Φ (p τ) j)
        (e j * Φ (a + s • (y - a)) j +
          (y j - a j) * (s * dCoord i (fun w => Φ w j) (a + s • (y - a)))) 0 := by
    intro j
    have hlin : HasDerivAt (fun τ : ℝ => (y + τ • e - a) j) (e j) 0 := by
      have h1 : (fun τ : ℝ => (y + τ • e - a) j) = fun τ => (y j - a j) + τ * e j := by
        ext τ; simp; ring
      rw [h1]
      exact (((hasDerivAt_id (0 : ℝ)).mul_const (e j)).const_add (y j - a j)).congr_deriv (one_mul _)
    exact (hlin.mul (hdΦj j)).congr_deriv (by simp [hp0])
  refine (((hterm 0).add (hterm 1)).add (hterm 2)).congr_deriv ?_
  rw [Fin.sum_univ_three]
  fin_cases i <;> simp [e] <;> ring

private lemma hasDerivAt_s_mul_Phi {Φ : (Fin 3 → ℝ) → Fin 3 → ℝ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (a y : Fin 3 → ℝ) (i : Fin 3) (s : ℝ) :
    HasDerivAt (fun r : ℝ => r * Φ (a + r • (y - a)) i)
      (Φ (a + s • (y - a)) i +
        s * (∑ j : Fin 3, (y j - a j) * dCoord j (fun w => Φ w i) (a + s • (y - a))))
      s := by
  have hp : HasDerivAt (fun r : ℝ => a + r • (y - a)) (y - a) s :=
    (((hasDerivAt_id s).smul_const (y - a)).const_add a).congr_deriv (one_smul _ _)
  have hΦi : Differentiable ℝ (fun w => Φ w i) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff.comp hΦ).differentiable
      (by simp)
  have hcomp := (hΦi (a + s • (y - a))).hasFDerivAt.comp_hasDerivAt s hp
  have hfd_expand : fderiv ℝ (fun w => Φ w i) (a + s • (y - a)) (y - a) =
      ∑ j : Fin 3, (y j - a j) * dCoord j (fun w => Φ w i) (a + s • (y - a)) := by
    have hvec : y - a = ∑ j : Fin 3, (y j - a j) • Pi.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have harg := congrArg (fderiv ℝ (fun w => Φ w i) (a + s • (y - a))) hvec
    rw [harg, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]; rfl
  rw [hfd_expand] at hcomp
  exact ((hasDerivAt_id s).mul hcomp).congr_deriv (by simp)

private lemma cross_curl_identity (Φ : (Fin 3 → ℝ) → Fin 3 → ℝ) (a y : Fin 3 → ℝ) (i : Fin 3)
    (s : ℝ) :
    (∑ j : Fin 3, (y j - a j) * dCoord i (fun w => Φ w j) (a + s • (y - a))) -
    (∑ j : Fin 3, (y j - a j) * dCoord j (fun w => Φ w i) (a + s • (y - a))) =
    (cross (y - a) (curl Φ (a + s • (y - a)))) i := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  fin_cases i
  · change ((y 0 - a 0) * dCoord 0 (fun w => Φ w 0) (a + s • (y - a)) +
      (y 1 - a 1) * dCoord 0 (fun w => Φ w 1) (a + s • (y - a)) +
      (y 2 - a 2) * dCoord 0 (fun w => Φ w 2) (a + s • (y - a))) -
      ((y 0 - a 0) * dCoord 0 (fun w => Φ w 0) (a + s • (y - a)) +
      (y 1 - a 1) * dCoord 1 (fun w => Φ w 0) (a + s • (y - a)) +
      (y 2 - a 2) * dCoord 2 (fun w => Φ w 0) (a + s • (y - a))) =
      (y 1 - a 1) * (dCoord 0 (fun w => Φ w 1) (a + s • (y - a)) -
        dCoord 1 (fun w => Φ w 0) (a + s • (y - a))) -
      (y 2 - a 2) * (dCoord 2 (fun w => Φ w 0) (a + s • (y - a)) -
        dCoord 0 (fun w => Φ w 2) (a + s • (y - a)))
    ring
  · change ((y 0 - a 0) * dCoord 1 (fun w => Φ w 0) (a + s • (y - a)) +
      (y 1 - a 1) * dCoord 1 (fun w => Φ w 1) (a + s • (y - a)) +
      (y 2 - a 2) * dCoord 1 (fun w => Φ w 2) (a + s • (y - a))) -
      ((y 0 - a 0) * dCoord 0 (fun w => Φ w 1) (a + s • (y - a)) +
      (y 1 - a 1) * dCoord 1 (fun w => Φ w 1) (a + s • (y - a)) +
      (y 2 - a 2) * dCoord 2 (fun w => Φ w 1) (a + s • (y - a))) =
      (y 2 - a 2) * (dCoord 1 (fun w => Φ w 2) (a + s • (y - a)) -
        dCoord 2 (fun w => Φ w 1) (a + s • (y - a))) -
      (y 0 - a 0) * (dCoord 0 (fun w => Φ w 1) (a + s • (y - a)) -
        dCoord 1 (fun w => Φ w 0) (a + s • (y - a)))
    ring
  · change ((y 0 - a 0) * dCoord 2 (fun w => Φ w 0) (a + s • (y - a)) +
      (y 1 - a 1) * dCoord 2 (fun w => Φ w 1) (a + s • (y - a)) +
      (y 2 - a 2) * dCoord 2 (fun w => Φ w 2) (a + s • (y - a))) -
      ((y 0 - a 0) * dCoord 0 (fun w => Φ w 2) (a + s • (y - a)) +
      (y 1 - a 1) * dCoord 1 (fun w => Φ w 2) (a + s • (y - a)) +
      (y 2 - a 2) * dCoord 2 (fun w => Φ w 2) (a + s • (y - a))) =
      (y 0 - a 0) * (dCoord 2 (fun w => Φ w 0) (a + s • (y - a)) -
        dCoord 0 (fun w => Φ w 2) (a + s • (y - a))) -
      (y 1 - a 1) * (dCoord 1 (fun w => Φ w 2) (a + s • (y - a)) -
        dCoord 2 (fun w => Φ w 1) (a + s • (y - a)))
    ring

/-! Bump function, kernel `K`, and potential `g` -/

private noncomputable def bumpFn (x₀ : Fin 3 → ℝ) (r : ℝ) (hr : 0 < r) : (Fin 3 → ℝ) → ℝ :=
  (ContDiffBump.mk (c := x₀) (r / 2) r (by positivity) (by linarith)).normed volume

private lemma bumpFn_contDiff {x₀ : Fin 3 → ℝ} {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ (⊤ : ℕ∞) (bumpFn x₀ r hr) :=
  ContDiffBump.contDiff_normed _

private lemma bumpFn_hasCompactSupport {x₀ : Fin 3 → ℝ} {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (bumpFn x₀ r hr) :=
  ContDiffBump.hasCompactSupport_normed _

private lemma bumpFn_tsupport {x₀ : Fin 3 → ℝ} {r : ℝ} (hr : 0 < r) :
    tsupport (bumpFn x₀ r hr) = closedBall x₀ r :=
  ContDiffBump.tsupport_normed_eq _

private lemma bumpFn_integral {x₀ : Fin 3 → ℝ} {r : ℝ} (hr : 0 < r) :
    ∫ a, bumpFn x₀ r hr a = 1 :=
  ContDiffBump.integral_normed _

private lemma bumpFn_integrable {x₀ : Fin 3 → ℝ} {r : ℝ} (hr : 0 < r) :
    Integrable (bumpFn x₀ r hr) volume :=
  ContDiffBump.integrable_normed _

private lemma bumpFn_eq_zero_of_notMem {x₀ : Fin 3 → ℝ} {r : ℝ} (hr : 0 < r)
    {a : Fin 3 → ℝ} (ha : a ∉ closedBall x₀ r) : bumpFn x₀ r hr a = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  rwa [bumpFn_tsupport]

/-- Regularized Poincaré homotopy kernel. -/
private noncomputable def kernelK (ρ : (Fin 3 → ℝ) → ℝ) (x z : Fin 3 → ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), t * (1 + t) * ρ (x - (1 + t) • z)

/-- Candidate weak curl potential. -/
private noncomputable def potentialG (ρ : (Fin 3 → ℝ) → ℝ)
    (f : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ∫ z : Fin 3 → ℝ, kernelK ρ x z • cross (f (x - z)) z

private lemma kernelK_continuousOn_ne_zero {x₀ : Fin 3 → ℝ} {r : ℝ}
    {ρ : (Fin 3 → ℝ) → ℝ} (hρ_cont : Continuous ρ)
    (hρ_zero : ∀ a, a ∉ closedBall x₀ r → ρ a = 0) :
    ContinuousOn (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => kernelK ρ p.1 p.2) {p | p.2 ≠ 0} := by
  intro ⟨x₁, z₁⟩ hz₁
  have hz₁_pos : 0 < ‖z₁‖ := norm_pos_iff.mpr hz₁
  obtain ⟨Mρ, hMρ_nn, hMρ⟩ := exists_bound_of_continuous_compact_supp hρ_cont
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ r) fun a ha => by
      by_contra hnot; exact ha (hρ_zero a hnot))
  let δ : ℝ := min 1 (‖z₁‖ / 2)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  let T : ℝ := (‖x₁ - x₀‖ + 1 + max r 0) / (‖z₁‖ / 2) + 1
  have hT_pos : 0 < T := by positivity
  let bound : ℝ → ℝ := Set.indicator (Ioc 0 T) (fun _ => T * (1 + T) * Mρ)
  have hbound_int : Integrable bound (volume.restrict (Ioi (0 : ℝ))) :=
    ((integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc).integrableOn
  refine ContinuousAt.continuousWithinAt ?_
  refine continuousAt_of_dominated (bound := bound)
    (Eventually.of_forall fun p =>
      (by fun_prop : Continuous fun t : ℝ => t * (1 + t) * ρ (p.1 - (1 + t) • p.2)).aestronglyMeasurable)
    ?_ hbound_int
    (ae_of_all _ fun t => (by fun_prop : Continuous fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      t * (1 + t) * ρ (p.1 - (1 + t) • p.2)).continuousAt)
  filter_upwards [Metric.ball_mem_nhds (x₁, z₁) hδ_pos] with p hp
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
  have hx_dist : ‖p.1 - x₁‖ < 1 := lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hp) (min_le_left _ _)
  have hz_dist : ‖p.2 - z₁‖ < ‖z₁‖ / 2 :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hp) (min_le_right _ _)
  have hz_lb : ‖z₁‖ / 2 ≤ ‖p.2‖ := by
    have htri := norm_add_le (z₁ - p.2) p.2
    rw [sub_add_cancel, norm_sub_rev] at htri; linarith
  by_cases hmem : p.1 - (1 + t) • p.2 ∈ closedBall x₀ r
  · have hnr : ‖p.1 - (1 + t) • p.2 - x₀‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hmem
    have h1tz : (1 + t) * ‖p.2‖ ≤ ‖x₁ - x₀‖ + 1 + r := by
      have h1 : (1 + t) * ‖p.2‖ = ‖(1 + t) • p.2‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [mem_Ioi.mp ht])]
      have heq : (1 + t) • p.2 = (p.1 - x₁) + (x₁ - x₀) - (p.1 - (1 + t) • p.2 - x₀) := by abel
      rw [h1, heq]
      calc ‖(p.1 - x₁) + (x₁ - x₀) - (p.1 - (1 + t) • p.2 - x₀)‖
          ≤ ‖(p.1 - x₁) + (x₁ - x₀)‖ + ‖p.1 - (1 + t) • p.2 - x₀‖ := norm_sub_le _ _
        _ ≤ ‖p.1 - x₁‖ + ‖x₁ - x₀‖ + r := by gcongr; exact norm_add_le _ _
        _ ≤ ‖x₁ - x₀‖ + 1 + r := by linarith
    have ht_le : t ≤ T := by
      have h1 : 1 + t ≤ (‖x₁ - x₀‖ + 1 + max r 0) / (‖z₁‖ / 2) := by
        rw [le_div_iff₀ (by positivity)]
        exact le_trans (by nlinarith [mem_Ioi.mp ht, hz_lb]) (h1tz.trans (by linarith [le_max_left r 0]))
      dsimp only [T]; linarith
    simp only [bound, Set.indicator_of_mem (show t ∈ Ioc 0 T from ⟨ht, ht_le⟩), Real.norm_eq_abs, abs_mul]
    have ht_pos : 0 < t := mem_Ioi.mp ht
    rw [abs_of_pos ht_pos, abs_of_pos (by linarith)]
    have hρb : |ρ (p.1 - (1 + t) • p.2)| ≤ Mρ := by simpa [Real.norm_eq_abs] using hMρ _
    have hprod : t * (1 + t) ≤ T * (1 + T) := by nlinarith
    exact mul_le_mul hprod hρb (abs_nonneg _) (by positivity)
  · rw [hρ_zero _ hmem, mul_zero, norm_zero]
    by_cases ht_mem : t ∈ Ioc 0 T
    · simp only [bound, Set.indicator_of_mem ht_mem]; positivity
    · simp only [bound, Set.indicator_of_notMem ht_mem, le_refl]

private lemma kernelK_aestronglyMeasurable {x₀ : Fin 3 → ℝ} {r : ℝ}
    {ρ : (Fin 3 → ℝ) → ℝ} (hρ_cont : Continuous ρ)
    (hρ_zero : ∀ a, a ∉ closedBall x₀ r → ρ a = 0) :
    AEStronglyMeasurable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => kernelK ρ p.1 p.2)
      (volume.prod volume) := by
  have hopen : IsOpen {p : (Fin 3 → ℝ) × (Fin 3 → ℝ) | p.2 ≠ 0} :=
    isOpen_ne.preimage continuous_snd
  have hmeas_res := (kernelK_continuousOn_ne_zero hρ_cont hρ_zero).aestronglyMeasurable
    (μ := volume.prod volume) hopen.measurableSet
  have hae : ∀ᵐ p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ∂(volume.prod volume),
      p ∈ {p : (Fin 3 → ℝ) × (Fin 3 → ℝ) | p.2 ≠ 0} :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Fin 3 → ℝ)))
      (ν := (volume : Measure (Fin 3 → ℝ)))).ae (p := fun z : Fin 3 → ℝ => z ≠ 0)
      (by filter_upwards [ae_all_coords_ne_zero] with z hz h0; exact hz 0 (by simp [h0]))
  rwa [Measure.restrict_eq_self_of_ae_mem hae] at hmeas_res

private lemma kernelK_bound_of_closedBall {x₀ : Fin 3 → ℝ} {r : ℝ}
    {ρ : (Fin 3 → ℝ) → ℝ} {Mρ D : ℝ}
    (hMρ_nn : 0 ≤ Mρ) (hMρ : ∀ a, |ρ a| ≤ Mρ)
    (hρ_zero : ∀ a, a ∉ closedBall x₀ r → ρ a = 0)
    (hD_nn : 0 ≤ D) {x z : Fin 3 → ℝ} (hx : ‖x - x₀‖ + r ≤ D) (hz : ∀ i : Fin 3, z i ≠ 0) :
    |kernelK ρ x z| * ‖z‖ ≤ Mρ * D ^ 3 * dom3 D z := by
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (abs_pos.mpr (hz 0)) (abs_coord_le_norm z 0)
  by_cases hzD : ‖z‖ ≤ D
  · have hpt : ∀ t ∈ Ioi (0 : ℝ),
        ‖t * (1 + t) * ρ (x - (1 + t) • z)‖ ≤
          Set.indicator (Ioc 0 (D / ‖z‖)) (fun _ => Mρ * D ^ 2 / ‖z‖ ^ 2) t := by
      intro t ht
      rw [mem_Ioi] at ht
      by_cases hmem : x - (1 + t) • z ∈ closedBall x₀ r
      · have hnr : ‖x - (1 + t) • z - x₀‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hmem
        have h1tz : (1 + t) * ‖z‖ ≤ D := by
          have heq : (1 + t) • z = (x - x₀) - (x - (1 + t) • z - x₀) := by abel
          have h1 : (1 + t) * ‖z‖ = ‖(1 + t) • z‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by linarith)]
          rw [h1, heq]; exact (norm_sub_le _ _).trans (by linarith)
        have ht_le : t ≤ D / ‖z‖ := by rw [le_div_iff₀ hz_pos]; linarith
        rw [Set.indicator_of_mem (show t ∈ Ioc 0 (D / ‖z‖) from ⟨ht, ht_le⟩),
          Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos ht, abs_of_pos (by linarith)]
        have h1t_le : 1 + t ≤ D / ‖z‖ := (le_div_iff₀ hz_pos).mpr h1tz
        have hprod_le : t * (1 + t) ≤ (D / ‖z‖) ^ 2 := by nlinarith
        calc t * (1 + t) * |ρ (x - (1 + t) • z)| ≤ (D / ‖z‖) ^ 2 * Mρ := by gcongr; exact hMρ _
          _ = Mρ * D ^ 2 / ‖z‖ ^ 2 := by field_simp [hz_pos.ne']
      · rw [hρ_zero _ hmem, mul_zero, norm_zero]
        by_cases ht_mem : t ∈ Ioc 0 (D / ‖z‖)
        · rw [Set.indicator_of_mem ht_mem]; positivity
        · rw [Set.indicator_of_notMem ht_mem]
    have hind_int : Integrable (Set.indicator (Ioc 0 (D / ‖z‖)) (fun _ : ℝ => Mρ * D ^ 2 / ‖z‖ ^ 2))
        (volume.restrict (Ioi (0 : ℝ))) :=
      ((integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc).integrableOn
    have hK_le : |kernelK ρ x z| ≤ (D / ‖z‖) * (Mρ * D ^ 2 / ‖z‖ ^ 2) := by
      calc |kernelK ρ x z| = ‖∫ t in Ioi (0 : ℝ), t * (1 + t) * ρ (x - (1 + t) • z)‖ := rfl
        _ ≤ ∫ t in Ioi (0 : ℝ), ‖t * (1 + t) * ρ (x - (1 + t) • z)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t in Ioi (0 : ℝ),
            Set.indicator (Ioc 0 (D / ‖z‖)) (fun _ : ℝ => Mρ * D ^ 2 / ‖z‖ ^ 2) t := by
            by_cases hint : Integrable (fun t : ℝ => ‖t * (1 + t) * ρ (x - (1 + t) • z)‖)
                (volume.restrict (Ioi 0))
            · exact integral_mono_ae hint hind_int (ae_restrict_of_forall_mem measurableSet_Ioi hpt)
            · rw [integral_undef hint]
              exact integral_nonneg fun t => by
                by_cases hm : t ∈ Ioc 0 (D / ‖z‖)
                · simp only [Pi.zero_apply, Set.indicator_of_mem hm]; positivity
                · simp [Set.indicator_of_notMem hm]
        _ = (D / ‖z‖) * (Mρ * D ^ 2 / ‖z‖ ^ 2) := by
            rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self,
              setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by positivity), sub_zero]
    calc |kernelK ρ x z| * ‖z‖ ≤ (D / ‖z‖) * (Mρ * D ^ 2 / ‖z‖ ^ 2) * ‖z‖ := by gcongr
      _ = Mρ * D ^ 3 * (‖z‖ ^ 2)⁻¹ := by field_simp [hz_pos.ne']
      _ ≤ Mρ * D ^ 3 * dom3 D z := by gcongr; exact inv_norm_sq_le_dom3 hz hzD
  · push_neg at hzD
    have hK0 : kernelK ρ x z = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      have hnot : x - (1 + t) • z ∉ closedBall x₀ r := by
        intro hmem
        have hnr : ‖x - (1 + t) • z - x₀‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hmem
        have heq : (1 + t) • z = (x - x₀) - (x - (1 + t) • z - x₀) := by abel
        have h1 : (1 + t) * ‖z‖ = ‖(1 + t) • z‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith [mem_Ioi.mp ht])]
        have h1tz : (1 + t) * ‖z‖ ≤ D := by rw [h1, heq]; exact (norm_sub_le _ _).trans (by linarith)
        have : ‖z‖ < (1 + t) * ‖z‖ := by nlinarith [mem_Ioi.mp ht, hz_pos]
        linarith
      rw [hρ_zero _ hnot, mul_zero]
    rw [hK0, abs_zero, zero_mul]
    exact mul_nonneg (mul_nonneg hMρ_nn (pow_nonneg hD_nn 3)) (dom3_nonneg D z)

private lemma mem_segJoin_of_kernelK_ne_zero {x₀ : Fin 3 → ℝ} {r : ℝ}
    {ρ : (Fin 3 → ℝ) → ℝ} (hρ_zero : ∀ a, a ∉ closedBall x₀ r → ρ a = 0)
    {B : Set (Fin 3 → ℝ)} {x z : Fin 3 → ℝ} (hx : x ∈ B) (hK : kernelK ρ x z ≠ 0) :
    x - z ∈ segJoin (closedBall x₀ r) B := by
  have hex : ∃ t ∈ Ioi (0 : ℝ), t * (1 + t) * ρ (x - (1 + t) • z) ≠ 0 := by
    by_contra hno; push_neg at hno
    exact hK (setIntegral_eq_zero_of_forall_eq_zero hno)
  rcases hex with ⟨t, ht, hne⟩
  have hρne : ρ (x - (1 + t) • z) ≠ 0 := right_ne_zero_of_mul hne
  have ha : x - (1 + t) • z ∈ closedBall x₀ r := by
    by_contra hnot; exact hρne (hρ_zero _ hnot)
  have hcomb : x - z = (1 / (1 + t)) • (x - (1 + t) • z) + (t / (1 + t)) • x := by
    have h1t : (1 + t : ℝ) ≠ 0 := by linarith [mem_Ioi.mp ht]
    ext k; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [h1t]; ring
  rw [hcomb]
  exact mem_segJoin_of_pos_t ht ha hx

/-- Local integrability of `potentialG` on `Ω`. -/
private lemma potentialG_locallyIntegrableOn
    {Ω : Set (Fin 3 → ℝ)} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    {x₀ : Fin 3 → ℝ} {r : ℝ} (hr_pos : 0 < r) (hr_sub : closedBall x₀ r ⊆ Ω)
    {f : (Fin 3 → ℝ) → Fin 3 → ℝ} (hf : LocallyIntegrableOn f Ω volume) :
    LocallyIntegrableOn (potentialG (bumpFn x₀ r hr_pos) f) Ω volume := by
  let ρ := bumpFn x₀ r hr_pos
  have hρ_cont : Continuous ρ := (bumpFn_contDiff hr_pos).continuous
  have hρ_zero : ∀ a, a ∉ closedBall x₀ r → ρ a = 0 :=
    fun a ha => bumpFn_eq_zero_of_notMem hr_pos ha
  obtain ⟨Mρ, hMρ_nn, hMρ⟩ :=
    exists_bound_of_continuous_compact_supp hρ_cont (bumpFn_hasCompactSupport hr_pos)
  have hMρ' : ∀ a, |ρ a| ≤ Mρ := fun a => by simpa [Real.norm_eq_abs] using hMρ a
  intro x hx
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hΩ_open x hx
  let B := closedBall x (δ / 2)
  have hB_sub : B ⊆ Ω := (closedBall_subset_ball (by linarith)).trans hball
  refine ⟨B, nhdsWithin_le_nhds (closedBall_mem_nhds x (by positivity)), ?_⟩
  let C := segJoin (closedBall x₀ r) B
  have hC_comp : IsCompact C :=
    isCompact_segJoin (isCompact_closedBall x₀ r) (isCompact_closedBall x (δ / 2))
  let fC : (Fin 3 → ℝ) → Fin 3 → ℝ := Set.indicator C f
  have hfC_int : Integrable fC volume :=
    (hf.integrableOn_compact_subset (segJoin_subset_of_convex hΩ_conv hr_sub hB_sub)
      hC_comp).integrable_indicator hC_comp.isClosed.measurableSet
  let D : ℝ := ‖x - x₀‖ + δ / 2 + r
  let F : (Fin 3 → ℝ) × (Fin 3 → ℝ) → Fin 3 → ℝ :=
    fun p => Set.indicator B (fun _ => (1 : ℝ)) p.1 • (kernelK ρ p.1 p.2 • cross (fC (p.1 - p.2)) p.2)
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) := by
    have h1 : AEStronglyMeasurable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
        Set.indicator B (fun _ => (1 : ℝ)) p.1) (volume.prod volume) :=
      ((measurable_const.indicator measurableSet_closedBall).comp measurable_fst).aestronglyMeasurable
    have h2 := kernelK_aestronglyMeasurable hρ_cont hρ_zero
    have h3 : AEStronglyMeasurable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => fC (p.1 - p.2))
        (volume.prod volume) :=
      (hfC_int.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).comp_measurePreserving
        (measurePreserving_sub_prod volume volume)
    exact h1.smul (h2.smul (continuous_cross.comp_aestronglyMeasurable
      (h3.prodMk measurable_snd.aestronglyMeasurable)))
  have hdom_int := (integrable_comp_sub_mul hfC_int.norm (integrable_dom3 D)).const_mul
    (2 * Mρ * D ^ 3)
  have hF_int : Integrable F (volume.prod volume) := by
    refine hdom_int.mono' hF_meas ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae ae_all_coords_ne_zero] with ⟨y, z⟩ hz
    by_cases hy : y ∈ B
    · simp only [F, Set.indicator_of_mem hy, one_smul, norm_smul, Real.norm_eq_abs]
      have hy_dist : ‖y - x₀‖ + r ≤ D := by
        have h1 : ‖y - x‖ ≤ δ / 2 := by simpa [B, mem_closedBall, dist_eq_norm] using hy
        have h2 : ‖y - x₀‖ ≤ ‖y - x‖ + ‖x - x₀‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (y - x) (x - x₀)
        dsimp only [D]; linarith
      have hKb := kernelK_bound_of_closedBall hMρ_nn hMρ' hρ_zero (by positivity) hy_dist hz
      calc |kernelK ρ y z| * ‖cross (fC (y - z)) z‖
          ≤ |kernelK ρ y z| * (2 * ‖fC (y - z)‖ * ‖z‖) := by gcongr; exact norm_cross_le _ _
        _ = 2 * ‖fC (y - z)‖ * (|kernelK ρ y z| * ‖z‖) := by ring
        _ ≤ 2 * ‖fC (y - z)‖ * (Mρ * D ^ 3 * dom3 D z) := by gcongr
        _ = 2 * Mρ * D ^ 3 * (‖fC (y - z)‖ * dom3 D z) := by ring
    · simp only [F, Set.indicator_of_notMem hy, zero_smul, norm_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (norm_nonneg _) (dom3_nonneg D z))
  rw [← integrable_indicator_iff measurableSet_closedBall]
  refine hF_int.integral_prod_left.congr (ae_of_all _ fun y => ?_)
  by_cases hy : y ∈ B
  · have hy' : y ∈ closedBall x (δ / 2) := hy
    simp only [F, Set.indicator_of_mem hy, Set.indicator_of_mem hy', one_smul, potentialG]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    change kernelK ρ y z • cross (fC (y - z)) z = kernelK ρ y z • cross (f (y - z)) z
    by_cases hK : kernelK ρ y z = 0
    · simp [hK]
    · have hmem : y - z ∈ C := mem_segJoin_of_kernelK_ne_zero hρ_zero hy hK
      simp [fC, Set.indicator_of_mem hmem]
  · have hy' : y ∉ closedBall x (δ / 2) := hy
    simp [F, Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']

/-! Modular helpers for the test function `φ`, auxiliary field `G`, and ray integrals -/

private noncomputable def psiIntegrand (ρ : (Fin 3 → ℝ) → ℝ) (Φ : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (y : Fin 3 → ℝ) (p : (Fin 3 → ℝ) × ℝ) : ℝ :=
  if 0 < p.2 then p.2 ^ 2 * ρ (y - p.2 • p.1) * dot p.1 (Φ (y + p.1)) else 0

private noncomputable def phiFn (ρ : (Fin 3 → ℝ) → ℝ) (Φ : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (y : Fin 3 → ℝ) : ℝ :=
  ∫ p, psiIntegrand ρ Φ y p ∂(volume.prod volume)

private noncomputable def gammaIntegrand (ρ : (Fin 3 → ℝ) → ℝ) (Φ : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (y : Fin 3 → ℝ) (p : (Fin 3 → ℝ) × ℝ) : Fin 3 → ℝ :=
  if 0 < p.2 then (p.2 * (1 + p.2) * ρ (y - p.2 • p.1)) • cross p.1 (curl Φ (y + p.1)) else 0

private noncomputable def GFn (ρ : (Fin 3 → ℝ) → ℝ) (Φ : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ∫ p, gammaIntegrand ρ Φ y p ∂(volume.prod volume)

private noncomputable def rayH (Φ : (Fin 3 → ℝ) → Fin 3 → ℝ) (a w : Fin 3 → ℝ) : ℝ :=
  ∫ s in Ioi (1 : ℝ), dot (w - a) (Φ (a + s • (w - a)))

private noncomputable def rayJ (Φ : (Fin 3 → ℝ) → Fin 3 → ℝ) (i : Fin 3) (a w : Fin 3 → ℝ) : ℝ :=
  ∫ s in Ioi (1 : ℝ), s * (cross (w - a) (curl Φ (a + s • (w - a)))) i

private lemma zt_bound_of_mem {x₀ : Fin 3 → ℝ} {r R₀ : ℝ} {Φ : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hρ_rad : ∀ a ∈ closedBall x₀ r, ‖a‖ ≤ R₀) (hΦ_rad : ∀ x ∈ tsupport Φ, ‖x‖ ≤ R₀)
    {y z : Fin 3 → ℝ} {t : ℝ} (ht : 0 < t)
    (ha : y - t • z ∈ closedBall x₀ r) (hx : y + z ∈ tsupport Φ) :
    (1 + t) * ‖z‖ ≤ 2 * R₀ := by
  have h1 : (1 + t) * ‖z‖ = ‖(1 + t) • z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
  have heq : (1 + t) • z = (y + z) - (y - t • z) := by rw [add_smul, one_smul]; abel
  rw [h1, heq]
  calc ‖(y + z) - (y - t • z)‖ ≤ ‖y + z‖ + ‖y - t • z‖ := norm_sub_le _ _
    _ ≤ R₀ + R₀ := add_le_add (hΦ_rad _ hx) (hρ_rad _ ha)
    _ = 2 * R₀ := by ring

private lemma phiFn_tsupport_subset {x₀ : Fin 3 → ℝ} {r : ℝ}
    {ρ : (Fin 3 → ℝ) → ℝ} (hρ_zero : ∀ a, a ∉ closedBall x₀ r → ρ a = 0)
    {Φ : (Fin 3 → ℝ) → Fin 3 → ℝ} (hΦ_supp : HasCompactSupport Φ) :
    tsupport (phiFn ρ Φ) ⊆ segJoin (closedBall x₀ r) (tsupport Φ) := by
  have hC_comp := isCompact_segJoin (isCompact_closedBall x₀ r) hΦ_supp
  refine closure_minimal (fun y hy => ?_) hC_comp.isClosed
  have hex : ∃ p : (Fin 3 → ℝ) × ℝ, psiIntegrand ρ Φ y p ≠ 0 := by
    by_contra hno; push_neg at hno; exact hy (by simp [phiFn, hno])
  rcases hex with ⟨⟨z, t⟩, hne⟩
  have ht : 0 < t := by by_contra hnt; exact hne (by simp [psiIntegrand, hnt])
  simp only [psiIntegrand, if_pos ht] at hne
  have hρne : ρ (y - t • z) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hne)
  have hΦne : Φ (y + z) ≠ 0 := fun h0 => (right_ne_zero_of_mul hne) (by simp [h0, dot_zero_right])
  have ha : y - t • z ∈ closedBall x₀ r := by by_contra hnot; exact hρne (hρ_zero _ hnot)
  have hy_eq : y = (1 / (1 + t)) • (y - t • z) + (t / (1 + t)) • (y + z) := by
    have h1t : (1 + t : ℝ) ≠ 0 := by linarith
    ext k; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [h1t]; ring
  rw [hy_eq]
  exact mem_segJoin_of_pos_t ht ha (subset_closure hΦne)

private lemma psiIntegrand_meas_and_bound {x₀ : Fin 3 → ℝ} {r R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    {ρ : (Fin 3 → ℝ) → ℝ} (hρ_smooth : ContDiff ℝ (⊤ : ℕ∞) ρ) (hρ_supp : HasCompactSupport ρ)
    (hρ_zero : ∀ a, a ∉ closedBall x₀ r → ρ a = 0)
    (hρ_rad : ∀ a ∈ closedBall x₀ r, ‖a‖ ≤ R₀)
    {Φ : (Fin 3 → ℝ) → Fin 3 → ℝ} (hΦ_smooth : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦ_supp : HasCompactSupport Φ)
    (hΦ_rad : ∀ x ∈ tsupport Φ, ‖x‖ ≤ R₀) :
    (∀ y, AEStronglyMeasurable (psiIntegrand ρ Φ y) (volume.prod volume)) ∧
    (∀ p, ContDiff ℝ (⊤ : ℕ∞) (fun y => psiIntegrand ρ Φ y p)) ∧
    (∀ k : ℕ, ∃ B : (Fin 3 → ℝ) × ℝ → ℝ, Integrable B (volume.prod volume) ∧
      ∀ y p, ‖iteratedFDeriv ℝ k (fun y' => psiIntegrand ρ Φ y' p) y‖ ≤ B p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y
    have hset : MeasurableSet {p : (Fin 3 → ℝ) × ℝ | 0 < p.2} :=
      measurableSet_lt measurable_const measurable_snd
    have hcont : Continuous (fun p : (Fin 3 → ℝ) × ℝ =>
        p.2 ^ 2 * ρ (y - p.2 • p.1) * dot p.1 (Φ (y + p.1))) :=
      (((continuous_snd.pow 2).mul
        (hρ_smooth.continuous.comp (continuous_const.sub (continuous_snd.smul continuous_fst)))).mul
        (continuous_dot.comp (continuous_fst.prodMk
          (hΦ_smooth.continuous.comp (continuous_const.add continuous_fst)))))
    exact (Measurable.ite hset hcont.measurable measurable_const).aestronglyMeasurable
  · rintro ⟨z, t⟩
    by_cases ht : 0 < t
    · simp only [psiIntegrand, if_pos ht]
      have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin 3 → ℝ => t ^ 2 * ρ (y - t • z)) :=
        contDiff_const.mul (hρ_smooth.comp (contDiff_id.sub contDiff_const))
      have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin 3 → ℝ => dot z (Φ (y + z))) := by
        simp_rw [← dotCLM_apply]
        exact (dotCLM z).contDiff.comp (hΦ_smooth.comp (contDiff_id.add contDiff_const))
      exact h1.mul h2
    · simp only [psiIntegrand, if_neg ht]; exact contDiff_const
  · intro k
    choose Mρk hMρk_nn hMρk using fun j => exists_bound_iteratedFDeriv hρ_smooth hρ_supp j
    choose MΦk hMΦk_nn hMΦk using fun j => exists_bound_iteratedFDeriv hΦ_smooth hΦ_supp j
    let D : ℝ := 2 * R₀
    let Ck : ℝ := ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * Mρk j * (3 * MΦk (k - j))
    have hCk_nn : 0 ≤ Ck := Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hMρk_nn j)) (mul_nonneg (by norm_num) (hMΦk_nn _))
    refine ⟨fun p => Ck * dom4 D p, (integrable_dom4 D (by positivity)).const_mul Ck, ?_⟩
    intro y ⟨z, t⟩
    by_cases ht : 0 < t
    · by_cases hdom : (1 + t) * ‖z‖ ≤ D
      · have hfn : (fun y' => psiIntegrand ρ Φ y' (z, t)) =
            fun y' => (t ^ 2 * ρ (y' - t • z)) * (dot z (Φ (y' + z))) := by
          ext y'; simp [psiIntegrand, if_pos ht]
        rw [hfn]
        have hf1 : ContDiff ℝ (⊤ : ℕ∞) (fun y' => t ^ 2 * ρ (y' - t • z)) :=
          contDiff_const.mul (hρ_smooth.comp (contDiff_id.sub contDiff_const))
        have hf2 : ContDiff ℝ (⊤ : ℕ∞) (fun y' => dot z (Φ (y' + z))) := by
          simp_rw [← dotCLM_apply]
          exact (dotCLM z).contDiff.comp (hΦ_smooth.comp (contDiff_id.add contDiff_const))
        have hle := norm_iteratedFDeriv_mul_le hf1 hf2 y (n := k) (WithTop.coe_le_coe.mpr le_top)
        have hb1 : ∀ j : ℕ, ‖iteratedFDeriv ℝ j (fun y' => t ^ 2 * ρ (y' - t • z)) y‖ ≤
            (1 + t) ^ 2 * Mρk j := by
          intro j
          have hcd : ContDiffAt ℝ j (fun y' => ρ (y' - t • z)) y :=
            ((hρ_smooth.comp (contDiff_id.sub contDiff_const)).of_le
              (WithTop.coe_le_coe.mpr le_top)).contDiffAt
          have heq : (fun y' => t ^ 2 * ρ (y' - t • z)) = t ^ 2 • (fun y' => ρ (y' - t • z)) := rfl
          rw [heq, iteratedFDeriv_const_smul_apply hcd, norm_smul, Real.norm_of_nonneg (sq_nonneg t),
            iteratedFDeriv_comp_sub]
          exact mul_le_mul (by nlinarith : t ^ 2 ≤ (1 + t) ^ 2) (hMρk j _) (norm_nonneg _) (by positivity)
        have hb2 : ∀ m : ℕ, ‖iteratedFDeriv ℝ m (fun y' => dot z (Φ (y' + z))) y‖ ≤
            3 * ‖z‖ * MΦk m := by
          intro m
          have hCLM_norm : ‖dotCLM z‖ ≤ 3 * ‖z‖ :=
            ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
              rw [dotCLM_apply, Real.norm_eq_abs]; exact abs_dot_le z v
          have heq : (fun y' => dot z (Φ (y' + z))) = (dotCLM z) ∘ (fun y' => Φ (y' + z)) := by
            ext y'; simp [dotCLM_apply]
          rw [heq]
          have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun y' => Φ (y' + z)) y :=
            (hΦ_smooth.comp (contDiff_id.add contDiff_const)).contDiffAt
          calc ‖iteratedFDeriv ℝ m ((dotCLM z) ∘ (fun y' => Φ (y' + z))) y‖
              ≤ ‖dotCLM z‖ * ‖iteratedFDeriv ℝ m (fun y' => Φ (y' + z)) y‖ :=
                (dotCLM z).norm_iteratedFDeriv_comp_left hcd (WithTop.coe_le_coe.mpr le_top)
            _ = ‖dotCLM z‖ * ‖iteratedFDeriv ℝ m Φ (y + z)‖ := by rw [iteratedFDeriv_comp_add_right]
            _ ≤ (3 * ‖z‖) * MΦk m := mul_le_mul hCLM_norm (hMΦk m _) (norm_nonneg _) (by positivity)
        calc ‖iteratedFDeriv ℝ k (fun y' => t ^ 2 * ρ (y' - t • z) * dot z (Φ (y' + z))) y‖
            ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
                ‖iteratedFDeriv ℝ j (fun y' => t ^ 2 * ρ (y' - t • z)) y‖ *
                ‖iteratedFDeriv ℝ (k - j) (fun y' => dot z (Φ (y' + z))) y‖ := hle
          _ ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
                ((1 + t) ^ 2 * Mρk j) * (3 * ‖z‖ * MΦk (k - j)) := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hnn_ρ := hMρk_nn j
              exact mul_le_mul (mul_le_mul_of_nonneg_left (hb1 j) (Nat.cast_nonneg _)) (hb2 (k - j))
                (norm_nonneg _) (by positivity)
          _ = Ck * ((1 + t) ^ 2 * ‖z‖) := by
              simp only [Ck, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
          _ = Ck * dom4 D (z, t) := by unfold dom4; rw [if_pos ⟨ht, hdom⟩]
      · have hev : (fun y' => psiIntegrand ρ Φ y' (z, t)) =ᶠ[𝓝 y] 0 := by
          by_cases ha : y - t • z ∈ closedBall x₀ r
          · have hx : y + z ∉ tsupport Φ := fun hx => hdom (zt_bound_of_mem hρ_rad hΦ_rad ht ha hx)
            have hpre : IsOpen ((fun y' : Fin 3 → ℝ => y' + z) ⁻¹' (tsupport Φ)ᶜ) :=
              (isClosed_tsupport Φ).isOpen_compl.preimage (continuous_id.add continuous_const)
            filter_upwards [hpre.mem_nhds hx] with y' hy'
            simp [psiIntegrand, image_eq_zero_of_notMem_tsupport hy', dot_zero_right]
          · have hpre : IsOpen ((fun y' : Fin 3 → ℝ => y' - t • z) ⁻¹' (closedBall x₀ r)ᶜ) :=
              isClosed_closedBall.isOpen_compl.preimage (continuous_id.sub continuous_const)
            filter_upwards [hpre.mem_nhds ha] with y' hy'
            simp [psiIntegrand, hρ_zero _ hy']
        rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev k).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
        exact mul_nonneg hCk_nn (dom4_nonneg D (z, t))
    · have h0 : (fun y' => psiIntegrand ρ Φ y' (z, t)) = 0 := by
        ext y'; simp [psiIntegrand, if_neg ht]
      rw [h0, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
      exact mul_nonneg hCk_nn (dom4_nonneg D (z, t))

private lemma phiFn_contDiff {x₀ : Fin 3 → ℝ} {r R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    {ρ : (Fin 3 → ℝ) → ℝ} (hρ_smooth : ContDiff ℝ (⊤ : ℕ∞) ρ) (hρ_supp : HasCompactSupport ρ)
    (hρ_zero : ∀ a, a ∉ closedBall x₀ r → ρ a = 0)
    (hρ_rad : ∀ a ∈ closedBall x₀ r, ‖a‖ ≤ R₀)
    {Φ : (Fin 3 → ℝ) → Fin 3 → ℝ} (hΦ_smooth : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦ_supp : HasCompactSupport Φ)
    (hΦ_rad : ∀ x ∈ tsupport Φ, ‖x‖ ≤ R₀) :
    ContDiff ℝ (⊤ : ℕ∞) (phiFn ρ Φ) := by
  obtain ⟨hmeas, hsmooth, hbound⟩ :=
    psiIntegrand_meas_and_bound hR₀ hρ_smooth hρ_supp hρ_zero hρ_rad hΦ_smooth hΦ_supp hΦ_rad
  rw [contDiff_infty]
  intro n
  exact contDiff_integral_of_iteratedFDeriv_bound n (psiIntegrand ρ Φ) hmeas hsmooth hbound

private lemma gammaIntegrand_integrable_and_GFn_continuous
    {x₀ : Fin 3 → ℝ} {r R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    {ρ : (Fin 3 → ℝ) → ℝ} (hρ_cont : Continuous ρ) (hρ_supp : HasCompactSupport ρ)
    (hρ_zero : ∀ a, a ∉ closedBall x₀ r → ρ a = 0)
    (hρ_rad : ∀ a ∈ closedBall x₀ r, ‖a‖ ≤ R₀)
    {Φ : (Fin 3 → ℝ) → Fin 3 → ℝ} (hΦ_smooth : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦ_supp : HasCompactSupport Φ)
    (hΦ_rad : ∀ x ∈ tsupport Φ, ‖x‖ ≤ R₀) :
    (∀ y, Integrable (gammaIntegrand ρ Φ y) (volume.prod volume)) ∧ Continuous (GFn ρ Φ) := by
  obtain ⟨Mρ, hMρ_nn, hMρ⟩ := exists_bound_of_continuous_compact_supp hρ_cont hρ_supp
  have hMρ' : ∀ a, |ρ a| ≤ Mρ := fun a => by simpa [Real.norm_eq_abs] using hMρ a
  have hcurl_cont : Continuous (curl Φ) := (contDiff_curl hΦ_smooth).continuous
  have hcurl_supp : HasCompactSupport (curl Φ) :=
    HasCompactSupport.of_support_subset_isCompact hΦ_supp (subset_closure.trans tsupport_curl_subset)
  obtain ⟨Mcurl, hMcurl_nn, hMcurl⟩ := exists_bound_of_continuous_compact_supp hcurl_cont hcurl_supp
  let D : ℝ := 2 * R₀
  have hmeas : ∀ y, AEStronglyMeasurable (gammaIntegrand ρ Φ y) (volume.prod volume) := fun y => by
    have hset : MeasurableSet {p : (Fin 3 → ℝ) × ℝ | 0 < p.2} :=
      measurableSet_lt measurable_const measurable_snd
    have hcont : Continuous (fun p : (Fin 3 → ℝ) × ℝ =>
        (p.2 * (1 + p.2) * ρ (y - p.2 • p.1)) • cross p.1 (curl Φ (y + p.1))) :=
      ((continuous_snd.mul (continuous_const.add continuous_snd)).mul
        (hρ_cont.comp (continuous_const.sub (continuous_snd.smul continuous_fst)))).smul
        (continuous_cross.comp (continuous_fst.prodMk
          (hcurl_cont.comp (continuous_const.add continuous_fst))))
    exact (Measurable.ite hset hcont.measurable measurable_const).aestronglyMeasurable
  have hbound : ∀ y p, ‖gammaIntegrand ρ Φ y p‖ ≤ (2 * Mρ * Mcurl) * dom4 D p := by
    intro y ⟨z, t⟩
    by_cases ht : 0 < t
    · by_cases hmem : y - t • z ∈ closedBall x₀ r ∧ y + z ∈ tsupport Φ
      · have hdom : (1 + t) * ‖z‖ ≤ D := zt_bound_of_mem hρ_rad hΦ_rad ht hmem.1 hmem.2
        simp only [gammaIntegrand, if_pos ht, dom4, if_pos (And.intro ht hdom),
          norm_smul, Real.norm_eq_abs, abs_mul]
        rw [abs_of_pos ht, abs_of_pos (by linarith)]
        have h3 : ‖cross z (curl Φ (y + z))‖ ≤ 2 * ‖z‖ * Mcurl :=
          (norm_cross_le _ _).trans (by gcongr; exact hMcurl _)
        calc t * (1 + t) * |ρ (y - t • z)| * ‖cross z (curl Φ (y + z))‖
            ≤ (1 + t) ^ 2 * Mρ * (2 * ‖z‖ * Mcurl) :=
              mul_le_mul (mul_le_mul (by nlinarith) (hMρ' _) (abs_nonneg _) (by positivity)) h3
                (norm_nonneg _) (by positivity)
          _ = 2 * Mρ * Mcurl * ((1 + t) ^ 2 * ‖z‖) := by ring
      · have h0 : gammaIntegrand ρ Φ y (z, t) = 0 := by
          simp only [gammaIntegrand, if_pos ht]
          by_cases ha : y - t • z ∈ closedBall x₀ r
          · rw [curl_eq_zero_of_notMem_tsupport (fun hx => hmem ⟨ha, hx⟩), cross_zero_right, smul_zero]
          · rw [hρ_zero _ ha, mul_zero, zero_smul]
        rw [h0, norm_zero]; exact mul_nonneg (by positivity) (dom4_nonneg D (z, t))
    · simp only [gammaIntegrand, if_neg ht, norm_zero]
      exact mul_nonneg (by positivity) (dom4_nonneg D (z, t))
  have hdom_int := (integrable_dom4 D (by positivity)).const_mul (2 * Mρ * Mcurl)
  refine ⟨fun y => hdom_int.mono' (hmeas y) (ae_of_all _ (hbound y)), ?_⟩
  refine continuous_of_dominated hmeas (fun y => ae_of_all _ (hbound y)) hdom_int
    (ae_of_all _ fun ⟨z, t⟩ => ?_)
  by_cases ht : 0 < t
  · simp only [gammaIntegrand, if_pos ht]
    exact (continuous_const.mul (hρ_cont.comp (continuous_id.sub continuous_const))).smul
      (continuous_cross.comp (continuous_const.prodMk
        (hcurl_cont.comp (continuous_id.add continuous_const))))
  · simp only [gammaIntegrand, if_neg ht]; exact continuous_const

private lemma GFn_eq_kernel {ρ : (Fin 3 → ℝ) → ℝ} {Φ : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {y : Fin 3 → ℝ} (hΓ_int : Integrable (gammaIntegrand ρ Φ y) (volume.prod volume)) :
    GFn ρ Φ y = ∫ z : Fin 3 → ℝ, kernelK ρ (y + z) z • cross z (curl Φ (y + z)) ∧
    Integrable (fun z : Fin 3 → ℝ => kernelK ρ (y + z) z • cross z (curl Φ (y + z))) volume := by
  have hslice : ∀ z : Fin 3 → ℝ,
      ∫ t : ℝ, gammaIntegrand ρ Φ y (z, t) = kernelK ρ (y + z) z • cross z (curl Φ (y + z)) := by
    intro z
    have hite : (fun t : ℝ => gammaIntegrand ρ Φ y (z, t)) =
        Set.indicator (Ioi (0 : ℝ)) (fun t => (t * (1 + t) * ρ (y - t • z)) • cross z (curl Φ (y + z))) := by
      ext t
      by_cases ht : 0 < t
      · simp [gammaIntegrand, Set.indicator_of_mem (mem_Ioi.mpr ht), if_pos ht]
      · simp [gammaIntegrand, Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht), if_neg ht]
    rw [hite, integral_indicator measurableSet_Ioi, integral_smul_const]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    have heq : y + z - (1 + t) • z = y - t • z := by rw [add_smul, one_smul]; abel
    rw [heq]
  refine ⟨?_, hΓ_int.integral_prod_left.congr (ae_of_all _ hslice)⟩
  rw [show GFn ρ Φ y = ∫ p, gammaIntegrand ρ Φ y p ∂(volume.prod volume) from rfl,
    integral_prod _ hΓ_int]
  exact integral_congr_ae (ae_of_all _ hslice)

/-- Joint integrability of `ρ(a) * dot (y - a) (Φ (a + s (y - a)))` on `ℝ³ × (1, ∞)`. -/
private lemma rayH_integrable_prod {x₀ : Fin 3 → ℝ} {r R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    {ρ : (Fin 3 → ℝ) → ℝ} (hρ_cont : Continuous ρ) (hρ_supp : HasCompactSupport ρ)
    (hρ_zero : ∀ a, a ∉ closedBall x₀ r → ρ a = 0)
    (hρ_rad : ∀ a ∈ closedBall x₀ r, ‖a‖ ≤ R₀)
    {Φ : (Fin 3 → ℝ) → Fin 3 → ℝ} (hΦ_cont : Continuous Φ) (hΦ_supp : HasCompactSupport Φ)
    (hΦ_rad : ∀ x ∈ tsupport Φ, ‖x‖ ≤ R₀) (y : Fin 3 → ℝ) :
    Integrable (fun p : (Fin 3 → ℝ) × ℝ => ρ p.1 * dot (y - p.1) (Φ (p.1 + p.2 • (y - p.1))))
      (volume.prod (volume.restrict (Ioi (1 : ℝ)))) := by
  obtain ⟨Mρ, hMρ_nn, hMρ⟩ := exists_bound_of_continuous_compact_supp hρ_cont hρ_supp
  have hMρ' : ∀ a, |ρ a| ≤ Mρ := fun a => by simpa [Real.norm_eq_abs] using hMρ a
  obtain ⟨MΦ, hMΦ_nn, hMΦ⟩ := exists_bound_of_continuous_compact_supp hΦ_cont hΦ_supp
  let D : ℝ := 2 * R₀
  let Q : (Fin 3 → ℝ) × ℝ → ℝ := fun p => ρ p.1 * dot (y - p.1) (Φ (p.1 + p.2 • (y - p.1)))
  have hQ_cont : Continuous Q :=
    (hρ_cont.comp continuous_fst).mul
      (continuous_dot.comp ((continuous_const.sub continuous_fst).prodMk
        (hΦ_cont.comp (continuous_fst.add
          (continuous_snd.smul (continuous_const.sub continuous_fst))))))
  rw [integrable_prod_iff hQ_cont.aestronglyMeasurable]
  have hslice : ∀ a : Fin 3 → ℝ, a ≠ y →
      Integrable (fun s : ℝ => Q (a, s)) (volume.restrict (Ioi (1 : ℝ))) ∧
      ∫ s in Ioi (1 : ℝ), ‖Q (a, s)‖ ≤
        Set.indicator (closedBall x₀ r) (fun _ => 3 * Mρ * MΦ * D) a := by
    intro a ha
    have hna : 0 < ‖y - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ha.symm)
    by_cases ha_mem : a ∈ closedBall x₀ r
    · let S : ℝ := max 1 (D / ‖y - a‖)
      have hbound_s : ∀ s ∈ Ioi (1 : ℝ),
          ‖Q (a, s)‖ ≤ Set.indicator (Ioc 1 S) (fun _ => 3 * Mρ * MΦ * ‖y - a‖) s := by
        intro s hs
        by_cases hΦm : a + s • (y - a) ∈ tsupport Φ
        · have hs_le : s ≤ D / ‖y - a‖ := by
            rw [le_div_iff₀ hna]
            have h1 : s * ‖y - a‖ = ‖s • (y - a)‖ := by
              rw [norm_smul, Real.norm_of_nonneg (by linarith [mem_Ioi.mp hs])]
            have heq : s • (y - a) = (a + s • (y - a)) - a := by abel
            rw [h1, heq]
            exact (norm_sub_le _ _).trans (by linarith [hΦ_rad _ hΦm, hρ_rad _ ha_mem])
          rw [Set.indicator_of_mem (show s ∈ Ioc 1 S from ⟨hs, hs_le.trans (le_max_right _ _)⟩),
            Real.norm_eq_abs, abs_mul]
          calc |ρ a| * |dot (y - a) (Φ (a + s • (y - a)))|
              ≤ Mρ * (3 * ‖y - a‖ * MΦ) :=
                mul_le_mul (hMρ' a) ((abs_dot_le _ _).trans (by gcongr; exact hMΦ _))
                  (abs_nonneg _) hMρ_nn
            _ = 3 * Mρ * MΦ * ‖y - a‖ := by ring
        · simp only [Q, image_eq_zero_of_notMem_tsupport hΦm, dot_zero_right, mul_zero, norm_zero]
          by_cases hsm : s ∈ Ioc 1 S
          · rw [Set.indicator_of_mem hsm]; positivity
          · rw [Set.indicator_of_notMem hsm]
      have hind_s : Integrable (Set.indicator (Ioc 1 S) (fun _ : ℝ => 3 * Mρ * MΦ * ‖y - a‖))
          (volume.restrict (Ioi (1 : ℝ))) :=
        ((integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc).integrableOn
      have hcont_s : Continuous (fun s : ℝ => Q (a, s)) :=
        hQ_cont.comp (continuous_const.prodMk continuous_id)
      have hint_s := hind_s.mono' hcont_s.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioi hbound_s)
      refine ⟨hint_s, ?_⟩
      rw [Set.indicator_of_mem ha_mem]
      calc ∫ s in Ioi (1 : ℝ), ‖Q (a, s)‖
          ≤ ∫ s in Ioi (1 : ℝ), Set.indicator (Ioc 1 S) (fun _ => 3 * Mρ * MΦ * ‖y - a‖) s :=
            integral_mono_ae hint_s.norm hind_s (ae_restrict_of_forall_mem measurableSet_Ioi hbound_s)
        _ = (S - 1) * (3 * Mρ * MΦ * ‖y - a‖) := by
            rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self,
              setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (le_max_left _ _)]
        _ ≤ (D / ‖y - a‖) * (3 * Mρ * MΦ * ‖y - a‖) := by
            have hS1 : S - 1 ≤ D / ‖y - a‖ := by
              simp only [S]
              rcases max_cases (1 : ℝ) (D / ‖y - a‖) with ⟨h, _⟩ | ⟨h, _⟩
              · rw [h]; linarith [div_nonneg (by positivity : 0 ≤ D) hna.le]
              · rw [h]; linarith
            gcongr
        _ = 3 * Mρ * MΦ * D := by field_simp [hna.ne']
    · have h0 : ∀ s : ℝ, Q (a, s) = 0 := fun s => by simp [Q, hρ_zero a ha_mem]
      simp [h0, Set.indicator_of_notMem ha_mem]
  have hae_ne : ∀ᵐ a : Fin 3 → ℝ ∂volume, a ≠ y := by
    filter_upwards [ae_coord_ne y 0] with a ha h0; exact ha (by simp [h0])
  refine ⟨by filter_upwards [hae_ne] with a ha using (hslice a ha).1, ?_⟩
  have hQ_meas : AEStronglyMeasurable Q (volume.prod (volume.restrict (Ioi (1 : ℝ)))) :=
    hQ_cont.aestronglyMeasurable
  refine ((integrableOn_const (s := closedBall x₀ r) (C := 3 * Mρ * MΦ * D)
      measure_closedBall_lt_top.ne).integrable_indicator
      measurableSet_closedBall).mono' hQ_meas.norm.integral_prod_right' ?_
  filter_upwards [hae_ne] with a ha
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact (hslice a ha).2

private lemma phiFn_eq_rayH {x₀ : Fin 3 → ℝ} {r R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    {ρ : (Fin 3 → ℝ) → ℝ} (hρ_smooth : ContDiff ℝ (⊤ : ℕ∞) ρ) (hρ_supp : HasCompactSupport ρ)
    (hρ_zero : ∀ a, a ∉ closedBall x₀ r → ρ a = 0)
    (hρ_rad : ∀ a ∈ closedBall x₀ r, ‖a‖ ≤ R₀)
    {Φ : (Fin 3 → ℝ) → Fin 3 → ℝ} (hΦ_smooth : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦ_supp : HasCompactSupport Φ)
    (hΦ_rad : ∀ x ∈ tsupport Φ, ‖x‖ ≤ R₀) (y : Fin 3 → ℝ) :
    phiFn ρ Φ y = ∫ a : Fin 3 → ℝ, ρ a * rayH Φ a y := by
  obtain ⟨hmeas, _, hbound⟩ :=
    psiIntegrand_meas_and_bound hR₀ hρ_smooth hρ_supp hρ_zero hρ_rad hΦ_smooth hΦ_supp hΦ_rad
  have hΨ_int_y : Integrable (psiIntegrand ρ Φ y) (volume.prod volume) := by
    rcases hbound 0 with ⟨B0, hB0_int, hB0⟩
    exact hB0_int.mono' (hmeas y) (ae_of_all _ fun p => by
      simpa [norm_iteratedFDeriv_zero] using hB0 y p)
  have hstep1 : phiFn ρ Φ y = ∫ t in Ioi (0 : ℝ),
      ∫ z : Fin 3 → ℝ, t ^ 2 * ρ (y - t • z) * dot z (Φ (y + z)) := by
    rw [show phiFn ρ Φ y = ∫ p, psiIntegrand ρ Φ y p ∂(volume.prod volume) from rfl,
      integral_prod_symm _ hΨ_int_y]
    have hite : (fun t : ℝ => ∫ z : Fin 3 → ℝ, psiIntegrand ρ Φ y (z, t)) =
        Set.indicator (Ioi (0 : ℝ))
          (fun t => ∫ z : Fin 3 → ℝ, t ^ 2 * ρ (y - t • z) * dot z (Φ (y + z))) := by
      ext t
      by_cases ht : 0 < t
      · simp [psiIntegrand, Set.indicator_of_mem (mem_Ioi.mpr ht), if_pos ht]
      · simp [psiIntegrand, Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht), if_neg ht]
    rw [hite, integral_indicator measurableSet_Ioi]
  have hstep2 : ∀ t ∈ Ioi (0 : ℝ),
      (∫ z : Fin 3 → ℝ, t ^ 2 * ρ (y - t • z) * dot z (Φ (y + z))) =
      (t ^ 2)⁻¹ * ∫ a : Fin 3 → ℝ, ρ a * dot (y - a) (Φ (a + (1 + t⁻¹) • (y - a))) := by
    intro t ht
    have ht_pos : 0 < t := mem_Ioi.mp ht
    let h1 : (Fin 3 → ℝ) → ℝ := fun u => t ^ 2 * ρ (y - u) * dot (t⁻¹ • u) (Φ (y + t⁻¹ • u))
    have hcomp : (fun z : Fin 3 → ℝ => t ^ 2 * ρ (y - t • z) * dot z (Φ (y + z))) =
        fun z => h1 (t • z) := by ext z; simp [h1, inv_smul_smul₀ ht_pos.ne']
    rw [hcomp, Measure.integral_comp_smul_of_nonneg volume h1 t (hR := ht_pos.le)]
    have hfr : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
    rw [hfr, smul_eq_mul]
    have h1eq : (∫ u, h1 u) =
        ∫ a, t ^ 2 * ρ a * dot (t⁻¹ • (y - a)) (Φ (y + t⁻¹ • (y - a))) := by
      rw [← integral_sub_left_eq (fun a : Fin 3 → ℝ =>
        t ^ 2 * ρ a * dot (t⁻¹ • (y - a)) (Φ (y + t⁻¹ • (y - a)))) y]
      refine integral_congr_ae (ae_of_all _ fun u => by simp [h1])
    rw [h1eq, ← integral_const_mul]
    refine Eq.trans ?_ (integral_const_mul _ _)
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    dsimp only
    have harg : y + t⁻¹ • (y - a) = a + (1 + t⁻¹) • (y - a) := by rw [add_smul, one_smul]; abel
    rw [harg, dot_smul_left]; field_simp [ht_pos.ne']
  rw [hstep1, setIntegral_congr_fun measurableSet_Ioi hstep2,
    ← integral_Ioi_one_eq_Ioi_zero (fun s : ℝ =>
      ∫ a : Fin 3 → ℝ, ρ a * dot (y - a) (Φ (a + s • (y - a))))]
  have hQ_int := rayH_integrable_prod hR₀ hρ_smooth.continuous hρ_supp hρ_zero hρ_rad
    hΦ_smooth.continuous hΦ_supp hΦ_rad y
  rw [← integral_prod_symm _ hQ_int, integral_prod _ hQ_int]
  refine integral_congr_ae (ae_of_all _ fun a => by simp [rayH, integral_const_mul])

private lemma GFn_eq_rayJ {x₀ : Fin 3 → ℝ} {r R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    {ρ : (Fin 3 → ℝ) → ℝ} (hρ_cont : Continuous ρ) (hρ_supp : HasCompactSupport ρ)
    (hρ_zero : ∀ a, a ∉ closedBall x₀ r → ρ a = 0)
    (hρ_rad : ∀ a ∈ closedBall x₀ r, ‖a‖ ≤ R₀)
    {Φ : (Fin 3 → ℝ) → Fin 3 → ℝ} (hΦ_smooth : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦ_supp : HasCompactSupport Φ)
    (hΦ_rad : ∀ x ∈ tsupport Φ, ‖x‖ ≤ R₀) (y : Fin 3 → ℝ) (i : Fin 3) :
    GFn ρ Φ y i = ∫ a : Fin 3 → ℝ, ρ a * rayJ Φ i a y := by
  obtain ⟨Mρ, hMρ_nn, hMρ⟩ := exists_bound_of_continuous_compact_supp hρ_cont hρ_supp
  have hMρ' : ∀ a, |ρ a| ≤ Mρ := fun a => by simpa [Real.norm_eq_abs] using hMρ a
  have hcurl_cont : Continuous (curl Φ) := (contDiff_curl hΦ_smooth).continuous
  have hcurl_supp : HasCompactSupport (curl Φ) :=
    HasCompactSupport.of_support_subset_isCompact hΦ_supp (subset_closure.trans tsupport_curl_subset)
  obtain ⟨Mcurl, hMcurl_nn, hMcurl⟩ := exists_bound_of_continuous_compact_supp hcurl_cont hcurl_supp
  have hΓ_int := (gammaIntegrand_integrable_and_GFn_continuous hR₀ hρ_cont hρ_supp hρ_zero hρ_rad
    hΦ_smooth hΦ_supp hΦ_rad).1 y
  have hΓi_int : Integrable (fun p => gammaIntegrand ρ Φ y p i) (volume.prod volume) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).integrable_comp hΓ_int
  have hstep1 : GFn ρ Φ y i = ∫ t in Ioi (0 : ℝ),
      ∫ z : Fin 3 → ℝ, t * (1 + t) * ρ (y - t • z) * (cross z (curl Φ (y + z))) i := by
    rw [show GFn ρ Φ y i = (∫ p, gammaIntegrand ρ Φ y p ∂(volume.prod volume)) i from rfl,
      eval_integral_fin3 hΓ_int i, integral_prod_symm _ hΓi_int]
    have hite : (fun t : ℝ => ∫ z : Fin 3 → ℝ, gammaIntegrand ρ Φ y (z, t) i) =
        Set.indicator (Ioi (0 : ℝ)) (fun t =>
          ∫ z : Fin 3 → ℝ, t * (1 + t) * ρ (y - t • z) * (cross z (curl Φ (y + z))) i) := by
      ext t
      by_cases ht : 0 < t
      · simp [gammaIntegrand, Set.indicator_of_mem (mem_Ioi.mpr ht), if_pos ht]
      · simp [gammaIntegrand, Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht), if_neg ht]
    rw [hite, integral_indicator measurableSet_Ioi]
  have hstep2 : ∀ t ∈ Ioi (0 : ℝ),
      (∫ z : Fin 3 → ℝ, t * (1 + t) * ρ (y - t • z) * (cross z (curl Φ (y + z))) i) =
      (t ^ 2)⁻¹ * ∫ a : Fin 3 → ℝ,
        ρ a * ((1 + t⁻¹) * (cross (y - a) (curl Φ (a + (1 + t⁻¹) • (y - a)))) i) := by
    intro t ht
    have ht_pos : 0 < t := mem_Ioi.mp ht
    let h1 : (Fin 3 → ℝ) → ℝ := fun u =>
      t * (1 + t) * ρ (y - u) * (cross (t⁻¹ • u) (curl Φ (y + t⁻¹ • u))) i
    have hcomp : (fun z : Fin 3 → ℝ => t * (1 + t) * ρ (y - t • z) * (cross z (curl Φ (y + z))) i) =
        fun z => h1 (t • z) := by ext z; simp [h1, inv_smul_smul₀ ht_pos.ne']
    rw [hcomp, Measure.integral_comp_smul_of_nonneg volume h1 t (hR := ht_pos.le)]
    have hfr : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
    rw [hfr, smul_eq_mul]
    have h1eq : (∫ u, h1 u) =
        ∫ a, t * (1 + t) * ρ a * (cross (t⁻¹ • (y - a)) (curl Φ (y + t⁻¹ • (y - a)))) i := by
      rw [← integral_sub_left_eq (fun a : Fin 3 → ℝ =>
        t * (1 + t) * ρ a * (cross (t⁻¹ • (y - a)) (curl Φ (y + t⁻¹ • (y - a)))) i) y]
      refine integral_congr_ae (ae_of_all _ fun u => by simp [h1])
    rw [h1eq, ← integral_const_mul]
    refine Eq.trans ?_ (integral_const_mul _ _)
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    dsimp only
    have harg : y + t⁻¹ • (y - a) = a + (1 + t⁻¹) • (y - a) := by rw [add_smul, one_smul]; abel
    rw [harg, cross_smul_left, Pi.smul_apply, smul_eq_mul]
    field_simp [ht_pos.ne']; ring
  rw [hstep1, setIntegral_congr_fun measurableSet_Ioi hstep2,
    ← integral_Ioi_one_eq_Ioi_zero (fun s : ℝ =>
      ∫ a : Fin 3 → ℝ, ρ a * (s * (cross (y - a) (curl Φ (a + s • (y - a)))) i))]
  let D : ℝ := 2 * R₀
  let Dy : ℝ := ‖y - x₀‖ + max r 0 + 1
  have hDy_nn : 0 ≤ Dy := by positivity
  let Q : (Fin 3 → ℝ) × ℝ → ℝ :=
    fun p => ρ p.1 * (p.2 * (cross (y - p.1) (curl Φ (p.1 + p.2 • (y - p.1)))) i)
  have hQ_cont : Continuous Q :=
    (hρ_cont.comp continuous_fst).mul (continuous_snd.mul
      (((continuous_apply i).comp continuous_cross).comp
        ((continuous_const.sub continuous_fst).prodMk
          (hcurl_cont.comp (continuous_fst.add
            (continuous_snd.smul (continuous_const.sub continuous_fst)))))))
  have hQ_int : Integrable Q (volume.prod (volume.restrict (Ioi (1 : ℝ)))) := by
    rw [integrable_prod_iff hQ_cont.aestronglyMeasurable]
    have hslice : ∀ a : Fin 3 → ℝ, (∀ j : Fin 3, (y - a) j ≠ 0) →
        Integrable (fun s : ℝ => Q (a, s)) (volume.restrict (Ioi (1 : ℝ))) ∧
        ∫ s in Ioi (1 : ℝ), ‖Q (a, s)‖ ≤ (2 * Mρ * Mcurl * D ^ 2 * Dy) * dom3 Dy (y - a) := by
      intro a ha
      have hna : 0 < ‖y - a‖ := lt_of_lt_of_le (abs_pos.mpr (ha 0)) (abs_coord_le_norm (y - a) 0)
      by_cases ha_mem : a ∈ closedBall x₀ r
      · have hya_le : ‖y - a‖ ≤ Dy := by
          have h1 : ‖a - x₀‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using ha_mem
          have h2 : ‖y - a‖ ≤ ‖y - x₀‖ + ‖x₀ - a‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (y - x₀) (x₀ - a)
          rw [norm_sub_rev x₀ a] at h2; linarith [le_max_left r 0]
        let S : ℝ := max 1 (D / ‖y - a‖)
        have hbound_s : ∀ s ∈ Ioi (1 : ℝ),
            ‖Q (a, s)‖ ≤ Set.indicator (Ioc 1 S) (fun _ => 2 * Mρ * Mcurl * D) s := by
          intro s hs
          have hs_pos : 0 < s := by linarith [mem_Ioi.mp hs]
          by_cases hΦm : a + s • (y - a) ∈ tsupport Φ
          · have hs_le : s ≤ D / ‖y - a‖ := by
              rw [le_div_iff₀ hna]
              have h1 : s * ‖y - a‖ = ‖s • (y - a)‖ := by
                rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
              have heq : s • (y - a) = (a + s • (y - a)) - a := by abel
              rw [h1, heq]; exact (norm_sub_le _ _).trans (by linarith [hΦ_rad _ hΦm, hρ_rad _ ha_mem])
            rw [Set.indicator_of_mem (show s ∈ Ioc 1 S from ⟨hs, hs_le.trans (le_max_right _ _)⟩),
              Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hs_pos]
            have hcr : |(cross (y - a) (curl Φ (a + s • (y - a)))) i| ≤ 2 * ‖y - a‖ * Mcurl :=
              (abs_coord_le_norm _ i).trans ((norm_cross_le _ _).trans (by gcongr; exact hMcurl _))
            calc |ρ a| * (s * |(cross (y - a) (curl Φ (a + s • (y - a)))) i|)
                ≤ Mρ * (s * (2 * ‖y - a‖ * Mcurl)) := by gcongr; exact hMρ' a
              _ = 2 * Mρ * Mcurl * (s * ‖y - a‖) := by ring
              _ ≤ 2 * Mρ * Mcurl * D := by gcongr; exact (le_div_iff₀ hna).mp hs_le
          · simp only [Q, curl_eq_zero_of_notMem_tsupport hΦm, cross_zero_right, Pi.zero_apply,
              mul_zero, norm_zero]
            by_cases hsm : s ∈ Ioc 1 S
            · rw [Set.indicator_of_mem hsm]; positivity
            · rw [Set.indicator_of_notMem hsm]
        have hind_s : Integrable (Set.indicator (Ioc 1 S) (fun _ : ℝ => 2 * Mρ * Mcurl * D))
            (volume.restrict (Ioi (1 : ℝ))) :=
          ((integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc).integrableOn
        have hint_s := hind_s.mono'
          (hQ_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
          (ae_restrict_of_forall_mem measurableSet_Ioi hbound_s)
        refine ⟨hint_s, ?_⟩
        calc ∫ s in Ioi (1 : ℝ), ‖Q (a, s)‖
            ≤ ∫ s in Ioi (1 : ℝ), Set.indicator (Ioc 1 S) (fun _ => 2 * Mρ * Mcurl * D) s :=
              integral_mono_ae hint_s.norm hind_s (ae_restrict_of_forall_mem measurableSet_Ioi hbound_s)
          _ = (S - 1) * (2 * Mρ * Mcurl * D) := by
              rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self,
                setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (le_max_left _ _)]
          _ ≤ (D / ‖y - a‖) * (2 * Mρ * Mcurl * D) := by
              have hS1 : S - 1 ≤ D / ‖y - a‖ := by
                simp only [S]
                rcases max_cases (1 : ℝ) (D / ‖y - a‖) with ⟨h, _⟩ | ⟨h, _⟩
                · rw [h]; linarith [div_nonneg (by positivity : 0 ≤ D) hna.le]
                · rw [h]; linarith
              gcongr
          _ = 2 * Mρ * Mcurl * D ^ 2 * ‖y - a‖ * (‖y - a‖ ^ 2)⁻¹ := by field_simp [hna.ne']
          _ ≤ 2 * Mρ * Mcurl * D ^ 2 * Dy * dom3 Dy (y - a) :=
              mul_le_mul (by gcongr) (inv_norm_sq_le_dom3 ha hya_le) (by positivity) (by positivity)
      · have h0 : ∀ s : ℝ, Q (a, s) = 0 := fun s => by simp [Q, hρ_zero a ha_mem]
        simp only [h0, norm_zero, integral_zero]
        exact ⟨integrable_zero _ _ _, mul_nonneg (by positivity) (dom3_nonneg Dy (y - a))⟩
    have hae_sub : ∀ᵐ a : Fin 3 → ℝ ∂volume, ∀ j : Fin 3, (y - a) j ≠ 0 :=
      (mp_sub_left y).quasiMeasurePreserving.ae ae_all_coords_ne_zero
    refine ⟨by filter_upwards [hae_sub] with a ha using (hslice a ha).1, ?_⟩
    have hdom_a : Integrable (fun a : Fin 3 → ℝ =>
        (2 * Mρ * Mcurl * D ^ 2 * Dy) * dom3 Dy (y - a)) volume :=
      (integrable_comp_sub_left (integrable_dom3 Dy) y).const_mul _
    have hQ_meas : AEStronglyMeasurable Q (volume.prod (volume.restrict (Ioi (1 : ℝ)))) :=
      hQ_cont.aestronglyMeasurable
    refine hdom_a.mono' hQ_meas.norm.integral_prod_right' ?_
    filter_upwards [hae_sub] with a ha
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (hslice a ha).2
  rw [← integral_prod_symm Q hQ_int, integral_prod Q hQ_int]
  refine integral_congr_ae (ae_of_all _ fun a => by simp [Q, rayJ, integral_const_mul])

/-- Continuity of `(a, w) ↦ rayJ Φ i a w` on `{(a, w) | a ≠ w}`. -/
private lemma rayJ_continuousOn_ne {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    {Φ : (Fin 3 → ℝ) → Fin 3 → ℝ} (hΦ_smooth : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (hΦ_rad : ∀ x ∈ tsupport Φ, ‖x‖ ≤ R₀) (i : Fin 3) :
    ContinuousOn (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => rayJ Φ i p.1 p.2) {p | p.1 ≠ p.2} := by
  have hcurl_cont : Continuous (curl Φ) := (contDiff_curl hΦ_smooth).continuous
  intro ⟨a₀, w₀⟩ hne
  have hδ0 : 0 < ‖w₀ - a₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  let ε : ℝ := min 1 (‖w₀ - a₀‖ / 4)
  have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  let S₀ : ℝ := max 2 ((‖a₀‖ + 1 + R₀) / (‖w₀ - a₀‖ / 2) + 1)
  let K_p : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) → ℝ → ℝ :=
    fun p s => s * (cross (p.2 - p.1) (curl Φ (p.1 + s • (p.2 - p.1)))) i
  have hK_cont : Continuous (fun q : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × ℝ => K_p q.1 q.2) :=
    continuous_snd.mul (((continuous_apply i).comp continuous_cross).comp
      (((continuous_snd.comp continuous_fst).sub (continuous_fst.comp continuous_fst)).prodMk
        (hcurl_cont.comp ((continuous_fst.comp continuous_fst).add
          (continuous_snd.smul ((continuous_snd.comp continuous_fst).sub
            (continuous_fst.comp continuous_fst)))))))
  obtain ⟨BK, hBK⟩ := ((isCompact_closedBall (a₀, w₀) ε).prod
    (isCompact_Icc (a := (1 : ℝ)) (b := S₀))).exists_bound_of_continuousOn hK_cont.continuousOn
  let bnd : ℝ → ℝ := Set.indicator (Ioc 1 S₀) (fun _ => max BK 0)
  have hbnd_int : Integrable bnd (volume.restrict (Ioi (1 : ℝ))) :=
    ((integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc).integrableOn
  refine ContinuousAt.continuousWithinAt ?_
  refine continuousAt_of_dominated (bound := bnd)
    (Eventually.of_forall fun p =>
      (hK_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ?_ hbnd_int
    (ae_of_all _ fun s => (hK_cont.comp (continuous_id.prodMk continuous_const)).continuousAt)
  filter_upwards [Metric.ball_mem_nhds (a₀, w₀) hε_pos] with p hp
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => ?_
  have ha_dist : ‖p.1 - a₀‖ < ε := lt_of_le_of_lt (le_max_left _ _) hp
  have hw_dist : ‖p.2 - w₀‖ < ε := lt_of_le_of_lt (le_max_right _ _) hp
  have ha1 : ‖p.1 - a₀‖ < 1 := lt_of_lt_of_le ha_dist (min_le_left _ _)
  have ha4 : ‖p.1 - a₀‖ < ‖w₀ - a₀‖ / 4 := lt_of_lt_of_le ha_dist (min_le_right _ _)
  have hw4 : ‖p.2 - w₀‖ < ‖w₀ - a₀‖ / 4 := lt_of_lt_of_le hw_dist (min_le_right _ _)
  have hlb : ‖w₀ - a₀‖ / 2 ≤ ‖p.2 - p.1‖ := by
    have heq : w₀ - a₀ = (w₀ - p.2) + ((p.2 - p.1) + (p.1 - a₀)) := by abel
    have htri : ‖w₀ - a₀‖ ≤ ‖w₀ - p.2‖ + ‖p.2 - p.1‖ + ‖p.1 - a₀‖ := by
      calc ‖w₀ - a₀‖ = ‖(w₀ - p.2) + ((p.2 - p.1) + (p.1 - a₀))‖ := by rw [heq]
        _ ≤ ‖w₀ - p.2‖ + ‖(p.2 - p.1) + (p.1 - a₀)‖ := norm_add_le _ _
        _ ≤ ‖w₀ - p.2‖ + (‖p.2 - p.1‖ + ‖p.1 - a₀‖) := by gcongr; exact norm_add_le _ _
        _ = ‖w₀ - p.2‖ + ‖p.2 - p.1‖ + ‖p.1 - a₀‖ := by ring
    rw [norm_sub_rev w₀ p.2] at htri; linarith
  by_cases hs_le : s ≤ S₀
  · simp only [bnd, Set.indicator_of_mem (show s ∈ Ioc 1 S₀ from ⟨hs, hs_le⟩)]
    exact (hBK (p, s) ⟨Metric.ball_subset_closedBall hp, ⟨(mem_Ioi.mp hs).le, hs_le⟩⟩).trans (le_max_left _ _)
  · push_neg at hs_le
    have hs_pos : 0 ≤ s := by linarith [mem_Ioi.mp hs]
    have hnot : p.1 + s • (p.2 - p.1) ∉ tsupport Φ := by
      intro hmem
      have h1 : s * (‖w₀ - a₀‖ / 2) ≤ ‖s • (p.2 - p.1)‖ := by
        rw [norm_smul, Real.norm_of_nonneg hs_pos]; gcongr
      have h2 : ‖s • (p.2 - p.1)‖ ≤ ‖p.1 + s • (p.2 - p.1)‖ + ‖p.1‖ := by
        simpa [add_sub_cancel_left] using norm_sub_le (p.1 + s • (p.2 - p.1)) p.1
      have h3 : ‖p.1‖ ≤ ‖a₀‖ + 1 := by
        have := norm_add_le (p.1 - a₀) a₀; rw [sub_add_cancel] at this; linarith
      have h4 : (‖a₀‖ + 1 + R₀) / (‖w₀ - a₀‖ / 2) + 1 < s :=
        lt_of_le_of_lt (le_max_right _ _) hs_le
      have h5 : ‖a₀‖ + 1 + R₀ < s * (‖w₀ - a₀‖ / 2) :=
        (div_lt_iff₀ (by positivity)).mp (show (‖a₀‖ + 1 + R₀) / (‖w₀ - a₀‖ / 2) < s by linarith)
      linarith [hΦ_rad _ hmem]
    have h0 : K_p p s = 0 := by
      simp only [K_p, curl_eq_zero_of_notMem_tsupport hnot, cross_zero_right, Pi.zero_apply, mul_zero]
    change ‖K_p p s‖ ≤ bnd s
    rw [h0, norm_zero]
    simp only [bnd, Set.indicator_of_notMem (show s ∉ Ioc 1 S₀ from fun h => not_lt_of_ge h.2 hs_le), le_refl]

/-- 1D FTC along a coordinate segment for `rayH` when `a` misses the line through `y` in direction `i`. -/
private lemma rayH_sub_eq_integral_rayJ {R₀ : ℝ}
    {Φ : (Fin 3 → ℝ) → Fin 3 → ℝ} (hΦ_smooth : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (hΦ_rad : ∀ x ∈ tsupport Φ, ‖x‖ ≤ R₀)
    (i j : Fin 3) (hij : j ≠ i) (y a : Fin 3 → ℝ) (haj : a j ≠ y j) (h : ℝ) :
    rayH Φ a (y + h • Pi.single i 1) - rayH Φ a y =
    h * ∫ θ in Ioc (0 : ℝ) 1,
      (rayJ Φ i a (y + (θ * h) • Pi.single i 1) - Φ (y + (θ * h) • Pi.single i 1) i) := by
  let e : Fin 3 → ℝ := Pi.single i 1
  have hej : e j = 0 := Pi.single_eq_of_ne hij 1
  have hδa : 0 < |y j - a j| := abs_pos.mpr (sub_ne_zero.mpr haj.symm)
  let Sa : ℝ := max 2 ((‖a‖ + R₀) / |y j - a j| + 1)
  have hSa_gt : 1 < Sa := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_left _ _)
  have hvanish : ∀ τ s : ℝ, Sa ≤ s → a + s • (y + τ • e - a) ∉ tsupport Φ := by
    intro τ s hs hmem
    have hdist_ge : |y j - a j| ≤ ‖y + τ • e - a‖ := by
      have hj_eq : (y + τ • e - a) j = y j - a j := by simp [hej]
      rw [← hj_eq]; exact abs_coord_le_norm _ j
    have hs_pos : 0 ≤ s := by linarith
    have h1 : s * |y j - a j| ≤ ‖s • (y + τ • e - a)‖ := by
      rw [norm_smul, Real.norm_of_nonneg hs_pos]; gcongr
    have h2 : ‖s • (y + τ • e - a)‖ ≤ ‖a + s • (y + τ • e - a)‖ + ‖a‖ := by
      simpa [add_sub_cancel_left] using norm_sub_le (a + s • (y + τ • e - a)) a
    have h3 : (‖a‖ + R₀) / |y j - a j| + 1 ≤ s := (le_max_right _ _).trans hs
    have h4 : ‖a‖ + R₀ + |y j - a j| ≤ s * |y j - a j| := by
      have := (div_le_iff₀ hδa).mp (show (‖a‖ + R₀) / |y j - a j| ≤ s - 1 by linarith); linarith
    linarith [hΦ_rad _ hmem]
  have hH_fin : ∀ τ : ℝ, rayH Φ a (y + τ • e) =
      ∫ s in (1 : ℝ)..Sa, dot (y + τ • e - a) (Φ (a + s • (y + τ • e - a))) := by
    intro τ
    rw [intervalIntegral.integral_of_le hSa_gt.le]
    refine setIntegral_eq_of_subset_zero measurableSet_Ioc measurableSet_Ioi Ioc_subset_Ioi_self ?_
    intro s hs1 hns
    have hs : Sa < s := by simp only [mem_Ioc, not_and, not_le] at hns; exact hns hs1
    rw [image_eq_zero_of_notMem_tsupport (hvanish τ s hs.le), dot_zero_right]
  have hJ_fin : ∀ τ : ℝ, rayJ Φ i a (y + τ • e) =
      ∫ s in (1 : ℝ)..Sa, s * (cross (y + τ • e - a) (curl Φ (a + s • (y + τ • e - a)))) i := by
    intro τ
    rw [intervalIntegral.integral_of_le hSa_gt.le]
    refine setIntegral_eq_of_subset_zero measurableSet_Ioc measurableSet_Ioi Ioc_subset_Ioi_self ?_
    intro s hs1 hns
    have hs : Sa < s := by simp only [mem_Ioc, not_and, not_le] at hns; exact hns hs1
    rw [curl_eq_zero_of_notMem_tsupport (hvanish τ s hs.le), cross_zero_right, Pi.zero_apply, mul_zero]
  have hdH : ∀ τ₀ : ℝ, HasDerivAt (fun τ : ℝ => rayH Φ a (y + τ • e))
      (rayJ Φ i a (y + τ₀ • e) - Φ (y + τ₀ • e) i) τ₀ := by
    intro τ₀
    simp_rw [hH_fin]
    let w₀ : Fin 3 → ℝ := y + τ₀ • e
    let F_s : ℝ → ℝ → ℝ := fun τ s => dot (y + τ • e - a) (Φ (a + s • (y + τ • e - a)))
    let F'_s : ℝ → ℝ → ℝ := fun τ s =>
      Φ (a + s • (y + τ • e - a)) i +
        s * (∑ k : Fin 3, ((y + τ • e) k - a k) *
          dCoord i (fun w => Φ w k) (a + s • (y + τ • e - a)))
    have hd_pt : ∀ τ s : ℝ, HasDerivAt (fun u => F_s u s) (F'_s τ s) τ := by
      intro τ s
      have h0 : HasDerivAt
          (fun τ_1 : ℝ => dot (y + τ • e + τ_1 • Pi.single i 1 - a)
            (Φ (a + s • (y + τ • e + τ_1 • Pi.single i 1 - a))))
          (F'_s τ s) (τ - τ) := by
        simpa [F'_s, e] using hasDerivAt_dot_ray hΦ_smooth a (y + τ • e) i s
      have hsub : HasDerivAt (fun u : ℝ => u - τ) 1 τ := (hasDerivAt_id τ).sub_const τ
      have hshift := HasDerivAt.comp (h := fun u : ℝ => u - τ) τ h0 hsub
      rw [mul_one] at hshift
      refine hshift.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
      have heq : y + τ • e + (u - τ) • e = y + u • e := by rw [add_assoc, ← add_smul]; simp
      simp [F_s, e, heq]
    have hF'_cont : Continuous (fun p : ℝ × ℝ => F'_s p.1 p.2) := by
      have h1 : Continuous (fun p : ℝ × ℝ => Φ (a + p.2 • (y + p.1 • e - a)) i) :=
        ((continuous_apply i).comp hΦ_smooth.continuous).comp
          (continuous_const.add (continuous_snd.smul
            ((continuous_const.add (continuous_fst.smul continuous_const)).sub continuous_const)))
      have h2 : Continuous (fun p : ℝ × ℝ => p.2 *
          ∑ k : Fin 3, ((y + p.1 • e) k - a k) *
            dCoord i (fun w => Φ w k) (a + p.2 • (y + p.1 • e - a))) := by
        refine continuous_snd.mul (continuous_finsetSum _ fun k _ => ?_)
        have hΦk : ContDiff ℝ (⊤ : ℕ∞) (fun w' => Φ w' k) :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).contDiff.comp hΦ_smooth
        have hdk : Continuous (fun w => dCoord i (fun w' => Φ w' k) w) := by
          change Continuous (fun w => (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ)))
            (fderiv ℝ (fun w' => Φ w' k) w))
          exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).continuous.comp
            (hΦk.continuous_fderiv (by simp))
        have harg : Continuous (fun p : ℝ × ℝ => a + p.2 • (y + p.1 • e - a)) :=
          continuous_const.add (continuous_snd.smul
            ((continuous_const.add (continuous_fst.smul continuous_const)).sub continuous_const))
        have hlin : Continuous (fun p : ℝ × ℝ => (y + p.1 • e) k - a k) := by
          have hadd : Continuous (fun p : ℝ × ℝ => y + p.1 • e) :=
            continuous_const.add (continuous_fst.smul continuous_const)
          exact ((continuous_apply k).comp hadd).sub continuous_const
        exact hlin.mul (hdk.comp harg)
      exact h1.add h2
    obtain ⟨B_a, hBa⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (τ₀ - 1) (τ₀ + 1) ×ˢ Icc (1 : ℝ) Sa)).exists_bound_of_continuousOn
        hF'_cont.continuousOn
    have hF_cont_s : ∀ τ, Continuous (F_s τ) := fun τ =>
      continuous_dot.comp (continuous_const.prodMk (hΦ_smooth.continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const))))
    have hd_int := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (F := F_s) (F' := F'_s) (bound := fun _ => max B_a 0)
      (Metric.ball_mem_nhds τ₀ zero_lt_one)
      (Eventually.of_forall fun τ => (hF_cont_s τ).aestronglyMeasurable)
      ((hF_cont_s τ₀).intervalIntegrable 1 Sa)
      ((hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (ae_of_all _ fun s hs τ hτ => by
        rw [Set.uIoc_of_le hSa_gt.le] at hs
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hτ
        exact (hBa (τ, s) ⟨⟨by linarith, by linarith⟩, ⟨hs.1.le, hs.2⟩⟩).trans (le_max_left _ _))
      (intervalIntegrable_const (μ := volume))
      (ae_of_all _ fun s _ τ _ => hd_pt τ s)
    refine hd_int.2.congr_deriv ?_
    have hsplit : ∀ s : ℝ, F'_s τ₀ s =
        (Φ (a + s • (w₀ - a)) i +
          s * ∑ k : Fin 3, (w₀ k - a k) * dCoord k (fun w => Φ w i) (a + s • (w₀ - a))) +
        s * (cross (w₀ - a) (curl Φ (a + s • (w₀ - a)))) i := by
      intro s
      have hid := cross_curl_identity Φ a w₀ i s
      simp only [F'_s, w₀] at hid ⊢
      rw [← hid]
      ring
    simp_rw [hsplit]
    have hc1 : Continuous (fun s : ℝ => Φ (a + s • (w₀ - a)) i +
        s * ∑ k : Fin 3, (w₀ k - a k) * dCoord k (fun w => Φ w i) (a + s • (w₀ - a))) := by
      have h1 : Continuous (fun s : ℝ => Φ (a + s • (w₀ - a)) i) :=
        ((continuous_apply i).comp hΦ_smooth.continuous).comp
          (continuous_const.add (continuous_id.smul continuous_const))
      have h2 : Continuous (fun s : ℝ => s *
          ∑ k : Fin 3, (w₀ k - a k) * dCoord k (fun w => Φ w i) (a + s • (w₀ - a))) := by
        refine continuous_id.mul (continuous_finsetSum _ fun k _ => continuous_const.mul ?_)
        have hΦi : ContDiff ℝ (⊤ : ℕ∞) (fun w' => Φ w' i) :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff.comp hΦ_smooth
        have hdk : Continuous (fun w => dCoord k (fun w' => Φ w' i) w) := by
          change Continuous (fun w => (ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ)))
            (fderiv ℝ (fun w' => Φ w' i) w))
          exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ))).continuous.comp
            (hΦi.continuous_fderiv (by simp))
        exact hdk.comp (continuous_const.add (continuous_id.smul continuous_const))
      exact h1.add h2
    have hc2 : Continuous (fun s : ℝ => s * (cross (w₀ - a) (curl Φ (a + s • (w₀ - a)))) i) :=
      continuous_id.mul (((continuous_apply i).comp continuous_cross).comp
        (continuous_const.prodMk ((contDiff_curl hΦ_smooth).continuous.comp
          (continuous_const.add (continuous_id.smul continuous_const)))))
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable 1 Sa) (hc2.intervalIntegrable 1 Sa)]
    have hftc_s := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hasDerivAt_s_mul_Phi hΦ_smooth a w₀ i s) (hc1.intervalIntegrable 1 Sa)
    rw [hftc_s, ← hJ_fin τ₀]
    have hSa_zero : Φ (a + Sa • (w₀ - a)) i = 0 := by
      simp [w₀, image_eq_zero_of_notMem_tsupport (hvanish τ₀ Sa le_rfl)]
    have h1_eq : a + (1 : ℝ) • (w₀ - a) = w₀ := by simp
    rw [hSa_zero, h1_eq]; ring
  have hdθ : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => rayH Φ a (y + (u * h) • e))
        (h * (rayJ Φ i a (y + (θ * h) • e) - Φ (y + (θ * h) • e) i)) θ := by
    intro θ _
    have hmul : HasDerivAt (fun u : ℝ => u * h) h θ := by
      simpa using (hasDerivAt_id θ).mul_const h
    change HasDerivAt ((fun τ : ℝ => rayH Φ a (y + τ • e)) ∘ fun u : ℝ => u * h) _ θ
    exact ((hdH (θ * h)).comp θ hmul).congr_deriv (by ring)
  have hcont_θ : Continuous (fun θ : ℝ =>
      h * (rayJ Φ i a (y + (θ * h) • e) - Φ (y + (θ * h) • e) i)) := by
    have hR₀' : 0 ≤ max R₀ 0 := le_max_right _ _
    have hrad' : ∀ x ∈ tsupport Φ, ‖x‖ ≤ max R₀ 0 := fun x hx => (hΦ_rad x hx).trans (le_max_left _ _)
    have hmap_cont : Continuous (fun θ : ℝ => (a, y + (θ * h) • e)) :=
      continuous_const.prodMk (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const))
    have hmap_ne : ∀ θ : ℝ, (a, y + (θ * h) • e) ∈ {p : (Fin 3 → ℝ) × (Fin 3 → ℝ) | p.1 ≠ p.2} := by
      intro θ h_eq
      have : a j = (y + (θ * h) • e) j := congrArg (fun v => v j) h_eq
      simp [hej] at this; exact haj this
    have hJ_cont : Continuous (fun θ : ℝ => rayJ Φ i a (y + (θ * h) • e)) :=
      (rayJ_continuousOn_ne hR₀' hΦ_smooth hrad' i).comp_continuous hmap_cont hmap_ne
    exact continuous_const.mul (hJ_cont.sub (((continuous_apply i).comp hΦ_smooth.continuous).comp
      (continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const))))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdθ (hcont_θ.intervalIntegrable 0 1)
  simp only [one_mul, zero_mul, zero_smul, add_zero] at hftc
  rw [← hftc, intervalIntegral.integral_of_le zero_le_one, integral_const_mul]

/-- Key pointwise identity `grad φ y + Φ y = G y`. -/
private lemma grad_phiFn_add_eq_GFn {x₀ : Fin 3 → ℝ} {r R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    {ρ : (Fin 3 → ℝ) → ℝ} (hρ_smooth : ContDiff ℝ (⊤ : ℕ∞) ρ) (hρ_supp : HasCompactSupport ρ)
    (hρ_zero : ∀ a, a ∉ closedBall x₀ r → ρ a = 0)
    (hρ_rad : ∀ a ∈ closedBall x₀ r, ‖a‖ ≤ R₀)
    (hρ_int_eq : ∫ a, ρ a = 1) (hρ_int : Integrable ρ volume)
    {Φ : (Fin 3 → ℝ) → Fin 3 → ℝ} (hΦ_smooth : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦ_supp : HasCompactSupport Φ)
    (hΦ_rad : ∀ x ∈ tsupport Φ, ‖x‖ ≤ R₀) (y : Fin 3 → ℝ) :
    grad (phiFn ρ Φ) y + Φ y = GFn ρ Φ y := by
  have hφ_smooth := phiFn_contDiff hR₀ hρ_smooth hρ_supp hρ_zero hρ_rad hΦ_smooth hΦ_supp hΦ_rad
  have hG_cont := (gammaIntegrand_integrable_and_GFn_continuous hR₀ hρ_smooth.continuous hρ_supp
    hρ_zero hρ_rad hΦ_smooth hΦ_supp hΦ_rad).2
  obtain ⟨Mρ, hMρ_nn, hMρ⟩ := exists_bound_of_continuous_compact_supp hρ_smooth.continuous hρ_supp
  have hMρ' : ∀ a, |ρ a| ≤ Mρ := fun a => by simpa [Real.norm_eq_abs] using hMρ a
  obtain ⟨MΦ, hMΦ_nn, hMΦ⟩ := exists_bound_of_continuous_compact_supp hΦ_smooth.continuous hΦ_supp
  have hcurl_cont : Continuous (curl Φ) := (contDiff_curl hΦ_smooth).continuous
  have hcurl_supp : HasCompactSupport (curl Φ) :=
    HasCompactSupport.of_support_subset_isCompact hΦ_supp (subset_closure.trans tsupport_curl_subset)
  obtain ⟨Mcurl, hMcurl_nn, hMcurl⟩ := exists_bound_of_continuous_compact_supp hcurl_cont hcurl_supp
  let D : ℝ := 2 * R₀
  ext i
  simp only [Pi.add_apply]
  change dCoord i (phiFn ρ Φ) y + Φ y i = GFn ρ Φ y i
  let j : Fin 3 := ⟨(i.val + 1) % 3, Nat.mod_lt _ (by norm_num)⟩
  have hij : j ≠ i := by fin_cases i <;> decide
  let e : Fin 3 → ℝ := Pi.single i 1
  have hej : e j = 0 := Pi.single_eq_of_ne hij 1
  have he1 : ‖e‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro k; simp [e, Pi.single_apply]; split_ifs <;> norm_num
  have hdiff_quot : ∀ h : ℝ, 0 < h → h ≤ 1 →
      (phiFn ρ Φ (y + h • e) - phiFn ρ Φ y) / h =
      ∫ θ in Ioc (0 : ℝ) 1, (GFn ρ Φ (y + (θ * h) • e) i - Φ (y + (θ * h) • e) i) := by
    intro h hh_pos hh_le
    have hint_H : ∀ w : Fin 3 → ℝ, Integrable (fun a : Fin 3 → ℝ => ρ a * rayH Φ a w) volume := by
      intro w
      have hQ := (rayH_integrable_prod hR₀ hρ_smooth.continuous hρ_supp hρ_zero hρ_rad
        hΦ_smooth.continuous hΦ_supp hΦ_rad w).integral_prod_left
      exact hQ.congr (ae_of_all _ fun a => by simp [rayH, integral_const_mul])
    have hsub_int : phiFn ρ Φ (y + h • e) - phiFn ρ Φ y =
        ∫ a : Fin 3 → ℝ, ρ a * (rayH Φ a (y + h • e) - rayH Φ a y) := by
      rw [phiFn_eq_rayH hR₀ hρ_smooth hρ_supp hρ_zero hρ_rad hΦ_smooth hΦ_supp hΦ_rad (y + h • e),
        phiFn_eq_rayH hR₀ hρ_smooth hρ_supp hρ_zero hρ_rad hΦ_smooth hΦ_supp hΦ_rad y,
        ← integral_sub (hint_H (y + h • e)) (hint_H y)]
      exact integral_congr_ae (ae_of_all _ fun a => by ring)
    let R : (Fin 3 → ℝ) × ℝ → ℝ :=
      fun p => ρ p.1 * (rayJ Φ i p.1 (y + (p.2 * h) • e) - Φ (y + (p.2 * h) • e) i)
    have hR_meas : AEStronglyMeasurable R (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
      let U : Set ((Fin 3 → ℝ) × ℝ) := {p | p.1 j ≠ y j}
      have hU_open : IsOpen U := isOpen_ne.preimage ((continuous_apply j).comp continuous_fst)
      have hmap_cont : Continuous (fun p : (Fin 3 → ℝ) × ℝ => (p.1, y + (p.2 * h) • e)) :=
        continuous_fst.prodMk (continuous_const.add ((continuous_snd.mul continuous_const).smul continuous_const))
      have hmap_sub : MapsTo (fun p : (Fin 3 → ℝ) × ℝ => (p.1, y + (p.2 * h) • e)) U
          {q : (Fin 3 → ℝ) × (Fin 3 → ℝ) | q.1 ≠ q.2} := by
        intro p hp h_eq
        have : p.1 j = (y + (p.2 * h) • e) j := congrArg (fun v => v j) h_eq
        simp [hej] at this; exact hp this
      have hR_cont_U : ContinuousOn R U :=
        (hρ_smooth.continuous.comp continuous_fst).continuousOn.mul
          (((rayJ_continuousOn_ne hR₀ hΦ_smooth hΦ_rad i).comp hmap_cont.continuousOn hmap_sub).sub
            (((continuous_apply i).comp hΦ_smooth.continuous).comp
              (continuous_const.add ((continuous_snd.mul continuous_const).smul continuous_const))).continuousOn)
      have hmr := hR_cont_U.aestronglyMeasurable
        (μ := volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) hU_open.measurableSet
      have hae_U : ∀ᵐ p : (Fin 3 → ℝ) × ℝ ∂(volume.prod (volume.restrict (Ioc (0 : ℝ) 1))), p ∈ U :=
        Measure.quasiMeasurePreserving_fst.ae (ae_coord_ne y j)
      rwa [Measure.restrict_eq_self_of_ae_mem hae_U] at hmr
    let D1 : ℝ := ‖y - x₀‖ + 2 + max r 0
    have hD1_nn : 0 ≤ D1 := by positivity
    have hslice_θ : ∀ θ ∈ Ioc (0 : ℝ) 1,
        Integrable (fun a : Fin 3 → ℝ => R (a, θ)) volume ∧
        ∫ a : Fin 3 → ℝ, ‖R (a, θ)‖ ≤
          (2 * Mρ * Mcurl * D ^ 2 * D1) * (∫ u, dom3 D1 u) +
          (Mρ * MΦ) * (volume (closedBall x₀ r)).toReal := by
      intro θ hθ
      let w : Fin 3 → ℝ := y + (θ * h) • e
      have hw_dist : ‖w - y‖ ≤ 1 := by
        calc ‖w - y‖ = (θ * h) * ‖e‖ := by
              simp [w, norm_smul, Real.norm_of_nonneg (mul_nonneg hθ.1.le hh_pos.le)]
          _ ≤ 1 * 1 := mul_le_mul (mul_le_one₀ hθ.2 hh_pos.le hh_le) he1 (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hdom_a : ∀ a : Fin 3 → ℝ, (∀ k : Fin 3, (w - a) k ≠ 0) →
          ‖R (a, θ)‖ ≤ (2 * Mρ * Mcurl * D ^ 2 * D1) * dom3 D1 (w - a) +
            Set.indicator (closedBall x₀ r) (fun _ => Mρ * MΦ) a := by
        intro a ha
        by_cases ha_mem : a ∈ closedBall x₀ r
        · have hna : 0 < ‖w - a‖ := lt_of_lt_of_le (abs_pos.mpr (ha 0)) (abs_coord_le_norm (w - a) 0)
          have hwa_le : ‖w - a‖ ≤ D1 := by
            have h1 : ‖a - x₀‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using ha_mem
            have h2 : ‖w - a‖ ≤ ‖w - y‖ + ‖y - x₀‖ + ‖x₀ - a‖ := by
              calc ‖w - a‖ = ‖(w - y) + ((y - x₀) + (x₀ - a))‖ := by congr 1; abel
                _ ≤ ‖w - y‖ + ‖(y - x₀) + (x₀ - a)‖ := norm_add_le _ _
                _ ≤ ‖w - y‖ + (‖y - x₀‖ + ‖x₀ - a‖) := by gcongr; exact norm_add_le _ _
                _ = ‖w - y‖ + ‖y - x₀‖ + ‖x₀ - a‖ := by ring
            rw [norm_sub_rev x₀ a] at h2; linarith [le_max_left r 0]
          let S : ℝ := max 1 (D / ‖w - a‖)
          have hJ_le : |rayJ Φ i a w| ≤ 2 * Mcurl * D ^ 2 * D1 * dom3 D1 (w - a) := by
            have hpt : ∀ s ∈ Ioi (1 : ℝ),
                ‖s * (cross (w - a) (curl Φ (a + s • (w - a)))) i‖ ≤
                  Set.indicator (Ioc 1 S) (fun _ => 2 * Mcurl * D) s := by
              intro s hs
              have hs_pos : 0 < s := by linarith [mem_Ioi.mp hs]
              by_cases hΦm : a + s • (w - a) ∈ tsupport Φ
              · have hs_le : s ≤ D / ‖w - a‖ := by
                  rw [le_div_iff₀ hna]
                  have h1 : s * ‖w - a‖ = ‖s • (w - a)‖ := by
                    rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
                  have heq : s • (w - a) = (a + s • (w - a)) - a := by abel
                  rw [h1, heq]; exact (norm_sub_le _ _).trans (by linarith [hΦ_rad _ hΦm, hρ_rad _ ha_mem])
                rw [Set.indicator_of_mem (show s ∈ Ioc 1 S from ⟨hs, hs_le.trans (le_max_right _ _)⟩),
                  Real.norm_eq_abs, abs_mul, abs_of_pos hs_pos]
                have hcr : |(cross (w - a) (curl Φ (a + s • (w - a)))) i| ≤ 2 * ‖w - a‖ * Mcurl :=
                  (abs_coord_le_norm _ i).trans ((norm_cross_le _ _).trans (by gcongr; exact hMcurl _))
                calc s * |(cross (w - a) (curl Φ (a + s • (w - a)))) i|
                    ≤ s * (2 * ‖w - a‖ * Mcurl) := by gcongr
                  _ = 2 * Mcurl * (s * ‖w - a‖) := by ring
                  _ ≤ 2 * Mcurl * D := by gcongr; exact (le_div_iff₀ hna).mp hs_le
              · simp only [curl_eq_zero_of_notMem_tsupport hΦm, cross_zero_right, Pi.zero_apply,
                  mul_zero, norm_zero]
                by_cases hsm : s ∈ Ioc 1 S
                · rw [Set.indicator_of_mem hsm]; positivity
                · rw [Set.indicator_of_notMem hsm]
            have hind_s : Integrable (Set.indicator (Ioc 1 S) (fun _ : ℝ => 2 * Mcurl * D))
                (volume.restrict (Ioi (1 : ℝ))) :=
              ((integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc).integrableOn
            have hcont_s : Continuous (fun s : ℝ => s * (cross (w - a) (curl Φ (a + s • (w - a)))) i) :=
              continuous_id.mul (((continuous_apply i).comp continuous_cross).comp
                (continuous_const.prodMk (hcurl_cont.comp
                  (continuous_const.add (continuous_id.smul continuous_const)))))
            have hint_s := hind_s.mono' hcont_s.aestronglyMeasurable
              (ae_restrict_of_forall_mem measurableSet_Ioi hpt)
            calc |rayJ Φ i a w| = ‖∫ s in Ioi (1 : ℝ), s * (cross (w - a) (curl Φ (a + s • (w - a)))) i‖ := rfl
              _ ≤ ∫ s in Ioi (1 : ℝ), ‖s * (cross (w - a) (curl Φ (a + s • (w - a)))) i‖ :=
                  norm_integral_le_integral_norm _
              _ ≤ ∫ s in Ioi (1 : ℝ), Set.indicator (Ioc 1 S) (fun _ => 2 * Mcurl * D) s :=
                  integral_mono_ae hint_s.norm hind_s (ae_restrict_of_forall_mem measurableSet_Ioi hpt)
              _ = (S - 1) * (2 * Mcurl * D) := by
                  rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self,
                    setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (le_max_left _ _)]
              _ ≤ (D / ‖w - a‖) * (2 * Mcurl * D) := by
                  have hS1 : S - 1 ≤ D / ‖w - a‖ := by
                    simp only [S]
                    rcases max_cases (1 : ℝ) (D / ‖w - a‖) with ⟨h', _⟩ | ⟨h', _⟩
                    · rw [h']; linarith [div_nonneg (by positivity : 0 ≤ D) hna.le]
                    · rw [h']; linarith
                  gcongr
              _ = 2 * Mcurl * D ^ 2 * ‖w - a‖ * (‖w - a‖ ^ 2)⁻¹ := by field_simp [hna.ne']
              _ ≤ 2 * Mcurl * D ^ 2 * D1 * dom3 D1 (w - a) :=
                  mul_le_mul (by gcongr) (inv_norm_sq_le_dom3 ha hwa_le) (by positivity) (by positivity)
          rw [Set.indicator_of_mem ha_mem]
          simp only [R, Real.norm_eq_abs, abs_mul]
          have hΦw : |Φ w i| ≤ MΦ := (abs_coord_le_norm _ i).trans (hMΦ w)
          calc |ρ a| * |rayJ Φ i a w - Φ w i|
              ≤ Mρ * (|rayJ Φ i a w| + |Φ w i|) :=
                mul_le_mul (hMρ' a) (abs_sub _ _) (abs_nonneg _) hMρ_nn
            _ ≤ Mρ * (2 * Mcurl * D ^ 2 * D1 * dom3 D1 (w - a) + MΦ) := by gcongr
            _ = 2 * Mρ * Mcurl * D ^ 2 * D1 * dom3 D1 (w - a) + Mρ * MΦ := by ring
        · simp only [R, hρ_zero a ha_mem, zero_mul, norm_zero, Set.indicator_of_notMem ha_mem, add_zero]
          exact mul_nonneg (by positivity) (dom3_nonneg D1 (w - a))
      have hdom_int : Integrable (fun a : Fin 3 → ℝ =>
          (2 * Mρ * Mcurl * D ^ 2 * D1) * dom3 D1 (w - a) +
          Set.indicator (closedBall x₀ r) (fun _ => Mρ * MΦ) a) volume :=
        ((integrable_comp_sub_left (integrable_dom3 D1) w).const_mul _).add
          ((integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
            measurableSet_closedBall)
      have hmeas_a : AEStronglyMeasurable (fun a : Fin 3 → ℝ => R (a, θ)) volume := by
        let U1 : Set (Fin 3 → ℝ) := {a | a j ≠ y j}
        have hU1 : IsOpen U1 := isOpen_ne.preimage (continuous_apply j)
        have hmap_sub : MapsTo (fun a : Fin 3 → ℝ => (a, w)) U1
            {q : (Fin 3 → ℝ) × (Fin 3 → ℝ) | q.1 ≠ q.2} := by
          intro a ha h_eq
          have : a j = w j := congrArg (fun v => v j) h_eq
          simp [w, hej] at this; exact ha this
        have hcont_a : ContinuousOn (fun a : Fin 3 → ℝ => R (a, θ)) U1 := by
          change ContinuousOn (fun a : Fin 3 → ℝ => ρ a * (rayJ Φ i a w - Φ w i)) U1
          exact hρ_smooth.continuous.continuousOn.mul
            (((rayJ_continuousOn_ne hR₀ hΦ_smooth hΦ_rad i).comp
              (continuous_id.prodMk continuous_const).continuousOn hmap_sub).sub continuousOn_const)
        have hmr := hcont_a.aestronglyMeasurable (μ := volume) hU1.measurableSet
        have hae_U1 : ∀ᵐ a : Fin 3 → ℝ ∂volume, a ∈ U1 := ae_coord_ne y j
        rwa [Measure.restrict_eq_self_of_ae_mem hae_U1] at hmr
      have hae_w : ∀ᵐ a : Fin 3 → ℝ ∂volume, ∀ k : Fin 3, (w - a) k ≠ 0 :=
        (mp_sub_left w).quasiMeasurePreserving.ae ae_all_coords_ne_zero
      have hint_a := hdom_int.mono' hmeas_a (by filter_upwards [hae_w] with a ha using hdom_a a ha)
      refine ⟨hint_a, ?_⟩
      calc ∫ a : Fin 3 → ℝ, ‖R (a, θ)‖
          ≤ ∫ a : Fin 3 → ℝ, ((2 * Mρ * Mcurl * D ^ 2 * D1) * dom3 D1 (w - a) +
              Set.indicator (closedBall x₀ r) (fun _ => Mρ * MΦ) a) :=
            integral_mono_ae hint_a.norm hdom_int (by filter_upwards [hae_w] with a ha using hdom_a a ha)
        _ = (2 * Mρ * Mcurl * D ^ 2 * D1) * (∫ a : Fin 3 → ℝ, dom3 D1 (w - a)) +
            ∫ a : Fin 3 → ℝ, Set.indicator (closedBall x₀ r) (fun _ => Mρ * MΦ) a := by
            rw [integral_add
              ((integrable_comp_sub_left (integrable_dom3 D1) w).const_mul _)
              ((integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
                measurableSet_closedBall),
              integral_const_mul]
        _ = (2 * Mρ * Mcurl * D ^ 2 * D1) * (∫ u, dom3 D1 u) +
            (Mρ * MΦ) * (volume (closedBall x₀ r)).toReal := by
            rw [integral_sub_left_eq (dom3 D1) w, integral_indicator measurableSet_closedBall,
              setIntegral_const, smul_eq_mul, Measure.real_def]
            ring
    have hR_int : Integrable R (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
      rw [integrable_prod_iff' hR_meas]
      refine ⟨ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ => (hslice_θ θ hθ).1, ?_⟩
      refine (integrableOn_const
          (C := (2 * Mρ * Mcurl * D ^ 2 * D1) * (∫ u, dom3 D1 u) +
            (Mρ * MΦ) * (volume (closedBall x₀ r)).toReal)
          measure_Ioc_lt_top.ne).mono'
        hR_meas.norm.prod_swap.integral_prod_right' ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ => ?_
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact (hslice_θ θ hθ).2
    have h1 : phiFn ρ Φ (y + h • e) - phiFn ρ Φ y =
        h * ∫ a : Fin 3 → ℝ, ∫ θ in Ioc (0 : ℝ) 1, R (a, θ) := by
      rw [hsub_int, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_coord_ne y j] with a ha
      rw [rayH_sub_eq_integral_rayJ hΦ_smooth hΦ_rad i j hij y a ha h]
      simp only [R, integral_const_mul]; ring
    rw [h1, mul_div_cancel_left₀ _ hh_pos.ne', integral_integral_swap hR_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ => ?_
    let w : Fin 3 → ℝ := y + (θ * h) • e
    have hG_w := GFn_eq_rayJ hR₀ hρ_smooth.continuous hρ_supp hρ_zero hρ_rad hΦ_smooth hΦ_supp hΦ_rad w i
    have hΦ_int : Integrable (fun a : Fin 3 → ℝ => ρ a * Φ w i) volume := hρ_int.mul_const (Φ w i)
    have hJ_int : Integrable (fun a : Fin 3 → ℝ => ρ a * rayJ Φ i a w) volume :=
      ((hslice_θ θ hθ).1.add hΦ_int).congr (ae_of_all _ fun a => by
        simp only [Pi.add_apply, R, w]; ring)
    simp only [R, mul_sub]
    rw [integral_sub hJ_int hΦ_int, ← hG_w, integral_mul_const, hρ_int_eq, one_mul]
  -- Take limit `h = (n + 1)⁻¹ → 0+`
  have hlim_lhs : Tendsto (fun n : ℕ =>
      (phiFn ρ Φ (y + ((n : ℝ) + 1)⁻¹ • e) - phiFn ρ Φ y) / ((n : ℝ) + 1)⁻¹)
      atTop (𝓝 (dCoord i (phiFn ρ Φ) y)) := by
    have hfd : HasFDerivAt (phiFn ρ Φ) (fderiv ℝ (phiFn ρ Φ) y) (y + (0 : ℝ) • e) := by
      simpa using (hφ_smooth.differentiable (by simp) y).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => y + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add y
    have hd : HasDerivAt (fun t : ℝ => phiFn ρ Φ (y + t • e)) (dCoord i (phiFn ρ Φ) y) 0 := by
      change HasDerivAt ((phiFn ρ Φ) ∘ fun t : ℝ => y + t • e) (fderiv ℝ (phiFn ρ Φ) y e) 0
      exact hfd.comp_hasDerivAt 0 hline
    have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
        Eventually.of_forall fun n => mem_Ioi.mpr (by positivity)⟩
    refine (hd.tendsto_slope_zero_right.comp hinv).congr fun n => ?_
    simp [div_eq_inv_mul]
  have hlim_rhs : Tendsto (fun n : ℕ =>
      ∫ θ in Ioc (0 : ℝ) 1,
        (GFn ρ Φ (y + (θ * ((n : ℝ) + 1)⁻¹) • e) i - Φ (y + (θ * ((n : ℝ) + 1)⁻¹) • e) i))
      atTop (𝓝 (GFn ρ Φ y i - Φ y i)) := by
    let F_cont : (Fin 3 → ℝ) → ℝ := fun w => GFn ρ Φ w i - Φ w i
    have hFc : Continuous F_cont :=
      ((continuous_apply i).comp hG_cont).sub ((continuous_apply i).comp hΦ_smooth.continuous)
    obtain ⟨BF, hBF⟩ := (isCompact_closedBall y 1).exists_bound_of_continuousOn hFc.continuousOn
    have htend := tendsto_integral_of_dominated_convergence (fun _ => max BF 0)
      (μ := volume.restrict (Ioc (0 : ℝ) 1))
      (F := fun n θ => F_cont (y + (θ * ((n : ℝ) + 1)⁻¹) • e))
      (f := fun _ => F_cont y)
      (fun n => (hFc.comp (continuous_const.add
        ((continuous_id.mul continuous_const).smul continuous_const))).aestronglyMeasurable)
      (integrableOn_const measure_Ioc_lt_top.ne)
      (fun n => ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ => by
        have hmem : y + (θ * ((n : ℝ) + 1)⁻¹) • e ∈ closedBall y 1 := by
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (mul_nonneg hθ.1.le (by positivity))]
          have hle1 : θ * ((n : ℝ) + 1)⁻¹ ≤ 1 :=
            mul_le_one₀ hθ.2 (by positivity) (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
          exact (mul_le_mul hle1 he1 (norm_nonneg _) zero_le_one).trans (by norm_num)
        exact (hBF _ hmem).trans (le_max_left _ _))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun θ _ => by
        have hinv0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h0 : Tendsto (fun n : ℕ => y + (θ * ((n : ℝ) + 1)⁻¹) • e) atTop (𝓝 y) := by
          simpa using (tendsto_const_nhds (x := y)).add
            (((tendsto_const_nhds (x := θ)).mul hinv0).smul (tendsto_const_nhds (x := e)))
        exact (hFc.tendsto y).comp h0)
    simpa [F_cont, setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one] using htend
  have heq_seq : ∀ n : ℕ,
      (phiFn ρ Φ (y + ((n : ℝ) + 1)⁻¹ • e) - phiFn ρ Φ y) / ((n : ℝ) + 1)⁻¹ =
      ∫ θ in Ioc (0 : ℝ) 1,
        (GFn ρ Φ (y + (θ * ((n : ℝ) + 1)⁻¹) • e) i - Φ (y + (θ * ((n : ℝ) + 1)⁻¹) • e) i) := fun n =>
    hdiff_quot ((n : ℝ) + 1)⁻¹ (by positivity)
      (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  linarith [tendsto_nhds_unique (hlim_lhs.congr heq_seq) hlim_rhs]

/-- Final weak curl identity on a nonempty open convex domain `Ω`. -/
private lemma weak_curl_identity
    {Ω : Set (Fin 3 → ℝ)} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    {x₀ : Fin 3 → ℝ} {r : ℝ} (hr_pos : 0 < r) (hr_sub : closedBall x₀ r ⊆ Ω)
    {f : (Fin 3 → ℝ) → Fin 3 → ℝ} (hf : LocallyIntegrableOn f Ω volume)
    (hdiv : IsWeaklyDivFree Ω f)
    {Φ : (Fin 3 → ℝ) → Fin 3 → ℝ} (hΦ_smooth : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (hΦ_supp : HasCompactSupport Φ) (hΦ_sub : tsupport Φ ⊆ Ω) :
    ∫ x in Ω, dot (f x) (Φ x) =
      ∫ x in Ω, dot (potentialG (bumpFn x₀ r hr_pos) f x) (curl Φ x) := by
  by_cases hΦ_empty : (tsupport Φ).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hΦ_empty
    have hΦ0 : ∀ x, Φ x = 0 := fun x => image_eq_zero_of_notMem_tsupport (by simp [hΦ_empty])
    have hc0 : ∀ x, curl Φ x = 0 := fun x => curl_eq_zero_of_notMem_tsupport (by simp [hΦ_empty])
    simp [hΦ0, hc0, dot_zero_right]
  let ρ := bumpFn x₀ r hr_pos
  have hρ_smooth : ContDiff ℝ (⊤ : ℕ∞) ρ := bumpFn_contDiff hr_pos
  have hρ_cont : Continuous ρ := hρ_smooth.continuous
  have hρ_supp : HasCompactSupport ρ := bumpFn_hasCompactSupport hr_pos
  have hρ_zero : ∀ a, a ∉ closedBall x₀ r → ρ a = 0 := fun a ha => bumpFn_eq_zero_of_notMem hr_pos ha
  obtain ⟨Mρ, hMρ_nn, hMρ⟩ := exists_bound_of_continuous_compact_supp hρ_cont hρ_supp
  have hMρ' : ∀ a, |ρ a| ≤ Mρ := fun a => by simpa [Real.norm_eq_abs] using hMρ a
  have hcurl_smooth := contDiff_curl hΦ_smooth
  have hcurl_supp : HasCompactSupport (curl Φ) :=
    HasCompactSupport.of_support_subset_isCompact hΦ_supp (subset_closure.trans tsupport_curl_subset)
  obtain ⟨Mcurl, hMcurl_nn, hMcurl⟩ :=
    exists_bound_of_continuous_compact_supp hcurl_smooth.continuous hcurl_supp
  obtain ⟨Rρ, hRρ⟩ := (isCompact_closedBall x₀ r).isBounded.subset_closedBall 0
  obtain ⟨RΦ, hRΦ⟩ := hΦ_supp.isBounded.subset_closedBall 0
  let R₀ : ℝ := max (max Rρ 0) (max RΦ 0) + 1
  have hR₀_nn : 0 ≤ R₀ := by positivity
  have hρ_rad : ∀ a ∈ closedBall x₀ r, ‖a‖ ≤ R₀ := fun a ha => by
    have h1 : ‖a‖ ≤ Rρ := by simpa [mem_closedBall, dist_eq_norm] using hRρ ha
    exact h1.trans (by linarith [le_max_left Rρ 0, le_max_left (max Rρ 0) (max RΦ 0)])
  have hΦ_rad : ∀ x ∈ tsupport Φ, ‖x‖ ≤ R₀ := fun x hx => by
    have h1 : ‖x‖ ≤ RΦ := by simpa [mem_closedBall, dist_eq_norm] using hRΦ hx
    exact h1.trans (by linarith [le_max_left RΦ 0, le_max_right (max Rρ 0) (max RΦ 0)])
  let C := segJoin (closedBall x₀ r) (tsupport Φ)
  have hC_comp := isCompact_segJoin (isCompact_closedBall x₀ r) hΦ_supp
  have hC_sub := segJoin_subset_of_convex hΩ_conv hr_sub hΦ_sub
  let fC : (Fin 3 → ℝ) → Fin 3 → ℝ := Set.indicator C f
  have hfC_int : Integrable fC volume :=
    (hf.integrableOn_compact_subset hC_sub hC_comp).integrable_indicator hC_comp.isClosed.measurableSet
  let φ := phiFn ρ Φ
  have hφ_tsupp_sub : tsupport φ ⊆ C := phiFn_tsupport_subset hρ_zero hΦ_supp
  have hφ_supp : HasCompactSupport φ := hC_comp.of_isClosed_subset (isClosed_tsupport φ) hφ_tsupp_sub
  have hφ_sub : tsupport φ ⊆ Ω := hφ_tsupp_sub.trans hC_sub
  have hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ :=
    phiFn_contDiff hR₀_nn hρ_smooth hρ_supp hρ_zero hρ_rad hΦ_smooth hΦ_supp hΦ_rad
  have hΓ_int := (gammaIntegrand_integrable_and_GFn_continuous hR₀_nn hρ_cont hρ_supp hρ_zero hρ_rad
    hΦ_smooth hΦ_supp hΦ_rad).1
  have hgrad_eq : ∀ y : Fin 3 → ℝ, grad φ y + Φ y = GFn ρ Φ y :=
    grad_phiFn_add_eq_GFn hR₀_nn hρ_smooth hρ_supp hρ_zero hρ_rad
      (bumpFn_integral (x₀ := x₀) hr_pos) (bumpFn_integrable (x₀ := x₀) hr_pos)
      hΦ_smooth hΦ_supp hΦ_rad
  -- Fubini on `(x, z)`
  let g := potentialG ρ f
  let P : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ :=
    fun p => kernelK ρ p.1 p.2 * dot (cross (fC (p.1 - p.2)) p.2) (curl Φ p.1)
  have hfC_sub_meas : AEStronglyMeasurable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => fC (p.1 - p.2))
      (volume.prod volume) :=
    (hfC_int.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).comp_measurePreserving
      (measurePreserving_sub_prod volume volume)
  have hK_meas := kernelK_aestronglyMeasurable hρ_cont hρ_zero
  have hP_int : Integrable P (volume.prod volume) := by
    have hP_meas : AEStronglyMeasurable P (volume.prod volume) :=
      hK_meas.mul (continuous_dot.comp_aestronglyMeasurable
        ((continuous_cross.comp_aestronglyMeasurable
          (hfC_sub_meas.prodMk measurable_snd.aestronglyMeasurable)).prodMk
          (hcurl_smooth.continuous.comp continuous_fst).aestronglyMeasurable))
    have hdom_int := (integrable_comp_sub_mul hfC_int.norm (integrable_dom3 (2 * R₀ + r))).const_mul
      (6 * Mcurl * Mρ * (2 * R₀ + r) ^ 3)
    refine hdom_int.mono' hP_meas ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae ae_all_coords_ne_zero] with ⟨x, z⟩ hz
    by_cases hx : x ∈ tsupport Φ
    · have hx_dist : ‖x - x₀‖ + r ≤ 2 * R₀ + r := by
        linarith [norm_sub_le x x₀, hΦ_rad x hx, hρ_rad x₀ (mem_closedBall_self hr_pos.le)]
      have hKb := kernelK_bound_of_closedBall hMρ_nn hMρ' hρ_zero (by positivity) hx_dist hz
      simp only [P, Real.norm_eq_abs, abs_mul]
      calc |kernelK ρ x z| * |dot (cross (fC (x - z)) z) (curl Φ x)|
          ≤ |kernelK ρ x z| * (3 * (2 * ‖fC (x - z)‖ * ‖z‖) * Mcurl) := by
            gcongr
            exact (abs_dot_le _ _).trans (mul_le_mul
              (mul_le_mul_of_nonneg_left (norm_cross_le _ _) (by norm_num))
              (hMcurl x) (norm_nonneg _) (by positivity))
        _ = 6 * Mcurl * ‖fC (x - z)‖ * (|kernelK ρ x z| * ‖z‖) := by ring
        _ ≤ 6 * Mcurl * ‖fC (x - z)‖ * (Mρ * (2 * R₀ + r) ^ 3 * dom3 (2 * R₀ + r) z) := by gcongr
        _ = 6 * Mcurl * Mρ * (2 * R₀ + r) ^ 3 * (‖fC (x - z)‖ * dom3 (2 * R₀ + r) z) := by ring
    · simp only [P, curl_eq_zero_of_notMem_tsupport hx, dot_zero_right, mul_zero, norm_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (norm_nonneg _) (dom3_nonneg _ z))
  let H_xz : (Fin 3 → ℝ) × (Fin 3 → ℝ) → Fin 3 → ℝ :=
    fun p => Set.indicator (tsupport Φ) (fun _ => (1 : ℝ)) p.1 •
      (kernelK ρ p.1 p.2 • cross (fC (p.1 - p.2)) p.2)
  have hHxz_int : Integrable H_xz (volume.prod volume) := by
    have h1 : AEStronglyMeasurable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
        Set.indicator (tsupport Φ) (fun _ => (1 : ℝ)) p.1) (volume.prod volume) :=
      ((measurable_const.indicator (isClosed_tsupport Φ).measurableSet).comp
        measurable_fst).aestronglyMeasurable
    have hmeas : AEStronglyMeasurable H_xz (volume.prod volume) :=
      h1.smul (hK_meas.smul (continuous_cross.comp_aestronglyMeasurable
        (hfC_sub_meas.prodMk measurable_snd.aestronglyMeasurable)))
    have hdom_int := (integrable_comp_sub_mul hfC_int.norm (integrable_dom3 (2 * R₀ + r))).const_mul
      (2 * Mρ * (2 * R₀ + r) ^ 3)
    refine hdom_int.mono' hmeas ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae ae_all_coords_ne_zero] with ⟨x, z⟩ hz
    by_cases hx : x ∈ tsupport Φ
    · simp only [H_xz, Set.indicator_of_mem hx, one_smul, norm_smul, Real.norm_eq_abs]
      have hx_dist : ‖x - x₀‖ + r ≤ 2 * R₀ + r := by
        linarith [norm_sub_le x x₀, hΦ_rad x hx, hρ_rad x₀ (mem_closedBall_self hr_pos.le)]
      have hKb := kernelK_bound_of_closedBall hMρ_nn hMρ' hρ_zero (by positivity) hx_dist hz
      calc |kernelK ρ x z| * ‖cross (fC (x - z)) z‖
          ≤ |kernelK ρ x z| * (2 * ‖fC (x - z)‖ * ‖z‖) := by gcongr; exact norm_cross_le _ _
        _ = 2 * ‖fC (x - z)‖ * (|kernelK ρ x z| * ‖z‖) := by ring
        _ ≤ 2 * ‖fC (x - z)‖ * (Mρ * (2 * R₀ + r) ^ 3 * dom3 (2 * R₀ + r) z) := by gcongr
        _ = 2 * Mρ * (2 * R₀ + r) ^ 3 * (‖fC (x - z)‖ * dom3 (2 * R₀ + r) z) := by ring
    · simp only [H_xz, Set.indicator_of_notMem hx, zero_smul, norm_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (norm_nonneg _) (dom3_nonneg _ z))
  have hRHS_eq : ∫ x in Ω, dot (g x) (curl Φ x) = ∫ y in Ω, dot (f y) (grad φ y + Φ y) := by
    have h1 : ∫ x in Ω, dot (g x) (curl Φ x) = ∫ x : Fin 3 → ℝ, dot (g x) (curl Φ x) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [curl_eq_zero_of_notMem_tsupport (fun h => hx (hΦ_sub h)), dot_zero_right]
    have h2 : ∫ x : Fin 3 → ℝ, dot (g x) (curl Φ x) = ∫ x : Fin 3 → ℝ, ∫ z : Fin 3 → ℝ, P (x, z) := by
      refine integral_congr_ae ?_
      filter_upwards [hHxz_int.prod_right_ae] with x hx_int
      by_cases hx : x ∈ tsupport Φ
      · have hgx : g x = ∫ z : Fin 3 → ℝ, kernelK ρ x z • cross (fC (x - z)) z := by
          refine integral_congr_ae (ae_of_all _ fun z => ?_)
          by_cases hK : kernelK ρ x z = 0
          · simp [hK]
          · have hmem : x - z ∈ C := mem_segJoin_of_kernelK_ne_zero hρ_zero hx hK
            simp [fC, Set.indicator_of_mem hmem]
        have hint_x : Integrable (fun z : Fin 3 → ℝ => kernelK ρ x z • cross (fC (x - z)) z) volume := by
          simpa [H_xz, Set.indicator_of_mem hx] using hx_int
        rw [hgx, ← integral_dot_const_right (curl Φ x) hint_x]
        exact integral_congr_ae (ae_of_all _ fun z => by simp [P, dot_smul_left])
      · simp [P, curl_eq_zero_of_notMem_tsupport hx, dot_zero_right]
    have hmp_add : MeasurePreserving addProdEquiv (volume.prod volume) (volume.prod volume) :=
      measurePreserving_add_prod volume volume
    have h3 : (∫ x : Fin 3 → ℝ, ∫ z : Fin 3 → ℝ, P (x, z)) =
        ∫ p : (Fin 3 → ℝ) × (Fin 3 → ℝ), P (p.1 + p.2, p.2) ∂(volume.prod volume) := by
      rw [← integral_prod P hP_int]
      exact (hmp_add.integral_comp' P).symm
    have h4 : (∫ p : (Fin 3 → ℝ) × (Fin 3 → ℝ), P (p.1 + p.2, p.2) ∂(volume.prod volume)) =
        ∫ y : Fin 3 → ℝ, dot (fC y) (GFn ρ Φ y) := by
      have hP_shift : Integrable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => P (p.1 + p.2, p.2))
          (volume.prod volume) :=
        (hmp_add.integrable_comp_emb addProdEquiv.measurableEmbedding).mpr hP_int
      rw [integral_prod _ hP_shift]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      obtain ⟨hGy_eq, hGy_int⟩ := GFn_eq_kernel (hΓ_int y)
      rw [hGy_eq, ← integral_dot_const_left (fC y) hGy_int]
      exact integral_congr_ae (ae_of_all _ fun z => by
        simp only [P, add_sub_cancel_right, dot_smul_right, dot_cross_right])
    have h5 : (∫ y : Fin 3 → ℝ, dot (fC y) (GFn ρ Φ y)) = ∫ y in Ω, dot (f y) (grad φ y + Φ y) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (fun y hy => ?_)]
      · refine setIntegral_congr_fun hΩ_open.measurableSet fun y _ => ?_
        rw [← hgrad_eq y]
        by_cases hyC : y ∈ C
        · simp [fC, Set.indicator_of_mem hyC]
        · have hφ0 : grad φ y = 0 := grad_eq_zero_of_notMem_tsupport (fun h => hyC (hφ_tsupp_sub h))
          have hΦ0 : Φ y = 0 := image_eq_zero_of_notMem_tsupport
            (fun h => hyC (right_subset_segJoin ⟨x₀, mem_closedBall_self hr_pos.le⟩ h))
          simp [hφ0, hΦ0, dot_zero_right]
      · have hnotC : y ∉ C := fun h => hy (hC_sub h)
        rw [← hgrad_eq y]
        have hφ0 : grad φ y = 0 := grad_eq_zero_of_notMem_tsupport (fun h => hnotC (hφ_tsupp_sub h))
        have hΦ0 : Φ y = 0 := image_eq_zero_of_notMem_tsupport
          (fun h => hnotC (right_subset_segJoin ⟨x₀, mem_closedBall_self hr_pos.le⟩ h))
        simp [hφ0, hΦ0, dot_zero_right]
    rw [h1, h2, h3, h4, h5]
  -- Split `∫ y in Ω, dot (f y) (grad φ y + Φ y)` and apply `hdiv`
  have hgrad_cont : Continuous (grad φ) := by
    refine continuous_pi fun i => ?_
    change Continuous (fun x => (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))) (fderiv ℝ φ x))
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).continuous.comp
      (hφ_smooth.continuous_fderiv (by simp))
  have hgrad_supp : HasCompactSupport (grad φ) :=
    HasCompactSupport.of_support_subset_isCompact hφ_supp fun _ hy => by
      by_contra hnot; exact hy (grad_eq_zero_of_notMem_tsupport hnot)
  have hgrad_tsupp_sub : tsupport (grad φ) ⊆ Ω :=
    (closure_minimal (fun _ hy => by
      by_contra hnot; exact hy (grad_eq_zero_of_notMem_tsupport hnot)) (isClosed_tsupport φ)).trans hφ_sub
  have hint_dot : ∀ (V : (Fin 3 → ℝ) → Fin 3 → ℝ), Continuous V → HasCompactSupport V →
      tsupport V ⊆ Ω → IntegrableOn (fun y => dot (f y) (V y)) Ω volume := by
    intro V hV_cont hV_supp hV_sub
    obtain ⟨MV, _, hMV⟩ := exists_bound_of_continuous_compact_supp hV_cont hV_supp
    have hfV : IntegrableOn f (tsupport V) volume := hf.integrableOn_compact_subset hV_sub hV_supp
    have hint_tsupp : IntegrableOn (fun y => dot (f y) (V y)) (tsupport V) volume := by
      refine (hfV.norm.const_mul (3 * MV)).mono'
        (continuous_dot.comp_aestronglyMeasurable
          (hfV.aestronglyMeasurable.prodMk hV_cont.aestronglyMeasurable))
        (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs]
      calc |dot (f y) (V y)| ≤ 3 * ‖f y‖ * ‖V y‖ := abs_dot_le _ _
        _ ≤ 3 * ‖f y‖ * MV := by gcongr; exact hMV y
        _ = 3 * MV * ‖f y‖ := by ring
    rw [← integrable_indicator_iff hΩ_open.measurableSet]
    have heq : Set.indicator Ω (fun y => dot (f y) (V y)) =
        Set.indicator (tsupport V) (fun y => dot (f y) (V y)) := by
      ext y
      by_cases hy : y ∈ tsupport V
      · simp [Set.indicator_of_mem hy, Set.indicator_of_mem (hV_sub hy)]
      · rw [Set.indicator_of_notMem hy]
        by_cases hyΩ : y ∈ Ω
        · rw [Set.indicator_of_mem hyΩ, image_eq_zero_of_notMem_tsupport hy, dot_zero_right]
        · rw [Set.indicator_of_notMem hyΩ]
    rw [heq]
    exact hint_tsupp.integrable_indicator (isClosed_tsupport V).measurableSet
  rw [hRHS_eq]
  simp_rw [dot_add_right]
  rw [integral_add (hint_dot (grad φ) hgrad_cont hgrad_supp hgrad_tsupp_sub)
    (hint_dot Φ hΦ_smooth.continuous hΦ_supp hΦ_sub), hdiv φ hφ_smooth hφ_supp hφ_sub, zero_add]

end OMA_mo_245089_Proof

theorem OMA.solution : type_of% @OMA.S_mo_245089.main := by
  intro Ω hΩ_open hΩ_conv f hf hdiv
  by_cases hne : Ω.Nonempty
  · rcases hne with ⟨x₀, hx₀⟩
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hΩ_open x₀ hx₀
    have hr_pos : 0 < δ / 2 := by positivity
    have hr_sub : Metric.closedBall x₀ (δ / 2) ⊆ Ω :=
      (Metric.closedBall_subset_ball (by linarith)).trans hball
    refine ⟨OMA_mo_245089_Proof.potentialG
      (OMA_mo_245089_Proof.bumpFn x₀ (δ / 2) hr_pos) f,
      OMA_mo_245089_Proof.potentialG_locallyIntegrableOn hΩ_open hΩ_conv hr_pos hr_sub hf,
      fun Φ hΦ_smooth hΦ_supp hΦ_sub =>
        OMA_mo_245089_Proof.weak_curl_identity hΩ_open hΩ_conv hr_pos hr_sub hf hdiv
          hΦ_smooth hΦ_supp hΦ_sub⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    refine ⟨fun _ _ => 0, ?_, ?_⟩
    · intro x hx; exact hx.elim
    · intro Φ _ _ _; simp [Measure.restrict_empty]
