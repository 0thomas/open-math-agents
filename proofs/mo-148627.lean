import OMAStatements.S_mo_148627

noncomputable section
namespace OMA.S_mo_148627
open MeasureTheory Set Metric
open scoped ENNReal BigOperators Pointwise

section
variable {X Y I J : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace J] [MeasurableSingletonClass J] [Fintype I] [Fintype J]

private def Mrg (μ : Measure X) (b : I → ℝ≥0∞) (ν : I → Measure X) : Prop :=
  (∑ i, ν i) = μ ∧ ∀ i, ν i univ = b i

private def pc (c : X → I → ℝ≥0∞) (ν : I → Measure X) : ℝ≥0∞ :=
  ∑ i, ∫⁻ x, c x i ∂(ν i)

private def tc (μ : Measure X) (b : I → ℝ≥0∞) (c : X → I → ℝ≥0∞) :=
  ⨅ ν : {ν // Mrg μ b ν}, pc c ν.1

private def lp (q : X → J) (μ : Measure X) (M : J → I → ℝ≥0∞) (i : I) : Measure X :=
  ∑ j, (M j i / μ (cell q j)) • μ.restrict (cell q j)

omit [Fintype J] in
private theorem cm {q : X → J} (hq : Measurable q) (j : J) : MeasurableSet (cell q j) :=
  hq (measurableSet_singleton j)

private theorem sc {q : X → J} (hq : Measurable q) (μ : Measure X) :
    (∑ j, μ.restrict (cell q j)) = μ := by
  classical
  have hd : Pairwise (fun i j => Disjoint (cell q i) (cell q j)) :=
    fun i j h => disjoint_left.mpr fun x hi hj => h ((show q x = i from hi).symm.trans hj)
  rw [← Measure.sum_fintype, ← Measure.restrict_iUnion hd (cm hq),
    show (⋃ j, cell q j) = univ by ext x; simp [cell], Measure.restrict_univ]

private theorem cg {q : X → J} (hq : Measurable q) (ν : I → Measure X) (d : J → I → ℝ≥0∞) :
    pc (fun x => d (q x)) ν = ∑ i, ∑ j, d j i * ν i (cell q j) :=
  Finset.sum_congr rfl fun i _ => by
    conv_lhs => rw [← sc hq (ν i)]
    rw [lintegral_finsetSum_measure]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← setLIntegral_const (μ := ν i) (cell q j) (d j i)]
    exact setLIntegral_congr_fun (cm hq _) fun x hx => congrArg (d · i) hx

private theorem ge {q : X → J} (hq : Measurable q) (μ : Measure X) [IsFiniteMeasure μ]
    (b : I → ℝ≥0∞) (d : J → I → ℝ≥0∞) :
    tc μ b (fun x => d (q x)) = finiteCost (fun j => μ (cell q j)) b d := by
  classical
  unfold tc finiteCost
  apply le_antisymm
  · refine le_iInf fun M => ?_
    have hM := M.2
    have hdiv (j : J) (i : I) : M.1 j i / μ (cell q j) * μ (cell q j) = M.1 j i :=
      ENNReal.div_mul_cancel' (fun hz => le_zero_iff.mp
        (((Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ i)).trans_eq (hM.1 j)).trans hz.le))
        (fun ht => (measure_ne_top μ _ ht).elim)
    have hm : Mrg μ b (lp q μ M.1) := by
      refine ⟨?_, fun i => ?_⟩
      · unfold lp; rw [Finset.sum_comm]; conv_rhs => rw [← sc hq μ]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_smul]
        by_cases hz : μ (cell q j) = 0
        · rw [Measure.restrict_eq_zero.mpr hz, smul_zero]
        · simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hM.1 j,
            ENNReal.mul_inv_cancel hz (measure_ne_top _ _), one_smul]
      · simp [lp, Measure.finsetSum_apply, Measure.smul_apply, hdiv, hM.2 i]
    refine (iInf_le _ ⟨lp q μ M.1, hm⟩).trans ?_
    rw [show pc (fun x => d (q x)) (lp q μ M.1) = _ from cg hq _ d]
    refine le_of_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    congr 1; unfold lp; rw [Measure.finsetSum_apply, Finset.sum_eq_single j]
    · rw [Measure.smul_apply, Measure.restrict_apply (cm hq j), inter_self, smul_eq_mul, hdiv]
    · intro k _ hn
      have hem : cell q j ∩ cell q k = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
        hn ((show q x = k from hx.2).symm.trans hx.1)
      simp [Measure.smul_apply, Measure.restrict_apply (cm hq j), hem]
    · simp
  · refine le_iInf fun ν => ?_
    rw [cg hq]
    refine iInf_le _ (⟨fun j i => ν.1 i (cell q j), fun j => ?_, fun i => ?_⟩ :
      {M // matrixFeasible (fun j => μ (cell q j)) b M})
    · simpa only [Measure.finsetSum_apply, cm hq j] using
        congrArg (fun η : Measure X => η (cell q j)) ν.2.1
    · have h := congrArg (fun η : Measure X => η univ) (sc hq (ν.1 i))
      simpa only [Measure.finsetSum_apply, MeasurableSet.univ, Measure.restrict_apply_univ, ν.2.2 i] using h

private theorem pu (μ : Measure X) (b : I → ℝ≥0∞) (c d : X → I → ℝ≥0∞) (δ : ℝ≥0∞)
    (hc : ∀ᵐ x ∂μ, ∀ i, c x i ≤ d x i + δ) : tc μ b c ≤ tc μ b d + δ * μ univ := by
  classical
  unfold tc
  rw [ENNReal.iInf_add]
  refine le_iInf fun ν => (iInf_le _ ν).trans ?_
  have hsum : (∑ i, ν.1 i univ) = μ univ := by
    simpa [Measure.finsetSum_apply] using congrArg (fun ρ : Measure X => ρ univ) ν.2.1
  rw [← hsum, Finset.mul_sum, pc, pc, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hac : ν.1 i ≪ μ :=
    Measure.absolutelyContinuous_of_le ((Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ i)).trans_eq ν.2.1)
  exact (lintegral_mono_ae (hac.ae_le (hc.mono fun x h => h i))).trans_eq
    (by rw [lintegral_add_right _ measurable_const, lintegral_const])

private theorem ceq [MeasurableSingletonClass Y] {μ : Measure X} {b : I → ℝ≥0∞} {v : I → Y}
    (hv : Function.Injective v) {c : X × Y → ℝ≥0∞} (hc : Measurable c) :
    couplingCost μ (atomicLaw b v) c = tc μ b (fun x i => c (x, v i)) := by
  classical
  let asm (ν : I → Measure X) : Measure (X × Y) := ∑ i, (ν i).map (fun x => (x, v i))
  let sl (i : I) : Set (X × Y) := Prod.snd ⁻¹' {v i}
  let dis (π : Measure (X × Y)) (i : I) : Measure X := (π.restrict (sl i)).map Prod.fst
  have hm (i : I) : Measurable (fun x : X => (x, v i)) := by fun_prop
  have hac (ν : I → Measure X) : (∫⁻ z, c z ∂(asm ν)) = pc (fun x i => c (x, v i)) ν := by
    rw [lintegral_finsetSum_measure]
    exact Finset.sum_congr rfl fun i _ => lintegral_map hc (hm i)
  unfold couplingCost tc
  apply le_antisymm
  · refine le_iInf fun ν => ?_
    rw [← hac ν.1]
    refine iInf_le _ (⟨asm ν.1, ?_, ?_⟩ :
      {π : Measure (X × Y) // π.map Prod.fst = μ ∧ π.map Prod.snd = atomicLaw b v})
    · rw [Measure.map_finset_sum' measurable_fst.aemeasurable]
      convert ν.2.1 using 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Measure.map_map measurable_fst (hm i)]; exact Measure.map_id
    · rw [Measure.map_finset_sum' measurable_snd.aemeasurable]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Measure.map_map measurable_snd (hm i)]
      change (ν.1 i).map (fun _ => v i) = _
      rw [Measure.map_const, ν.2.2]
  · refine le_iInf fun π => ?_
    have hss : (∑ i, π.1.restrict (sl i)) = π.1 := by
      rw [← Measure.sum_fintype, ← Measure.restrict_iUnion
        (fun i j hij => disjoint_left.mpr fun z hi hj => hij (hv ((show z.2 = v i from hi).symm.trans hj)))
        (fun i => measurable_snd (measurableSet_singleton _))]
      refine Measure.restrict_eq_self_of_ae_mem ?_
      rw [ae_iff]
      have hpre : {x : X × Y | x ∉ ⋃ i, sl i} = Prod.snd ⁻¹' (range v)ᶜ := by
        ext x; simp [sl, mem_range, eq_comm]
      rw [hpre, ← Measure.map_apply measurable_snd (finite_range v).measurableSet.compl, π.2.2]
      simp [atomicLaw, Measure.finsetSum_apply, Measure.smul_apply, Measure.dirac_apply, Set.indicator]
    have hra : asm (dis π.1) = π.1 := by
      conv_rhs => rw [← hss]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Measure.map_map (hm i) measurable_fst]
      refine Eq.trans (Measure.map_congr ?_) Measure.map_id
      filter_upwards [ae_restrict_mem (measurable_snd (measurableSet_singleton _))] with z hz
      exact Prod.ext rfl (show z.2 = v i from hz).symm
    have he := hac (dis π.1); rw [hra] at he; rw [he]
    refine iInf_le _ (⟨dis π.1, ?_, fun i => ?_⟩ : {ν // Mrg μ b ν})
    · rw [← Measure.map_finset_sum' measurable_fst.aemeasurable, hss, π.2.1]
    · rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ,
        Measure.restrict_apply_univ, ← Measure.map_apply measurable_snd (measurableSet_singleton _),
        π.2.2, atomicLaw, Measure.finsetSum_apply, Finset.sum_eq_single i]
      · simp [Measure.smul_apply]
      · intro j _ hji; have hn : v j ≠ v i := fun h => hji (hv h)
        simp [Measure.smul_apply, Set.indicator, hn]
      · simp

private theorem se [Nonempty I] : ∑ i : I, equalMass I i = 1 := by
  classical simp [equalMass, Finset.sum_const, nsmul_eq_mul, ENNReal.mul_inv_cancel, Fintype.card_ne_zero]

private theorem bc (μ : Measure X) [IsProbabilityMeasure μ] {b : I → ℝ≥0∞}
    (hb : ∑ i, b i = 1) (c : X → I → ℝ≥0∞) (D : ℝ≥0∞) (hD : ∀ᵐ x ∂μ, ∀ i, c x i ≤ D) :
    tc μ b c ≤ D := by
  have hm : Mrg μ b (fun i => b i • μ) :=
    ⟨by rw [← Finset.sum_smul, hb, one_smul], fun i => by simp [Measure.smul_apply]⟩
  refine (iInf_le _ ⟨_, hm⟩).trans ((Finset.sum_le_sum fun i _ =>
    lintegral_mono_ae ((Measure.absolutelyContinuous_of_le le_rfl |>.smul_left _).ae_le
      (hD.mono fun x hx => hx i))).trans_eq ?_)
  simp [hm.2, ← Finset.mul_sum, hb]

private theorem tml (μ : Measure X) (b : I → ℝ≥0∞) {e : X → Y} (he : Measurable e)
    (c : Y → I → ℝ≥0∞) (hc : ∀ i, Measurable (fun y => c y i)) :
    tc (μ.map e) b c ≤ tc μ b (fun x i => c (e x) i) := by
  refine le_iInf fun ν => ?_
  have hη : Mrg (μ.map e) b (fun i => (ν.1 i).map e) :=
    ⟨by rw [← Measure.map_finset_sum' he.aemeasurable, ν.2.1],
     fun i => by simpa [Measure.map_apply he] using ν.2.2 i⟩
  exact (iInf_le _ ⟨_, hη⟩).trans (le_of_eq (Finset.sum_congr rfl fun i _ => lintegral_map (hc i) he))

private theorem np {m : Measure X} {s : Set X} (h₀ : m s ≠ 0) (ht : m s ≠ ∞) :
    IsProbabilityMeasure (normalizedOn m s) :=
  ⟨by simp [normalizedOn, Measure.smul_apply, ENNReal.inv_mul_cancel h₀ ht]⟩
end

section
variable {X I : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [Fintype I]

private theorem wps (μ β : Measure X) (p : ℕ) : wpCost β μ p = wpCost μ β p := by
  have h (a b : Measure X) : wpCost b a p ≤ wpCost a b p := by
    refine le_iInf fun π => (iInf_le _ ⟨π.1.map Prod.swap, by
      rw [Measure.map_map measurable_fst measurable_swap, Measure.map_map measurable_snd measurable_swap]
      exact ⟨π.2.2, π.2.1⟩⟩).trans ?_
    rw [lintegral_map (by fun_prop) measurable_swap]
    exact le_of_eq (lintegral_congr fun z => by simp [dist_comm z.2 z.1])
  exact le_antisymm (h μ β) (h β μ)
end

section
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Fintype I]

private theorem ppe (m : Measure E) (P : Set E) {v : I → E} (hv : Function.Injective v) (p : ℕ) :
    polyPower m P v p = tc (normalizedOn m P) (equalMass I) (metricCost v p) := by
  rw [polyPower, wps, wpCost, ceq hv (by fun_prop)]; rfl

private theorem pd [Nonempty I] (m : Measure E) [m.IsAddHaarMeasure] (P : Set E) {v : I → E}
    (hv : Function.Injective v) {p : ℕ} (hp : p ≠ 0) {t : ℝ} (ht : 0 < t) :
    polyDistance m (t • P) (fun i => t • v i) p = t * polyDistance m P v p := by
  let e : E ≃ᵐ E := (Homeomorph.smul (Units.mk0 t ht.ne')).toMeasurableEquiv
  have hv' : Function.Injective (fun i => t • v i) := e.injective.comp hv
  have hunif : (normalizedOn m P).map e = normalizedOn m (t • P) := by
    ext s hmeas
    have him : s ∩ e '' P = e '' ((e ⁻¹' s) ∩ P) := by
      ext y; exact ⟨by rintro ⟨hy, x, hx, rfl⟩; exact ⟨x, ⟨hy, hx⟩, rfl⟩,
        by rintro ⟨x, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, x, h2, rfl⟩⟩
    have hsc (A : Set E) : m (e '' A) = ENNReal.ofReal (t ^ Module.finrank ℝ E) * m A :=
      Measure.addHaar_smul_of_nonneg m ht.le A
    change (normalizedOn m P).map e s = normalizedOn m (e '' P) s
    rw [Measure.map_apply e.measurable hmeas, normalizedOn, normalizedOn, Measure.smul_apply,
      Measure.smul_apply, Measure.restrict_apply hmeas, Measure.restrict_apply (e.measurable hmeas),
      him, hsc, hsc]
    simp only [smul_eq_mul]
    simpa only [← ENNReal.div_eq_inv_mul] using (ENNReal.mul_div_mul_left (m (e ⁻¹' s ∩ P)) (m P)
      (ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos ht _))) ENNReal.ofReal_ne_top).symm
  have hmc (i : I) : Measurable (fun y : E => metricCost (fun j => t • v j) p y i) := by
    unfold metricCost; fun_prop
  have hmap : tc ((normalizedOn m P).map e) (equalMass I) (metricCost (fun i => t • v i) p) =
      tc (normalizedOn m P) (equalMass I) (fun x i => metricCost (fun j => t • v j) p (e x) i) := by
    refine le_antisymm (tml _ _ e.measurable _ hmc) ?_
    have h2 := tml ((normalizedOn m P).map e) (equalMass I) e.symm.measurable
      (fun x i => metricCost (fun j => t • v j) p (e x) i) (fun i => (hmc i).comp e.measurable)
    simpa using h2
  have hc (x : E) (i : I) : metricCost (fun j => t • v j) p (e x) i =
      ENNReal.ofReal (t ^ p) * metricCost v p x i := by
    simp [metricCost, e, dist_smul₀, Real.norm_eq_abs, abs_of_pos ht, mul_pow,
      ENNReal.ofReal_mul (pow_nonneg ht.le _)]
  have hmul : tc (normalizedOn m P) (equalMass I) (fun x i => ENNReal.ofReal (t ^ p) * metricCost v p x i) =
      ENNReal.ofReal (t ^ p) * tc (normalizedOn m P) (equalMass I) (metricCost v p) := by
    unfold tc pc
    rw [ENNReal.mul_iInf_of_ne (ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos ht _))) ENNReal.ofReal_ne_top]
    congr 1; funext ν; simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Finset.mul_sum]
  rw [polyDistance, polyDistance, ppe m _ hv', ppe m _ hv, ← hunif, hmap]
  simp_rw [hc]
  rw [hmul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ht.le _),
    Real.mul_rpow (pow_nonneg ht.le _) ENNReal.toReal_nonneg, Real.pow_rpow_inv_natCast ht.le hp]
end

end OMA.S_mo_148627

open MeasureTheory Set Metric OMA.S_mo_148627 in
open scoped ENNReal BigOperators Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_148627.main := by
  classical
  constructor
  · intro d K hd hK P v hv hH hV hvol p hp
    let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    let : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
    have hP : IsCompact P := hH ▸ (finite_range v).isCompact_convexHull ℝ
    have hin (i : Fin K) : v i ∈ P := hH ▸ subset_convexHull ℝ _ (mem_range_self i)
    let μ := normalizedOn volume P
    let : IsProbabilityMeasure μ := np hvol.ne' hP.measure_lt_top.ne
    let : NullSingletonClass μ := ⟨fun x => by simp [μ, normalizedOn, Measure.smul_apply]⟩
    have hs : ∀ᵐ x ∂μ, x ∈ P := Measure.ae_smul_measure (ae_restrict_mem hP.isClosed.measurableSet) _
    have hpos : 0 < polyPower volume P v p := by
      rw [ppe volume P hv]
      refine lt_of_lt_of_le (b := ∫⁻ x, ⨅ i, metricCost v p x i ∂μ) ?_ (le_iInf fun ν => ?_)
      · refine pos_iff_ne_zero.mpr fun hz => ?_
        have hf : Measurable (fun x => ⨅ i, metricCost v p x i) :=
          Measurable.iInf fun i => by dsimp [metricCost]; fun_prop
        have hout : ∀ᵐ x ∂μ, x ∉ range v := by
          simpa [ae_iff, range] using (finite_range v).countable.measure_zero μ
        obtain ⟨x, hx, h0⟩ := (hout.and ((lintegral_eq_zero_iff hf).mp hz)).exists
        obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun i => metricCost v p x i)
        exact (ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos (dist_pos.mpr fun h => hx ⟨i, h.symm⟩) _))) (hi.trans h0)
      · conv_lhs => dsimp [μ]; rw [← ν.2.1, lintegral_finsetSum_measure]
        exact Finset.sum_le_sum fun i _ => lintegral_mono fun x => iInf_le _ i
    have hfin : polyPower volume P v p < ∞ := by
      rw [ppe volume P hv]
      exact lt_of_le_of_lt (bc μ se (metricCost v p) (ENNReal.ofReal (diam P ^ p))
        (hs.mono fun x hx i => ENNReal.ofReal_le_ofReal
          (pow_le_pow_left₀ dist_nonneg (dist_le_diam_of_mem hP.isBounded hx (hin i)) _)))
        ENNReal.ofReal_lt_top
    have hp0 : p ≠ 0 := by rcases hp with rfl | rfl <;> decide
    have hW : 0 < polyDistance volume P v p := Real.rpow_pos_of_pos (ENNReal.toReal_pos hpos.ne' hfin.ne) _
    refine ⟨hpos, hfin, hW, Real.rpow_inv_natCast_pow ENNReal.toReal_nonneg hp0, ?_, ?_, ?_⟩
    · intro h hh
      let : CompactSpace P := isCompact_iff_compactSpace.mp hP
      obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.mp (isCompact_univ (X := P)).totallyBounded h hh
      let := ht.fintype
      let n := Fintype.card t
      let c : Fin n → P := fun k => ((Fintype.equivFin t).symm k).1
      let test (x : P) (k : ℕ) : Prop := ∃ hk : k < n, dist x (c ⟨k, hk⟩) < h
      have ex (x : P) : ∃ k, test x k := by
        obtain ⟨y, hy, hm⟩ := mem_iUnion₂.mp (hcov (mem_univ x))
        let k := Fintype.equivFin t ⟨y, hy⟩
        exact ⟨k.1, k.2, by simpa [c, k] using hm⟩
      let q (x : P) : Fin n := ⟨Nat.find (ex x), (Nat.find_spec (ex x)).choose⟩
      have hq : Measurable q := by
        have hfind := measurable_find ex fun k => by
          by_cases hk : k < n
          · simpa [test, hk] using (measurableSet_lt (measurable_id.dist measurable_const)
              (measurable_const (a := h)) : MeasurableSet {x : P | dist x (c ⟨k, hk⟩) < h})
          · simp [test, hk]
        refine measurable_to_countable' fun k => ?_
        rw [show q ⁻¹' {k} = (fun x => Nat.find (ex x)) ⁻¹' {k.1} by ext x; exact Fin.ext_iff]
        exact hfind (measurableSet_singleton _)
      obtain ⟨q', hq', he⟩ := (MeasurableEmbedding.subtype_coe hP.isClosed.measurableSet).exists_measurable_extend
        hq (fun _ => ⟨q ⟨v ⟨0, hK⟩, hin ⟨0, hK⟩⟩⟩)
      have hnear (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ P) : dist x (c (q' x)).1 < h := by
        have he' : q' x = q ⟨x, hx⟩ := congrFun he ⟨x, hx⟩
        rw [he']; exact (Nat.find_spec (ex ⟨x, hx⟩)).choose_spec
      refine ⟨n, fun j => (c j).1, q', hq', fun j => (c j).2, hnear, ?_⟩
      dsimp only
      rw [ppe volume P hv, ← ge hq']
      let d' (x : EuclideanSpace ℝ (Fin d)) := metricCost v p (c (q' x)).1
      let e := if p = 1 then h else 2 * diam P * h
      have he0 : 0 ≤ e := by dsimp [e]; split_ifs <;> positivity
      have H : ∀ᵐ x ∂μ, ∀ i, metricCost v p x i ≤ d' x i + ENNReal.ofReal e ∧
          d' x i ≤ metricCost v p x i + ENNReal.ofReal e := by
        filter_upwards [hs] with x hx i
        have hxy := (hnear x hx).le
        have hd' := (abs_dist_sub_le x (c (q' x)).1 (v i)).trans hxy
        have hmod : |dist x (v i) ^ p - dist (c (q' x)).1 (v i) ^ p| ≤ e := by
          rcases hp with rfl | rfl
          · simpa [e] using hd'
          · simp only [e, OfNat.ofNat_ne_one, if_false]
            rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg), mul_comm]
            have h1 := dist_le_diam_of_mem hP.isBounded hx (hin i)
            have h2 := dist_le_diam_of_mem hP.isBounded (c (q' x)).2 (hin i)
            exact (mul_le_mul hd' (add_le_add h1 h2) (add_nonneg dist_nonneg dist_nonneg)
              (dist_nonneg.trans hxy)).trans_eq (by ring)
        have hab := abs_le.mp hmod
        dsimp [d', metricCost]
        rw [← ENNReal.ofReal_add (pow_nonneg dist_nonneg _) he0,
            ← ENNReal.ofReal_add (pow_nonneg dist_nonneg _) he0]
        exact ⟨ENNReal.ofReal_le_ofReal (by linarith [hab.2]), ENNReal.ofReal_le_ofReal (by linarith [hab.1])⟩
      exact ⟨by simpa only [measure_univ, mul_one] using pu μ _ (metricCost v p) d' _ (H.mono fun x hx i => (hx i).1),
             by simpa only [measure_univ, mul_one] using pu μ _ d' (metricCost v p) _ (H.mono fun x hx i => (hx i).2)⟩
    · intro t ht
      let e := LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin d)) t ht.ne'
      refine ⟨e.injective.comp hv, ?_, ?_, ?_, pd volume P hv hp0 ht⟩
      · rw [show range (fun i => t • v i) = t • range v from range_comp (t • ·) v, convexHull_smul, ← hH]
      · change range (e ∘ v) = extremePoints ℝ (e '' P); rw [range_comp, hV]; exact image_extremePoints e P
      · rw [Measure.addHaar_smul_of_nonneg volume ht.le]
        exact ENNReal.mul_pos (ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos ht _))) hvol.ne'
    · intro r hr
      exact ⟨r / polyDistance volume P v p, div_pos hr hW, by
        rw [pd volume P hv hp0 (div_pos hr hW), div_mul_cancel₀ _ hW.ne']⟩
  · intro K hK P v hv hvol p hp
    let : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
    let : IsProbabilityMeasure (normalizedOn volume P) := np hvol.ne' (toFinite P).isCompact.measure_lt_top.ne
    have hp0 : p ≠ 0 := by rcases hp with rfl | rfl <;> decide
    have h0 : polyPower volume P v p = 0 := le_zero_iff.mp ((ppe volume P hv p).le.trans
      (bc _ se (metricCost v p) 0 (Filter.Eventually.of_forall fun x i => by
        simp [metricCost, Subsingleton.elim x (v i), zero_pow hp0])))
    exact ⟨h0, by simp [polyDistance, h0, Real.zero_rpow, hp0]⟩
