import OMAStatements.S_mo_180381

/-! Proof of mo-180381: explicit antiderivative of 1/(P(t) - c) via Weierstrass zeta and sigma. -/

namespace OMAProof
open OMA.S_mo_180381 PeriodPair Filter Topology

variable (L : PeriodPair)

noncomputable def zt (l : ℂ) (z : ℂ) : ℂ := if l = 0 then 0 else (1 / (z - l) + 1 / l + z / l ^ 2)

noncomputable def zeta0 (z : ℂ) : ℂ := ∑' l : L.lattice, zt l z

lemma zeta_eq (z : ℂ) : zeta L z = 1 / z + zeta0 L z := rfl

lemma zt_eq (l z : ℂ) (hl : l ≠ 0) (hz : z ≠ l) : zt l z = z ^ 2 / (l ^ 2 * (z - l)) := by
  have : z - l ≠ 0 := sub_ne_zero.mpr hz
  simp only [zt, if_neg hl]
  field_simp
  ring

lemma zt_bound (r : ℝ) (hr : 0 < r) (s : ℂ) (hs : ‖s‖ < r) (l : ℂ) (h : 2 * r ≤ ‖l‖) :
    ‖zt l s‖ ≤ 2 * r ^ 2 * ‖l‖ ^ (-3 : ℝ) := by
  have hl0 : 0 < ‖l‖ := by linarith
  have hl : l ≠ 0 := norm_pos_iff.mp hl0
  have hsl : s ≠ l := by rintro rfl; linarith
  have h1 : ‖l‖ / 2 ≤ ‖s - l‖ := by
    rw [norm_sub_rev]
    have := norm_sub_norm_le l s
    linarith
  rw [zt_eq l s hl hsl, Real.rpow_neg hl0.le, norm_div, norm_mul, norm_pow, norm_pow]
  have h3 : (‖l‖ ^ (3 : ℝ)) = ‖l‖ ^ 3 := by norm_cast
  have hsl0 : 0 < ‖s - l‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hsl)
  rw [h3, div_le_iff₀ (by positivity)]
  have : ‖s‖ ^ 2 ≤ r ^ 2 := by gcongr
  calc ‖s‖ ^ 2 ≤ r ^ 2 := this
    _ = 2 * r ^ 2 * (‖l‖ ^ 3)⁻¹ * (‖l‖ ^ 2 * (‖l‖ / 2)) := by field_simp
    _ ≤ 2 * r ^ 2 * (‖l‖ ^ 3)⁻¹ * (‖l‖ ^ 2 * ‖s - l‖) := by gcongr

lemma hasSumLocallyUniformly_zeta0 :
    HasSumLocallyUniformly (fun (l : L.lattice) (z : ℂ) ↦ zt l z) (zeta0 L) := by
  refine L.hasSumLocallyUniformly_aux (u := fun r l ↦ 2 * r ^ 2 * ‖(l : ℂ)‖ ^ (-3 : ℝ)) _
    (fun _ _ ↦ (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _) fun r hr ↦
    Filter.eventually_atTop.mpr ⟨2 * r, ?_⟩
  rintro _ h s hs l rfl
  exact zt_bound r hr s hs l h

lemma hasSum_zeta0 (z : ℂ) : HasSum (fun l : L.lattice ↦ zt l z) (zeta0 L z) :=
  (hasSumLocallyUniformly_zeta0 L).hasSum

lemma differentiableOn_zeta0 : DifferentiableOn ℂ (zeta0 L) (L.lattice \ {0})ᶜ := by
  refine (hasSumLocallyUniformly_zeta0 L)
    |>.tendstoLocallyUniformlyOn.differentiableOn
      (.of_forall fun s ↦ .fun_sum fun i hi ↦ ?_) L.isOpen_compl_lattice_sdiff
  unfold zt
  split_ifs with h
  · simp
  refine .add (.add (.div (by fun_prop) (by fun_prop) fun x hx ↦ ?_) (by fun_prop)) (by fun_prop)
  have : x ≠ i := by rintro rfl; simp_all
  simpa [sub_eq_zero]

lemma eqOn_deriv_zeta0 :
    Set.EqOn (deriv (zeta0 L)) (fun z ↦ - L.weierstrassPExcept 0 z) (L.lattice \ {0})ᶜ := by
  refine ((hasSumLocallyUniformly_zeta0 L).tendstoLocallyUniformlyOn.deriv
    (.of_forall fun s ↦ ?_) L.isOpen_compl_lattice_sdiff).unique ?_
  · refine .fun_sum fun i hi ↦ ?_
    unfold zt
    split_ifs
    · simp
    refine .add (.add (.div (by fun_prop) (by fun_prop) fun x hx ↦ ?_) (by fun_prop)) (by fun_prop)
    have : x ≠ i := by rintro rfl; simp_all
    simpa [sub_eq_zero]
  · have := ((L.hasSumLocallyUniformly_weierstrassPExcept 0).neg).tendstoLocallyUniformlyOn
      (s := (↑L.lattice \ {0})ᶜ)
    refine this.congr ?_
    intro s l hl
    simp only [Function.comp_apply]
    rw [deriv_fun_sum]
    · simp only [Pi.neg_apply]
      rw [← Finset.sum_neg_distrib]
      congr with x
      unfold zt
      split_ifs with hl₁
      · simp
      have hl₂ : l - x ≠ 0 := fun e ↦ hl₁ (by
        obtain rfl := sub_eq_zero.mp e
        simpa using hl)
      have hd : HasDerivAt (fun z : ℂ ↦ 1 / (z - (x : ℂ)) + 1 / (x : ℂ) + z / (x : ℂ) ^ 2)
          (-1 / (l - (x : ℂ)) ^ 2 + 1 / (x : ℂ) ^ 2) l := by
        have h1 : HasDerivAt (fun z : ℂ ↦ z - (x : ℂ)) 1 l := (hasDerivAt_id l).sub_const (x : ℂ)
        have h2 := h1.inv hl₂
        have h3 : HasDerivAt (fun z : ℂ ↦ z / (x : ℂ) ^ 2) (1 / (x : ℂ) ^ 2) l :=
          (hasDerivAt_id l).div_const _
        convert! (h2.add_const (1 / (x : ℂ))).add h3 using 1
        · ext z; simp [one_div]
      rw [hd.deriv]
      ring
    · intros x hxs
      unfold zt
      split_ifs with hl₁
      · simp
      have hl₂ : l - x ≠ 0 := fun e ↦ hl₁ (by
        obtain rfl := sub_eq_zero.mp e
        simpa using hl)
      exact .add (.add (.div (by fun_prop) (by fun_prop) (by simpa)) (by fun_prop)) (by fun_prop)

/-! ### lattice basics -/

lemma lattice_countable : (L.lattice : Set ℂ).Countable := by
  have : Countable L.lattice := L.latticeEquivProd.injective.countable
  exact Set.countable_coe_iff.mp this

lemma isPreconnected_compl : IsPreconnected (L.lattice : Set ℂ)ᶜ :=
  ((lattice_countable L).isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected

lemma isOpen_compl : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl

lemma add_mem_iff (z : ℂ) (l : L.lattice) : z + l ∈ L.lattice ↔ z ∈ L.lattice :=
  L.lattice.add_mem_iff_left l.2

lemma zero_notMem_of {z : ℂ} (hz : z ∉ L.lattice) : z ≠ 0 := by
  rintro rfl; exact hz L.lattice.zero_mem

/-! ### zeta -/

lemma hasDerivAt_zeta0 {z : ℂ} (hz : z ∈ ((L.lattice : Set ℂ) \ {(0 : ℂ)})ᶜ) :
    HasDerivAt (zeta0 L) (-L.weierstrassPExcept 0 z) z := by
  have hopen : (↑L.lattice \ {(0 : ℂ)})ᶜ ∈ 𝓝 z := L.isOpen_compl_lattice_sdiff.mem_nhds hz
  have := ((differentiableOn_zeta0 L).differentiableAt hopen).hasDerivAt
  rwa [eqOn_deriv_zeta0 L hz] at this

lemma weierstrassPExcept_zero_eq (z : ℂ) :
    L.weierstrassPExcept 0 z = L.weierstrassP z - 1 / z ^ 2 := by
  have := L.weierstrassPExcept_def ⟨0, L.lattice.zero_mem⟩ z
  simp only [sub_zero] at this
  rw [this]; simp; ring

lemma hasDerivAt_zeta {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (zeta L) (-L.weierstrassP z) z := by
  have hz0 : z ≠ 0 := zero_notMem_of L hz
  have h0 := hasDerivAt_zeta0 L (z := z) (by simp [hz])
  have h1 : HasDerivAt (fun w : ℂ ↦ 1 / w) (-(z ^ 2)⁻¹) z := by
    simpa [one_div] using hasDerivAt_inv hz0
  have h := h1.add h0
  have e : -(z ^ 2)⁻¹ + -L.weierstrassPExcept 0 z = -L.weierstrassP z := by
    rw [weierstrassPExcept_zero_eq]; ring
  rw [e] at h
  exact h

lemma zt_zero (l : ℂ) : zt l 0 = 0 := by
  unfold zt; split_ifs <;> simp

lemma zeta0_zero : zeta0 L 0 = 0 := by
  simp [zeta0, zt_zero]

lemma zt_neg (l z : ℂ) : zt (-l) (-z) = - zt l z := by
  unfold zt
  by_cases hl : l = 0
  · simp [hl]
  rw [if_neg (neg_ne_zero.mpr hl), if_neg hl]
  have : -z - -l = -(z - l) := by ring
  rw [this]
  simp only [one_div, inv_neg, neg_sq, neg_div]
  ring

lemma zeta0_neg (z : ℂ) : zeta0 L (-z) = - zeta0 L z := by
  unfold zeta0
  rw [← tsum_neg, ← (Equiv.neg L.lattice).tsum_eq]
  congr with l
  simp only [Equiv.neg_apply, NegMemClass.coe_neg]
  exact zt_neg _ _

lemma zeta_neg (z : ℂ) : zeta L (-z) = - zeta L z := by
  rw [zeta_eq, zeta_eq, zeta0_neg]
  simp only [one_div, inv_neg]
  ring

lemma zeta_quasiperiodic (l : L.lattice) :
    ∃ η : ℂ, ∀ z, z ∉ L.lattice → zeta L (z + l) = zeta L z + η := by
  have hd : ∀ z ∈ (L.lattice : Set ℂ)ᶜ,
      HasDerivAt (fun w ↦ zeta L (w + l) - zeta L w) 0 z := by
    intro z hz
    have hz' : z + l ∉ L.lattice := by rw [add_mem_iff]; exact hz
    have h1 := (hasDerivAt_zeta L hz').comp_add_const z (l : ℂ)
    have h2 := hasDerivAt_zeta L hz
    rw [L.weierstrassP_add_coe] at h1
    have h3 := h1.sub h2
    rw [sub_self] at h3
    exact h3
  obtain ⟨η, hη⟩ := (isOpen_compl L).exists_is_const_of_deriv_eq_zero (isPreconnected_compl L)
    (f := fun w ↦ zeta L (w + l) - zeta L w)
    (fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hd z hz).deriv)
  exact ⟨η, fun z hz ↦ by have := hη z hz; linear_combination this⟩

/-! ### Liouville for elliptic functions with removable singularities -/

lemma tendsto_add_nhdsNE (z c : ℂ) : Tendsto (fun v ↦ v + c) (𝓝[≠] z) (𝓝[≠] (z + c)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((continuous_add_const c).tendsto z |>.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  simpa using hv

lemma elliptic_const (f : ℂ → ℂ) (S : Set ℂ) (hS : ∀ z, ∀ᶠ w in 𝓝[≠] z, w ∉ S)
    (hper : ∀ (z : ℂ) (l : L.lattice), z ∉ S → f (z + l) = f z)
    (hdiff : ∀ z, z ∉ S → DifferentiableAt ℂ f z)
    (hb : ∀ z ∈ S, ∃ l : L.lattice,
      IsBoundedUnder (· ≤ ·) (𝓝[≠] (z + l)) (fun w ↦ ‖f w‖)) :
    ∃ K, ∀ z, z ∉ S → f z = K := by
  have hd : ∀ z, ∀ᶠ w in 𝓝[≠] z, DifferentiableAt ℂ f w := fun z ↦
    (hS z).mono fun w hw ↦ hdiff w hw
  have hper' : ∀ z (l : L.lattice), (fun v ↦ f (v + l)) =ᶠ[𝓝[≠] z] f := fun z l ↦
    (hS z).mono fun v hv ↦ hper v l hv
  have hb' : ∀ z, IsBoundedUnder (· ≤ ·) (𝓝[≠] z) (fun w ↦ ‖f w‖) := by
    intro z
    by_cases hz : z ∈ S
    · obtain ⟨l, C, hC⟩ := hb z hz
      refine ⟨C, ?_⟩
      simp only [eventually_map] at hC ⊢
      have h1 := (tendsto_add_nhdsNE z l).eventually hC
      filter_upwards [h1, hper' z l] with w hw hw'
      rwa [← hw']
    · exact IsBoundedUnder.mono nhdsWithin_le_nhds
        ((hdiff z hz).continuousAt.norm.isBoundedUnder_le)
  set g : ℂ → ℂ := fun z ↦ limUnder (𝓝[≠] z) f with hg
  have htend : ∀ z, Tendsto f (𝓝[≠] z) (𝓝 (g z)) := by
    intro z
    refine Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under (hd z) ?_
    obtain ⟨C, hC⟩ := hb' z
    refine ⟨C + ‖f z‖, ?_⟩
    simp only [eventually_map] at hC ⊢
    filter_upwards [hC] with w hw
    exact (norm_sub_le _ _).trans (by linarith)
  have hgf : ∀ z, ContinuousAt f z → g z = f z := fun z hz ↦
    (hz.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
  have hev : ∀ z, ∀ᶠ w in 𝓝[≠] z, g w = f w ∧ DifferentiableAt ℂ g w := by
    intro z
    have h1 := hd z
    rw [eventually_nhdsWithin_iff] at h1
    have h2 : ∀ᶠ w in 𝓝[≠] z, ∀ᶠ v in 𝓝 w, DifferentiableAt ℂ f v := by
      rw [eventually_nhdsWithin_iff]
      have h3 := h1.eventually_nhds
      filter_upwards [h3] with w hw hwz
      filter_upwards [hw, (isOpen_compl_singleton (x := z)).mem_nhds hwz] with v hv hvz
      exact hv hvz
    filter_upwards [h2] with w hw
    have hgw : g =ᶠ[𝓝 w] f := by
      filter_upwards [hw] with v hv using hgf v hv.continuousAt
    exact ⟨hgw.eq_of_nhds, (hw.self_of_nhds.congr_of_eventuallyEq hgw)⟩
  have hgdiff : Differentiable ℂ g := by
    intro z
    have hcont : ContinuousAt g z := by
      rw [← continuousWithinAt_compl_self]
      have : Tendsto g (𝓝[≠] z) (𝓝 (g z)) :=
        (htend z).congr' (by filter_upwards [hev z] with w hw using hw.1.symm)
      exact this
    exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (by filter_upwards [hev z] with w hw using hw.2) hcont).differentiableAt
  have hgper : ∀ z w, w ∈ L.lattice → g (z + w) = g z := by
    intro z w hw
    have h1 := (htend (z + w)).comp (tendsto_add_nhdsNE z w)
    have h2 : Tendsto f (𝓝[≠] z) (𝓝 (g (z + w))) :=
      h1.congr' (hper' z ⟨w, hw⟩)
    exact tendsto_nhds_unique h2 (htend z)
  have hbdd := IsZLattice.isCompact_range_of_periodic L.lattice g hgdiff.continuous hgper
  refine ⟨g 0, fun z hz ↦ ?_⟩
  rw [← hgf z (hdiff z hz).continuousAt]
  exact hgdiff.apply_eq_apply_of_bounded hbdd.isBounded z 0

/-! ### ℘ basics -/

lemma ev_notMem (z : ℂ) : ∀ᶠ w in 𝓝[≠] z, w ∉ L.lattice := by
  filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds z),
    self_mem_nhdsWithin] with w hw hwz
  simp only [Set.mem_compl_iff, Set.mem_diff, SetLike.mem_coe, Set.mem_singleton_iff, not_and,
    not_not] at hw
  exact fun h ↦ hwz (hw h)

lemma ev_add_notMem (z c : ℂ) : ∀ᶠ w in 𝓝[≠] z, w + c ∉ L.lattice :=
  (tendsto_add_nhdsNE z c).eventually (ev_notMem L (z + c))

lemma wp_eq (z : ℂ) (hz : z ∈ L.lattice) (w : ℂ) :
    L.weierstrassP w = 1 / (w - z) ^ 2 + L.weierstrassPExcept 0 (w - z) := by
  rw [weierstrassPExcept_zero_eq, ← L.weierstrassP_sub_coe w ⟨z, hz⟩]
  ring

lemma continuousAt_wpE0 : ContinuousAt (L.weierstrassPExcept 0) 0 :=
  ((L.differentiableOn_weierstrassPExcept 0).differentiableAt
    (L.isOpen_compl_lattice_sdiff.mem_nhds (by simp))).continuousAt

lemma hasDerivAt_wp {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt L.weierstrassP (L.derivWeierstrassP z) z := by
  have := ((L.differentiableOn_weierstrassP).differentiableAt
    ((isOpen_compl L).mem_nhds hz)).hasDerivAt
  rwa [L.deriv_weierstrassP] at this

/-! ### Part 1: every value is taken -/

lemma part1 (c : ℂ) : ∃ a : ℂ, a ∉ L.lattice ∧ L.weierstrassP a = c := by
  by_contra hne
  push_neg at hne
  set f : ℂ → ℂ := fun t ↦ 1 / (L.weierstrassP t - c) with hf
  -- near a lattice point `z`, `f w = (w - z)^2 / (1 + (w - z)^2 (℘₀(w - z) - c))`
  have hloc : ∀ z ∈ L.lattice, Tendsto f (𝓝[≠] z) (𝓝 0) := by
    intro z hz
    set q : ℂ → ℂ := fun w ↦ (w - z) ^ 2 / (1 + (w - z) ^ 2 * (L.weierstrassPExcept 0 (w - z) - c))
    have hq : ContinuousAt q z := by
      have h1 : ContinuousAt (fun w ↦ L.weierstrassPExcept 0 (w - z)) z := by
        exact ContinuousAt.comp (g := L.weierstrassPExcept 0) (f := fun w ↦ w - z)
          (by simpa using continuousAt_wpE0 L) (by fun_prop)
      refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      simp
    have hq0 : q z = 0 := by simp [q]
    have : Tendsto q (𝓝[≠] z) (𝓝 (q z)) := hq.tendsto.mono_left nhdsWithin_le_nhds
    rw [hq0] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw' : w - z ≠ 0 := sub_ne_zero.mpr hw
    simp only [q, f, wp_eq L z hz w]
    field_simp
    ring
  obtain ⟨K, hK⟩ := elliptic_const L f L.lattice (ev_notMem L)
    (fun z l _ ↦ by simp only [f, L.weierstrassP_add_coe])
    (fun z hz ↦ by
      refine DifferentiableAt.div (by fun_prop) ((hasDerivAt_wp L hz).differentiableAt.sub_const c)
        (sub_ne_zero.mpr (hne z hz)))
    (fun z hz ↦ ⟨0, by simpa using (hloc z hz).norm.isBoundedUnder_le⟩)
  have hK0 : K = 0 := by
    have h1 := hloc 0 L.lattice.zero_mem
    have h2 : f =ᶠ[𝓝[≠] (0 : ℂ)] fun _ ↦ K := by
      filter_upwards [ev_notMem L 0] with w hw using hK w hw
    have h3 := h1.congr' h2
    exact (tendsto_nhds_unique tendsto_const_nhds h3)
  have hω := L.ω₁_div_two_notMem_lattice
  have := hK _ hω
  rw [hK0] at this
  simp only [f, one_div, inv_eq_zero, sub_eq_zero] at this
  exact hne _ hω this

/-! ### sigma -/

noncomputable def sF (l z : ℂ) : ℂ :=
  if l = 0 then 1 else (1 - z / l) * Complex.exp (z / l + z ^ 2 / (2 * l ^ 2))

noncomputable def sG (l z : ℂ) : ℂ := sF l z - 1

noncomputable def sP (z : ℂ) : ℂ := ∏' l : L.lattice, sF l z

lemma sigma_eq (z : ℂ) : sigma L z = z * sP L z := rfl

lemma hasDerivAt_E (v : ℂ) :
    HasDerivAt (fun v : ℂ ↦ (1 - v) * Complex.exp (v + v ^ 2 / 2) - 1)
      (-(v ^ 2) * Complex.exp (v + v ^ 2 / 2)) v := by
  have h1 : HasDerivAt (fun v : ℂ ↦ 1 - v) (-1) v := by
    simpa using (hasDerivAt_id v).const_sub (1 : ℂ)
  have h2 : HasDerivAt (fun v : ℂ ↦ v + v ^ 2 / 2) (1 + v) v := by
    have := (hasDerivAt_id v).add ((hasDerivAt_pow 2 v).div_const 2)
    refine this.congr_deriv ?_
    simp
  have := (h1.mul h2.cexp).sub_const 1
  refine this.congr_deriv ?_
  ring

lemma E_bound (u : ℂ) (hu : ‖u‖ ≤ 1 / 2) :
    ‖(1 - u) * Complex.exp (u + u ^ 2 / 2) - 1‖ ≤ 3 * ‖u‖ ^ 3 := by
  have hconv : Convex ℝ (Metric.closedBall (0 : ℂ) ‖u‖) := convex_closedBall _ _
  have hb : ∀ v ∈ Metric.closedBall (0 : ℂ) ‖u‖,
      ‖-(v ^ 2) * Complex.exp (v + v ^ 2 / 2)‖ ≤ 3 * ‖u‖ ^ 2 := by
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right] at hv
    rw [norm_mul, norm_neg, norm_pow, Complex.norm_exp]
    have h1 : (v + v ^ 2 / 2).re ≤ 1 := by
      refine (Complex.re_le_norm _).trans ?_
      refine (norm_add_le _ _).trans ?_
      rw [norm_div, norm_pow]
      simp only [Complex.norm_ofNat]
      have : ‖v‖ ≤ 1 / 2 := hv.trans hu
      have h0 : 0 ≤ ‖v‖ := norm_nonneg _
      nlinarith
    have h2 : Real.exp (v + v ^ 2 / 2).re ≤ 3 :=
      (Real.exp_le_exp.mpr h1).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
    have h3 : ‖v‖ ^ 2 ≤ ‖u‖ ^ 2 := by gcongr
    calc ‖v‖ ^ 2 * Real.exp (v + v ^ 2 / 2).re ≤ ‖u‖ ^ 2 * 3 := by
          gcongr
      _ = 3 * ‖u‖ ^ 2 := by ring
  have := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun v : ℂ ↦ (1 - v) * Complex.exp (v + v ^ 2 / 2) - 1)
    (fun v _ ↦ (hasDerivAt_E v).hasDerivWithinAt) hb (x := 0) (y := u)
    (by simp) (by simp)
  simp only [sub_zero, zero_pow two_ne_zero, zero_div, add_zero, Complex.exp_zero, mul_one,
    sub_self] at this
  calc _ ≤ 3 * ‖u‖ ^ 2 * ‖u‖ := this
    _ = 3 * ‖u‖ ^ 3 := by ring

lemma sG_bound (r : ℝ) (hr : 0 < r) (z : ℂ) (hz : ‖z‖ < r) (l : ℂ) (h : 2 * r ≤ ‖l‖) :
    ‖sG l z‖ ≤ 3 * r ^ 3 * ‖l‖ ^ (-3 : ℝ) := by
  have hl0 : 0 < ‖l‖ := by linarith
  have hl : l ≠ 0 := norm_pos_iff.mp hl0
  have hu : ‖z / l‖ ≤ 1 / 2 := by
    rw [norm_div, div_le_iff₀ hl0]; linarith
  have e : z / l + z ^ 2 / (2 * l ^ 2) = z / l + (z / l) ^ 2 / 2 := by
    field_simp
  simp only [sG, sF, if_neg hl, e]
  refine (E_bound _ hu).trans ?_
  rw [Real.rpow_neg hl0.le, norm_div]
  have h3 : (‖l‖ ^ (3 : ℝ)) = ‖l‖ ^ 3 := by norm_cast
  rw [h3, div_pow]
  have : ‖z‖ ^ 3 ≤ r ^ 3 := by gcongr
  have : 0 < ‖l‖ ^ 3 := by positivity
  calc _ = 3 * ‖z‖ ^ 3 * (‖l‖ ^ 3)⁻¹ := by ring
    _ ≤ _ := by gcongr

lemma finite_small (R : ℝ) : {l : L.lattice | ‖(l : ℂ)‖ ≤ R}.Finite := by
  have := isCompact_iff_finite.mp (isCompact_closedBall (0 : L.lattice) R)
  refine this.subset fun l hl ↦ ?_
  simpa using hl

lemma sG_ev (R : ℝ) (hR : 0 < R) : ∀ᶠ l : L.lattice in cofinite,
    ∀ x ∈ Metric.ball (0 : ℂ) R, ‖sG l x‖ ≤ 3 * R ^ 3 * ‖(l : ℂ)‖ ^ (-3 : ℝ) := by
  rw [Filter.eventually_cofinite]
  refine (finite_small L (2 * R)).subset fun l hl ↦ ?_
  simp only [Set.mem_setOf_eq] at hl ⊢
  by_contra hlt
  push_neg at hlt
  apply hl
  intro x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  exact sG_bound R hR x hx l hlt.le

lemma summable_u (C : ℝ) : Summable fun l : L.lattice ↦ C * ‖(l : ℂ)‖ ^ (-3 : ℝ) :=
  (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _

lemma sF_eq (l z : ℂ) : sF l z = 1 + sG l z := by simp [sG]

lemma multipliable_sF (R : ℝ) (hR : 0 < R) :
    MultipliableLocallyUniformlyOn (fun (l : L.lattice) z ↦ sF l z) (Metric.ball 0 R) := by
  have h := Summable.multipliableLocallyUniformlyOn_one_add (f := fun (l : L.lattice) z ↦ sG l z)
    Metric.isOpen_ball (summable_u L (3 * R ^ 3)) (sG_ev L R hR) ?_
  · simpa [← sF_eq] using h
  · intro l
    refine Continuous.continuousOn ?_
    unfold sG sF
    split_ifs <;> fun_prop

lemma sF_ne_zero (l : L.lattice) {z : ℂ} (hz : z ∉ L.lattice) : sF l z ≠ 0 := by
  unfold sF
  split_ifs with h
  · exact one_ne_zero
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  intro h'
  rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq h] at h'
  exact hz (h' ▸ l.2)

lemma logDeriv_sF (l : L.lattice) {z : ℂ} (hz : z ∉ L.lattice) :
    logDeriv (sF l) z = zt l z := by
  by_cases hl : (l : ℂ) = 0
  · have : sF (l : ℂ) = fun _ ↦ 1 := by ext; simp [sF, hl]
    rw [this]; simp [zt, hl]
  have hzl : z ≠ l := fun h ↦ hz (h ▸ l.2)
  have hfun : sF (l : ℂ) = fun z ↦ (1 - z / l) * Complex.exp (z / l + z ^ 2 / (2 * l ^ 2)) := by
    ext; simp [sF, hl]
  have hd : HasDerivAt (sF l) (-(z ^ 2 / l ^ 3) * Complex.exp (z / l + z ^ 2 / (2 * l ^ 2))) z := by
    rw [hfun]
    have h1 : HasDerivAt (fun z : ℂ ↦ 1 - z / l) (-(1 / l)) z := by
      simpa using ((hasDerivAt_id z).div_const (l : ℂ)).const_sub (1 : ℂ)
    have h2 : HasDerivAt (fun z : ℂ ↦ z / l + z ^ 2 / (2 * l ^ 2)) (1 / l + z / l ^ 2) z := by
      have := ((hasDerivAt_id z).div_const (l : ℂ)).add ((hasDerivAt_pow 2 z).div_const (2 * l ^ 2))
      refine this.congr_deriv ?_
      field_simp
      ring
    refine (h1.mul h2.cexp).congr_deriv ?_
    field_simp
    ring
  rw [logDeriv_apply, hd.deriv, hfun, zt_eq _ _ hl hzl]
  have hlz : (l : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hzl)
  have hzl' : z - (l : ℂ) ≠ 0 := sub_ne_zero.mpr hzl
  have h1 : (1 - z / l) ≠ 0 := by
    rw [sub_ne_zero, ne_comm, Ne, div_eq_one_iff_eq hl]; exact hzl
  field_simp
  ring

lemma hasDerivAt_sP {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (sP L) (zeta0 L z * sP L z) z ∧ sP L z ≠ 0 := by
  set R := ‖z‖ + 1
  have hR : 0 < R := by positivity
  have hzR : z ∈ Metric.ball (0 : ℂ) R := by simp [R]
  have hm := multipliable_sF L R hR
  have hsum : Summable fun l : L.lattice ↦ ‖sG l z‖ := by
    refine Summable.of_norm_bounded_eventually (summable_u L (3 * R ^ 3)) ?_
    filter_upwards [sG_ev L R hR] with l hl
    simpa using hl z hzR
  have hne : sP L z ≠ 0 := by
    have := tprod_one_add_ne_zero_of_summable (f := fun l : L.lattice ↦ sG l z)
      (fun l ↦ by rw [← sF_eq]; exact sF_ne_zero L l hz) hsum
    simpa [sP, ← sF_eq] using this
  have hdiffP : DifferentiableAt ℂ (sP L) z := by
    have h := hm.hasProdLocallyUniformlyOn
    have hdo : DifferentiableOn ℂ (fun x ↦ ∏' l : L.lattice, sF l x) (Metric.ball 0 R) := by
      refine h.differentiableOn (.of_forall fun s ↦ ?_) Metric.isOpen_ball
      refine DifferentiableOn.fun_finset_prod fun l _ ↦ ?_
      refine Differentiable.differentiableOn ?_
      unfold sF; split_ifs <;> fun_prop
    exact hdo.differentiableAt (Metric.isOpen_ball.mem_nhds hzR)
  have hlog := logDeriv_tprod_eq_tsum Metric.isOpen_ball hzR (f := fun (l : L.lattice) x ↦ sF l x)
    (fun l ↦ sF_ne_zero L l hz)
    (fun l ↦ by unfold sF; split_ifs <;> fun_prop)
    (by simpa only [logDeriv_sF L _ hz] using (hasSum_zeta0 L z).summable) hm hne
  simp only [logDeriv_sF L _ hz] at hlog
  refine ⟨?_, hne⟩
  have h1 : deriv (sP L) z = zeta0 L z * sP L z := by
    have : logDeriv (sP L) z = zeta0 L z := hlog
    rw [logDeriv_apply] at this
    field_simp at this
    rw [this]; ring
  rw [← h1]
  exact hdiffP.hasDerivAt

lemma hasDerivAt_sigma {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (sigma L) (zeta L z * sigma L z) z ∧ sigma L z ≠ 0 := by
  obtain ⟨h1, h2⟩ := hasDerivAt_sP L hz
  have hz0 := zero_notMem_of L hz
  refine ⟨?_, ?_⟩
  · have := (hasDerivAt_id z).mul h1
    refine this.congr_deriv ?_
    simp only [id, zeta_eq, sigma_eq]
    field_simp
  · rw [sigma_eq]; exact mul_ne_zero hz0 h2

/-! ### Part 2: the generic case -/

lemma ev_nhds_add_notMem {z c : ℂ} (h : z + c ∉ L.lattice) : ∀ᶠ w in 𝓝 z, w + c ∉ L.lattice :=
  (continuous_add_const c).continuousAt.preimage_mem_nhds ((isOpen_compl L).mem_nhds h)

lemma sigma_lattice {z : ℂ} (hz : z ∈ L.lattice) : sigma L z = 0 := by
  rw [sigma_eq]
  by_cases h0 : z = 0
  · simp [h0]
  · have : sP L z = 0 := by
      unfold sP
      apply tprod_of_exists_eq_zero
      refine ⟨⟨z, hz⟩, ?_⟩
      simp [sF, h0]
    simp [this]

lemma two_notMem {a : ℂ} (hpa : L.derivWeierstrassP a ≠ 0) : a + a ∉ L.lattice := by
  intro h
  apply hpa
  have h1 := L.derivWeierstrassP_sub_coe a ⟨a + a, h⟩
  have : a - (a + a) = -a := by ring
  simp only [this, L.derivWeierstrassP_neg] at h1
  linear_combination (-1 / 2 : ℂ) * h1

lemma continuousAt_zeta0_zero : ContinuousAt (zeta0 L) 0 :=
  ((differentiableOn_zeta0 L).differentiableAt
    (L.isOpen_compl_lattice_sdiff.mem_nhds (by simp))).continuousAt

lemma order_two {B : ℂ → ℂ} (hB : AnalyticAt ℂ B 0) (h0 : B 0 = 0) (h1 : deriv B 0 = 0) :
    ∃ g : ℂ → ℂ, ContinuousAt g 0 ∧ ∀ᶠ w in 𝓝 0, B w = w ^ 2 * g w := by
  have hord : ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt B 0 := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hB]
    intro i hi
    interval_cases i
    · simpa using h0
    · simpa using h1
  obtain ⟨g, hg, hBg⟩ := (natCast_le_analyticOrderAt hB).mp hord
  exact ⟨g, hg.continuousAt, by simpa using hBg⟩

lemma key_generic {a : ℂ} (ha : a ∉ L.lattice) (hpa : L.derivWeierstrassP a ≠ 0) (t : ℂ)
    (ht : t ∉ L.lattice) (ht1 : t - a ∉ L.lattice) (ht2 : t + a ∉ L.lattice) :
    (L.weierstrassP t - L.weierstrassP a) * (zeta L (t - a) - zeta L (t + a) + 2 * zeta L a)
      = L.derivWeierstrassP a := by
  set B : ℂ → ℂ := fun t ↦ zeta L (t - a) - zeta L (t + a) + 2 * zeta L a with hB
  set Φ : ℂ → ℂ := fun t ↦ (L.weierstrassP t - L.weierstrassP a) * B t with hΦ
  set S : Set ℂ := {t | t ∈ L.lattice ∨ t - a ∈ L.lattice ∨ t + a ∈ L.lattice} with hSdef
  have h2a := two_notMem L hpa
  have hna : -a ∉ L.lattice := fun h ↦ ha (by simpa using L.lattice.neg_mem h)
  have hn2a : -a - a ∉ L.lattice := fun h ↦ h2a (by
    have := L.lattice.neg_mem h
    rwa [show -(-a - a) = a + a by ring] at this)
  have hS : ∀ z, ∀ᶠ w in 𝓝[≠] z, w ∉ S := by
    intro z
    filter_upwards [ev_notMem L z, ev_add_notMem L z (-a), ev_add_notMem L z a] with w h1 h2 h3
    simp only [S, Set.mem_setOf_eq, not_or]
    exact ⟨h1, by simpa [sub_eq_add_neg] using h2, h3⟩
  have hper : ∀ (z : ℂ) (l : L.lattice), z ∉ S → Φ (z + l) = Φ z := by
    intro z l hz
    simp only [S, Set.mem_setOf_eq, not_or] at hz
    obtain ⟨η, hη⟩ := zeta_quasiperiodic L l
    simp only [Φ, B, L.weierstrassP_add_coe]
    have e1 : z + l - a = (z - a) + l := by ring
    have e2 : z + l + a = (z + a) + l := by ring
    rw [e1, e2, hη _ hz.2.1, hη _ hz.2.2]
    ring
  have hdiffB : ∀ z, z - a ∉ L.lattice → z + a ∉ L.lattice →
      HasDerivAt B (-L.weierstrassP (z - a) + L.weierstrassP (z + a)) z := by
    intro z h1 h2
    have d1 := (hasDerivAt_zeta L h1).comp_sub_const z a
    have d2 := (hasDerivAt_zeta L h2).comp_add_const z a
    have := (d1.sub d2).add_const (2 * zeta L a)
    refine this.congr_deriv ?_
    ring
  have hdiff : ∀ z, z ∉ S → DifferentiableAt ℂ Φ z := by
    intro z hz
    simp only [S, Set.mem_setOf_eq, not_or] at hz
    exact ((hasDerivAt_wp L hz.1).differentiableAt.sub_const _).mul
      (hdiffB z hz.2.1 hz.2.2).differentiableAt
  -- limit at `a`
  have hlim_a : Tendsto Φ (𝓝[≠] a) (𝓝 (L.derivWeierstrassP a)) := by
    set Q : ℂ → ℂ := fun w ↦ 1 + (w - a) * (zeta0 L (w - a) - zeta L (w + a) + 2 * zeta L a)
    have hQc : ContinuousAt Q a := by
      have c1 : ContinuousAt (fun w ↦ zeta0 L (w - a)) a :=
        ContinuousAt.comp (g := zeta0 L) (f := fun w ↦ w - a)
          (by simpa using continuousAt_zeta0_zero L) (by fun_prop)
      have c2 : ContinuousAt (fun w ↦ zeta L (w + a)) a :=
        ContinuousAt.comp (g := zeta L) (f := fun w ↦ w + a)
          ((hasDerivAt_zeta L h2a).continuousAt) (by fun_prop)
      exact continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul
        ((c1.sub c2).add continuousAt_const))
    have hQa : Q a = 1 := by simp [Q]
    have hsl := (hasDerivAt_wp L ha).tendsto_slope
    have := hsl.mul (hQc.tendsto.mono_left nhdsWithin_le_nhds)
    rw [hQa, mul_one] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw' : w - a ≠ 0 := sub_ne_zero.mpr hw
    simp only [Φ, B, Q, slope_def_field, zeta_eq]
    field_simp
    ring
  -- limit at `-a`
  have hlim_na : Tendsto Φ (𝓝[≠] (-a)) (𝓝 (L.derivWeierstrassP a)) := by
    set Q : ℂ → ℂ := fun w ↦ -1 + (w + a) * (zeta L (w - a) - zeta0 L (w + a) + 2 * zeta L a)
    have hQc : ContinuousAt Q (-a) := by
      have c1 : ContinuousAt (fun w ↦ zeta0 L (w + a)) (-a) :=
        ContinuousAt.comp (g := zeta0 L) (f := fun w ↦ w + a)
          (by simpa using continuousAt_zeta0_zero L) (by fun_prop)
      have c2 : ContinuousAt (fun w ↦ zeta L (w - a)) (-a) :=
        ContinuousAt.comp (g := zeta L) (f := fun w ↦ w - a)
          ((hasDerivAt_zeta L hn2a).continuousAt) (by fun_prop)
      exact continuousAt_const.add ((continuousAt_id.add continuousAt_const).mul
        ((c2.sub c1).add continuousAt_const))
    have hQa : Q (-a) = -1 := by simp [Q]
    have hsl := (hasDerivAt_wp L hna).tendsto_slope
    have := hsl.mul (hQc.tendsto.mono_left nhdsWithin_le_nhds)
    rw [hQa, L.derivWeierstrassP_neg, neg_mul_neg, mul_one] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw' : w + a ≠ 0 := by
      intro h; apply hw; simp only [Set.mem_singleton_iff]; linear_combination h
    simp only [Φ, B, Q, slope_def_field, zeta_eq, L.weierstrassP_neg, sub_neg_eq_add]
    field_simp
    ring
  -- bounded near `0`
  have hlim_0 : ∃ c, Tendsto Φ (𝓝[≠] 0) (𝓝 c) := by
    have hB0 : B 0 = 0 := by simp [B, zeta_neg]; ring
    have h1 : (0 : ℂ) - a ∉ L.lattice := by simpa using hna
    have h2 : (0 : ℂ) + a ∉ L.lattice := by simpa using ha
    have hBd : deriv B 0 = 0 := by
      rw [(hdiffB 0 h1 h2).deriv]; simp
    have hBan : AnalyticAt ℂ B 0 := by
      rw [Complex.analyticAt_iff_eventually_differentiableAt]
      filter_upwards [ev_nhds_add_notMem L (z := 0) (c := -a) (by simpa using hna),
        ev_nhds_add_notMem L (z := 0) (c := a) (by simpa using ha)] with w hw1 hw2
      exact (hdiffB w (by simpa [sub_eq_add_neg] using hw1) hw2).differentiableAt
    obtain ⟨g, hg, hBg⟩ := order_two hBan hB0 hBd
    set R : ℂ → ℂ := fun w ↦ (1 + w ^ 2 * (L.weierstrassPExcept 0 w - L.weierstrassP a)) * g w
    have hR : ContinuousAt R 0 := by
      have := continuousAt_wpE0 L
      exact ((continuousAt_const.add ((continuousAt_id.pow 2).mul
        (this.sub continuousAt_const))).mul hg)
    refine ⟨R 0, (hR.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hBg] with w hw hw2
    have hw0 : w ≠ 0 := hw
    simp only [Φ, R, hw2, wp_eq L 0 L.lattice.zero_mem w, sub_zero]
    field_simp
    ring
  have hb : ∀ z ∈ S, ∃ l : L.lattice,
      IsBoundedUnder (· ≤ ·) (𝓝[≠] (z + l)) (fun w ↦ ‖Φ w‖) := by
    intro z hz
    simp only [S, Set.mem_setOf_eq] at hz
    rcases hz with hz | hz | hz
    · refine ⟨⟨-z, L.lattice.neg_mem hz⟩, ?_⟩
      obtain ⟨c, hc⟩ := hlim_0
      simpa using hc.norm.isBoundedUnder_le
    · refine ⟨⟨-(z - a), L.lattice.neg_mem hz⟩, ?_⟩
      simpa using hlim_a.norm.isBoundedUnder_le
    · refine ⟨⟨-(z + a), L.lattice.neg_mem hz⟩, ?_⟩
      have e : z + -(z + a) = -a := by ring
      simp only [e]
      exact hlim_na.norm.isBoundedUnder_le
  obtain ⟨K, hK⟩ := elliptic_const L Φ S hS hper hdiff hb
  have hKa : K = L.derivWeierstrassP a := by
    have h2 : Φ =ᶠ[𝓝[≠] a] fun _ ↦ K := by
      filter_upwards [hS a] with w hw using hK w hw
    exact tendsto_nhds_unique tendsto_const_nhds (hlim_a.congr' h2)
  have := hK t (by simp only [S, Set.mem_setOf_eq, not_or]; exact ⟨ht, ht1, ht2⟩)
  rw [hKa] at this
  exact this

lemma part2 (a : ℂ) (ha : a ∉ L.lattice) (hpa : L.derivWeierstrassP a ≠ 0) (t : ℂ)
    (ht : t ∉ L.lattice) (hslit : sigma L (t - a) / sigma L (t + a) ∈ Complex.slitPlane) :
    HasDerivAt (antiderivGeneric L a) (1 / (L.weierstrassP t - L.weierstrassP a)) t := by
  have hne := Complex.slitPlane_ne_zero hslit
  have hs1 : sigma L (t - a) ≠ 0 := fun h ↦ hne (by simp [h])
  have hs2 : sigma L (t + a) ≠ 0 := fun h ↦ hne (by simp [h])
  have ht1 : t - a ∉ L.lattice := fun h ↦ hs1 (sigma_lattice L h)
  have ht2 : t + a ∉ L.lattice := fun h ↦ hs2 (sigma_lattice L h)
  have hk := key_generic L ha hpa t ht ht1 ht2
  have hden : L.weierstrassP t - L.weierstrassP a ≠ 0 := by
    intro h; rw [h, zero_mul] at hk; exact hpa hk.symm
  obtain ⟨d1, _⟩ := hasDerivAt_sigma L ht1
  obtain ⟨d2, _⟩ := hasDerivAt_sigma L ht2
  have e1 := d1.comp_sub_const t a
  have e2 := d2.comp_add_const t a
  have hq := (e1.div e2 hs2).clog hslit
  have hlin : HasDerivAt (fun t ↦ 2 * zeta L a * t) (2 * zeta L a) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * zeta L a)
  have := (hlin.add hq).div_const (L.derivWeierstrassP a)
  unfold antiderivGeneric
  refine this.congr_deriv ?_
  have v2 : (zeta L (t - a) - zeta L (t + a) + 2 * zeta L a) / L.derivWeierstrassP a
      = 1 / (L.weierstrassP t - L.weierstrassP a) := by
    rw [div_eq_div_iff hpa hden]; linear_combination hk
  rw [← v2]
  simp only [Pi.div_apply]
  field_simp
  ring

/-! ### Part 3: the half-period case -/

lemma order_two' {B : ℂ → ℂ} {z₀ : ℂ} (hB : AnalyticAt ℂ B z₀) (h0 : B z₀ = 0)
    (h1 : deriv B z₀ = 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧ ∀ᶠ w in 𝓝 z₀, B w = (w - z₀) ^ 2 * g w := by
  have hord : ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt B z₀ := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hB]
    intro i hi
    interval_cases i
    · simpa using h0
    · simpa using h1
  obtain ⟨g, hg, hBg⟩ := (natCast_le_analyticOrderAt hB).mp hord
  exact ⟨g, hg, by simpa using hBg⟩

lemma not_ev_const {a : ℂ} (ha : a ∉ L.lattice) (c : ℂ) :
    ¬ (∀ᶠ w in 𝓝[≠] a, L.weierstrassP w = c) := by
  intro h
  have han : AnalyticOnNhd ℂ (fun z ↦ L.weierstrassP z - c) (L.lattice : Set ℂ)ᶜ :=
    fun z hz ↦ (L.analyticOnNhd_weierstrassP z hz).sub analyticAt_const
  have hfr : ∃ᶠ z in 𝓝[≠] a, L.weierstrassP z - c = 0 :=
    (h.mono fun w hw ↦ by simp [hw]).frequently
  have hEq := han.eqOn_zero_of_preconnected_of_frequently_eq_zero (isPreconnected_compl L) ha hfr
  have h1 : Tendsto (fun w ↦ w ^ 2 * (c - L.weierstrassPExcept 0 w)) (𝓝[≠] 0) (𝓝 0) := by
    have : ContinuousAt (fun w ↦ w ^ 2 * (c - L.weierstrassPExcept 0 w)) 0 :=
      (continuousAt_id.pow 2).mul (continuousAt_const.sub (continuousAt_wpE0 L))
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : (fun w ↦ w ^ 2 * (c - L.weierstrassPExcept 0 w)) =ᶠ[𝓝[≠] 0] fun _ ↦ 1 := by
    filter_upwards [ev_notMem L 0, self_mem_nhdsWithin] with w hw hw0
    have h3 : L.weierstrassP w - c = 0 := hEq hw
    have hw0' : w ≠ 0 := hw0
    rw [weierstrassPExcept_zero_eq, show L.weierstrassP w = c by linear_combination h3]
    field_simp
    ring
  have := tendsto_nhds_unique (h1.congr' h2) tendsto_const_nhds
  exact one_ne_zero this.symm

lemma key_half {a : ℂ} (ha : a ∉ L.lattice) (hpa : L.derivWeierstrassP a = 0) (t : ℂ)
    (ht : t ∉ L.lattice) (ht2 : t + a ∉ L.lattice) :
    (L.weierstrassP t - L.weierstrassP a) * (L.weierstrassP (t + a) - L.weierstrassP a)
      = 3 * L.weierstrassP a ^ 2 - L.g₂ / 4 ∧ 3 * L.weierstrassP a ^ 2 - L.g₂ / 4 ≠ 0 := by
  set e := L.weierstrassP a with he
  set Ψ : ℂ → ℂ := fun t ↦ (L.weierstrassP t - e) * (L.weierstrassP (t + a) - e) with hΨ
  set S : Set ℂ := {t | t ∈ L.lattice ∨ t + a ∈ L.lattice} with hSdef
  have hna : -a ∉ L.lattice := fun h ↦ ha (by simpa using L.lattice.neg_mem h)
  have hS : ∀ z, ∀ᶠ w in 𝓝[≠] z, w ∉ S := by
    intro z
    filter_upwards [ev_notMem L z, ev_add_notMem L z a] with w h1 h3
    simp only [S, Set.mem_setOf_eq, not_or]
    exact ⟨h1, h3⟩
  have hper : ∀ (z : ℂ) (l : L.lattice), z ∉ S → Ψ (z + l) = Ψ z := by
    intro z l _
    simp only [Ψ, L.weierstrassP_add_coe]
    rw [show z + l + a = (z + a) + l by ring, L.weierstrassP_add_coe]
  have hdiff : ∀ z, z ∉ S → DifferentiableAt ℂ Ψ z := by
    intro z hz
    simp only [S, Set.mem_setOf_eq, not_or] at hz
    exact ((hasDerivAt_wp L hz.1).differentiableAt.sub_const _).mul
      (((hasDerivAt_wp L hz.2).comp_add_const z a).differentiableAt.sub_const _)
  set h : ℂ → ℂ := fun t ↦ L.weierstrassP (t + a) - e with hh
  have hh_der : ∀ t, t + a ∉ L.lattice → HasDerivAt h (L.derivWeierstrassP (t + a)) t := by
    intro t ht
    exact ((hasDerivAt_wp L ht).comp_add_const t a).sub_const e
  have ha0 : (0 : ℂ) + a ∉ L.lattice := by simpa using ha
  have hhan : AnalyticAt ℂ h 0 := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [ev_nhds_add_notMem L ha0] with w hw
    exact (hh_der w hw).differentiableAt
  have hh0 : h 0 = 0 := by simp [h, e]
  have hh1 : deriv h 0 = 0 := by rw [(hh_der 0 ha0).deriv]; simpa using hpa
  obtain ⟨g, hg, hhg⟩ := order_two' hhan hh0 hh1
  simp only [sub_zero] at hhg
  -- limit at 0
  set R : ℂ → ℂ := fun w ↦ (1 + w ^ 2 * (L.weierstrassPExcept 0 w - e)) * g w with hRdef
  have hR : ContinuousAt R 0 :=
    ((continuousAt_const.add ((continuousAt_id.pow 2).mul
        ((continuousAt_wpE0 L).sub continuousAt_const))).mul hg.continuousAt)
  have hR0 : R 0 = g 0 := by simp [R]
  have hlim0 : Tendsto Ψ (𝓝[≠] 0) (𝓝 (g 0)) := by
    rw [← hR0]
    refine (hR.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hhg] with w hw hw2
    have hw0 : w ≠ 0 := hw
    have h5 : L.weierstrassP (w + a) - e = w ^ 2 * g w := hw2
    simp only [Ψ, R, h5, wp_eq L 0 L.lattice.zero_mem w, sub_zero]
    field_simp
    ring
  -- bounded near -a
  set k : ℂ → ℂ := fun t ↦ L.weierstrassP t - e with hkdef
  have hk_der : ∀ t, t ∉ L.lattice → HasDerivAt k (L.derivWeierstrassP t) t :=
    fun t ht ↦ (hasDerivAt_wp L ht).sub_const e
  have hkan : AnalyticAt ℂ k (-a) := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [(isOpen_compl L).mem_nhds hna] with w hw
    exact (hk_der w hw).differentiableAt
  have hk0 : k (-a) = 0 := by simp [k, e]
  have hk1 : deriv k (-a) = 0 := by
    rw [(hk_der _ hna).deriv, L.derivWeierstrassP_neg, hpa, neg_zero]
  obtain ⟨g2, hg2, hkg⟩ := order_two' hkan hk0 hk1
  have hlimna : ∃ c, Tendsto Ψ (𝓝[≠] (-a)) (𝓝 c) := by
    set R2 : ℂ → ℂ := fun w ↦ g2 w * (1 + (w + a) ^ 2 * (L.weierstrassPExcept 0 (w + a) - e))
    have hR2 : ContinuousAt R2 (-a) := by
      have c1 : ContinuousAt (fun w ↦ L.weierstrassPExcept 0 (w + a)) (-a) :=
        ContinuousAt.comp (g := L.weierstrassPExcept 0) (f := fun w ↦ w + a)
          (by simpa using continuousAt_wpE0 L) (by fun_prop)
      exact hg2.continuousAt.mul (continuousAt_const.add
        (((continuousAt_id.add continuousAt_const).pow 2).mul (c1.sub continuousAt_const)))
    refine ⟨R2 (-a), (hR2.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hkg] with w hw hw2
    have hw0 : w + a ≠ 0 := by
      intro h0; apply hw; simp only [Set.mem_singleton_iff]; linear_combination h0
    have h5 : L.weierstrassP w - e = (w - -a) ^ 2 * g2 w := hw2
    rw [sub_neg_eq_add] at h5
    simp only [Ψ, R2, h5, wp_eq L 0 L.lattice.zero_mem (w + a), sub_zero]
    field_simp
    ring
  have hb : ∀ z ∈ S, ∃ l : L.lattice,
      IsBoundedUnder (· ≤ ·) (𝓝[≠] (z + l)) (fun w ↦ ‖Ψ w‖) := by
    intro z hz
    simp only [S, Set.mem_setOf_eq] at hz
    rcases hz with hz | hz
    · refine ⟨⟨-z, L.lattice.neg_mem hz⟩, ?_⟩
      simpa using hlim0.norm.isBoundedUnder_le
    · refine ⟨⟨-(z + a), L.lattice.neg_mem hz⟩, ?_⟩
      obtain ⟨c, hc⟩ := hlimna
      have e' : z + -(z + a) = -a := by ring
      simp only [e']
      exact hc.norm.isBoundedUnder_le
  obtain ⟨K, hK⟩ := elliptic_const L Ψ S hS hper hdiff hb
  have hKg : K = g 0 := by
    have h2 : Ψ =ᶠ[𝓝[≠] 0] fun _ ↦ K := by
      filter_upwards [hS 0] with w hw using hK w hw
    exact tendsto_nhds_unique tendsto_const_nhds (hlim0.congr' h2)
  -- K ≠ 0
  have hK0 : K ≠ 0 := by
    intro hK0
    apply not_ev_const L ha e
    have hev : ∀ᶠ t in 𝓝[≠] (0 : ℂ), L.weierstrassP (t + a) = e := by
      have hne : ∀ᶠ t in 𝓝[≠] (0 : ℂ), L.weierstrassP t - e ≠ 0 := by
        have hc : ContinuousAt (fun w ↦ 1 + w ^ 2 * (L.weierstrassPExcept 0 w - e)) 0 :=
          continuousAt_const.add ((continuousAt_id.pow 2).mul
            ((continuousAt_wpE0 L).sub continuousAt_const))
        have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), 1 + w ^ 2 * (L.weierstrassPExcept 0 w - e) ≠ 0 :=
          hc.eventually_ne (by simp)
        filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with w hw hw0
        intro hzero
        apply hw
        have hw0' : w ≠ 0 := hw0
        have h6 : L.weierstrassPExcept 0 w - e = -1 / w ^ 2 := by
          rw [weierstrassPExcept_zero_eq]; linear_combination hzero
        rw [h6]; field_simp; ring
      filter_upwards [hS 0, hne] with w hw hw2
      have h7 := hK w hw
      rw [hK0] at h7
      rcases mul_eq_zero.mp h7 with h1 | h1
      · exact absurd h1 hw2
      · exact sub_eq_zero.mp h1
    have ht' := tendsto_add_nhdsNE a (-a)
    rw [add_neg_cancel] at ht'
    filter_upwards [ht'.eventually hev] with w hw
    simpa using hw
  -- the value of K, from the differential equation
  have hode : 4 * (g 0) ^ 2 = g 0 * (12 * e ^ 2 - L.g₂) := by
    have hga : ∀ᶠ t in 𝓝 (0 : ℂ), AnalyticAt ℂ g t := hg.eventually_analyticAt
    have hev2 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), (2 * g t + t * deriv g t) ^ 2 =
        g t * (12 * e ^ 2 - L.g₂ + 12 * e * t ^ 2 * g t + 4 * t ^ 4 * g t ^ 2) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hga,
        nhdsWithin_le_nhds hhg.eventually_nhds, nhdsWithin_le_nhds (ev_nhds_add_notMem L ha0),
        nhdsWithin_le_nhds hhg] with t ht0 htg hthg hta hhgt
      have ht0' : t ≠ 0 := ht0
      have d1 : HasDerivAt (fun s ↦ s ^ 2 * g s) (2 * t * g t + t ^ 2 * deriv g t) t := by
        have := (hasDerivAt_pow 2 t).mul htg.differentiableAt.hasDerivAt
        refine this.congr_deriv ?_
        simp
      have d2 : HasDerivAt h (2 * t * g t + t ^ 2 * deriv g t) t := d1.congr_of_eventuallyEq hthg
      have hu := (hh_der t hta).unique d2
      have hode1 := L.derivWeierstrassP_sq (t + a) hta
      have hode0 := L.derivWeierstrassP_sq a ha
      rw [hpa] at hode0
      have hpt : L.weierstrassP (t + a) = e + t ^ 2 * g t := by
        have h8 : h t = t ^ 2 * g t := hhgt
        simp only [h] at h8
        linear_combination h8
      rw [hu, hpt] at hode1
      have h9 : t ^ 2 * ((2 * g t + t * deriv g t) ^ 2 -
          g t * (12 * e ^ 2 - L.g₂ + 12 * e * t ^ 2 * g t + 4 * t ^ 4 * g t ^ 2)) = 0 := by
        linear_combination hode1 - hode0
      rcases mul_eq_zero.mp h9 with h1 | h1
      · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h1) ht0'
      · linear_combination h1
    have hgc := hg.continuousAt
    have hgdc := hg.deriv.continuousAt
    have c1 : ContinuousAt (fun t ↦ (2 * g t + t * deriv g t) ^ 2) 0 :=
      ((continuousAt_const.mul hgc).add (continuousAt_id.mul hgdc)).pow 2
    have c2 : ContinuousAt (fun t ↦ g t * (12 * e ^ 2 - L.g₂ + 12 * e * t ^ 2 * g t +
        4 * t ^ 4 * g t ^ 2)) 0 :=
      hgc.mul (((continuousAt_const.add ((continuousAt_const.mul (continuousAt_id.pow 2)).mul
        hgc)).add ((continuousAt_const.mul (continuousAt_id.pow 4)).mul (hgc.pow 2))))
    have := tendsto_nhds_unique ((c1.tendsto.mono_left nhdsWithin_le_nhds).congr' hev2)
      (c2.tendsto.mono_left nhdsWithin_le_nhds)
    simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at this
    linear_combination this
  have hKv : K = 3 * e ^ 2 - L.g₂ / 4 := by
    rw [hKg] at hK0 ⊢
    have h10 : g 0 * (4 * g 0 - (12 * e ^ 2 - L.g₂)) = 0 := by linear_combination hode
    rcases mul_eq_zero.mp h10 with h1 | h1
    · exact absurd h1 hK0
    · linear_combination h1 / 4
  refine ⟨?_, hKv ▸ hK0⟩
  rw [← hKv]
  exact hK t (by simp only [S, Set.mem_setOf_eq, not_or]; exact ⟨ht, ht2⟩)

lemma part3 (a : ℂ) (ha : a ∉ L.lattice) (hpa : L.derivWeierstrassP a = 0) (t : ℂ)
    (ht : t ∉ L.lattice) (ht2 : t + a ∉ L.lattice) :
    HasDerivAt (antiderivHalfPeriod L a) (1 / (L.weierstrassP t - L.weierstrassP a)) t := by
  obtain ⟨hk, hK0⟩ := key_half L ha hpa t ht ht2
  have hden : L.weierstrassP t - L.weierstrassP a ≠ 0 := by
    intro h; rw [h, zero_mul] at hk; exact hK0 hk.symm
  have d := ((hasDerivAt_zeta L ht2).comp_add_const t a).add
    ((hasDerivAt_id t).const_mul (L.weierstrassP a))
  have := d.neg.div_const (3 * L.weierstrassP a ^ 2 - L.g₂ / 4)
  unfold antiderivHalfPeriod
  refine this.congr_deriv ?_
  rw [div_eq_div_iff hK0 hden]
  linear_combination hk

end OMAProof

theorem OMA.solution : type_of% @OMA.S_mo_180381.main :=
  ⟨fun L c ↦ OMAProof.part1 L c, fun L a ha hpa t ht hs ↦ OMAProof.part2 L a ha hpa t ht hs,
    fun L a ha hpa t ht ht2 ↦ OMAProof.part3 L a ha hpa t ht ht2⟩
